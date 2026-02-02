import argparse
import traceback
import struct
import os
import sys

DEBUG = False

FWDT_TYPE_BYTE = 0x00
FWDT_TYPE_USHORT = 0x10
FWDT_TYPE_UINT = 0x20
FWDT_TYPE_ARRAY = 0x40
FWDT_TYPE_END = 0x50

CONTENT_MAP = {
    0x0008: ("boot_firmware.bin"),
    0x02BD: ("firmware.bin"),
    0x0321: ("jepp.bin"),
    0x0381: ("bmap.bin"),
    0x03C1: ("BB.bin"),
    0x03D5: ("audio_data1.bin"),
    0x03D6: ("audio_data2.bin"),
    0x0401: ("external.bin"),
    0x0505: ("firmware_file.bin"),
    0x0510: ("logo.bin"),
    0x0533: ("dskimg_0533.img"),
    0x0555: ("fw_0555.bin"),
    0x0566: ("files.bin"),
    0x057F: ("resources_057F.bin"),
    0x0588: ("data.txt"),
    0x059E: ("resources_059E.bin"),
    0x05A2: ("boot.img"),
    0x05A5: ("font.ttf"),
    0x05F9: ("embedded1.gcd"),
    0x05FA: ("embedded2.gcd"),
    0x05FB: ("embedded3.gcd"),
    0x05FD: ("embedded4.gcd"),
    0x05FE: ("embedded5.gcd")
}

def as_u32(buffer, offset):
    return int.from_bytes(buffer[offset : offset + 4], "little")
    
def as_u16(buffer, offset):
    return int.from_bytes(buffer[offset : offset + 2], "little")

def read_uint(handle):
    return int.from_bytes(handle.read(4), "little")

def read_ushort(handle):
    return int.from_bytes(handle.read(2), "little")

def read_at(handle, position, size):
    saved_position = handle.tell()
    handle.seek(position, os.SEEK_SET)
    data = handle.read(size)
    handle.seek(saved_position, os.SEEK_SET)
    return data

def logd(message):
    if DEBUG:
        print("[DB]", message)

def logw(message):
    print("[?] WARNING:", message)

def loge(message):
    print("[!] ERROR:", message)

class FDR_Field:
    def __init__(self, id, type):
        self.id = id
        self.type = type
        self.data = None

class FirmwareDescriptorRecord:
    def __init__(self):
        self.field_list = [] 
        self.field_map = {}

    def add_field(self, id, type):
        field = FDR_Field(id, type)
        self.field_list.append(field)
        self.field_map[(id, type)] = field
    
    def get_field_value(self, id, type):
        try:
            return self.field_map[(id, type)].data
        except KeyError:
            return None


class FirmwareStream:
    def __init__(self, descriptor, records):
        self.descriptor = descriptor
        self.size = descriptor.get_field_value(21, FWDT_TYPE_UINT)
        self.id = descriptor.get_field_value(10, FWDT_TYPE_USHORT)
        self.key = descriptor.get_field_value(10, FWDT_TYPE_BYTE)
        self.records = records
        self.record_count = len(records)
        self.current_index = 0
        self.trans_table = bytes([b ^ self.key for b in range(256)])
        total_size = sum(r.size for r in records)
        if total_size > self.size:
            logw(f"Data will be truncated for stream {self.id}, this may be just padding.")
        if total_size < self.size:
            loge(f"Not enough data found for stream {self.id}!")
            raise Exception()

class GCDRecord:
    def __init__(self, handle):
        self.handle = handle
        self.id = read_ushort(handle)
        self.size = read_ushort(handle)
        self.data_position = handle.tell()

    def get_data(self):
        return read_at(self.handle, self.data_position, self.size)

class GCD:
    def __init__(self, path):
        self.handle = open(path, mode='rb')
        self.size = os.path.getsize(path)
        self.records = []
        self.firmware_descriptors = []
        self.firmware_records = {}
        self.firmware = []
        self.copyright = None
        self.part_number = ""
        self.__parse()
    
    def close(self):
        self.handle.close()

    def __read_fw_descriptor_type_record(self, data, length):
        offset = 0
        fdr = FirmwareDescriptorRecord()
        if length > 0 and length & 1 == 0:
            while offset < length:
                id   = data[offset]
                type = data[offset + 1]
                fdr.add_field(id, type)
                offset += 2
        else:
            return 0
        self.firmware_descriptors.append(fdr)
        return 1
    
    def __read_fw_descriptor_record(self, data, length):
        offset = 0
        fdr = self.firmware_descriptors[-1]
        for field in fdr.field_list:
            logd(f"Reading field id={field.id} type={hex(field.type)}")
            if field.type == FWDT_TYPE_BYTE:
                if offset >= length:
                    return 0
                field.data = data[offset]
                offset += 1
            elif field.type == FWDT_TYPE_USHORT:
                if offset + 2 > length:
                    return 0
                field.data = as_u16(data, offset)
                offset += 2
            elif field.type == FWDT_TYPE_UINT:
                if offset + 4 > length:
                    return 0
                field.data = as_u32(data, offset)
                offset += 4
            elif field.type == FWDT_TYPE_ARRAY:
                if offset + 31 > length:
                    return 0
                field.data = data[offset:offset+31]
                offset += 31
            elif field.type == FWDT_TYPE_END:
                return 1
            else:
                logw(f"Unknown field type: {hex(field.type)}")
                continue
        return 1
    
    def __decode_part_number(self, data, length):
        if length == 2:
            return hex(as_u16(data, 0))
        elif length == 9:
            part_number = ""
            bit_accumulator = 0
            bits_available = 0
            for byte in data:
                bit_accumulator |= (byte << bits_available)
                bits_available += 8
                while bits_available >= 6:
                    val = bit_accumulator & 0x3F
                    part_number += chr(val + 0x20)
                    bit_accumulator >>= 6
                    bits_available -= 6
            return part_number[::-1]
    
    def __handle_record(self, record):
        if record.id == 0x0001: # checkpoint
            self.handle.seek(record.size, os.SEEK_CUR)
        elif record.id == 0x0002: # filler record
            self.handle.seek(record.size, os.SEEK_CUR)
        elif record.id == 0x0003: # part number
            if record.size > 0:
                data = self.handle.read(record.size)
                self.part_number = self.__decode_part_number(data, record.size)
        elif record.id == 0x0005: # copyright
            if record.size > 0:
                self.copyright = self.handle.read(record.size)
        elif record.id == 0x0006: # fw descriptor type
            data = self.handle.read(record.size)
            if not self.__read_fw_descriptor_type_record(data, record.size):
                loge(f"Invalid type record at {hex(record.data_position)}")
                self.close()
                quit()
        elif record.id == 0x0007: # fw descriptor
            data = self.handle.read(record.size)
            if not self.__read_fw_descriptor_record(data, record.size):
                loge(f"Invalid descriptor record at {hex(record.data_position)}")
                self.close()
                quit()
        elif record.id == 0xffff: # end record
            return 0
        else:
            self.firmware_records.setdefault(record.id, []).append(record)
            self.handle.seek(record.size, os.SEEK_CUR)
        return 1

    def __parse(self):
        logd(f"parsing content... [size={self.size}]")
        magic = self.handle.read(6)
        if magic != b'GARMIN':
            raise Exception("Invalid GCD magic!")
        version = read_ushort(self.handle)
        if version != 100:
            raise Exception("Invalid GCD version!")
        while self.handle.tell() < self.size:
            record = GCDRecord(self.handle)
            self.records.append(record)
            if self.__handle_record(record) == 0:
                break
    
    def next_firmware_chunk(self, firmware):
        if (firmware.current_index >= firmware.record_count):
            return None
        record = firmware.records[firmware.current_index]
        chunk = record.get_data()
        if firmware.key is not None and firmware.key != 0x00:
            chunk = chunk.translate(firmware.trans_table)
        firmware.current_index += 1
        return chunk
    
    def read_firmware(self):
        firm = None
        if len(self.firmware) != 0:
            return self.firmware
        for desc in self.firmware_descriptors:
            id = desc.get_field_value(10, FWDT_TYPE_USHORT)
            records = self.firmware_records.get(id)
            if records is None:
                continue
            try:
                firm = FirmwareStream(desc, records)
            except:
                continue
            self.firmware.append(firm)
        return self.firmware

def gcd_extract(extdir, gcd):
    os.makedirs(extdir, exist_ok=True)
    filename = None
    firmwares = gcd.read_firmware()
    if gcd.copyright is not None:
        with open(os.path.join(extdir, "COPYRIGHT.TXT"), mode="wb") as file:
            file.write(gcd.copyright)
    for firm in firmwares:
        if firm.id in CONTENT_MAP:
            filename = CONTENT_MAP[firm.id]
        else:
            filename = hex(firm.id) + ".bin"
        size = firm.size
        with open(os.path.join(extdir, filename), mode="wb") as file:
            written = 0
            while True:
                chunk = gcd.next_firmware_chunk(firm)
                if chunk is None:
                    break
                remaining = size - written
                if len(chunk) > remaining:
                    chunk = chunk[:remaining]
                    file.write(chunk)
                    break
                file.write(chunk)
                written += len(chunk)
    print(f"Extracted to \"{extdir}\"")

parser = argparse.ArgumentParser(description="Garmin firmware extractor (v1.0)")
parser.add_argument("-i", "--input", help="Input .GCD file")
parser.add_argument("-d", "--extdir", default=None, help="Extraction destination")
args = parser.parse_args()

try:
    if not args.input:
        parser.print_help(sys.stderr)
        quit()
    gcd = GCD(args.input)
    print("<== Firmware Info ==>")
    print("Record count:", len(gcd.records))
    copyright = ""
    if gcd.copyright is not None:
        copyright = gcd.copyright.decode('utf-8')
    print("Copyright:", copyright)
    print("Part number:", gcd.part_number)
    print("Contents:", len(gcd.firmware_descriptors))
    if args.extdir is not None:
        gcd_extract(args.extdir, gcd)
    gcd.close()
except Exception as e:
    print("Error while reading the input file! Error:", repr(e))
    print(traceback.format_exc())
    quit()
    