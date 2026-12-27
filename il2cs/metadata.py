"""global-metadata.dat reader. Layouts are tables per version, so new versions are added as data."""
import struct
from collections import namedtuple

MAGIC = 0xFAB11BAF

_COMMON = ('stringLiteral stringLiteralData string events properties methods paramDefaults fieldDefaults '
           'defaultData marshaledSizes parameters fields genericParams genericConstraints genericContainers '
           'nestedTypes interfaces vtable interfaceOffsets types ')
SECTIONS = {
    31: _COMMON + 'images assemblies fieldRefs referencedAssemblies attributeData attributeRanges '
                  'indirectParams indirectRanges winrtNames winrtStrings exportedTypes',
}
SECTIONS[29] = SECTIONS[31]
SECTIONS[24.1] = _COMMON + ('rgctxEntries images assemblies usageLists usagePairs fieldRefs referencedAssemblies attributeInfo '
                            'attributeTypes indirectParams indirectRanges winrtNames exportedTypes')

# name:format; i = int32, I = uint32, h = int16, H = uint16
RECORDS = {
    31: {
        'types': 'name:i ns:i byval:i declaring:i parent:i element:i container:i flags:I fieldStart:i methodStart:i '
                 'eventStart:i propertyStart:i nestedStart:i interfaceStart:i vtableStart:i offsetStart:i methodCount:H '
                 'propertyCount:H fieldCount:H eventCount:H nestedCount:H vtableCount:H interfaceCount:H offsetCount:H '
                 'bits:I token:I',
        'methods': 'name:i declaring:i returns:i returnToken:I paramStart:i container:i token:I flags:H iflags:H '
                   'slot:H paramCount:H',
        'parameters': 'name:i token:I type:i',
        'fields': 'name:i type:i token:I',
        'properties': 'name:i getter:i setter:i attrs:I token:I',
        'events': 'name:i type:i add:i remove:i raise_:i token:I',
        'images': 'name:i assembly:i typeStart:i typeCount:i exportedStart:i exportedCount:i entry:i token:I '
                  'attrStart:i attrCount:i',
        'assemblies': 'image:i token:I refStart:i refCount:i name:i culture:i key:i algorithm:I hashSize:i flags:I '
                      'major:i minor:i build:i revision:i keyA:I keyB:I',
        'genericContainers': 'owner:i count:i isMethod:i start:i',
        'genericParams': 'owner:i name:i constraintStart:h constraintCount:h num:H flags:H',
        'fieldDefaults': 'field:i type:i data:i',
        'paramDefaults': 'param:i type:i data:i',
        'attributeRanges': 'token:I start:I',
        'stringLiteral': 'length:I data:i',
        'fieldRefs': 'type:i field:i',
        'interfaceOffsets': 'type:i offset:i',
    },
}
RECORDS[29] = dict(RECORDS[31])
RECORDS[29]['methods'] = RECORDS[31]['methods'].replace('returnToken:I ', '')
RECORDS[24.1] = dict(RECORDS[31])
del RECORDS[24.1]['attributeRanges']
RECORDS[24.1].update({
    'types': RECORDS[31]['types'].replace('byval:i ', 'byval:i byref:i ').replace('container:i ', 'rgctxStart:i rgctxCount:i container:i '),
    'methods': 'name:i declaring:i returns:i paramStart:i container:i methodIndex:i invoker:i wrapper:i rgctxStart:i rgctxCount:i '
               'token:I flags:H iflags:H slot:H paramCount:H',
    'assemblies': 'image:i token:I refStart:i refCount:i name:i culture:i hash:i key:i algorithm:I hashSize:i flags:I '
                  'major:i minor:i build:i revision:i keyA:I keyB:I',
    'rgctxEntries': 'kind:i data:i',
    'usageLists': 'start:I count:I',
    'usagePairs': 'target:I source:I',
    'attributeInfo': 'token:I start:i count:i',
})


class Metadata:
    def __init__(self, path):
        with open(path, 'rb') as f:
            self.data = d = f.read()
        self.added = []
        magic, self.version = struct.unpack_from('<Ii', d)
        if magic != MAGIC:
            raise ValueError('metadata is encrypted or damaged (magic %#x)' % magic)
        if self.version == 24: self.version = self._minor()
        if self.version not in SECTIONS:
            raise ValueError('metadata version %s is not supported yet' % self.version)
        names = SECTIONS[self.version].split()
        self.sections = {n: struct.unpack_from('<ii', d, 8 + 8 * i) for i, n in enumerate(names)}
        for key, spec in RECORDS[self.version].items():
            setattr(self, key, self._records(key, spec))
        for key in ('nestedTypes', 'interfaces', 'genericConstraints', 'vtable', 'referencedAssemblies'):
            start, size = self.sections[key]
            setattr(self, key, struct.unpack_from('<%di' % (size // 4), d, start))

    def _minor(self):
        """Unity changed version 24 five times without giving it another number; the size of the header and of the records tell which one it is."""
        head = struct.unpack_from('<i', self.data, 8)[0]
        images = struct.unpack_from('<ii', self.data, 8 + 8 * 21)
        types = struct.unpack_from('<ii', self.data, 8 + 8 * 19)
        width = struct.calcsize('<' + ''.join(p.split(':')[1] for p in RECORDS[24.1]['types'].split()))
        if head == 0x110 and images[1] % 40 == 0 and types[1] % width == 0: return 24.1
        return 24

    def _records(self, key, spec):
        pairs = [p.split(':') for p in spec.split()]
        layout = struct.Struct('<' + ''.join(p[1] for p in pairs))
        row = namedtuple(key, [p[0] for p in pairs])
        start, size = self.sections[key]
        if size % layout.size:
            raise ValueError('layout of %s does not fit version %s' % (key, self.version))
        return [row._make(x) for x in layout.iter_unpack(self.data[start:start + size])]

    def named(self, name):
        """An index for a name that is not in the file."""
        self.added.append(name)
        return (1 << 40) + len(self.added) - 1

    def string(self, index):
        if index >> 40: return self.added[index - (1 << 40)]
        start = self.sections['string'][0] + index
        return self.data[start:self.data.index(b'\0', start)].decode('utf-8', 'replace')

    def literal(self, index):
        s = self.stringLiteral[index]
        start = self.sections['stringLiteralData'][0] + s.data
        return self.data[start:start + s.length].decode('utf-8', 'replace')
