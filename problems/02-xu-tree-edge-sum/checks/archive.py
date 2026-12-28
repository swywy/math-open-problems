#!/usr/bin/env python3
"""Create the source archive from the allowlisted files only. No build cache."""
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED, ZIP_STORED
import sys

root=Path(__file__).resolve().parents[1]
fixed=[
    'README.md','notes/research.md','notes/literature.md',
    'formal/lean-toolchain','formal/lakefile.toml','formal/lake-manifest.json',
    'formal/Audit.lean','formal/Xu.lean','formal/Literal.lean',
    'report/report.tex','report/figures.py','report/build.sh',
    'output/pdf/xu-tree-sum-zh.pdf','proof/NOTICE.md','proof/trees.ndjson.gz',
    'checks/nanoda.json'
]
logs=['lake-build-first.log','lean.log','external.log','clean-rebuild.log',
      'tests-pilot.log','tests-full.log','exploration.txt','examples-full.json',
      'illustrations.log','report-build.log','smoke.log','consistency.log']
patterns=['checks/*.py','checks/*.sh','experiments/*.py','examples/*.json',
          'formal/Xu/*.lean','proof/licenses/*.txt']
files=[*fixed,*('logs/'+name for name in logs)]
for pattern in patterns:
    found=sorted(p.relative_to(root).as_posix() for p in root.glob(pattern))
    if not found: raise FileNotFoundError(pattern)
    files.extend(found)
if len(files)!=len(set(files)): raise ValueError('duplicate name')
def add(z,name,data):
    info=ZipInfo('xu-tree-sum/'+name,(2026,12,27,13,0,0))
    info.create_system=3
    info.external_attr=(0o100755 if name.endswith('.sh') else 0o100644)<<16
    kind=ZIP_STORED if name.endswith(('.gz','.pdf')) else ZIP_DEFLATED
    z.writestr(info,data,compress_type=kind,compresslevel=9)
target=Path(sys.argv[1]) if len(sys.argv)>1 else root/'output'/'xu-tree-sum-source.zip'
target.parent.mkdir(parents=True,exist_ok=True)
manifest=[]
with ZipFile(target,'x') as z:
    for name in sorted(files):
        path=root/name
        if path.is_symlink() or not path.is_file() or root not in path.resolve().parents:
            raise ValueError(name)
        data=path.read_bytes()
        if not data: raise ValueError(f'empty file {name}')
        manifest.append(sha256(data).hexdigest()+'  '+name+'\n')
        add(z,name,data)
    add(z,'SHA256SUMS',''.join(manifest).encode('ascii'))
print("entries",len(files)+1,"bytes",target.stat().st_size)
print(sha256(target.read_bytes()).hexdigest(),target.name)

