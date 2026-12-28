#!/usr/bin/env python3
"""Check cross-references and recorded outputs, not the mathematics.

Optional --pdf also checks the supplied PDF with pypdf, without opening links.
No local Lean installation or package downloads needed.
"""
from pathlib import Path
from argparse import ArgumentParser
from hashlib import sha256
import re
import gzip
import json

base=Path(__file__).resolve().parents[1]
def read(file):
    return (base/file).read_text(encoding='utf-8')
def require(test,details):
    if not test:
        raise ValueError(details)
def main(check_pdf):
    tex=read('report/report.tex')
    lean=read('logs/lean.log')
    ext=read('logs/external.log')
    tests=read('logs/tests-full.log')
    check=read('logs/clean-rebuild.log')
    refs=[name for items in re.findall(r'^\\proofref\{([^}]+)\}',tex,re.M)
          for name in items.replace(r'\_','_').split(', ')]
    require(len(refs)>=30 and all(f"'{name}' " in lean for name in refs), refs)
    print("Lean names in report footers checked against audit output",len(refs))
    for name in ('Xu.sum_existence','Literal.question'):
        require(f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" in lean,name)
        require('theorem '+name+'.' in ext,name)
    for s in ['PASS: replay from imports','PASS: fresh replay of Literal including its imports',
              'Screened 16 proof files; 157 explicit declaration names','exit code 0']:
        require(s in lean,s)
    for s in ['Checked 10055 declarations with no errors','PASS: both negative controls rejected',
              "axiom records ['Classical.choice', 'Quot.sound', 'propext']"]:
        require(s in ext and s in check,s)
    require('PASS: decompressed proof bytes identical after clean project build' in check,'clean export')
    digest=sha256()
    with gzip.open(base/'proof/trees.ndjson.gz','rb') as f:
        while buf:=f.read(2**20):
            digest.update(buf)
    require(all(digest.hexdigest() in log for log in (ext,check)), 'export checksum')
    print("Reference export digest matches both logs",digest.hexdigest())
    for s in ['modular multiset-target checks 2174501 moduli 1.. 10 random 5000',
              'degree pairs 32 232107 cumulative 835242',
              'unlabeled trees 20 823065 cumulative including singleton 1346024',
              'random including subdivisions 10000','large path star random 10000',
              'negative certificate tests rejected 11 of 11']:
        require(s in tests,s)
    require(tests.strip().endswith('PASS'),'test completion')
    samples=json.loads(read('logs/examples-full.json'))
    coverage=json.loads(tests.split('several branches) ')[1].splitlines()[0])
    require(set(samples)==set(coverage) and min(coverage.values())>0,'coverage')
    print("Test counters and sample coverage agree",len(coverage),"trace keys")
    if check_pdf:
        from pypdf import PdfReader
        r=PdfReader(base/'output/pdf/xu-tree-sum-zh.pdf')
        require(len(r.pages)==14,'page count')
        urls=set()
        for i,p in enumerate(r.pages,1):
            text=p.extract_text()
            require('公开数学问题研究计划' in text and '\ufffd' not in text,i)
            require(text.strip().endswith(str(i)+' / 14'),i)
            for ref in p.get('/Annots',[]):
                action=ref.get_object()['/A']
                require(action['/S']=='/URI' and action['/URI'].startswith('https://'),action)
                urls.add(str(action['/URI']))
        expected=set(re.findall(r'\\src\{(https://[^}]+)\}',tex))
        require(urls==expected,urls.symmetric_difference(expected))
        print("PDF pages",len(r.pages),"distinct HTTPS references",len(urls))
    print("PASS: document/log consistency only")

if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('--pdf',action='store_true')
    main(parser.parse_args().pdf)

