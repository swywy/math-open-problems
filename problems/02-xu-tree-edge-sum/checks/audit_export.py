#!/usr/bin/env python3
"""Inspect the emitted declaration names. This is not a proof checker."""
import gzip
import hashlib
import json
import sys
from collections import Counter

def audit(path):
    stream=gzip.open(path,"rb") if path.endswith(".gz") else open(path,"rb")
    names={0: ""}
    types=Counter()
    used,roots=set(),set()
    targets={"Xu.sum_existence","Literal.question"}
    expected={"propext","Classical.choice","Quot.sound"}
    digest=hashlib.sha256()
    with stream as f:
        for n,line in enumerate(f,1):
            digest.update(line)
            if n==1:
                print("export metadata",json.loads(line)["meta"])
            if line.startswith(b'{"in":'):
                d=json.loads(line)
                a=d.get("str",d.get("num"))
                prefix=names[a["pre"]]
                names[d["in"]]=(prefix+"." if prefix else "")+str(a.get("str",a.get("i")))
            elif line.startswith((b'{"axiom":',b'{"thm":',b'{"def":',b'{"opaque":')):
                d=json.loads(line)
                kind=next(iter(d))
                types[kind]+=1
                body=d[kind]
                name=names[body["name"]]
                if kind=="axiom": used.add(name)
                if kind=="thm" and name in targets and isinstance(body.get("value"),int):
                    roots.add(name)
    print("NDJSON records",n,"SHA256 of decompressed bytes",digest.hexdigest())
    print("selected record types",dict(sorted(types.items())))
    print("theorem records",sorted(roots))
    print("axiom records",sorted(used))
    if used!=expected or targets!=roots:
        raise ValueError("unexpected axioms or missing targets")
    print("PASS record inventory only. Type checking is a separate step.")

if __name__=="__main__":
    audit(sys.argv[1])
