#!/usr/bin/env python3
"""Negative controls for the external checker, using private temporary copies.

Run after a successful check. The original compressed export is read-only.
"""
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

def controls(binary, source):
    ref=json.loads(Path(__file__).with_name("nanoda.json").read_text())
    ref["pp_to_stdout"]=False
    ref["pp_declars"]=[]
    with tempfile.TemporaryDirectory() as tmp:
        file=Path(tmp)/"test.ndjson"
        cfg=Path(tmp)/"test.json"
        ref["use_stdin"]=False
        ref["export_file_path"]=str(file)
        def run(label):
            cfg.write_text(json.dumps(ref))
            p=subprocess.run([binary,str(cfg)],capture_output=True,text=True,
                             env=dict(os.environ,RUST_BACKTRACE="0"))
            print(label,"exit",p.returncode)
            print((p.stderr or p.stdout).strip()[:700])
            if not p.returncode:
                raise RuntimeError("negative control accepted")
            return p.stderr+p.stdout
        names={0:""}
        count=0
        with file.open("wb") as dst,gzip.open(source,"rb") as f:
            for line in f:
                if line.startswith(b'{"in":'):
                    d=json.loads(line)
                    a=d.get("str",d.get("num"))
                    prefix=names[a["pre"]]
                    names[d["in"]]=(prefix+"." if prefix else "")+str(a.get("str",a.get("i")))
                elif line.startswith(b'{"thm":'):
                    d=json.loads(line)
                    decl=d["thm"]
                    if names[decl["name"]]=="Literal.question":
                        # Replace ONLY its proof with its own statement.
                        # The latter has type Prop, not the required proposition.
                        count+=1
                        decl["value"]=decl["type"]
                        line=json.dumps(d,separators=(",",":")).encode()+b"\n"
                dst.write(line)
        if count!=1: raise ValueError("unexpected theorem count")
        first=run("incorrect proof of Literal.question")
        if "def_eq" not in first and "mismatch" not in first.lower():
            raise ValueError("unexpected checker failure; inspect log")
        ref["permitted_axioms"].remove("Classical.choice")
        with file.open("wb") as dst,gzip.open(source,"rb") as f:
            while chunk:=f.read(2**20):
                dst.write(chunk)
        second=run("intact proof with Classical.choice disallowed")
        if "choice" not in second.lower():
            raise ValueError("unexpected checker failure; inspect log")
        print("PASS: both negative controls rejected")

if __name__=="__main__":
    controls(sys.argv[1],sys.argv[2])
