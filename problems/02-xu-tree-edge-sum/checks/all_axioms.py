#!/usr/bin/env python3
"""Audit every explicitly named declaration in the project's proof files."""
import re
import subprocess
from pathlib import Path

root=Path(__file__).resolve().parents[1]/"formal"
sources=[root/"Xu.lean",*sorted((root/"Xu").glob("*.lean")),root/"Literal.lean"]
# The text screen supplements rather than replaces the kernel and #print axioms.
forbidden=re.compile(r"\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide|bv_decide|"
                     r"implemented_by|extern|trustCompiler|run_tac|elab|macro|set_option|"
                     r"partial|opaque|ofReduceBool|ofReduceNat|run_cmd|initialize)\b")
decl=re.compile(r"^(?:@\[[^\]]+\] )?(?:lemma|theorem|def|structure) ([A-Za-z0-9_.]+)",re.M)
allowed={"propext","Classical.choice","Quot.sound"}
targets=["Xu.sum_existence","Literal.question"]
names=[]
for path in sources:
    content=path.read_text()
    hits=forbidden.findall(content)
    if hits: raise RuntimeError((path,hits))
    namespace="Literal" if path.name=="Literal.lean" else "Xu"
    for n in decl.findall(content):
        names.append(namespace+"."+n)
if len(set(names))!=len(names) or not set(targets)<=set(names): raise RuntimeError(names)
print("Screened",len(sources),"proof files;",len(names),"explicit declaration names",flush=True)
cmd="import Literal\n"+"".join(f"#print axioms {n}\n" for n in names)
run=subprocess.run(["lake","env","lean","--stdin"],input=cmd,cwd=root,capture_output=True,text=True)
if run.returncode:
    print(run.stdout,run.stderr)
    run.check_returncode()
seen={}
for line in run.stdout.splitlines():
    print(line)
    match=re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)",line)
    if not match:
        raise RuntimeError("unrecognized Lean output")
    name,body=match.groups()
    used=set(body.split(", ")) if body else set()
    if name in seen or not used<=allowed:
        raise RuntimeError((name,used))
    seen[name]=used
if set(names)!=set(seen) or any(seen[n]!=allowed for n in targets):
    raise RuntimeError("audit mismatch")
print("PASS: all explicit declarations within the allowlist. Both target theorems use exactly",sorted(allowed))
