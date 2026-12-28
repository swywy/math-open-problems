"""Check the frozen export with nanoda and run two negative controls.
Use: python3 checks/run_nanoda.py /path/to/nanoda_bin
"""
from pathlib import Path
import gzip, hashlib, json, subprocess, sys, tempfile, os
root=Path(__file__).resolve().parents[1]
cfg=root/'checks/nanoda.json'
src=root/'evidence/theorem.ndjson.gz'
checker=sys.argv[1] if len(sys.argv)>1 else 'nanoda_bin'
raw=gzip.decompress(src.read_bytes())
print('Bytes',len(raw),'SHA256',hashlib.sha256(raw).hexdigest(),flush=True)
prefix,_,last=raw.rstrip().rpartition(b'\n')
obj=json.loads(last)
final=obj['thm']
if not (b'"str":"conjecture_6_1"' in prefix and final['type']!=final['value']):
    raise ValueError('invalid export or unexpected final declaration')
def run(config,data):
    return subprocess.run([checker,str(config)],input=data,stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT,env=dict(os.environ,RUST_BACKTRACE='0'))
ok=run(cfg,raw)
out=ok.stdout.decode('utf-8','replace')
print(out,flush=True)
if ok.returncode or 'theorem Staircase.conjecture_6_1' not in out or 'Checked 8739 declarations with no errors' not in out or 'skipping exported' in out:
    raise SystemExit('positive test failed')
# Negative control 1. The statement itself is a proposition, not its own proof.
final['value']=final['type']
bad=run(cfg,prefix+b'\n'+json.dumps(obj,separators=(',',':')).encode()+b'\n')
msg=bad.stdout.decode('utf-8','replace')
if not bad.returncode: raise SystemExit('negative test unexpectedly accepted')
print('Negative control 1: changed final proof to its type, rejected with',bad.returncode)
print(msg[:540].strip())
# Negative control 2. Remove one genuinely used axiom from the whitelist.
with tempfile.TemporaryDirectory() as directory:
    temp=Path(directory)/'strict.json'
    data=json.loads(cfg.read_text())
    data['permitted_axioms'].remove('Classical.choice')
    temp.write_text(json.dumps(data))
    bad=run(temp,raw)
    msg=bad.stdout.decode('utf-8','replace')
    if not bad.returncode or 'Classical.choice' not in msg:
        raise SystemExit('whitelist test failed')
    print('Negative control 2: removed Classical.choice, rejected with',bad.returncode)
    print(msg[:230].strip())
print('PASS positive test and both negative controls')
