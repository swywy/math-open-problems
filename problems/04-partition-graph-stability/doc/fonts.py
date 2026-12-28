"""Materialize static Noto CJK font weights for the optional report generator."""
from pathlib import Path
from hashlib import sha256
from urllib.request import urlopen
from fontTools.ttLib import TTFont
from fontTools.varLib.instancer import instantiateVariableFont
import sys

sources = {
    "NotoSansSC": ("a85815a42757630ce188fdad368c2dfc444d4773",
                   "a3041811a78c361b1de50f953c805e0244951c21c5bd412f7232ef0d899af0da"),
    "NotoSerifSC": ("8b0a1d0f5983c89bc2b93f1b5fb55f9e252744b5",
                    "050080d9255a86808f2945bffac582b31ef32bc36411ce29563b4961670c66f9"),
}
target = Path(sys.argv[1]) if len(sys.argv)>1 else Path('.fonts')
target.mkdir(exist_ok=True, parents=True)
for name,(rev,digest) in sources.items():
    path=target/(name+'.ttf')
    url=f'https://raw.githubusercontent.com/google/fonts/{rev}/ofl/{name.lower()}/{name}%5Bwght%5D.ttf'
    if path.is_file():
        data=path.read_bytes()
    else:
        print('Fetching', url,flush=True)
        with urlopen(url,timeout=120) as f:
            data=f.read()
    if sha256(data).hexdigest()!=digest:
        raise RuntimeError(f"Font hash mismatch for {name}")
    if not path.is_file():
        path.write_bytes(data)
for name,w,out in [('NotoSansSC',700,'bold'),('NotoSerifSC',430,'body'),('NotoSansSC',450,'sans')]:
    print('Generating',out,flush=True)
    f=TTFont(target/(name+'.ttf'))
    v=instantiateVariableFont(f,{'wght':w},inplace=True)
    v.save(target/(out+'.ttf'))
