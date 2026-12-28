"""Recheck the optional PDF's internal structure and source links. Requires pypdf."""
import sys
from pathlib import Path
from pypdf import PdfReader
if not __debug__:
    raise RuntimeError("Do not run with Python -O")
path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent.parent/'doc'/'研究报告.pdf'
r=PdfReader(str(path),strict=True)
assert not r.is_encrypted
assert len(r.pages)==len(r.outline)==8
assert '猜想 6.1' in r.metadata.title
pages=['划分图的稳定阈值与端点边数','从原图到两座阶梯','把额外的格子分到两端','一条边的并集只多一格',
       '从完全图中扣除两条路径','不枚举原图也能算出稳定边数','机器检查的命题与信任边界','如何复核结果与查重范围']
links=[]
for i,p in enumerate(r.pages):
    text=''.join(p.extract_text().split())
    assert pages[i] in text and pages[i]==r.outline[i].title
    assert '\ufffd' not in text and len(text)>290
    assert 594<float(p.mediabox.width)<596 and 840<float(p.mediabox.height)<843
    if i==6:
        for key in ['8,739','Staircase.conjecture_6_1','Lean.trustCompiler','propext','Quot.sound','Classical.choice','native_decide']:
            assert key in text,key
    for obj in p.get('/Annots',[]):
        a=obj.get_object()
        assert a['/Subtype']=='/Link' and a['/A']['/S']=='/URI'
        url=a['/A']['/URI']
        assert url.startswith('https://')
        links.append(url)
    print('page',i+1,'OK',len(text),'non-space characters')
assert len(links)==10 and len(set(links))==9
assert links.count('https://arxiv.org/pdf/2612.35794v1#page=6')==2
assert links.count('https://arxiv.org/pdf/2612.35794v1#page=2')==1
print('PASS 8 pages, 8 bookmarks, 10 links (9 distinct)')
