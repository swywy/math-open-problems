#!/usr/bin/env python3
"""Build the Chinese paper from local files, with vector diagrams from the actual solutions."""
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from math import log10

from pypdf import PdfReader, PdfWriter
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont

ROOT = Path(__file__).resolve().parents[1]
HERE = Path(__file__).resolve().parent
TMP, OUT = ROOT/'tmp'/'pdfs', ROOT/'output'/'pdf'
sys.path.insert(0,str(ROOT))
from src import blocks, series

TEAL, DARK, GOLD = map(HexColor, ('#00766C','#143149','#A85E1E'))
MID, SOFT, LINE = map(HexColor, ('#476376','#95ABB5','#D3E0E4'))
TINT = HexColor('#FBEECF')
FONTFOLDER = Path(os.environ.get('DEJAVU_DIR','/usr/share/fonts/truetype/dejavu'))
for tag,name in [('DVS','DejaVuSans'),('DVB','DejaVuSans-Bold'),('DVM','DejaVuSansMono')]:
    pdfmetrics.registerFont(TTFont(tag, str(FONTFOLDER/(name+'.ttf'))))


def label(c,x,y,txt,size=8,color=DARK,font="DVS",align="center"):
    c.setFillColor(color)
    c.setFont(font,size)
    {'center':c.drawCentredString, 'left':c.drawString, 'right':c.drawRightString}[align](x,y,txt)


def diagram(c,m,w,cx,cy,step,highlight=(),axes=False):
    if not blocks.dominated(m,w):
        raise ValueError('diagram not dominating')
    n = len(w)
    x0 = cx-(n-1)*step/2
    ymax = cy+(m-1)*step/2
    ymin = cy-(m-1)*step/2
    for j in highlight:
        c.setFillColor(TINT)
        c.roundRect(x0+(j-.41)*step,ymin-.42*step,step*.82,(m-.16)*step,3,fill=1,stroke=0)
    c.setStrokeColor(LINE)
    c.setLineWidth(.8)
    for j in range(n):
        x = x0+j*step
        c.line(x,ymin,x,ymax)
        if axes:
            label(c,x,ymax+step*.65,str(j+1),7.5,GOLD if j in highlight else MID,'DVM')
    for i in range(m):
        y = ymax-i*step
        c.line(x0,y,x0+step*(n-1),y)
        if axes:
            label(c,x0-.79*step,y-2.4,str(i+1),7.5,MID,'DVM')
        for j,z in enumerate(w):
            x = x0+j*step
            chosen = (z>>i)&1
            c.setFillColor((GOLD if j in highlight else TEAL) if chosen else SOFT)
            c.circle(x,y,step*(.234 if chosen else .078),stroke=0,fill=1)


def figures():
    c=Canvas(str(TMP/'hero.pdf'),pagesize=(470,176),invariant=1)
    w=blocks.solutions(7,2)
    for i,word in enumerate(w):
        diagram(c,7,word,118+232*i,88,20.8,(3,),True)
        label(c,118+232*i,4,blocks.display(word),9.3,DARK,'DVM')
    c.setStrokeColor(LINE)
    c.line(233,16,233,162)
    c.save()
    c=Canvas(str(TMP/'blocks.pdf'),pagesize=(470,134),invariant=1)
    for m,cx,step in [(5,78,18.8),(6,246,16.6),(7,402,15.7)]:
        v=blocks.BLOCK[m]
        diagram(c,m,v,cx,75,step,(0,len(v)-1))
        label(c,cx,6,f'{m} × {len(v)}',9.6,MID,'DVB')
    c.setStrokeColor(LINE)
    for x in (156,333): c.line(x,15,x,124)
    c.save()
    c=Canvas(str(TMP/'growth.pdf'),pagesize=(470,161),invariant=1)
    rec=json.loads((ROOT/'data/series.json').read_text())[-1]
    xx=lambda i: 36+i*16.65
    yy=lambda v: 22+log10(v)*13.45
    for j in range(0,9,2):
        y=yy(10**j)
        c.setStrokeColor(LINE)
        c.setLineWidth(.55)
        c.line(xx(0),y,xx(25),y)
        label(c,26,y-2.1,['1','100','10⁴','10⁶','10⁸'][j//2],7.8,MID,'DVS','right')
    for j in range(0,26,5):
        label(c,xx(j),8,str(j),8,MID,'DVM')
    label(c,464,8,'j',8.5,MID,'DVS')
    for row,color in zip(rec['residues'],(MID,TEAL,GOLD)):
        r=row['r']
        vals=series.expand(row['numerator'],row['denominator'],26)
        if vals != row['initial'][:26]:
            raise ValueError("plotted coefficients do not match")
        c.setLineWidth(1.25)
        c.setStrokeColor(color)
        c.setFillColor(color)
        for j,v in enumerate(vals):
            if j>0:
                c.line(xx(j-1),yy(vals[j-1]),xx(j),yy(v))
            if r==1:
                c.rect(xx(j)-1.45,yy(v)-1.45,2.9,2.9,stroke=0,fill=1)
            elif r==2:
                c.circle(xx(j),yy(v),1.85,stroke=0,fill=1)
            else:
                path=c.beginPath()
                path.moveTo(xx(j),yy(v)+2.4)
                path.lineTo(xx(j)-2.1,yy(v)-1.65)
                path.lineTo(xx(j)+2.1,yy(v)-1.65)
                path.close()
                c.drawPath(path,fill=1,stroke=0)
        x=43+(r-1)*56
        label(c,x,150,f'r = {r}',8.4,color,'DVB','left')
    c.save()

PAGES = [
    ('结论与范围','RESULTS'),
    ('支配集与逐列归纳','TRANSFER'),
    ('覆盖全部长度的短证书','PERIODICITY'),
    ('所有最优解的构造','CLASSIFICATION'),
    ('逐边不等式与取等计数','LOCAL BOUNDS'),
    ('两种活状态固定点','FIXED POINTS'),
    ('形式化陈述和核验结果','VERIFICATION'),
    ('附录一  全长度递推的证明','APPENDIX   /   RECURRENCES'),
    ('附录二  十五个生成函数','APPENDIX   /   FORMULAS'),
    ('附录三  宽七的增长分化','APPENDIX   /   GROWTH'),
    ('文献、检索范围与复现','SOURCES'),
]



def table():
    records=json.loads((ROOT/'data/series.json').read_text(encoding='utf-8'))
    text=[]
    for idx,record in enumerate(records):
        m=record['width']
        if idx: text.append(r'\midrule')
        for d in record['residues']:
            r=d['r']
            if 'degree' in d:
                e=d['degree']+1
                den='A' if e==1 else 'A^'+str(e)
                lead=d['leading']
            else:
                den='A^2Q' if r==2 else 'A^3BQ^2'
                lead=r'\ast'
            coeffs=[str(y) for y in d['numerator']]
            label=str(m) if r==1 else ''
            digits=', '.join(coeffs)
            line=' & '.join([label,str(r),r'\('+den+r'\)', r'\('+lead+r'\)'])
            if len(digits)>65:
                first=', '.join(coeffs[:11])
                last=', '.join(coeffs[11:])
                text.append(line+r' & \blk{['+first+r',}\\[-1pt]')
                text.append(r' & & & & \blk{ '+last+r']}\\')
            else:
                text.append(line+r' & \blk{['+digits+r']}\\')
    (TMP/'series-table.tex').write_text('\n'.join(text)+'\n',encoding='utf-8')


def decorate(pdf):
    src = PdfReader(str(pdf))
    if len(src.pages) != len(PAGES):
        raise ValueError(f'{len(src.pages)} pages rendered, expected {len(PAGES)}')
    dst=PdfWriter(clone_from=src)
    for i,(title,tag) in enumerate(PAGES):
        page=dst.pages[i]
        w,h=float(page.mediabox.width),float(page.mediabox.height)
        data=io.BytesIO()
        overlay=Canvas(data,pagesize=(w,h),invariant=1)
        left,right=59.52,w-59.52
        overlay.setFillColor(TEAL)
        overlay.rect(left,h-41,4.6,8.1,fill=1,stroke=0)
        label(overlay,left+11,h-40.3,'GRID DOMINATION',8.2,DARK,'DVB','left')
        label(overlay,right,h-40.3,tag,7.8,TEAL,'DVB','right')
        overlay.setLineWidth(.58)
        overlay.setStrokeColor(LINE)
        overlay.line(left,h-50.8,right,h-50.8)
        overlay.line(left,49,right,49)
        label(overlay,left,33,'SU ET AL.    /    CONJECTURE 1',7.6,MID,'DVB','left')
        label(overlay,right,32.6,f'{i+1:02d}    /    {len(PAGES):02d}',8,TEAL,'DVM','right')
        overlay.save()
        data.seek(0)
        page.merge_page(PdfReader(data).pages[0])
        dst.add_outline_item(title,i)
    dst.add_metadata({'/Title':'矩形网格的最小支配集计数','/Author':'Codex',
                      '/Subject':'Su 等《Dominion on Grids》猜想 1 的证明、分类与可复查证书',
                      '/Keywords':'domination, dominion, grids, transfer, Lean 4, 支配集'})
    target=OUT/'dominion.pdf'
    with target.open('wb') as h:
        dst.write(h)
    for i,page in enumerate(PdfReader(target).pages):
        text=page.extract_text()
        if len(text)<130 or '\ufffd' in text:
            raise ValueError(f'check text layer of page {i+1}')
    print(f'{target}: {len(PAGES)} pages, {target.stat().st_size} bytes')


def main():
    TMP.mkdir(parents=True,exist_ok=True)
    OUT.mkdir(parents=True,exist_ok=True)
    env=dict(os.environ)
    for k,d in [('XDG_CACHE_HOME','cache'),('TEXMFVAR','texmf-var'),('TEXMFCONFIG','texmf-config')]:
        (TMP/d).mkdir(exist_ok=True)
        env[k]=str(TMP/d)
    env['SOURCE_DATE_EPOCH']='1798329600'
    figures()
    table()
    shutil.copyfile(HERE/'main.tex',TMP/'main.tex')
    cmd=['xelatex','-no-shell-escape','-halt-on-error','-interaction=nonstopmode','main.tex']
    run=subprocess.run(cmd,cwd=TMP,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if run.returncode==0 and b'Rerun to get /PageLabels' in run.stdout:
        run=subprocess.run(cmd,cwd=TMP,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (TMP/'run.log').write_bytes(run.stdout)
    if run.returncode:
        print(run.stdout.decode('utf-8',errors='replace')[-2000:])
        run.check_returncode()
    text=(TMP/'main.log').read_text(errors='replace')
    for s in text.splitlines():
        if re.search('Overfull|Missing character|Font Warning|LaTeX Warning',s):
            print(s[:180])
    if 'Overfull ' in text or 'Missing character:' in text:
        raise ValueError('check the TeX log before releasing the PDF')
    decorate(TMP/'main.pdf')


if __name__=='__main__':
    main()
