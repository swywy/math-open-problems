"""Chinese mathematical report. Usage: python3 doc/report.py .fonts path/to/report.pdf"""
import os
import sys
import re
import csv
import math
import tempfile
from functools import lru_cache
from pathlib import Path
from itertools import combinations
os.environ.setdefault("MPLCONFIGDIR", str(Path(tempfile.gettempdir())/'staircase-mplcache'))
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics as pm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.pagesizes import A4
from reportlab.lib.colors import HexColor as col
from matplotlib.mathtext import MathTextParser
from matplotlib.font_manager import FontProperties
from matplotlib import rcParams

fonts = Path(sys.argv[1]) if len(sys.argv)>1 else Path('.fonts')
output = Path(sys.argv[2]) if len(sys.argv)>2 else Path('report.pdf')
output.parent.mkdir(exist_ok=True,parents=True)
base = Path(__file__).resolve().parent.parent
for typ in ('bold','body','sans'):
    f=TTFont(typ,str(fonts/(typ+'.ttf')))
    f.face.name=('Staircase'+typ.title()).encode()
    pm.registerFont(f)

os.environ.setdefault('SOURCE_DATE_EPOCH', '1798416600')
rcParams['mathtext.fontset']='stix'
parser=MathTextParser('path')
@lru_cache(None)
def stix(path):
    name=Path(path).stem
    if not name.startswith('STIX'):
        raise ValueError(name)
    pm.registerFont(TTFont(name,path))
    return name

@lru_cache(2048)
def formula(expr,fs):
    return parser.parse('$'+expr+'$',dpi=72,prop=FontProperties(size=fs))

W,H=A4
L=50
R=W-L
CW=W-2*L
fg='#142D3D'
body='#1B303E'
muted='#465F6F'
teal='#00746D'
tealdark='#005E58'
light='#EAF5F2'
faint='#F2F6F8'
line='#C4D4D9'
orange='#B3441C'
peach='#FFF0E8'
white='#FFFFFF'
blue='#235897'
black='#000000'
c=canvas.Canvas(str(output),pagesize=A4,invariant=1,pageCompression=1,initialFontName='sans')
c.setTitle('划分图的稳定阈值与端点边数 | Lyudogovskiy 猜想 6.1')
c.setAuthor('第四题研究记录')
c.setCreator('Staircase / doc/report.py')
c.setSubject('两族全称图同构、两个精确差值及机器核验')
c.setKeywords('2612.35794, Conjecture 6.1, staircase, partition graph, Lean, Nanoda')

def rect(x,y,w,h,fill,stroke=None,sw=0.6):
    c.setLineWidth(sw)
    if fill:c.setFillColor(col(fill))
    if stroke:c.setStrokeColor(col(stroke))
    c.rect(x,H-y-h,w,h,fill=int(bool(fill)),stroke=int(bool(stroke)))
def ln(x1,y1,x2,y2,color=line,w=0.75):
    c.setStrokeColor(col(color));c.setLineWidth(w);c.line(x1,H-y1,x2,H-y2)
def dot(x,y,r,fill,stroke=None,sw=1):
    c.setFillColor(col(fill));c.setLineWidth(sw)
    if stroke:c.setStrokeColor(col(stroke))
    c.circle(x,H-y,r,fill=1,stroke=int(bool(stroke)))
def tt(x,y,s,fs=11.4,font='sans',color=fg,align='left'):
    ww=pm.stringWidth(s,font,fs)
    if align=='right':x-=ww
    if align=='mid':x-=ww/2
    if x<15 or x+ww>W-15:raise ValueError((s,x,ww))
    if font in ['bold','sans','body']:
        missing=[z for z in s if ord(z) not in pm.getFont(font).face.charToGlyph]
        if missing:raise ValueError('Font coverage '+str(missing))
    c.setFont(font,fs)
    c.setFillColor(col(color));c.drawString(x,H-y,s)
    return ww
def eq(x,y,s,fs=15,color=fg,align='mid'):
    p=formula(s,fs)
    if align=='mid':x-=p.width/2
    if align=='right':x-=p.width
    if x<L-2 or x+p.width>R+2:raise ValueError((s,x,p.width))
    c.setFillColor(col(color))
    for g,size,n,dx,dy in p.glyphs:
        name=stix(g.fname)
        if n not in pm.getFont(name).face.charToGlyph:raise ValueError((s,n,name))
        c.setFont(name,size);c.drawString(x+dx,H-y+dy,chr(n))
    for dx,dy,w,h in p.rects:
        c.rect(x+dx,H-y+dy,w,h,stroke=0,fill=1)
    return p.width
def link(x,y,s,url,fs=10.5,font='bold'):
    width=tt(x,y,s,fs,font,tealdark)
    ln(x,y+2.7,x+width,y+2.7,teal,0.5)
    c.linkURL(url,(x,H-y-4,x+width,H-y+fs+2),relative=0,thickness=0)
    return width

def tokens(s,fs,font):
    t=[]
    for tok in re.findall(r'\$[^$]+\$|[a-zA-Z0-9_./:=-]+|.',s):
        mathmode=tok.startswith('$')
        if mathmode:
            w=formula(tok[1:-1],fs*1.16).width+2
        else:w=pm.stringWidth(tok,font,fs)
        t.append((tok,w,mathmode))
    return t
def wrap(s,fs,width,font):
    units=tokens(s,fs,font)
    endbad='（「“‘《〈【〔'
    beginbad='，。；：、？！）』”’》〉】〕…％．,.)'
    while units:
        n=0;w=0
        while n<len(units) and w+units[n][1]<=width:
            w+=units[n][1];n+=1
        if n==0:raise ValueError(s)
        if n<len(units):
            while n>1 and (units[n-1][0] in endbad or units[n][0] in beginbad):n-=1
        row=units[:n]
        units=units[n:]
        while units and units[0][0]==' ':units.pop(0)
        while row and row[-1][0]==' ':row.pop()
        yield row, bool(units)

def para(y,s,x=L,width=CW,fs=11.4,lead=20.4,font='body',color=body):
    for row,inter in wrap(s,fs,width,font):
        w=sum(e[1] for e in row)
        extra=max(0,(width-w)/max(len(row)-1,1)) if inter else 0
        if extra>1.15:extra=0
        cx=x
        a=''
        for j,(t,d,ismath) in enumerate(row):
            if ismath:
                if a:tt(start,y,a,fs,font,color);a=''
                eq(cx+1,y,t[1:-1],fs*1.16,color,'left')
            else:
                if not a:start=cx
                a+=t
                if extra>0:
                    tt(start,y,a,fs,font,color);a=''
            cx+=d+extra
        if a:tt(start,y,a,fs,font,color)
        y+=lead
    return y

def heading(y,s):
    rect(L,y-10.5,3,12.5,teal)
    tt(L+10,y,s,13.5,'bold',fg)
    return y+24
def note(y,s,h=56):
    rect(L,y,CW,h,light)
    rect(L,y,2.6,h,teal)
    end=para(y+20,s,L+13,CW-25,10.4,17.8,'sans',tealdark)
    if end-17.8>y+h-7:raise ValueError(('note overflow',end,y+h))
    return y+h

def header(n,section,title,subtitle):
    global page
    page=n
    c.bookmarkPage('s'+str(n))
    c.addOutlineEntry(title,'s'+str(n),0)
    tt(L,32,'第四题    /    划分图',9.4,'bold',teal)
    tt(R,32,section+'     /     2026.12.28',9.3,'sans',muted,'right')
    ln(L,44,R,44)
    tt(L,85,title,23.1,'bold',fg)
    tt(L,110,subtitle,10.7,'sans',muted)
    ln(L,H-50,R,H-50)
    tt(L,H-29,'Lyudogovskiy   ·   arXiv 2612.35794v1   ·   猜想 6.1',9,'sans',muted)
    tt(R,H-29,f'{n:02d}    /    08',9.5,'bold',teal,'right')
def finish(y):
    print('page',page,'last y',round(y,1),'max 780',flush=True)
    if y>781: raise ValueError(('Review overflow',page,y))
    c.showPage()
def arrow(x,y,length=36):
    ln(x,y,x+length,y,muted,1.25)
    ln(x+length-5,y-4,x+length,y,muted,1.25)
    ln(x+length-5,y+4,x+length,y,muted,1.25)
def table(y,widths,head,rows,height=24,fs=10.3,first_left=True):
    assert abs(sum(widths)-CW)<0.01
    for i,row in enumerate([head]+rows):
        rect(L,y,CW,height,fg if i==0 else (faint if i%2==1 else white))
        x=L
        for j,(w,txt) in enumerate(zip(widths,row)):
            color=white if i==0 else (teal if j==0 else body)
            font='bold' if i==0 or j==0 else 'sans'
            xx=x+10 if j==0 and first_left else x+w/2
            align='left' if j==0 and first_left else 'mid'
            t=tt(xx,y+height/2+0.34*fs,str(txt),fs,font,color,align)
            if t>w-7:raise ValueError(('table',txt,w,t))
            x+=w
        y+=height
    ln(L,y,R,y)
    return y

source='https://arxiv.org/pdf/2612.35794v1'

# 1. Statement and an induced six-vertex example.
header(1,'研究结论','划分图的稳定阈值与端点边数','Fedor B. Lyudogovskiy 的猜想 6.1    /    两项同构与两项精确差值')
y=para(146,r'固定整数 $h\geq 0$。令 $H(q)$ 为原文定义的有序划分对图。平方族和乘积族分别取 $q=k^2+h$ 和 $q=k(k+1)+h$，无向边数分别记作 $e_{□}(k,h)$ 和 $e_p(k,h)$。')
y=heading(y+10,'定理　两族的稳定范围与最短区间的边数差')
rect(L,y-6,CW,123,light)
tt(L+14,y+16,'平方族',11.7,'bold',tealdark)
eq(L+95,y+16,r'k,\ell\geq h+2\quad\Longrightarrow\quad H(k^2+h)\cong H(\ell^2+h)',14.6,fg,'left')
eq(L+95,y+40,r'e_{□}(h+1,h)-e_{□}(h+2,h)=2h^2+h+1',14.6,fg,'left')
ln(L+14,y+55,R-14,y+55,'#B6D8D1')
tt(L+14,y+78,'乘积族',11.7,'bold',tealdark)
eq(L+95,y+78,r'k,\ell\geq h+1\quad\Longrightarrow\quad H(k(k+1)+h)\cong H(\ell(\ell+1)+h)',13.05,fg,'left')
eq(L+95,y+102,r'e_p(h,h)-e_p(h+1,h)=4h^2-2h+2\quad (h\geq1)',14.6,fg,'left')
y=para(y+143,r'两条差值均为正。因此，只要存在前一个合法参数，稳定阈值就不能降低。乘积族在 $h=0$ 时从 $k=1$ 开始，最后一条差值不适用。')
y=heading(y+12,'例　为什么恰好少了 11 条边')
y=para(y,r'取平方族 $h=2$，从 $k=3$ 走到 $k=4$。两个图各有 30 个顶点。边数从 91 变到 80，所有变化都集中在下图的六个顶点上。')
def hexagon(x,y,full):
    coords=[(x+65*math.cos(math.radians(a)),y+47*math.sin(math.radians(a)))
            for a in (210,270,330,150,90,30)]
    keep={(0,1),(1,2),(3,4),(4,5)}
    for i,j in combinations(range(6),2):
        if (i,j) not in keep and full:ln(*coords[i],*coords[j],orange,1.0)
    for i,j in keep:ln(*coords[i],*coords[j],teal,2.8)
    for xx,yy in coords:dot(xx,yy,4.7,fg,white,0.95)
y+=6
rect(L,y,CW,155,faint)
hexagon(L+123,y+69,True)
hexagon(R-123,y+69,False)
arrow(W/2-18,y+69,36)
tt(L+123,y+139,'H(11) 内的完全图，15 条边',10.55,'bold',fg,'mid')
tt(R-123,y+139,'H(18) 内的两条路径，4 条边',10.55,'bold',fg,'mid')
ln(L+4,y+173,L+21,y+173,teal,2.4)
tt(L+27,y+177,'保留的路径边',9.8,'sans',tealdark)
ln(L+131,y+173,L+148,y+173,orange,1.6)
tt(L+154,y+177,'端点特有的 11 条边',9.8,'sans',orange)
tt(R,y+177,'仅画这六个顶点的诱导子图',9.8,'sans',muted,'right')
y=para(y+205,r'证明将每个顶点拆成两座阶梯和四个划分。阶梯增大时，四个划分保留不变。唯一可能消失的边，来自两端顶点的并集恰好填满一对最省格子的更大阶梯。')
ln(L,y+2,R,y+2)
link(L,y+21,'原文第 6 页，猜想 6.1',source+'#page=6',9.9)
tt(R,y+21,'已核验四条全称命题    /    未经同行评审',9.75,'sans',muted,'right')
finish(y+21)

# 2. Threshold arithmetic and all quantifiers.
header(2,'证明  1 / 4','从原图到两座阶梯','先固定不同正行长数，再确定有多少格子可以自由分配。')
y=heading(148,'有序划分对图')
y=para(y,r'整数划分 $U$ 用左上封闭的 Ferrers 格图表示。行从上向下编号，列从左向右编号，均从 1 开始。记 $d(U)$ 为不同正行长的数目，$D(U,W)$ 为两图对称差的格数。允许空划分。令 $t=\lfloor\sqrt{4q+1}\rfloor-1$。原文式 (2) 给出的顶点集为')
eq(W/2,y+6,r'X_q=\{(U,V): |U|+|V|=q,\quad d(U)+d(V)=t\}.',15.4)
y=para(y+35,r'两顶点 $(U,V),(W,Z)$ 相邻当且仅当 $D(U,W)+D(V,Z)=2$。原论文的定理 1.1 固定 $q$ 并改变外层阶梯大小。本题改变 $q$，研究此处直接定义的 $H(q)$。')
y=heading(y+13,'最少需要多少格子')
y=para(y,r'记 $\delta_a=(a,a-1,\ldots,1)$，$T_a=a(a+1)/2$，并取 $\delta_0=\varnothing$。含 $a$ 种正行长的划分必含 $\delta_a$。如果 $a\geq b+2$，把 $(a,b)$ 改成 $(a-1,b+1)$，总格数减少 $a-b-1>0$。因此下式的最小值恰在 $|a-b|\leq1$ 时取得。')
eq(W/2,y+8,r'w(t)=\min_{a+b=t}(T_a+T_b),\quad w(2k-1)=k^2,\quad w(2k)=k(k+1).',14.6)
y=para(y+39,r'这里奇数式取 $k\geq1$，并有 $w(0)=0$。直接平方可知 $t$ 由 $w(t)\leq q<w(t+1)$ 唯一确定。分奇偶两种情形，就得到原文推论 3.2 的两个参数区间。')
y=table(y+2,[90,120,100,100,CW-410],['族','偏移量 q','位置 h','轮廓和 t','最小 k'],[
    ['平方','k² + h','0 ≤ h < k','2k − 1','h + 1'],
    ['乘积','k(k + 1) + h','0 ≤ h ≤ k','2k','max(1, h)']],24,10.4)
y=heading(y+31,'每个轮廓的余量')
y=para(y,r'写 $(a,b)=(d(U),d(V))$，称它为轮廓。去掉两座必含的阶梯后，剩余格数 $u=q-T_a-T_b$ 非负。因为 $T_{a+1}+T_b$ 与 $T_a+T_{b+1}$ 都至少为 $w(t+1)>q$，分别减去 $T_a+T_b$ 可得 $u<a+1$ 和 $u<b+1$。')
y=note(y+5,r'关键界为 $0\leq u\leq \min(a,b)$。因此每座阶梯的额外格子都不足以填满下一条外对角线，两个分量均可使用下一页的坐标。',55)
finish(y)

# 3. Two end coordinates. The three absent cells are on the first outer diagonal.
header(3,'证明  2 / 4','把额外的格子分到两端','每个轮廓用四个有序划分标号，阶梯增大时保留这些标号。')
y=heading(148,'一座阶梯的可逆坐标')
y=para(y,r'先看第一分量 $U\supseteq\delta_a$。外对角线 $i+j=a+2$ 有 $a+1$ 格，至少一格不在 $U$ 中。取一个这样的空位 $(i,j)$。前 $i-1$ 行至少长 $j$，从第 $i$ 行起至多长 $j-1$。要达到恰好 $a=(i-1)+(j-1)$ 种正行长，上方各行必须严格递减，下方的正行长必须取遍 $1,\ldots,j-1$。')
y=para(y+4,r'因此上方各行向右超出阶梯的长度弱递减，左边 $j-1$ 列向下超出的长度也弱递减。去掉零项，记所得的两个划分为 $A,B$。它们在第一条外对角线上所占的行号恰为一段前缀与一段后缀。')
y+=2
rect(L,y,CW,148,faint)
d=16.4;xx=L+24;yy=y+15
rows=(8,6,4,3,2,2,1)
for i in range(1,8):
    for j in range(1,9):
        px=xx+(j-1)*d;py=yy+(i-1)*d
        if j<=rows[i-1]:
            cl='#B9CED9' if i+j<=7 else (teal if i<=2 else orange)
            rect(px,py,d,d,cl,white,0.95)
        elif i+j==8:
            c.setDash(2,1.4);rect(px+1,py+1,d-2,d-2,None,muted,0.75);c.setDash()
for idx,(cl,desc) in enumerate([('#B9CED9','阶梯 δ₆，有 21 格'),(teal,'上端各行向右延伸，A = (2, 1)'),(orange,'左端各列向下延伸，B = (1, 1)')]):
    yy=y+25+idx*23
    if idx==0:
        rect(L+192,yy-7.5,9,9,cl)
        tt(L+210,yy,'阶梯',10.4,'sans',fg)
        eq(L+234,yy,r'\delta_6',12.3,fg,'left')
        tt(L+246,yy,'，有 21 格',10.4,'sans',fg)
    else:
        rect(L+192,yy-7.5,9,9,cl);tt(L+210,yy,desc,10.4,'sans',fg)
ln(L+192,y+84,R-18,y+84,line)
tt(L+192,y+104,'行长为 (8, 6, 4, 3, 2, 2, 1)，恰有 6 种。',10.3,'sans',muted)
tt(L+192,y+125,'虚线处有三个空位。选择哪一个都得到相同的标号。',9.6,'sans',muted)
y=para(y+173,r'重建时，从 $\delta_a$ 开始，把 $A$ 的第 $r$ 行贴到阶梯第 $r$ 行右端，把 $B$ 的第 $s$ 行竖着贴到第 $s$ 列下端。新增格子的坐标分别是')
eq(W/2,y+8,r'(r,a+1-r+p)\quad ((r,p)\in A),\qquad (a+1-s+p,s)\quad ((s,p)\in B).',14)
y=para(y+36,r'若 $|A|+|B|\leq a$，两个非空行数之和也至多为 $a$。仍取中间空位 $(i,j)$ 为界，上方严格递减，左边各列严格递减且第 $j$ 列恰高 $i-1$，故下方恰取遍 $1,\ldots,j-1$。两端不相交，空位之间的延伸量全为零，坐标唯一。空阶梯也适用。')
y=heading(y+9,'同时增大两座阶梯')
y=para(y,r'第二分量同理得到 $C,D$。四个有序划分的总大小为 $u$。固定它们，令')
eq(W/2,y+6,r'(t,q,a,b)\longmapsto (t+2,\ q+t+2,\ a+1,\ b+1).',15.3,tealdark)
y=para(y+34,r'余量不变，且 $w(t+2)=w(t)+t+2$，$w(t+3)=w(t+1)+t+3$，因此新轮廓和正确。新轮廓不可能有零项，否则需要 $T_{t+2}=T_{t+1}+t+2\geq w(t+1)+t+2>q+t+2$ 格。反向各减一便得合法原轮廓，故是双射。两族都对应 $k\mapsto k+1$。')
finish(y-10)

# 4. The decisive union test.
header(4,'证明  3 / 4','一条边的并集只多一格','取并后，同一分量两端的延伸一旦相交，就会迫使整个更高阶梯出现。')
y=heading(148,'基准边在每次平移中保留')
y=para(y,r'把两个分量放在两张不同的纸上。两顶点各含 $q$ 格，相邻等价于它们的并集恰有 $q+1$ 格。称同一轮廓内、四个标号的对称差格数之和为 2 的顶点对为基准边。平移双射保留这一定义。')
y=para(y+4,r'基准边一定是实际边。逐个标号取并再贴回阶梯，得到的格数至多为 $q+1$，因为重叠只能减少格数。顶点不同，故并集至少有 $q+1$ 格，等号成立。')
y=heading(y+9,'哪些实际边可能不是基准边')
y=para(y,r'若轮廓不同，对两个坐标分别取最大值，它们之和至少为 $t+1$。并集必含这两座较大的阶梯，所以至少有 $w(t+1)$ 格。')
y=para(y+4,r'若轮廓相同，逐个标号取并后，只要每个分量的两端不相交，就能按标号精确计算并集大小。这时相邻必为基准边。剩下的可能是重叠。若第一分量中有一格 $(i,j)$ 同时来自两端，则 $i+j\geq a+2$。延伸量弱递减，故外对角线的前 $i$ 格和后 $j$ 格都在并集中，覆盖了全部 $a+1$ 格。并集遂含 $(\delta_{a+1},\delta_b)$。第二分量同理。')
y+=1
rect(L,y,CW,121,faint)
def strip(x,y,n,l,r):
    for t in range(n):
        cl=teal if t<l else orange if t>=n-r else white
        rect(x+t*21,y,19,14,cl,line if cl==white else None)
for off,n,s in [(0,5,'原外对角线，5 格'),(CW/2+9,6,'增大后，6 格')]:
    x=L+off+19
    tt(x,y+21,s,10.4,'bold',fg)
    for z,(l,r) in enumerate([(1,3),(3,1)]):
        tt(x,y+46+z*22,'甲' if z==0 else '乙',9.8,'sans',muted)
        strip(x+26,y+34.5+z*22,n,l,r)
    tt(x,y+99,'中格被两种延伸占用' if n==5 else '两端取并后恰好分开',9.9,'sans',muted)
ln(W/2,y+14,W/2,y+106,line)
y=para(y+144,r'图中两组标号的延伸均只有一格厚，另一分量相同。两组标号的对称差总数为 4。左边重叠一格，实际对称差为 2。右边重叠消失，实际对称差恢复为 4。',fs=10.35,lead=18.4,font='sans',color=muted)
y=heading(y+9,'非基准边只能出现在最短区间的末端')
y=para(y,r'以上两种情形均给出 $q+1\geq w(t+1)$。又 $q<w(t+1)$，所以必须处处取等。由于 $w$ 严格递增，并集只能是一对格数最少的阶梯，满足')
eq(W/2,y+5,r'q+1=w(t+1),\qquad m+n=t+1,\qquad |m-n|\leq 1.',15,tealdark)
y=para(y+32,r'平方族中 $w(t+1)-q=k-h$，乘积族中为 $k+1-h$。只要差大于 1，所有边都是基准边，平移双射就是图同构。逐次复合给出第 1 页的两条同构结论。')
finish(y-9)

# 5. Saturated unions and exact edge counts.
header(5,'证明  4 / 4','从完全图中扣除两条路径','逐个并集计数。同一条边的并集唯一，所以不会重计。')
y=heading(148,'从一对阶梯删一个角')
y=para(y,r'设 $q+1=w(t+1)$，取达到最小值的有序对 $(m,n)$。待计数的情形都有 $m,n\geq1$。从 $(\delta_m,\delta_n)$ 的任一可删角删去一格，恰使一种正行长消失，得到 $X_q$ 的一个顶点。反过来，它的每个含 $q$ 格且仍为划分对的子集，都这样得到。')
y=para(y+4,r'这给出 $m+n$ 个顶点。任意两个不同删法的并集都等于原阶梯对，故这些顶点诱导完全图 $K_{m+n}$。上一页已证明，所有非基准边都在这样的完全图中。')
y=heading(y+12,'哪些边在平移后保留')
y=para(y,r'在第一座阶梯中删格的 $m$ 个顶点，轮廓都是 $(m-1,n)$。把第一条外对角线缺口前的格数记为 $r$，从 0 到 $m-1$ 依次排列，标号为')
eq(W/2,y+9,r'((1^r),(1^{m-1-r}),\varnothing,\varnothing).',16.1)
y=para(y+37,r'这里 $(1^r)$ 表示由 $r$ 个 1 组成的划分。两标号的对称差总大小为 $2|r-r^\prime|$，故基准边恰好连接连续位置，共 $m-1$ 条。第二座同理给出 $n-1$ 条。组间轮廓不同，无基准边。每个完全图多出')
rect(L,y+4,CW,48,light)
eq(W/2,y+32,r'\binom{m+n}{2}-(m-1)-(n-1)',17.3,tealdark)
y=para(y+78,r'条边。不同最小阶梯对给出的边集不相交，因为边确定其并集。这里无需假定完全图的顶点集互不相交。平移后只有基准边，因而计得的正是所求边数差。')
y=heading(y+11,'代入两个端点')
y=para(y,r'平方族在 $k=h+1$ 时有且仅有 $(m,n)=(h+1,h+1)$。故当 $h\geq0$ 时，')
eq(W/2,y+13,r'e_{□}(h+1,h)-e_{□}(h+2,h)=\binom{2h+2}{2}-2h=2h^2+h+1.',15.1)
y=para(y+48,r'乘积族在 $k=h\geq1$ 时有 $(h+1,h)$ 及其反序两个有序对。故')
eq(W/2,y+13,r'e_p(h,h)-e_p(h+1,h)=2\left[\binom{2h+1}{2}-(2h-1)\right]=4h^2-2h+2.',14.9)
y=para(y+47,r'最小情形也包含在计数中。平方族 $h=0$ 时从一条边变为零条边。乘积族 $h=1$ 时，两个三角形各保留一条边，共少四条边。四项主张得证。')
finish(y-9)

# 6. Auxiliary formula and independent small data checks.
header(6,'附加推论','不枚举原图也能算出稳定边数','本页给出推导和计算交叉检查。它未做 Lean 形式化，主定理的证明不依赖本页。')
y=heading(148,'先算一个轮廓')
y=para(y,r'记 $B_u$ 为总大小 $u$ 的有序四元划分按换一格相邻时的边数，$u\leq0$ 时取零。每条边两端的交集是唯一的 $u-1$ 格前驱。设其不同正行长数逐分量相加为 $d$。每种行长只在首行添格，每个分量可另起一行，共 $d+4$ 种添法。任选两种便得到一条边。')
y=para(y+3,r'所以须对全部前驱求和 $\binom{d+4}{2}=6+4d+\binom{d}{2}$。引入形式幂级数')
eq(W/2,y+15,r'F(z)=\prod_{s\geq1}(1-z^s)^{-4},\qquad R=\frac{z}{1-z},\qquad S=\frac{z^2}{1-z^2}.',15.8)
y=para(y+51,r'以 $y$ 标记不同正行长数。指定分量中行长 $s$ 的贡献为 $1+yz^s/(1-z^s)$，故二元生成函数为 $F(z)\Pi_{s\geq1}(1+(y-1)z^s)^4$。关于 $y-1$ 的一次和二次系数分别为 $4RF$ 和 $(8R^2-2S)F$。二次项需删去同一分量、同一行长被重复选取的情形，再将有序选择数除以二。于是')
rect(L,y+2,CW,44,light)
eq(W/2,y+29,r'B_u=[z^{u-1}]F(z)\,(6+16R+8R^2-2S)\qquad(u>0).',16,tealdark)
y=heading(y+76,'再按轮廓求和')
y=para(y,r'平方族取 $(a,b)=(k+j,k-1-j)$，乘积族取 $(k+j,k-j)$。由第 2 页，所余格数分别为 $h-j(j+1)$ 与 $h-j^2$。稳定区中，凡余量非负的 $j$ 都有 $a,b\geq0$。')
eq(W/2,y+15,r'e_{□}(k,h)=\sum_{j\in\mathbb{Z}}B_{h-j(j+1)},\qquad e_p(k,h)=\sum_{j\in\mathbb{Z}}B_{h-j^2}.',15.6)
y=para(y+55,r'将 $B_u$ 换成 $[z^u]F(z)$ 就得到顶点数，负下标取零。下表列出部分独立枚举结果。两个“端点”列分别指 $k=h+1$ 与 $k=h$ 的边数，破折号表示该参数不合法。',fs=10.6,lead=18.6,font='sans',color=muted)
data={(r['family'],int(r['h'])):r for r in csv.DictReader((base/'evidence/independent.csv').open())}
rows=[]
for h in (0,1,2,4,8,16):
    row=[h]
    for fam in ('square','product'):
        obj=data[fam,h]
        for tag in ('vertices','E0','E1'):
            row.append('—' if tag=='E0' and (fam,h)==('product',0) else f"{int(obj[tag]):,}")
    rows.append(row)
y=table(y+2,[33]+[(CW-33)/6]*6,['h','平方顶点','平方端点','平方稳定','乘积顶点','乘积端点','乘积稳定'],rows,22.65,9.8,False)
finish(y)

# 7. Full statement, verification and trust boundary.
header(7,'形式化核验','机器检查的命题与信任边界','主定理  Staircase.conjecture_6_1     /     Lean 4.24.0     /     Mathlib v4.24.0')
y=heading(148,'从原文逐项对照')
y=para(y,r'形式化直接使用 Mathlib 的 YoungDiagram。Specification.lean 在证明之外重写了顶点、相邻及边数定义。它与主文件中的定义按计算相等，两条同构与两条差值的合取可直接由主定理给出，无需添加转移假设。')
y=table(y+5,[144,CW-144],['原文对象','对应的 Lean 对象或计算'],[
    ['不同正行长数','U.rowLens.toFinset.card'],
    ['两格对称差','两个分量的格集分别取对称差，再将基数相加'],
    ['同构与无向边数','SimpleGraph.Iso   与   Nat.card (H q).edgeSet'],
    ['最小阈值','另证阈值前后不同构，按原题排除乘积族 h = 0'],
    ['整数等式','两条差值均在整数中另证，排除自然数减法截断']],24.2,10.1)
y=heading(y+32,'内核重检与独立核验')
y=para(y,r'先在全新目录编译 11 个证明模块和审计文件。Replay.lean 从信任级别为零的空内核开始，按依赖顺序重建并核对声明。重编译后的主定理导出逐字节相同。')
y=para(y+4,r'另用 Rust 实现的 Nanoda 0.4.33 读取主定理的导出，公理白名单只含下方三项。以命题本身替换最终证明项，或从白名单移除 Classical.choice，两次测试均按预期被拒绝。')
y=table(y+4,[150,125,CW-275],['检查方式','声明数','结果'],[
    ['Lean 空内核','8,739','核验通过，项目名下共 438 条'],
    ['Nanoda','8,739','零错误，两次负对照均被拒绝']],24.3,10.25)
y=heading(y+30,'实际公理与剩余信任')
y=note(y-6,r'主定理的公理依赖仅为 propext、Classical.choice 和 Quot.sound。未使用 native_decide，也没有引入 Lean.trustCompiler、占位证明或自设公理。',57)
y=para(y+25,r'这仍需信任相应的检查器、编译运行环境和导出流程。独立检查器核对导出项的类型，不能替人判断命题是否忠实翻译了论文。对照文件中的整数差和阈值推论另经 Lean 编译，未并入上述主定理的统计。',fs=10.6,lead=18.5,font='sans',color=muted)
finish(y-7)

# 8. Audit trail and scope.
header(8,'复算与文献','如何复核结果与查重范围','源码包附完整证明、导出证明项、检查程序、数值明细、构建日志及校验清单。')
y=heading(148,'三条计算路线')
y=para(y,r'Python 直接枚举整数划分、逐格比较对称差，覆盖 27 个参数输入。C++ 独立生成合法行长和重复次数，用删格再添格求所有邻居。平方族和乘积族各取 $0\leq h\leq16$，比较最小合法参数、稳定阈值及阈值后两步。$h\leq14$ 时还逐条核对标号边集。乘积族 $h=0$ 的前两个合法取样相同。')
y=para(y+4,r'第三条路线按第 6 页的级数提取系数，并与直接记录不同正行长数的动态规划比对至 $u=50$。两种算法与 C++ 枚举的 34 行计数都一致。有限检验用于发现错误，全称结论来自结构证明。')
y=heading(y+11,'复现入口')
y=table(y-2,[162,CW-162],['在解压目录执行','用途及条件'],[
    ['sha256sum -c SHA256SUMS','复核清单所列文件的内容'],
    ['lake env bash check.sh','准备好固定版本依赖后，编译并从空内核回放'],
    ['bash checks/validate.sh','复算三条数值路线并与存档输出逐行比较']],24.6,10)
y=para(y+21,r'Nanoda 可直接核验随包的压缩证明项，其来源版本、构建命令、负对照和重导出方法见 README.md。选题、检索式、来源散列值和复查边界详见《证据说明》。',fs=10.4,lead=18.8,font='sans',color=muted)
y=heading(y+12,'原始出处与已有工作')
tt(L,y,'Fedor B. Lyudogovskiy, Degree Maximizers near a Staircase in the Partition Graph.',10.7,'bold',fg)
y+=23
link(L,y,'arXiv 2612.35794v1', 'https://arxiv.org/abs/2612.35794v1',10)
link(L+118,y,'第 2 页式 (2)',source+'#page=2',10)
link(L+210,y,'第 6 页猜想 6.1',source+'#page=6',10)
link(L+322,y,'作者的计算附件','https://arxiv.org/src/2612.35794v1/anc/staircase-maximizers.py',10)
y=para(y+25,r'原文署期 2026 年 12 月 9 日，第 6 页明确列出两条同构和两条差值尚待证明。原作者的阶梯坐标、轮廓计数和有限验证均属已有工作。早期问题 7.9 固定偏移量，已由该文定理 1.1 解决。本次仅讨论改变偏移量的猜想 6.1。',fs=10.7,lead=18.5)
link(L,y+3,'较早的固定偏移量问题','https://arxiv.org/pdf/2603.27248v1#page=24',9.8)
link(L+134,y+3,'Briand 的阶梯坐标','https://doi.org/10.1016/j.dam.2022.02.012',9.8)
link(L+251,y+3,'trureturing 公开目录','https://the-omega-institute.github.io/trureturing-mdbook/toc.html',9.8)
y=heading(y+34,'候选排除与检索边界')
y=para(y,r'还核对了 Bonato 等人的超立方体燃烧猜想。原句所含 $k=1$ 与同文定理 3 冲突，持续可选规则下 $k\geq2$ 的情形已有公开解答，故没有选用。',fs=10.45,lead=18.1)
link(L,y+1,'备选原文第 7 页','https://arxiv.org/pdf/2505.10727v1#page=7',9.8)
link(L+115,y+1,'公开解答与规则说明','https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Combinatorics/Graph/Hypercube/LiminalBurningFixedCapacity.html',9.8)
y=para(y+26,r'截至 2026 年 12 月 28 日，按题名、编号、作者、关键词检索 arXiv、网络、GitHub 与公开 AI 解答，未检出同一猜想的全解。检索不覆盖私人稿件和未收录页面。本报告未经同行评审，不主张确定优先权。',fs=10.5,lead=18.1,font='sans',color=tealdark)
finish(y-7)
c.save()
