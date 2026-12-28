"""Original vector figures for the Chinese note. Requires reportlab."""
import sys
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor, white
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
import reportlab

# Use the embeddable family bundled with ReportLab. Distributions that split
# out the sample fonts may use the equivalent DejaVu faces.
for face,suffix,alt in [("VR","",""),("VB","Bd","-Bold"),("VI","It","-Oblique"),("VBI","BI","-BoldOblique")]:
    path=Path(reportlab.__file__).resolve().parent/"fonts"/f"Vera{suffix}.ttf"
    if not path.is_file():
        path=Path("/usr/share/fonts/truetype/dejavu")/f"DejaVuSans{alt}.ttf"
    pdfmetrics.registerFont(TTFont(face,str(path)))

out=Path(sys.argv[1] if len(sys.argv)>1 else ".")
out.mkdir(parents=True,exist_ok=True)
ink=HexColor("#18354A")
teal=HexColor("#006E70")
teal2=HexColor("#D7F0EC")
clay=HexColor("#AD4A2B")
clay2=HexColor("#FBE5D9")
slate=HexColor("#526977")
pale=HexColor("#E1E9EA")

def new(name,w,h):
    c=canvas.Canvas(str(out/(name+".pdf")),pagesize=(w,h),invariant=True,initialFontName="VR")
    c.setTitle(name)
    c.setAuthor("Mathematical research notes")
    return c

def label(c,x,y,s,color=ink,size=10,font="VR"):
    c.setFillColor(color)
    c.setFont(font,size)
    c.drawCentredString(x,y,str(s))

def segment(c,a,b,color=slate,width=1.3):
    c.setStrokeColor(color)
    c.setLineWidth(width)
    c.line(*a,*b)

def node(c,x,y,label_value,col,r=11):
    c.setFillColor(col)
    c.circle(x,y,r,fill=1,stroke=0)
    label(c,x,y-3.6,label_value,white,11,"VB")

def seven():
    c=new("seven",420,142)
    ctr=(201,117)
    points=[(74,74),(210,74),(344,74)]
    leaves=[(32,20),(210,20),(389,20)]
    for a,b,mid,end in zip(points,leaves,[4,1,2],[3,5,7]):
        segment(c,ctr,a)
        segment(c,a,b)
        for (x,y),(u,v),d,dx,dy in [(ctr,a,abs(6-mid),(-12 if mid==1 else 0),(0 if mid==1 else 6)),(a,b,abs(mid-end),(-13 if mid!=2 else 13),0)]:
            label(c,(x+u)/2+dx,(y+v)/2+dy-3,d,slate,10,"VB")
        node(c,*a,mid,teal)
        node(c,*b,end,clay)
    node(c,*ctr,6,clay)
    c.showPage(); c.save()

def exchange():
    c=new("exchange",420,116)
    sizes={"X":120,"U":77,"W":68,"Y":119}
    palette={"X":(teal2,teal),"U":(teal,white),"W":(clay,white),"Y":(clay2,clay)}
    names={"X":"X","U":"U","W":"W","Y":"Y"}
    locations={}
    for row,(order,y) in enumerate([("XUWY",82),("XWUY",7)]):
        x=12
        for item in order:
            w=sizes[item]
            locations[item,row]=(x+w/2,y)
            fill,fg=palette[item]
            c.setFillColor(fill)
            c.roundRect(x,y,w,26,2,stroke=0,fill=1)
            label(c,x+w/2,y+9,names[item],fg,11,"VBI")
            if item in ("X","Y"):
                label(c,x+w/2+8,y+6,"0",fg,8,"VR")
            x+=w+4
    for item,col in [("U",teal),("W",clay)]:
        x,y=locations[item,0]; u,v=locations[item,1]
        c.setStrokeColor(col)
        c.setLineWidth(1.35)
        c.bezier(x,y-3,x,y-25,u,v+49,u,v+33)
        a=c.beginPath(); a.moveTo(u-3.3,v+35); a.lineTo(u,v+29); a.lineTo(u+3.3,v+35); a.close()
        c.setFillColor(col); c.drawPath(a,stroke=0,fill=1)
    label(c,146,54,"- k",clay,11,"VBI")
    label(c,274,54,"+ l",teal,11,"VBI")
    c.showPage(); c.save()

def leaf():
    c=new("contact",422,94)
    for off,sequences in [(0,("xxPxy","xxyPx")),(218,("xxxPy","xxyxP"))]:
        # Last two X vertices (positions 2..3) are crossed by the leaf.
        for row,seq in enumerate(sequences):
            y=72-row*52
            centers=[off+22+39*i for i in range(5)]
            xa=centers[seq.index("P")]
            xb=centers[seq.index("y")]
            c.setStrokeColor(ink)
            c.setLineWidth(1.3)
            c.bezier(xa,y,xa,y+23,xb,y+23,xb,y)
            for x,item in zip(centers,seq):
                if item=="x":
                    c.setFillColor(teal2); c.circle(x,y,9,fill=1,stroke=0)
                    label(c,x,y-3,"x",teal,10,"VI")
                elif item=="P": node(c,x,y,"v",teal,10)
                else: node(c,x,y,"y",clay,10)
        label(c,off+100,45,"J = 1" if off==0 else "J = 2",slate,10,"VB")
    segment(c,(209,7),(209,87),pale,.9)
    c.showPage(); c.save()
seven()
exchange()
leaf()
