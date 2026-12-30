import re,html
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import Paragraph
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib.colors import HexColor as color
from reportlab.lib.enums import TA_CENTER
from pypdf import PdfReader
for font,fn in [('G','georgia.ttf'),('GB','georgiab.ttf'),('GI','georgiai.ttf'),('S','segoeui.ttf'),('SB','segoeuib.ttf'),('M','cambria.ttc'),('MI','cambriai.ttf')]:
    fm.registerFont(TTFont(font,'C:/Windows/Fonts/'+fn))
fm.registerFontFamily('G',normal='G',bold='GB',italic='GI',boldItalic='GB')
fm.registerFontFamily('M',normal='M',bold='M',italic='MI',boldItalic='MI')
ink='#182A3E';teal='#036861'; grey='#51657A'; pale='#E9F5F1'
base='outputs/trinomial-rounds'
doc=Path(base+'.md').read_text(encoding='utf8')
pdf=canvas.Canvas(base+'.pdf',pagesize=(612,792))
pdf.setTitle('One round of trinomials versus two')
pdf.setAuthor('Research note')
X=49;W=514
def text(x,y,s,font='SB',size=9,co=teal):
    pdf.setFillColor(color(co));pdf.setFont(font,size);pdf.drawString(x,y,s)
def line(y):
    pdf.setStrokeColor(color('#ABC3C8'));pdf.setLineWidth(.6);pdf.line(X,y,X+W,y)
chars={'mathbb Q':'ℚ','qquad':'      ','quad':'   ','rtimes':'⋊','mid':'∣','le':'≤','ge':'≥','ne':'≠','cap':'∩','subseteq':'⊆','gcd':'gcd','min':'min','psi':'ψ','rho':'ρ','delta':'δ','sigma':'σ','beta':'β',' ':' ','{':'{','}':'}','operatorname{Gal}':'Gal'}
chars.update(ldots='…',alpha='α',lfloor='⌊',rfloor='⌋',equiv='≡',tau='τ',**{'in':'∈','lambda':'λ','mu':'μ','theta':'θ','zeta':'ζ','prod':'∏','sum':'∑','mathbb F':'𝔽'})
def mathtex(s):
    s=s.replace('{p^2}','{p²}').replace('{u_i}','{uᵢ}').replace('G_{K_w}','G(K_w)').replace('\\mathbb F','F')
    s=re.sub(r'\\(mathbb [QF]|operatorname\{Gal\}|[A-Za-z]+|.)',lambda m:chars[m[1]],s)
    s=s.replace('-', '−').replace("'",'′').replace('      ','       ')
    s=re.sub(r'([=<>≤≥≠∣⊆])',r' \1 ',s)
    s=html.escape(s,quote=False)
    s=re.sub('([_^])(?:\\{([^{}]+)\\}|(.))',lambda m: ('<sub>' if m[1]=='_' else '<super>')+(m[2] or m[3])+('</sub>' if m[1]=='_' else '</super>'),s)
    return '<font name="M">'+s+'</font>'
def markup(s):
    s=re.sub(r'\$([^$]+)\$',lambda m:mathtex(m[1]),s)
    s=re.sub(r'\*\*(.*?)\*\*',r'<b>\1</b>',s)
    s=re.sub(r'\[([^\]]+)\]\((https://[^)]+)\)',r'<link color="#036861" href="\2"><u>\1</u></link>',s)
    return s
def draw(body,sz,lead,gap,show):
    y=686
    for par in body:
        if par.startswith('## '):
            y-=16
            if show:text(X,y,par[3:],'SB',12.6)
            y-=8
            continue
        if par.startswith('|'):
            for i,row in enumerate(par.splitlines()):
                if i==1: continue
                if show:
                    pdf.setFillColor(color(pale if i==0 else '#F0F4F8'));pdf.rect(X,y-21,W,21,fill=1,stroke=0)
                    for l,cell in zip([10,168,250,330,455],row.strip('|').split('|')):
                        pp=Paragraph(markup(cell.strip()),ParagraphStyle('cell',fontName='SB',fontSize=11.5,leading=13,textColor=color(teal if i==0 else ink)))
                        pp.wrap(149,30);pp.drawOn(pdf,X+l,y-17)
                y-=22
            y-=gap
            continue
        box=par.startswith('> ');eq=par.startswith('$$')
        pad=11 if box else 0
        content=mathtex(par[2:-2].strip()) if eq else markup(par[2:] if box else par)
        pp=Paragraph(content,ParagraphStyle('par',fontName='G',fontSize=sz+(1.35 if eq else 0),leading=lead+(2 if eq else 0),textColor=color(teal if eq else ink),alignment=TA_CENTER if eq else 0,splitLongWords=0))
        h=pp.wrap(W-2*pad,800)[1]
        if show:
            if box:
                pdf.setFillColor(color(pale));pdf.rect(X,y-h-2*pad,W,h+2*pad,fill=1,stroke=0)
            pp.drawOn(pdf,X+pad,y-h-pad)
        y-=h+gap+2*pad
    return y+gap
for j,page in enumerate(re.split('^# ',doc,flags=re.M)[1:],1):
    title,*body=page.strip().split('\n\n')
    text(X,753,'NUMBER THEORY     /     LOCAL FIELDS AND GALOIS GROUPS')
    text(503,753,'NOTE   %02d / 10'%j,'SB',8.6,grey)
    line(742);line(45)
    text(X,28,'One round of trinomials versus two','S',9,grey)
    text(483,28,'12 December 2026','S',8.6,grey)
    text(X,706,title,'G',22,ink)
    pdf.bookmarkPage('pg'+str(j));pdf.addOutlineEntry(title,'pg'+str(j))
    for m in range(72):
        sz=12.15-m*.055;lead=18.75-m*.115;gap=10-m*.11
        if draw(body,sz,lead,gap,False)>61:break
    print(j,round(sz,2),draw(body,sz,lead,gap,True))
    pdf.showPage()
pdf.save()
print([(len(t), t.count(chr(0xfffd))) for t in (p.extract_text() for p in PdfReader(base+'.pdf').pages)])
