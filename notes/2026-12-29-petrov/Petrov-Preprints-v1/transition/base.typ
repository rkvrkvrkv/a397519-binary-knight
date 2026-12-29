#let ink=rgb("#192f3c")
#let tone=rgb("#03695e")
#let light=rgb("#eff6f4")
#let pale=rgb("#ccdcd9")
#let sans="IBM Plex Sans"
#let init(doc, ru: true) = {
 set page(paper:"a4",margin:(x:20mm,top:21mm,bottom:20mm),
  header:context {set text(font:sans,size:8.2pt,weight:"semibold",fill:tone)
   if ru [ГРАФЫ  /  ОБМЕН МЯЧАМИ] else [GRAPH THEORY  /  CYCLIC INTERVALS]
   h(1fr); if ru [РАБОЧАЯ ЗАПИСКА     ·     29.12.2026] else [RESEARCH NOTE     ·     28 DEC 2026]
   v(2pt);line(length:100%,stroke:0.65pt+pale)},
  footer:context {line(length:100%,stroke:0.6pt+pale);v(2pt)
   set text(font:sans,size:8.1pt,fill:ink)
   if ru [Кирилл Ромашов и ChatGPT   /   Для обсуждения] else [Kirill Romashov and ChatGPT   /   Working draft]
   h(1fr);counter(page).display("1");"   /   ";str(counter(page).final().first())})
 set text(font:"Liberation Serif",size:13.6pt,fill:ink,lang:if ru {"ru"} else {"en"})
 set par(leading:0.70em,justify:true,spacing:0.88em)
 set math.equation(numbering:none)
 show heading.where(level:1):it=>block(above:0pt,below:10pt)[#set par(justify:false,leading:.48em)
  #text(font:sans,size:21pt,weight:"bold",fill:ink,it.body)]
 show heading.where(level:2):it=>block(above:14pt,below:7.5pt)[#text(font:sans,size:13.5pt,weight:"semibold",fill:tone,it.body)]
 show link: it=>text(fill:tone,it)
 show raw: set text(font:"DejaVu Sans Mono",size:10pt)
 set table(stroke:none,inset:(x:7pt,y:5pt),align:center+horizon,fill:(x,y)=>if y==0{ink}else if calc.odd(y){light}else{white})
 show table.cell.where(y:0):set text(fill:white,font:sans,weight:"semibold",size:10.4pt)
 doc
}
#let boxnote(body)=block(fill:light,stroke:(left:2.4pt+tone),width:100%,inset:(x:11pt,y:9pt),above:8pt,below:9pt,body)
#let tiny(body)=block(above:7pt)[#set text(size:10.4pt)
#set par(leading:0.48em,spacing:0.46em)
#body]
#let topic(x)=block(below:7pt)[#text(font:sans,size:10pt,weight:"semibold",fill:tone,x)]
