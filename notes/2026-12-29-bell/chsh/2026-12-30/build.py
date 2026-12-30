"""Run from the release directory with XeLaTeX and PyMuPDF installed."""
from pathlib import Path
import fitz, shutil, subprocess
from concurrent.futures import ThreadPoolExecutor
root=Path(__file__).resolve().parent
tmp=root/'build'
shutil.copytree(root/'tex',tmp,dirs_exist_ok=True)
def build(p):
    for i in range(2):
        with p.with_suffix('.outlog').open('w') as log:
            subprocess.run(['xelatex','-interaction=nonstopmode','-halt-on-error',p.name],cwd=tmp,stdout=log,check=True)
with ThreadPoolExecutor(3) as pool:
    list(pool.map(build,sorted(tmp.glob('CHSH-*.tex'))))
papers=[('CHSH-Guide-7H', 'Reading guide and principal results'), ('CHSH-Communication', 'I. The communication crossover'), ('CHSH-Second-Order', 'II. No quadratic term'), ('CHSH-Dimension', 'III. Fixed sender dimension'), ('CHSH-Joint', 'IV. Joint dimension and alphabet scaling'), ('CHSH-Pressure', 'V. The sharp finite-density correction'), ('CHSH-Endpoint', 'VI. The positive first remainder'), ('CHSH-Coefficient', 'VII. The second coefficient'), ('CHSH-Enclosure', 'VIII. Two certificates for the second coefficient'), ('CHSH-Tail', 'IX. Optimal endpoint measures and local rigidity'), ('CHSH-Cells', 'X. Joint scaling at every positive density'), ('CHSH-Flux', 'XI. The sharp truncation constant and local rigidity'), ('CHSH-Sweep', 'XII. A sharper enclosure for the second coefficient'), ('CHSH-Scalar-Revision', 'XIII. Scalar labels suffice for the second coefficient'), ('CHSH-Uniqueness', 'XIV. Uniqueness of the endpoint covering'), ('CHSH-Density', 'XV. Density and signed corrections'), ('CHSH-Receiver', 'XVI. The receiver dimension threshold'), ('CHSH-Qutrit', 'XVII. One bit is optimal for a qutrit receiver')]
volumes={
 'Two-Qutrits':[('CHSH-Qutrit-Curve','Two qutrits without communication')],
 'One-Bit':[papers[17]],
 'Threshold':[('CHSH-Threshold-K7F','The dimension-free threshold')],
 'One-Way':papers[1:7]+[papers[10],papers[16]],
 'Endpoint-Game':papers[7:10]+papers[11:16]}
for title,entries in volumes.items():
    out=fitz.open()
    toc=[]
    for stem,label in entries:
        with fitz.open(tmp/(stem+'.pdf')) as d:
            off=len(out)
            toc.append([1,label,off+1])
            toc.extend([[l+1,t,i+off] for l,t,i in d.get_toc() if i>0])
            out.insert_pdf(d)
    out.set_toc(toc)
    out.set_metadata({'title':'CHSH | '+title.replace('-',' '),'author':'Kirill Romashov, developed with ChatGPT'})
    out.save(root/('CHSH-'+title+'.pdf'),deflate=True,garbage=4,use_objstms=1)
    print(title,len(out))
