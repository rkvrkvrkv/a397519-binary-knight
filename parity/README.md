# Fixed and moving zeros in A397519

Kirill Romashov research project · Preprints v1 · 12 December 2026

The two papers are independent. Both start from [Scott R. Shannon’s definition](https://oeis.org/A397519). The [surjectivity question](https://lefttosolve.com/p/oeis-a397519) and the recurrence of simultaneous freedom at columns 0 and 1 remain unresolved in these papers.

| Work | Main result | Where to check the critical step |
| --- | --- | --- |
| [Zero positions of one parity and additive bases in A397519](one-parity.pdf) · [source](one-parity.tex) | Every integer with its zeros confined to one parity occurs. Every integer from 15 onwards is a sum of six distinct terms. | Sections 2–3, especially the order constraint on triples and the two counts. Appendix B checks the two orders used for a separate fixed-column result. |
| [Parity changes in the binary knight sequence A397519](switches.pdf) · [source](switches.tex) | Except for a power-saving number of adjacent pairs of rows, one row in the pair has logarithmically many parity changes among its low zero positions. | Sections 2–3 on increasing matchings and Sections 5–7 on the transfer from greedy order. The constants are existential. |
| [A ten-bit test for the two lowest free positions](residues.md) | Failure of H1 at width two would restrict the tail to 434 classes modulo 1024. | Eleven local implications, two shortening maps and a hand count. |

## Calculate summands

Run the following command inside this directory with Python 3.10 or later. No third-party packages are needed.

    python3 one_parity.py 4032034699649

The argument can be any positive integer within the interpreter’s decimal conversion limit. The program prints a sum of two different terms, a sum of six different terms when the target is at least 15, and a difference. For this example the six summands are

$$
4\,032\,034\,699\,649=0+1+2+3+1\,833\,682\,533\,374+2\,198\,352\,166\,269.
$$

These are values. For recorded indices and the earlier finite certificate, see the [repository overview](../README.md).

## Reproduce the checks

Use the default interpreter with assertions enabled. Check file integrity before rebuilding files. The residue checker recreates the CSV.

    sha256sum -c SHA256SUMS
    python3 one_parity.py
    python3 switches.py
    python3 residues.py
    python3 experiment.py 1000000

Compare the first three Python outputs, in order, with [checks.txt](checks.txt). The experiment compares the generator to direct greedy search for the first 2,000 terms, then reports aggregate counts for the first million turns, including turn 0. Its expected output is [observed.txt](observed.txt). No numerical frequency is substituted for a theorem constant.

In [residues.csv](residues.csv), the first column is the value of the integer modulo 1024. A flag of 1 in the second column means that this residue can occur only finitely often **if** H1 fails at width two. A flag of 0 leaves it undecided.

## Rebuild the papers

With a standard TeX Live installation, run the following in a POSIX shell. Rebuilt PDFs can differ in their metadata and fonts.

    for name in one-parity switches; do
      pdflatex -halt-on-error -interaction=nonstopmode "$name.tex"
      pdflatex -halt-on-error -interaction=nonstopmode "$name.tex"
    done

Kirill Romashov initiated and directed this research. OpenAI’s ChatGPT developed the arguments, code and exposition. These preprints have not been formally verified or externally refereed. Please [report a gap or suggest a reference](https://github.com/rkvrkvrkv/a397519-binary-knight/issues) with the paper title and section.
