# Five Bell manuscripts for independent review

Start with Bell-Guide.pdf and RELATED.md. Each directory contains one main paper with source and supporting data. In First use Bell-Sharp.pdf, the 39-page revised paper. The superseded First draft is omitted. No general solution of the bipartite problem or experimental observation is claimed. Please check the arguments and contact the sender about any failed calculation, missing hypothesis or prior work with an overlapping theorem.

From the extracted folder, run with assertions enabled on Python 3.10 or later.

~~~sh
python3 -B review.py --manifest-only
python3 -B review.py
python3 -B review.py --numeric
python3 -B review.py --full
~~~

The first option verifies SHA-256 integrity. The default checks selected exact examples with the Python standard library. The numeric option includes additional diagnostics requiring NumPy. The full option also reruns the integer certificate and graph checks using C++17 and Python, which can take substantial CPU time. See the top-level verification report for the current replay status. No code verifies the analytic steps automatically. The programs do not use a network connection. Test data in Qutrit are synthetic.

The manuscript authorship and AI assistance are described in the papers. These are working drafts. No historical priority has been established.
