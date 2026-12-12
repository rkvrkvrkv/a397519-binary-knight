# Beyond A397519

Research project of Kirill Romashov, 13 December 2026. Working materials for independent review. OpenAI's ChatGPT developed the proofs, code and exposition under Kirill Romashov's direction.

## Как читать

- В Beyond-A397519-RU.pdf на четырёх страницах собраны основные выводы с примерами.
- В Beyond-A397519.pdf приведены доказательства на английском. Исходный текст находится в Beyond-A397519.tex.
- Разделы 1–8 посвящены паросочетаниям. Разделы 9–18 исследуют жадные последовательности. В разделе 19 приведены следствия для сумм и разностей. Для A397519 используются результаты предыдущей работы [4].
- Для воспроизведения запустите в распакованной папке `python3 verify.py`. Интернет и сторонние библиотеки не нужны. Сравнить вывод можно с CHECKS.txt. Десятичные приближения при разных версиях Python могут отличаться в последнем разряде.

Главные гипотезы о перестановках для трёх последовательностей с ходом коня остаются открытыми в этой работе. Нет заявления о научном приоритете. Полная независимая рецензия и формальная проверка не проводились.

## Reproduction

Run `python3 verify.py` from the extracted directory with Python 3.10 or later. Tested on Python 3.12.16 on Linux. All test programs use the standard library only. Expect the two exhaustive comparisons to take longer than the small certificates. Running the following from the extracted folder also checks archive integrity on Linux.

```sh
sha256sum -c SHA256SUMS
```

To rebuild the English paper use a TeX installation with Latin Modern, TikZ, microtype, hyperref and the other standard packages in the source. Run `pdflatex Beyond-A397519.tex` twice to populate the bookmarks. The PDF files are included so that no TeX installation is needed for review.

## Which checks matter

- fibonacci.py certifies the two rational endpoints and the exponent comparison in Section 7. The decimal approximation in matching.py is only illustrative.
- gaps.py is the finite enumeration and rational tail calculation for Sections 12 and 13. The reasoning in the manuscript explains how the last test covers all larger gaps.
- matching.py compares the exact formula with ordinary augmenting paths for 74,386 labelled bipartite site graphs of sizes 1×1, 2×2, 2×3, 3×2, 3×3, 3×4, 4×3 and 4×4. It independently counts path classes through 28 vertices and symmetric shifts through width 15. Larger table entries use the path formula.
- tree.py and moving.py test the geometry of the splitting and moving arguments. extras.py tests physical color phases, the one-lag bounds, the memory counterexample, and the arithmetic decompositions.
- sequence_test.py implements a block sieve. It compares with term-by-term minimization for 350 rows of each sequence, checks the initial OEIS data, checks examples in the text, and prints the first missing value in the tested prefix. A missing value at a finite horizon says nothing about permanent absence.
- independent.py uses a different search based on skipping only candidate intervals where a forbidden digit stays unchanged. Its complete lists are compared with the sieve over indices 0 through 10,000. A109812 is extended by a zero at index 0. No offline verification assumes that OEIS supplied all 10,001 rows.
- CHECKS.txt is the recorded output. The software tests cannot prove the infinite results on their own.

## Attribution and sources

Initial sequence data used for comparison are from The On-Line Encyclopedia of Integer Sequences, OEIS Foundation Inc., under the OEIS [license terms](https://oeis.org/wiki/The_OEIS_End-User_License_Agreement). Digit indices start at zero on the right.

- Rémy Sigrist, [A394166](https://oeis.org/A394166).
- N. J. A. Sloane, [A396188](https://oeis.org/A396188).
- Michael S. Branicky, [A396426](https://oeis.org/A396426).
- Scott R. Shannon, [A397519](https://oeis.org/A397519).
- Leroy Quet, [A109812](https://oeis.org/A109812).

The preceding [A397519 paper and checks](https://github.com/rkvrkvrkv/a397519-binary-knight/tree/ec85f724f8a11be83375781209768ea57ebfbc6c/power-bounds) supply the displayed-zero parity result. The gap, moving, splitting and rational checks adapt scripts from that project. See the references in Section 20, including @brennanmceachran for the [earlier powers-of-two submission](https://github.com/lefttosolve2/open-math-agents/pull/260262), @survexman for prefix closure, and the work of Ahlswede and Cai on matching channels and Apollonio, Caramia and Franciosa on Galois lattices.
