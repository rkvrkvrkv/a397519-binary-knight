# Два переноса метода паросочетаний

Исследовательский проект Кирилла Ромашова, 13 декабря 2026 года. Материалы для независимой проверки. Кирилл Ромашов инициировал исследование и определил его направление. ChatGPT разработал математические аргументы, программы и изложение. Внешнее рецензирование и проверка приоритета остаются отдельными задачами.

1. Откройте **Two-Problems.html** в браузере. Страница автономна. Здесь можно найти любой шар и его пару, провести 64 обмена, а также проверить все 720 сообщений маленького кода.
2. **Petrov-Swaps.pdf** содержит компьютерно проверяемое доказательство для 10 участников и любого числа цветов. Для 11–15 участников доказаны также случаи с остатками ±3. Точные формулировки и известные случаи приведены на первой странице.
3. **Matching-Codes.pdf** отвечает на вопрос 2 из § VIII.A статьи Ахлсведе и Цая в интерпретации с одновременной перестановкой позиций и асимптотической скоростью. Для точного оптимума при каждой длине приведён отдельный алгоритм. Формальное требование одной орбиты к этому второму алгоритму не предъявляется.
4. **SEARCH.md** содержит карту совпадений, проверенные ссылки, объём просмотра и ограничения поиска. **REPLAY.log** фиксирует результаты запуска проверок.

Основная гипотеза о перестановке A397519 и гипотеза Петрова для всех размеров здесь не доказаны. Отдельно стоит проверить лемму о переключениях, двойной подсчёт всех классов матриц и оценку длины блоков в кодирующем алгоритме.

## Replay

Run the following command in this directory. The programs assume Python 3.10+ and a C++17 compiler supporting GCC/Clang bit-count intrinsics. No network access or third-party Python modules are needed. Do not run Python with assertion removal. Allow several minutes for all proof checks. Memory use is highest on the 10.5 table. The script creates binaries in a temporary directory, deletes those binaries on exit and deterministically re-creates example.json.

    sh run.sh

For just the largest table, compile and run the standalone verifier. It writes the group order histogram to standard error. The second program checks the exact labelled mass against an unrelated row-filling recurrence.

    c++ -O3 -std=c++17 petrov.cpp -o check
    ./check 10 5 verify cert/10.5.txt 2> replay.log
    python3 count.py replay.log

The verifier does not need the generator of representatives. A table line contains a graph6 record with the first n vertices the rows, followed by two zero-based auxiliary columns or the pair -1 -1 for a symmetry check. Classes are only identified under independent permutations of the two parts. In particular swapping whole parts is not factored out. The software does not assume that hashes are collision free.

To regenerate a table from a working installation of nauty 2.8.9, the representative order may differ. The exact mass and the number of classes should agree. Only plain graph6 output without a header is used.

    genbg -d5 -D5 10 10 generated.g6
    ./check 10 5 build generated.g6 > local-cert.txt
    ./check 10 5 verify local-cert.txt 2> local.log
    python3 count.py local.log

**second.cpp** provides a separate implementation of the class comparison, subgroup counts, symmetry and subexchange checks. It parses graph6 in the opposite orientation. It depends on an external nauty build. The default script above needs no nauty installation. The log of this additional run is in SECOND.log. For example, with NAUTY pointing to the configured source directory containing nauty.a and nauty.h, use

    c++ -std=c++17 -O3 -I"$NAUTY" second.cpp "$NAUTY/nauty.a" -o other
    ./other 10 5 cert/10.5.txt > other.log
    python3 count.py other.log

## Extremal certificates

    c++ -std=c++17 -O3 lex.cpp -o lex
    ./lex 13 cert/13.3.lex
    ./lex 14 cert/14.3.lex
    ./lex 15 cert/15.3.lex

The verifier enumerates prefixes of a hypothetical extremal counterexample independently of the strategy file. A strategy begins with the number of moves followed by n decimal row masks of its extremal root. Each move contains a two-bit column mask followed by n row masks for the source state. The first column is the most significant of the n bits. Each move must force a symmetry, a strict lexicographic improvement of the root up to row and column permutations, or a previous move in the same list after sorting rows. The order of root records is irrelevant. Repeated, missing or unexpected roots invalidate a complete certificate.

**discover.cpp** is optional search code for these strategies, with no role in the verifier. Compile with the same C++17 flags. Pass n, 3 and a search depth as arguments. Supply n row masks per input line, as in the header of each proof without the initial move count. Successful proof records go to standard output, failures to standard error. Increasing the search depth can consume substantial time and memory. A failed search is inconclusive.

## Getting actual ball pairs

    c++ -std=c++17 -O3 swaps.cpp -o solve
    python3 test_swaps.py ./solve

The solver uses the full-class tables. It handles every k for n up to 10 and the indicated small residues for n = 11 or 12. For n = 13, 14 and 15 the proof by extremality is provided separately. The solver limits individual demonstration input sizes to k at most one million. The theorem has no such limit.

Input starts with n and k. Each subsequent instance is a list of n*k colour integers, from zero to k-1, in owner order. Each owner has k consecutive slots and each colour appears n times. A result line starts with the number of auxiliary reductions followed by the involution of physical slot indices, starting at zero. Fixed points need no exchanges. Equal-colour exchanges may be omitted. The count of auxiliary reductions is unrelated to the number of physical swaps.

**example.json** contains zero-based original and final colours together with the actual disjoint exchanges for the interactive example. The web page displays colours and slot positions starting at one. **SWAPS.log** records 2,800 checks of physical outcomes. No optimality in the number of swaps is asserted.

## Matching codes

    python3 check_products.py

**products.py** implements the product decomposition, optimal local indexing by an integer-flow schedule and the single-orbit construction. The two classes have different purposes. For instance, within Python use

    from products import Exact, Orbit
    E = [(0,0), (1,0), (2,0), (2,1), (2,2)]
    code = Exact(E, 128)
    left, right = code.encode(397519)
    assert code.decode(left, 0) == code.decode(right, 1) == 397519
    orbit = Orbit(E, 3, 7, marked=True)
    assert orbit.size == 15120

The length of the orbit example is 3 times 7. A marked orbit needs a sufficiently large inner matching. The small inner graph is enumerated by design. The polynomial bound for exact indexing is in the length with the support held fixed. Constants can be large. The package does not promise a practical solver for growing alphabets. **PRODUCTS.log** is an additional regression log. The finite code tests support the analytic proofs and do not replace them.

Use a standard TeX Live installation with Latin Modern, microtype, TikZ and hyperref to rebuild either English paper with pdflatex twice. The included checksums cover all archive files except the checksum list itself.
