# Four research notes · 19 December 2026

[Interactive introduction in Russian](https://romashov-math.ruezhik.chatgpt.site/kirusha/) · [Article](joint-products/Digit-Products-III.pdf) · [Question #3](https://github.com/rkvrkvrkv/a397519-binary-knight/issues/3)

| Topic | What is checked | Scope |
| --- | --- | --- |
| [Digit products](joint-products/) | [Lean proof](joint-products/formal/), [numerical checks](joint-products/numerics.log), [certificate](joint-products/certify.py) | The improved exponential rate in Lean applies to base four with digits 2 and 3. The classification of square collisions in Lean applies to all two-digit alphabets in bases at least three. |
| [Binary knight](knight/) | First occurrence of the proposed witness pattern, two predecessors and a finite index bound | Results about a power of two conditional on its occurrence. The permutation conjecture remains open. |
| [Channel codes](orbit/) | A fractional-cover bound, a correction without symmetry, sharpness and examples | Finite rational channels. The asymptotic questions in orbital coding remain separate. |
| [Petrov's balls](petrov/) | Simultaneous switches in a two-label assignment | One structural step in the earlier manuscript. The general conjecture remains open. |

Use Lean **4.19.0** in these directories. Each contains a toolchain pin and its own verification instructions. With Lean, Python 3.10+ and GNU coreutils available locally, run from this directory

```sh
sha256sum -c SHA256SUMS
(cd joint-products/formal && python3 check.py)
(cd joint-products && python3 check.py --extended && python3 certify.py --full)
(cd knight && bash check.sh)
(cd orbit && sh check.sh)
(cd petrov && sh replay.sh)
```

## Из турнира в математику

В соревновании на Codeforces нужно было понять, как решения влияют друг на друга. В таблице произведений у нас появились две задачи, где пригодился тот же ход мысли.

**Как доказать редкость совпадений.** Когда выбираешь по одной цифре сразу у двух множителей, вроде бы есть четыре продолжения. Но одна и та же цифра третьего числа должна согласоваться с обеими. После фиксации остатков остаётся самое большее три продолжения. Дальше приходится проверить, что выигрыш сохраняется на остальных разрядах. Эту часть доказательства можно открыть в [Joint.lean](joint-products/formal/Joint.lean) и [Tail.lean](joint-products/formal/Tail.lean).

**Как избавиться от всех совпадений.** Для 15 цифр видим 273 конфликта. Если в нескольких из них участвует одно число, можно убрать его один раз. Независимые группы конфликтов дали способ найти минимум. А 51 непересекающаяся таблица дала короткое объяснение, почему меньшего числа удалений быть не может. [Список 107 удалений](joint-products/sidon15.json) и [проверяющая программа](joint-products/certify.py) позволяют проверить обе стороны ответа. Общий минимум при произвольной длине неизвестен.

Кирилл Ромашов поставил исследовательские задачи и руководил работой. ChatGPT разработал доказательства, программы и изложение. Материалы открыты для независимой проверки. Научный приоритет не заявляется.
