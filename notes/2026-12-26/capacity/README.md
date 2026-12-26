# Capacity of distinct rows under finite exclusion rules

[Four-page paper](Distinct-Rows.pdf) · [Standalone Typst source](Distinct-Rows.typ) · [All papers](../)

For any finite symmetric set of forbidden relative offsets, the exponential rate of the longest legal list of distinct rows is unchanged by requiring a cyclic list. It equals the largest horizontal entropy rate of one row among translation-invariant legal arrays. The type-class argument, staggered strips and coprime counters appear on page 2. Page 3 explains why average row entropy suffices.

The knight example uses groups with moduli 2, 3, 5 and 7. There are four phases. The least product of two simultaneously active moduli is 6. The example makes 24 data rows and closes the period with two rows bearing distinct marks. The program checks all 26 rows, including the seam, and 36 further examples.

## Run locally

Use Python 3.11 or newer, with assertions enabled. These commands need only its standard library and read the files in this directory.

    python3 -B example.py
    python3 -B verify_flow.py
    python3 -c "import gzip,pathlib; pathlib.Path('good12.json').write_bytes(gzip.open('good12.json.gz','rb').read())"
    python3 -B verify_codes.py good12.json

Use a fresh directory for decompression. The last check enumerates 5,166,204 legal triples of width 12. The two verifiers compare integers. The decimal printed beside the lower certificate is informational. Corresponding output is in [example.txt](example.txt), [lower.log](lower.log) and [upper.log](upper.log).

The numerical interval concerns the growth rate of the longest legal list when the order is free. Only the upper bound transfers to the waiting time for the greedy all-ones value. Neither endpoint estimates the natural density of A397519.
