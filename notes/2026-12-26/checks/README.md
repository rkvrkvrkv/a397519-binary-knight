# A finite prefix check

After 373,300,000 terms, the first absent nonnegative integer is 132,617. There are 1,681,064 hits in [0, 2241418). Every integer endpoint from 1 through 2,241,418 meets the three-quarter threshold. At 2,241,419 the inequality fails for this snapshot by one unit in four times the count. More terms can fill holes.

Run `python3 -B coverage.py` with assertions enabled. The compact snapshot contains one bit for each nonnegative integer below 2^22, packed least-significant bit first. For x, read bit x mod 8 of byte floor(x/8). The check scans all endpoints. It proves the counts conditional on this snapshot.

## Independent regeneration

In a fresh writable copy of this directory use a 64-bit C++20 compiler and several GB of RAM. This longer run is optional.

    g++ -std=c++20 -O3 -march=native knight.cpp -o knight
    ./knight 373300000 0 visits.bin > checkpoints.txt
    python3 -B coverage.py visits.bin

Check that the last record in visits.bin.counts with key “terms” gives 373300000. The generator can end early on a resource threshold. Run the generator and reader on the same machine with 32-bit unsigned integers. The last command checks all 4,194,304 bits against the first-visit table.

[The other checks](proof-checks.txt) concern the mathematical notes in [the archive](../Proofs-and-checks.zip). The certificate replays do not check the limiting arguments.
