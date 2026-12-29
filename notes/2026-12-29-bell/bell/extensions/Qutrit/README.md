# A four-setting Bell test for qutrit entanglement

Internal research draft by Kirill Romashov, developed with OpenAI ChatGPT. Independent mathematical review is requested. There are no experimental observations in this package.

The score on the first page uses only integer coefficients. The local and Schmidt-number-two bounds are both zero. The maximum is 100. At the stated parameters the maximum certifies the maximally entangled vector of rank three and the effects on the state up to local isometries. See Section 2 for the exceptional second optimum at a different parameter. The last section gives a finite-sample test of the lower threshold, under explicit assumptions. This is a separate question from the one about all Bell facets.

## Quick review

Check the rank cases in Section 1. Check both reflection paths, the propagation of the scalar equations and the stop estimate in Section 2. Compare the setting and outcome indexing before reproducing the last section. The qutrit-specific score has a threshold for independent uniform-output noise of 400/61761. Under the same behavior noise this is over fifteen times the tolerated probability for the binary n = 3 example in our separate all-dimension construction. This comparison is internal and does not assert an experimental record. The survival of a positive violation at a given noise level does not make the robust isometry bound informative at that noise level.

## Reproduction

Build the TeX file twice using XeLaTeX, with a third pass if labels change. Use Python 3.10 or later with assertions on. No extra packages or network access are required. Run these commands in the extracted folder.

~~~sh
python3 -B chains.py
python3 -B qutrit.py --table my-factors.csv
python3 -B qutrit.py --counts synthetic-ideal.csv
python3 -B qutrit.py --counts synthetic-null.csv
python3 -B qutrit.py --counts synthetic-uniform.csv
~~~

Compare the full text outputs with the logs. The last three commands print the same check summaries and then give the result on a particular synthetic record. The auxiliary command `python3 -B fixtures.py` regenerates these three records, runs the test, checks a negative input case and summarizes the results. Each artificial count table is a largest-remainder rounding of exact expectations for 440,000 trials. This is a software check. There are no random draws or measured data.

## Protocol

A real test would require preregistering the conditional null, the trial and reporting rules, the setting generation and separation conditions, and one denominator D in {10000, 14000, 24000, 60000}. The two inputs must be independent of each other and the devices with per-site probabilities (15, 15, 15, 19)/64 every trial. No discarding failures or unreported trials. The table factors.csv is for D = 10000. Use --denominator D for a different prespecified value in both table generation and analysis. Input counts must have the header i,j,x,y,count and exactly one row for each of the 64 cells, including zeros. Inputs run from 1 to 4, outputs are 0 and 1. This implementation accepts up to 100 million trials.

The count reader computes a lower bound on the final product of factors. Each factor is rounded downward before powers and multiplication with a 192-bit integer mantissa and variable exponent. A value of 1 in the parts-per-trillion field reports an upper bound of 10^-12. It is not zero. The same computation may be repeated on complete prefixes of a data stream. A final table alone cannot recover the largest product reached earlier or verify device independence or data completeness. Choosing a denominator after data collection without multiplicity control breaks the test.

The failure bounds in the paper refer to the product at a given horizon and hence bound failure of the sequential test as well. They use independent identical behavior only under the alternative. The assumptions and the meaning of statistical rejection are part of the mathematical statement. No analysis here rules out unrestricted shared entanglement using many copies of smaller pairs in the same trial.

