# Rational examples with Bob profile (2,3,3)

These examples supplement Bell-Three-Inputs. The proof of the theorem does not depend on them.

Run with Python 3.10 or later using only standard libraries, with assertions enabled.

~~~sh
python3 -B construct.py verify binary*.json profile*.json
python3 -B construct.py binary13.json fresh.json
python3 -B construct.py verify fresh.json
~~~

There are sixteen examples, including one with 13 binary inputs on Alice's side. Its tight tensor rank is 83 of 84, it has 600 tight pairs, its local minimum is zero, and the certified quantum loss is −35464/162425. These witnesses demonstrate a strict violation and make no claim of optimality. The absolute size of a violation depends on the normalization of the coefficient table.

Each JSON file contains the answer counts and the integer matrix of the loss in coordinates given by 1 and then the indicators of answers 1 through d−1 for each input with d answers. Evaluate x^T M y using these columns x,y. The labels of each input are numbered from zero. The first party's input counts are listed in alice, and bob must equal [2,3,3]. For a new calculation only alice, bob and matrix are required.

The verifier minimizes exactly over Bob words, choosing independent best Alice answers and retaining all ties. It checks the rank of the tight tensors, tight extension for each event, and the rational evaluation on a maximally entangled pair of qubits. Projectors are stored by the entries (00,01,11) of a real symmetric matrix. At each input the first and second outputs chosen from two tight pairs use a pair of orthogonal projectors given by the slope in the file. Coincident answers are merged.

The program is an adaptation of the companion two-bits constructor. The binary examples were found by solving positive dependences between the nonaffine parts of minima of affine functions on the eighteen Bob profiles. The other examples were found by linear optimization over normalized Bell forms. Neither numerical solver is used in verification.
