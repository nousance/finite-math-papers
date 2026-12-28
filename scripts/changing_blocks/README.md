# Programs for Paper 10

Programs for [the paper](../../papers/changing-blocks/paper.pdf). Saved examples are next to the programs. No proof depends on them.

| Program | What it does | Used for |
| --- | --- | --- |
| [count_decoder.py](count_decoder.py) ([output](count_decoder.txt)) | Invert reported counts with rational arithmetic, estimate the error cost and compare two group sizes. | Proposition 5.2 and Theorem 5.4 |
| [test_count_decoder.py](test_count_decoder.py) | Independent forward maps, sharp three-slot constants by vertex enumeration, invalid inputs and an indistinguishable pair at the cutoff. | Propositions 5.2 and 5.3 |
| [constant_bounds.py](constant_bounds.py) ([output](constant_bounds.txt)) | Reads pairs of mixtures from [constant_examples.json](constant_examples.json) and compares their reports with labels kept and lost, in exact arithmetic. For $h\ge 2$ the pairs were found by a search, which is not included. Appendix A.3 gives independent witnesses for these lower bounds. | Table 2 |
| [typical_pairs.py](typical_pairs.py) ([output](typical_pairs.txt)) | Draws 4000 random pairs of mixtures for each size and compares how many groups are needed to tell them apart. Floating point, fixed seed. | Table 3 |
| [invisible_pairs.py](invisible_pairs.py) ([output](invisible_pairs.txt)) | Tests the pairs of mixtures that no group size tells apart, and the numbers in Table 1, with exact fractions. | Table 1, and a test of Theorem 1.1 and Proposition 2.4 |

Run these commands from the directory containing this file.

```sh
python3 count_decoder.py
python3 -m unittest discover -s . -v
python3 constant_bounds.py
uv run --with numpy python typical_pairs.py
python3 invisible_pairs.py
```

## Reconstructing a table

Use Python 3.10 or newer in this directory. Start with a table giving the conditional frequencies **within each block**, even when blocks have different probabilities. The block key is a tuple of increasing slot numbers starting at zero. The key within a table has the outside counts in slot order and the sorted inside counts. For pooling replace the latter by a one-element tuple holding the total. Use fractions for exact data.

```python
from fractions import Fraction
from count_decoder import Decoder, nearest_probability

decoder = Decoder(m=4, b=2, n=3, pooled=True)
truth = {(1, 1, 1, 0): Fraction(2, 3), (2, 0, 1, 0): Fraction(1, 3)}
tables = decoder.report(truth)  # replace with the observed tables
assert tables[0, 1][(1, 0), (2,)] == 1
estimate = decoder.decode(tables)
assert estimate[1, 1, 1, 0] == Fraction(2, 3)
assert decoder.error_bound() == 10
probabilities = nearest_probability(estimate)
```

A missing event contributes zero. A missing block raises an error. The inverse works for signed tables too, so it does not enforce normalisation. The outputs are probabilities of **labelled counts**, with no claim about the hidden mixing law. At the cutoff `d(m,b)` or above the decoder rejects the request because even consistent tables can have multiple preimages. Below the cutoff construction enumerates all $\binom{m+n-1}{n}$ cells for every block and may use a dense inverse. Use it for small groups.

The cost of a block is the largest sum of absolute entries in one of its inverse columns. The triangle inequality bounds the output TV error by the sum of these costs times the largest input TV error. This bound for arbitrary input errors need not be optimal on exact report differences. For three slots and two trials the matrix costs are 3 and 9. The sharp factors on actual report differences are $5/3$ and $5/2$. The check eliminates the last labelled cell by the zero-mass constraint, puts both signs of a unit bound on every report event, and solves all independent five-row systems with exact fractions. It finds 90 vertices for lost labels and 84 for pooling, counting both signs.

Noisy tables can give a signed answer. `nearest_probability` sets negative entries to zero and rescales the rest, using the uniform distribution if none are positive. This is an $\ell^1$ minimiser because each negative entry must be cancelled and the change in the remaining total mass costs at least its absolute size. The resulting TV error is at most twice the raw bound.

`comparison_bound` applies Theorem 5.4 at $r=2h-1$ or at $r=2h$ with `arbitrary=True`. The default prefactor is explicit and usually very pessimistic. Supply `at_threshold` only for a proved upper bound for the same report at size $r$, never for a lower bound from Table 2. The shorter sizes in Theorem 5.5 have a separate existence proof.

Theorem 5.6 and Corollary 5.7 cover uniform comparison and fitting. Proposition 5.8 gives the cost of seeing fewer slots. Proposition 5.9 gives the sorting estimator. The scripts here do not implement these results.

## Random coverage

`missed_pair_probability(m, b, groups)` gives the probability that at least two slots lie in the intersection of all the named blocks under independent uniform draws. For four slots and two lost labels, one **specified** pair is hidden throughout five groups with probability $6^{-5}$. The event that **some** pair stays hidden has probability $6^{-4}$, which is what the function returns. This distinction matters when interpreting the order term in Theorem 4.5. The tests also enumerate designs with overlapping triples and quadruples. The function says nothing about whether every block has appeared.

## Spending a trial budget

For a balanced design using **one common length** in Theorem 4.6, the [Paper 9 calculator](../lost_labels/README.md#spending-a-trial-budget) gives an example. Use its equal-size schedule with `--block 1` for each labelled projection, counting the pooled total as an extra slot. Give each of the $M$ blocks a budget of $\lfloor T/M\rfloor$ trials, large enough for at least $2h-1$ trials per block. For example, with $m=4$, $b=h=2$ and $T=4608$ there are six blocks. With `--budget 768 --block 1 --types 2`, the equal-size schedule gives 54 groups of 14 per block, using 4,536 trials in all.

For **several lengths** use Appendix D of Paper 10. The calculator's mixed schedule belongs to Paper 9. Appendix D reserves $B=\lfloor T/M^2\rfloor$ trials per intended block. With balanced assignments repeat each request for all $M$ names and use the intended one. With random assignments make each request once and keep it only when the intended name appears. Every request counts against the budget. The scripts here do not implement the pilot, the second round or the mixture fits.
