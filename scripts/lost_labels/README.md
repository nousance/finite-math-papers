# Programs for Paper 9

Programs for [the paper](../../papers/lost-labels/paper.pdf). The saved examples are next to the scripts.

| Program | What it does | Used for |
| --- | --- | --- |
| [group_sizes.py](group_sizes.py) ([output](group_sizes.txt)) | Choose preassigned integer group lengths and counts under a trial budget. | Theorem 5.6 |
| [nine_trials.py](nine_trials.py) ([output](nine_trials.txt)) | Calculate a finite lower bound for a pair of three-sided dice, using exact fractions. | Section 5.1 |
| [test_group_sizes.py](test_group_sizes.py) | Check the designs and the example, including every ordered word at eight and nine trials. | Sections 5.1 and 5.2 |
| [collisions.py](collisions.py) ([output](collisions.txt)) | Computes with exact fractions the group size at which the reports of each pair in Table 2 first differ. Tests the collisions on the cosine curve with 80 digits for blocks of 2 to 6 slots. | Table 2 and a test of the lower bounds in Section 3. No proof depends on it. |
| [random_types.py](random_types.py) ([output](random_types.txt)) | Computes the bounds for types chosen at random, with the rank condition in Part 4 of Theorem 6.1 tested modulo a prime at one choice of points. Tests the polynomials in the proofs of Theorem 6.1 and Proposition 6.3 on grids. | Checks the ranks for the lower values in Table 3 from $h=4$ on independently of the paper’s argument with exponent vectors modulo two. |
| [four_types.py](four_types.py) ([output](four_types.txt)) | Computes the pole of the curve through four types for the two examples in the proof of Proposition 6.4. | The two examples give open sets for sizes 10 and 12. Lean also checks the pole inequalities. |

Run these commands from the directory containing this file.

```sh
python3 group_sizes.py --budget 4608 --block 3 --types 2
python3 nine_trials.py
python3 -m unittest discover -s . -v
uv run --with mpmath python -B collisions.py
python3 random_types.py
python3 four_types.py
```

## Spending a trial budget

`group_sizes.py` takes the total number of trials, the largest fixed block size and the upper bound on the number of types. It requires Python 3.10 or newer and no external packages. With `--budget 4608 --block 3 --types 2` it gives two schedules.

| Schedule | Groups | Trials used |
| --- | --- | --- |
| Equal | 88 groups of 52 | 4,576 |
| Several sizes | 128 of 9, 32 of 36, 8 of 144 and 2 of 576 | 4,608 |

The second schedule uses half the groups of each size to choose candidate locations and reserves the other half for the fit. Both halves and their lengths are fixed in advance. Start with the longest groups when processing the pilot observations. The proof uses the largest whole number of complete levels that fits. Any remainder is unallocated. When the blocks are singletons and there are two types the program uses the separate anchor, mean and distance design of Appendix D.3. A budget below the identification threshold is rejected. If there is only enough for a single group at that threshold, the mixed schedule returns that group.

These are constructions for asymptotic rates. The two-round design in Appendix D.2 chooses later lengths from the first set of reports and is outside this script. The script does not fit a continuous mixture, optimise a finite-sample constant or certify that one of these two numerical designs wins at the example budget.

## A concrete lower bound

`nine_trials.py` takes the first example of Table 2 and halves each displacement from the uniform type. The two mixtures are then $5/126$ apart. The calculation uses all nondecreasing triples of counts. For one group with laws $P,Q$, squared Hellinger distance is bounded by

$$
D=\sum_{x:P(x)+Q(x)>0}\frac{(P(x)-Q(x))^2}{P(x)+Q(x)}.
$$

If $ND\le1/4$, total variation for $N$ independent groups is at most $1/2$. Hence at least one of the two expected errors is at least $5/504$. The program prints $\lfloor1/(4D)\rfloor$ using exact fractions and prints `all` when the reports agree. The program also rounds the twelve terms upward before summing. For thirty billion groups of nine trials, this gives 0.249 as an upper bound on squared Hellinger distance. The paper uses a symmetric polynomial to give a bound below 0.219. The tests check the identity for each report class. Above the printed count this particular certificate gives no conclusion.

The tests sum probabilities over all $3^9$ ordered words independently of the unordered multinomial calculation, check the two-by-two transport cost and the ninth-power scaling, and test the integer budget boundaries. Neither asymptotic theorem rests on a numerical experiment.
