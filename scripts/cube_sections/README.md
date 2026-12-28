# Calculations for cube sections

## The example in dimension nine

`python3 nine.py` checks the hyperplane in ten coordinates from Proposition 10.1 of [the paper](../../papers/cube-sections/paper.pdf) and the earlier sixteen-coordinate example. Each has 127 points. It also checks that no graph on nine vertices has 127 cliques. It needs only the Python standard library. The Lean proofs of `nine` in `Review/CubeSections` and `small` in `Review/CubeSectionGap` are independent of this enumeration.

## Comparing a density with a rational threshold

Appendix D of [Paper 7](../../papers/cube-sections/paper.pdf) gives a three-way decision procedure for affine tests. Run these commands here with Python 3.10 or later. Only the standard library is needed.

```sh
printf '%s\n' '{"variables":3,"tests":[[0,1,1,0,1],[0,1,0,1,1]]}' | python3 threshold.py 5/8
python3 threshold.py 1/2 --star 100000
python3 -m unittest discover -s . -v
```

A row `[c0,c1,...,ck,b]` requires $c_0+\sum_{i=1}^k c_i x_i\in\{0,b\}$ on independent uniform bits. All entries are integers with $b\ne0$. Enter the threshold as an exact fraction in $(0,1]$. The first system has five solutions out of eight. The star has density $1/2+2^{-100001}$.

| Output | Meaning |
| --- | --- |
| `sign` | The comparison of the full density with the threshold. |
| `subsystem` | Zero-based row indices. Keeping only these rows leaves the comparison unchanged. For equality they give the same solution set. A subsystem alone with sign `>` cannot certify that the full system has sign `>`. |
| `controls` | Zero-based input indices exposed before dealing with one remaining bit at a time. |
| `retained` and `tail` | The sum of retained terms as a fraction and whether any smaller terms were omitted. Both are null on early rejection. The star returns `1/2` and `true`. |
| `determining_inputs` | On equality, agreement on these input positions decides membership in the solution set. They need not form a minimal set. |

The scan takes time exponential in the number of controls. Use `--max-controls 16` to refuse an enumeration above $2^{16}$ settings. An exceeded limit is an error. The program does not list circuits or search across dimensions. For sparse input use `compare(k, rows, Fraction(a, b))` with `Test(offset, ((index, weight), ...), target)` and distinct zero-based indices.

## Recovering the count in §4.3 after the reduction in §4.2

Call `prefix.count(weights, target, h, tests, q, upper_scale)` after choosing the first $h$ bits as controls. In addition to the tests, require that the sum of the vectors at positions with bit one equals `target`. Supply one integer tuple per position. Use empty tuples if there is no vector equation. A test can have at most one noncontrol term and its coefficient must be the target of that test up to sign.

```python
from prefix import count
from threshold import Test

result = count(
    [(0,), (0,), (1,)], (1,), 2,
    [Test.dense([0, 1, -1, 1, 1])], 0, 1,
)
assert result.lower == result.upper == 3
```

The test is $y+x_1-x_2\in\{0,1\}$ and the equation is $y=1$. Two settings force the same bit in opposite directions. Counting only which bit is forced would lose the answer.

The two scales satisfy $0\le q\le Q\le k$, where `upper_scale` is $Q$. Choose $q$ large enough that some feasible control setting forces at most $q$ bits. The function counts the retained settings’ contribution exactly and bounds the omitted contribution. Taking both scales equal to $k$ always works and gives the exact count. The time depends on $2^h$ and the numbers of attainable vector sums. The code tests the affine interpolation of forced totals using the controls as coordinates. It takes the integer vectors directly. The disjoint bases and the coefficient encoding by Fourier averaging and sampling in Appendix B are outside its scope. The program does not implement the weighted graph construction in §10.3, the choice of scale or the entropy and affine multiplicity estimates in Appendix C.
