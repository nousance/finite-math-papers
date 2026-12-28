# Programs for the paper on clique counts

[The paper](../../papers/clique-counts/paper.pdf) uses the standard Python library (3.10 or later) for the examples and exact checks below. The original comparisons for the graph examples, the order ranges of Theorem 11.6 and the separation result have their own Lean proofs. For the stronger ranges of Theorem 11.7, `CliqueWindowRanges` proves both tables. Lean checks the same level witnesses and plans as the programs below, and `CliqueWindows` proves Lemma C.1 and Proposition C.2. `CliqueWriting` covers the mathematical rule for writing words and the basic recount. The programs and the two shortcuts for grouping choices in the recount are outside the comparisons.

## Specify the number of open sets

Run these commands here. A count includes the empty set. Each pipe passes an order without the requested count or the data used to obtain it.

```sh
python3 construct_order.py --points 512 --count '2^412-1' | python3 verify_order.py
python3 construct_order.py --points 1153 --count '10^300+2026' | python3 verify_order.py
python3 construct_order.py --points 11 --count 99 | python3 verify_order.py --output topology
python3 construct_order.py --points 515 --count '10^116+2026' |
    python3 verify_order.py --output section | python3 section_count.py
```

The first two return the requested counts in decimal and send the point count to standard error. Use `--output hex` for a long answer. The constructor accepts decimal, hex, binary and a power `a^b` with an optional signed decimal offset. Theorem 11.7 guarantees that an order exists for the inputs below. Write $z=\lfloor\log_2 y\rfloor$ and take $n<y$.

| Minimum $n$ | 10 | 216 | 357 | 468 | 1,253 | 3,210 | 9,791 | 22,153 | 50,809 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Upper bound on $z/n$ | 2/3 | 7/10 | 3/4 | 4/5 | 9/10 | 19/20 | 49/50 | 99/100 | 199/200 |

| Exact $n$ | 512 | 1,024 | 1,153 | 2,048 | 4,096 | 8,192 | 16,384 | 65,536 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Exponent $E$ for $n<y<2^E$ | 412 | 909 | 1,036 | 1,907 | 3,926 | 8,008 | 16,182 | 65,292 |

Also allowed are some individual counts outside these ranges, including powers of two. Failure to find a plan leaves the membership question undecided. Plan construction and recount can take minutes or longer at the large end. Treat an order as a mathematical input of known size. The explicit topology and pair exports can require quadratic space or output. Recounting an arbitrary level can require exponentially many operations.

### Reuse the order or the section

[construct_order.py](construct_order.py) returns a JSON object. For example, `{"core":2,"positive":[["1","2"]],"negative":[]}` has four points and nine open sets. Its core contributes four. The two positive points each contribute two alone, and together contribute one.

* Core points are numbered from zero, followed by positive points and then negative ones in storage order. Each side lists levels farthest first. Each level is a nonempty array of hexadecimal strings. Bit $i$ marks incomparability with core point $i$. Every nearer mask must contain the union at the preceding level. An object such as `{"prefix":2,"repeat":3}` stands for three successive singleton levels, all seeing the first two core points.
* [verify_order.py](verify_order.py) checks the nesting and counts by branching on the points of each level. Its `topology` output is the array of minimal open neighbourhoods, again in hexadecimal. All unions of these neighbourhoods, including the empty union, form the topology. The neighbourhood of $i$ is the principal down-set of $i$.
* The `section` output starts with the number of inputs, followed by one unordered pair for each strict comparability. For a pair $i,j$ forbid $x_i=x_j=1$. The satisfying assignments are the antichains. Equivalently add the output coordinate $x_i+x_j$ and require every coordinate to be binary. The graph with this list as its edges has the requested number of independent sets. Its complement has that many cliques.
* The last example above uses [section_count.py](section_count.py) as a second recount, operating only on the list of forbidden pairs. Use this path for modest sizes. The two Python modules also expose `construct(n, y)`, `verify(frame)`, `neighbourhoods(frame)` and `section(neighbourhoods(frame))`.

### Check the stronger ranges

```sh
python3 window_ranges.py
python3 order_windows.py --exhaustive
python3 -m unittest -v test_construct_order
```

[window_ranges.py](window_ranges.py) checks [618 intervals](window_ranges.json) by exact integer arithmetic. It starts with [order_windows.py](order_windows.py) checking [394 levels](order_windows.json) by all nonempty intersections of at most four masks. It then checks the plan inequalities for each exponent, including both endpoints of its required interval of point counts. It covers 4,241,381,122 pairs, including intervening point counts where the theorem asks for an isolated example. Appendix C.2 proves the case $n>2^{17}$. Appendix C.4 gives a recurrence for finding plans. Checking the stored plans requires no repetition of that search. The old plans and their old bounds can be checked separately below.

A larger optional check exercises the first $n$ above the finite plan list. The answer is a leading `3` followed by 32,604 copies of `f` in hexadecimal, with a `0x` prefix.

```sh
python3 construct_order.py --points 131073 --count '2^130418-1' |
    python3 verify_order.py --output hex |
    python3 -c 'import sys; assert int(sys.stdin.read(), 16) == (1 << 130418) - 1'
```

The exhaustive option verifies the exception 507 by enumerating column multisets and all splits into consecutive levels. This negative result concerns one side of a nine-point window only. The positive range check uses no exclusion search. To regenerate the small table on standard output run `python3 order_windows.py --generate`. The plan search is unnecessary for verification. Each line of [window_ranges.json](window_ranges.json) gives two inclusive exponent endpoints and a list of triples as for [order_ranges.json](order_ranges.json) below. The empty list uses the first case of Proposition C.2.

[test_construct_order.py](test_construct_order.py) includes direct intersections, every local budget through ten bits, direct enumeration of unions of neighbourhoods for small outputs, malformed orders, rate transitions, large schedules and a comparison of one-pass encoding with brute force. The programs are intended for local mathematical experiments with Python assertions enabled.

### Reproduce the additional finite checks

From this directory, run

```sh
python3 -B windows.py
python3 -B short_plans.py
c++ -std=c++20 -O3 extension.cpp -o extension
./extension
```

[windows.py](windows.py) enumerates cells for four masks and checks the exception at 507 across levels. [short_plans.py](short_plans.py) keeps 228,621 triples and verifies the stronger ranges, including the 28 equalities. Both programs use assertions, so run Python with optimizations off.

[extension.cpp](extension.cpp) checks the two recurrences for adding one point through starting order 33. It uses the highest target 68,967,951 and about 270 MiB of working space. The last column is the first target left unmarked in the search range, with zero for none. A missing mark by itself proves no impossibility. These finite checks are separate from the formal comparisons.

## Finite examples for graphs

These programs belong to §10 of the paper and to the examples in §6 and §8. They use exact integers and only the Python standard library, version 3.10 or later. No proof relies on their output being right. The Lean proof of the subspace example takes its data from `clique_interval.py` and checks them again. It is `large_section` in `Review/CliqueExamples`.

| File | What it does |
| --- | --- |
| [clique_blocks.py](clique_blocks.py) | Builds the blocks of §5 and the graphs, and counts cliques in two ways |
| [clique_interval.py](clique_interval.py) | Constructs a graph with a prescribed number of cliques and prints it as a list of coordinate pairs for a linear subspace |
| [section_count.py](section_count.py) | Counts the points of the cube on such a subspace from the pairs alone |
| [test_schedule.py](test_schedule.py) | Checks the budgets in the table of §10.1 and the examples |

`python3 clique_interval.py | python3 section_count.py` prints $10^{300}+2026$. The first program writes a subspace of dimension 1,153 in 28,857 coordinates. `python3 clique_interval.py --dimension 22 --target 2026` gives a small case. `python3 test_schedule.py` runs all checks in less than ten seconds.

## Orders and finite topologies

These programs belong to §11.5 and Appendix A of the paper. They too use exact integers and only the standard library. Appendix C.4 also gives a recurrence for Theorem 11.6 and the individual bounds after it. The program `order_ranges.py` and the Lean comparison `CliqueOrderRanges` independently check explicit plans for these results. No proof relies on `orders.py`.

| File | What it does |
| --- | --- |
| [order_ranges.json](order_ranges.json) | The 188 plans for Theorem 11.6 and the plans for the table. Each line gives the first and the last $z$ that a plan serves, and its blocks $(\ell,t,g)$. The first unit has $a_0=t_1(2g_1+3)-1$ points |
| [order_ranges.py](order_ranges.py) | Checks that every pair $(n,z)$ with $515\le n<67960$ and $n/2 < z\le r(n)n$ has a certificate as in Proposition A.10, that the same holds for the table, and that $Q\le n/20$ for $n\ge67960$ |
| [orders.py](orders.py) | Builds orders from the description in Appendix A and counts their antichains again from the relation alone |

`python3 order_ranges.py` takes less than a second and prints

```
188 plans, z from 258 to 64561: all 1038575033 pairs (n, z) have a certificate
n, E_0, n - E_0, number of plans
512 381 131 4
1024 875 149 8
1153 992 161 5
2048 1877 171 8
4096 3908 188 9
8192 7988 204 13
16384 16152 232 10
65536 65278 258 14
N = 17, g = 5: Q = 3398, and 20 Q = 67960 <= 67960 <= n
N = 18, g = 5: Q = 3439, and 20 Q = 68780 <= 131073 <= n
N = 19, g = 5: Q = 3481, and 20 Q = 69620 <= 262145 <= n
all checks passed
```

`python3 orders.py` takes about 12 seconds. It checks

- the example of A.3 with 594, 598, 602 and 702 antichains,
- Lemma A.5 for all data of ten small blocks,
- three plans with two or three blocks, for random data,
- Proposition A.3 for all $y\le100$,
- Proposition A.7 for one small plan and all $y$ from 2048 to 4095, on 27 to 79 points.

At the end it builds an order on 515 points with exactly $10^{116}+2026$ antichains from the plan in the list, and counts them again.

## Clique counts that no topology has

These programs belong to §11.6 and Appendix B of the paper. Appendix B.3 computes the exact sets through 15 points by constructing orders and searching for missing counts by degree. Here `exact_sets.cpp` enumerates orders and graphs separately through 15 points, giving an independent check. The script `exact_sets.py` uses two additional lists through 14 points. This checks Proposition B.6, the table of §11.6 and equality in Theorem 1.3 through 14 points.

Appendix B.4 proves Theorem B.9, including the separation in Theorem 1.3 from 15 points on, by two vertex deletions and short tables that can be checked by hand. The two search programs independently confirm the exclusions by searching systems with the two bounds of Lemma B.8. They do not reproduce the classification of seven graphs.

Lean proves Proposition B.6, Theorem B.9 and Theorem 1.3, including the table of §11.6 in Proposition B.6, without these programs. The comparisons are `CliqueTopologySmall` and `CliqueTopologySearch`. `connected_graphs.cpp` computes the lists for graphs a second time. The other programs are tests. All results are exact. The C++ programs need a compiler with integers of 128 bits, such as `g++` or `clang++`. The Python programs use only the standard library.

| File | What it does |
| --- | --- |
| [exact_sets.cpp](exact_sets.cpp) | Lists all elements of $T_0(n)$ or of $\Gamma(n)$ from $\theta2^n$ on, for all $n$ up to a given number, by enumeration |
| [connected_graphs.cpp](connected_graphs.cpp) | Lists the same elements of $\Gamma(n)$ in another way. It builds only connected graphs, counts independent sets and multiplies the numbers of the components. It shares no code with `exact_sets.cpp` |
| [orders_14.txt](lists/orders_14.txt), [graphs_14.txt](lists/graphs_14.txt), [orders_15.txt](lists/orders_15.txt), [graphs_15.txt](lists/graphs_15.txt) | The four outputs of `exact_sets.cpp` read by `exact_sets.py`, in the folder `lists` |
| [scan_13.txt](lists/scan_13.txt) | An output of the search programs, in the same folder |
| [exact_sets.py](exact_sets.py) | Reads the four lists, checks the conclusions of Proposition B.6 and prints the table of §11.6 |
| [published_tables.py](published_tables.py) | Compares the sets $T_0(n)$ for $3\le n\le15$ with the tables of A. Flammenkamp |
| [order_search.cpp](order_search.cpp) | Searches systems using the first bound in (24) |
| [order_search_second.cpp](order_search_second.cpp) | Searches systems using the second bound in (24) |
| [order_search_test.py](order_search_test.py) | Compares the test runs of both search programs with the exact sets and with an enumeration of orders on at most 20 points |
| [difference_graphs.py](difference_graphs.py) | Counts the cliques of the two graphs of Appendix B.4 over all sets of vertices, and those of the graph in the proof of Theorem B.4 for $n=1066$, 1067 and 1500 |

### The last missing counts

Run `python3 high_tail.py` in this directory with assertions enabled. It uses the standard library. The last column counts failures of the orientation test in Appendix B.10. The three remaining triples are `(4432, 132, 16)`, `(4448, 66, 16)` and `(4480, 23, 16)`. The last pair of parameters, `(4480, 23)`, is the only coincidence with the family of Theorem 11.10. These are expected outputs. The proof explains why the reduction to this finite check suffices.

### At most 15 points

```
g++ -O2 -std=c++17 -o exact_sets exact_sets.cpp
./exact_sets orders 14 1267 16384 > lists/orders_14.txt
./exact_sets graphs 14 1267 16384 > lists/graphs_14.txt
./exact_sets orders 15 2791 32768 > lists/orders_15.txt
./exact_sets graphs 15 3500 32768 > lists/graphs_15.txt
```

The last two arguments give $\theta$. Each run writes one line for each $n$, with $n$, the least integer $t\ge\theta2^n$ and all elements from $t$ on, and a log to the standard error. The runs need one processor and less than 3 GB of memory each. The table shows what the logs say about the last step.

| Run | Seconds | Classes on $n-1$ points | Ways to add a point | Elements from $t$ on |
| --- | --- | --- | --- | --- |
| orders, $n=14$, $t=1267$ | 131 | 4,913,160 | 35,904,536 | 2,094 |
| graphs, $n=14$, $t=1267$ | 651 | 7,738,545 | 132,713,249 | 2,094 |
| orders, $n=15$, $t=2791$ | 141 | 3,605,193 | 23,246,209 | 3,316 |
| graphs, $n=15$, $t=3500$ | 61 | 507,192 | 6,409,793 | 2,608 |

The two lists for graphs were computed again with the second program:

```
g++ -O2 -std=c++17 -o connected_graphs connected_graphs.cpp
./connected_graphs 14 1267 16384 | cmp - lists/graphs_14.txt
./connected_graphs 15 3500 32768 | cmp - lists/graphs_15.txt
```

Both comparisons find no difference. The first run takes 158 seconds and the second 10. The last lines of the two logs are

```
connected graphs, n = 13, from 634 on: 999 values, 24710291 extensions, 3070780 classes [124.5 s]
connected graphs, n = 14, from 1267 on: 1717 values, 32408701 extensions [157.7 s]

connected graphs, n = 14, from 1750 on: 1234 values, 746399 extensions, 117442 classes [7.4 s]
connected graphs, n = 15, from 3500 on: 1992 values, 868465 extensions [9.8 s]
```

For the lists of orders there is no second program here. The sets $T_0(n)$ that result from them agree with published tables, see the second test below.

`python3 exact_sets.py` takes less than a second and prints

```
n           1     2     3     4     5     6     7     8     9    10    11    12    13    14    15
T_0(n)      1     2     4     8    16    30    55    99   178   318   573  1027  1848  3346  6091
Gamma       1     2     4     8    16    30    55    99   178   318   573  1027  1848  3346  6092
f(n)        3     5     7    11    19    29    47    79   127   191   379   635  1267  2047  3583
in Gamma(15) and not in T_0(15): 3821
T(n) is the union of T_0(n) and {2, ..., n} for all n <= 15
1383 in T(13): False   2 * 1383 in T_0(14): True
all checks passed
```

Three tests:

- `./exact_sets orders 11 0 1 > orders.txt` and `./exact_sets graphs 10 0 1 > graphs.txt` go through all orders on at most 11 points and all graphs on at most 10 vertices, in 21 and 10 seconds. Their logs give 2, 5, 16, 63, 318, 2045, 16999, 183231 and 2567284 classes of orders on 2 to 10 points and 2, 4, 11, 34, 156, 1044, 12346 and 274668 classes of graphs on 2 to 9 vertices. These are the known numbers, [OEIS A000112](https://oeis.org/A000112) and [OEIS A000088](https://oeis.org/A000088). `python3 exact_sets.py orders=orders.txt graphs=graphs.txt` finds that the numbers of antichains and of cliques in these runs are exactly the elements of the sets $T_0(n)$ for $n\le11$ and $\Gamma(n)$ for $n\le10$.
- `python3 -I -B published_tables.py FOLDER` compares the sets $T_0(n)$ with the files `T3.txt` to `T15.txt` that are linked from [the page of A. Flammenkamp](https://wwwhomes.uni-bielefeld.de/achim/com_addi_topo.html). Download them into a folder of their own. For each $n$ from 3 to 15 the numbers of open sets in his table are exactly the elements of our set $T_0(n)$.
- `./connected_graphs 10 0 1 | cmp - graphs.txt`, with `graphs.txt` from the first test, finds no difference. So both programs find the same sets $\Gamma(n)$ for $n\le10$ when they go through all graphs. The run takes five seconds. Its log gives 1, 2, 6, 21, 112, 853, 11117 and 261080 classes of connected graphs on 2 to 9 vertices, which are the known numbers, [OEIS A001349](https://oeis.org/A001349).

### Every number of points from 15 on

```
g++ -O2 -std=c++17 -o order_search order_search.cpp
g++ -O2 -std=c++17 -o order_search_second order_search_second.cpp
./order_search 3821 15
./order_search_second 3821 15
./order_search 8983 16
./order_search_second 8983 16
```

The first run for 3821 takes about three seconds and prints one line for each pair $(w,\delta)$ that is possible.

```
w = 4, delta = 0, tau = 1.865723: 0 systems, 1067 partial systems on w - 1 points, 123473 choices [0.0 s]
w = 5, delta = 0, tau = 3.731445: 0 systems, 6967 partial systems on w - 1 points, 934398 choices [0.1 s]
w = 6, delta = 0, tau = 7.462891: 0 systems, 20539 partial systems on w - 1 points, 3686982 choices [0.5 s]
w = 7, delta = 0, tau = 14.925781: 0 systems, 28989 partial systems on w - 1 points, 8560279 choices [3.0 s]
w = 3, delta = 1, tau = 1.865723: 0 systems, 21 partial systems on w - 1 points, 690 choices [3.0 s]
w = 4, delta = 1, tau = 3.731445: 0 systems, 105 partial systems on w - 1 points, 5235 choices [3.1 s]
w = 5, delta = 1, tau = 7.462891: 0 systems, 189 partial systems on w - 1 points, 14449 choices [3.1 s]
w = 2, delta = 2, tau = 1.865723: 0 systems, 1 partial systems on w - 1 points, 9 choices [3.1 s]
no system: 2^i 3821 is not in T(15 + i) for any i >= 0
```

The second run for 3821 goes through the same eight pairs and ends with the same line after one second. The other two commands take 0.2 seconds each. Both go through the same nine pairs with $w\le6$ and end with `no system: 2^i 8983 is not in T(16 + i) for any i >= 0`.

Tests:

- `./order_search -scan 13 1025 8191` and `./order_search_second -scan 13 1025 8191` print the file [lists/scan_13.txt](lists/scan_13.txt), the first in 80 seconds and the second in 31. For each odd $k_0$ in this range it contains the least number of points that the systems allow, or $-1$ if there is no system. `python3 order_search_test.py` compares it with the exact sets and prints

```
3584 odd numbers k from 1025 to 8191
in T(13): 308
not in T(13), but 2^i k in T(13 + i) for some i: {1383: 14, 1479: 14}
no system: 3274
the scan agrees with T(13), T(14) and T(15)
```

- `./exact_sets orders 20 3821 32768 > orders_20.txt` lists the numbers of antichains of all orders on $n\le20$ points from $3821\cdot2^{n-15}$ on, without the notion of a system. It takes 140 seconds, and on 19 points it keeps 1,104,894 classes. `python3 order_search_test.py orders_20.txt` then also prints

```
orders_20.txt: agrees with the scan for 13 <= n <= 20
2^(n - 15) 3821 is not in T(n) for 15 <= n <= 20
2^(n - 16) 8983 is not in T(n) for 16 <= n <= 20
```

- `./order_search 8392449 26` and the same command for the second program find systems. They say that $2^ik_0$ with $k_0=8392449$ is in $T(26+i)$ exactly for $i\ge2$.
- `python3 difference_graphs.py` takes less than a second.
