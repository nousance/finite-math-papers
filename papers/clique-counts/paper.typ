#import "../template/article.typ": *
#let release-file = release-file.with(tag: release)
#let comparison = comparison.with(tag: release)
#show: article.with(
  title: "How many clique counts are possible?",
  short: "How many clique counts are possible?",
  category: "Combinatorics",
  issued: datetime(year: 2027, month: 1, day: 1),
  status: "published",
  version: 2,
  keywords: ("clique counts", "independent sets", "graph enumeration", "asymptotic enumeration", "finite topologies"),
  msc: ("05C30", "05C69", "05A16", "06A07", "54A25"),
  abstract: [
    Let $Gamma(n)$ be the set of possible numbers of cliques in a graph on $n$ vertices, counting the empty clique. Put $L=log_2 n$, $u=log_2 L$ and $v=log_2 u$. We prove $n-log_2 abs(Gamma(n)) = L^2 slash (2(u-v+O(1)))$. The leading term $L^2 slash (2u)$ answers the question of Neve, Pokrovskiy and Shapiro about the power of the logarithm. For the upper bound on $abs(Gamma(n))$ we give a short description of the leading digits of a count. For the lower bound we construct graphs in which one edge toggles a chosen binary digit. The same two terms govern the end of the initial run of consecutive counts and the largest power of two modulo which all residues occur. All three estimates carry over to the numbers of open sets of finite topologies on $n$ points. For $T_0$ topologies these numbers form a subset of $Gamma(n)$, equal to it exactly when $n<=14$. Lean verifies this equality criterion, the three graph estimates with explicit error constants for sufficiently large $n$ and the two terms for topologies. By a written proof the two terms remain if we count independent sets of bipartite graphs only, or equivalently antichains of orders of height at most two. The initial run of these counts starts at $2^ceil(n slash 2)+2^floor(n slash 2)-1$. We also show that $2^(Theta(n))$ clique counts are missed by all topologies. For $n>=16$ the largest missed count is $8983 dot 2^(n-16)$. We give all misses from $35 dot 2^(n-8)$ upwards by a finite calculation, and determine the order of their number above every fixed positive density.
  ],
)
#let low(x) = $floor(#x)$

= Introduction <intro>
#opening[
  Take $n$ switches, each on or off. Forbid certain pairs from both being on. Join two switches by an edge if they may both be on. The sets of switches that can be on together are exactly the cliques. How many settings can we have? Forbidding every pair gives $n+1$ settings and allowing every pair gives $2^n$. Three switches can give 4, 5, 6 or 8 settings but never 7. Erdős and Erné #cited("EE") asked which numbers occur and showed that for large $n$ almost none do. Yet the possible counts begin with a long unbroken run. We determine both the length of this run and the number of possible counts to two terms on a logarithmic scale.
]

For a finite simple graph $G$ let $gamma(G)$ count its cliques, including the empty set. Write $Gamma(n)={gamma(G) : abs(V(G))=n}$. Its initial run starts at $n+1$ and ends at $I(n)$, just before the first gap. To measure how many low digits we can prescribe, let $rho(n)$ be the largest $b$ such that $Gamma(n)$ meets every residue class modulo $2^b$. Logarithms are natural, and $log_2$ denotes the binary logarithm.

#theorem(main: true)[
  Put $L=log_2 n$, $u=log_2 L$ and $v=log_2 u$. Each of the three deficits
  $ n-log_2 abs(Gamma(n)), quad n-log_2 I(n), quad n-rho(n) $
  equals
  $ frac(L^2, 2(u-v+O(1))) = frac(L^2, 2u)+frac(L^2 v, 2u^2)+O(L^2/u^2) quad (n arrow.r infinity). $
] <main>

#caveats[
  The bounded terms may differ. The theorem gives no multiplicative asymptotic for $abs(Gamma(n))$ and is a poor guide at moderate sizes. The error bounds in @explicit hold from $n=4$ but are wide. At $log_2 n=64$, @upper with $B=11$ saves more than 33 bits in $log_2 abs(Gamma(n))$. The construction works much earlier. For $n=1153$ every integer above $n$ and below $2^997$ occurs (@budgets). The topology estimates in @top have similar limitations. For the large counts in @tail-law we can estimate the fraction missed by topologies. We do not know whether most clique counts in the whole set occur for topologies.
]

Any $2^b$ consecutive integers cover all residues modulo $2^b$, so
#eq[$ I(n)-n <= abs(Gamma(n)), quad low(log_2 (I(n)-n)) <= rho(n) <= log_2 abs(Gamma(n)), $] <relate>
and it suffices to bound $abs(Gamma(n))$ from above and $I(n)$ from below. We give finite bounds in @upper and @interval respectively.

== Previous work <previous>
Erdős and Erné #cited("EE")[p. 235] asked which counts occur for graphs of fixed order. The corresponding question for the number of open sets of a finite topology is older (@topologies). For $n>=5$, Stanley #cited("Sta")[Theorem 1, p. 75] classified up to homeomorphism the $T_0$ topologies on $n$ points with at least $7/16 dot 2^n$ open sets. F. a Campo #cited("Cam")[abstract] reports a classification down to $2^(n-2)$ open sets. The review of Vollert’s thesis #cited("Vol")[second paragraph] reports that he characterized the attainable clique counts from $2^(n-2)$ to $2^n$ by their binary digits. In this range they coincide with the sizes of $T_0$ topologies (@small-n). Erné #cited("Ern")[abstract] estimated the average number of open sets.

Linek #cited("Lin")[abstract] showed that every positive integer occurs as the number of independent sets of a bipartite graph if the order may vary. By the account of Dainiak and Kurnosov #cited("DaKu")[p. 20], $2 low(log_2 k)$ vertices suffice for the number $k$. Law #cited("Law")[Theorem 3] showed that the numbers of independent sets of trees meet every residue class for every modulus, with no bound on the number of vertices. Ragnarsson and Tenner #cited("RT")[Definition 1.1, p. 2] studied the first missing count for topologies (@topologies). Erné and Stege #cited("ES")[abstract] and Flammenkamp #cited("Fla") computed the sets of sizes of $T_0$ topologies for small $n$ (@small-n). We rely on abstracts and later accounts for #cited("Ern"), #cited("Lin"), #cited("Cam") and #cited("ES"), and on the review and later accounts for #cited("Vol").

For graphs of fixed order, Erdős and Erné proved, as quoted by Neve, Pokrovskiy and Shapiro #cited("NPS")[Theorem 1.1],
$ 2^(n-6 n^(5 slash 6)) <= abs(Gamma(n)) = o(2^(n-0.4 log_2 n)). $
In fact every integer $n<y<=2^(n-6 n^(5 slash 6))$ occurs #cited("EE")[Theorem 2, pp. 239–242]. The edge replacement in @interval-section and the largest clique argument in @erdos also come from #cited("EE")[pp. 236–237]. Their proof gives $abs(Gamma(n))=O(2^n n^(-alpha))$ for $alpha=log_2(4 slash 3)$. Indeed if $w$ vertices lie outside a largest clique and the count exceeds $2^n (4 slash n)^alpha$, then @erdos writes it as a sum of at most $2^w<n slash 4$ powers of two. It has fewer than $n slash 4$ ones in binary. By the binomial theorem there are at most $3^(n slash 4)(1+1 slash 3)^(n+1)=o(2^n n^(-alpha))$ such words of length $n+1$.

Taking complements turns cliques into independent sets. In that language Kovács and Nagy #cited("KN")[Theorem 1.3] give the upper bound $O(2^n n^(-0.2075))$ for all $n$ and the lower bound $2^(n-2^((1+o(1))sqrt(L)))$ for infinitely many $n$. They ask how fast $2^n slash abs(Gamma(n))$ grows #cited("KN")[§8, p. 16]. Its binary logarithm is the first deficit in @main. Their upper bound counts graphs with a small vertex cover up to isomorphism #cited("KN")[§3]. Our upper bound counts descriptions of leading digits using a scale and vertex prices.

For the lower bound Kovács and Nagy use partial joins to realize $c+sum_(j in S)2^j$ with fixed $c$ for every $S subset.eq {a,dots,n_0-a}$ #cited("KN")[§2.2, Lemma 4.7 and Propositions 5.1, 5.6 and 6.1]. Here $a$ is a positive constant and one part of the join is an independent set of size $n_0$ #cited("KN")[pp. 13–15]. In the complement it is a clique. For each $0<=j<a$ add a vertex joined only to $j$ or $j+1$ members of this clique. Together these vertices add $2^a-1$ plus any integer from 0 to $2^a-1$. Thus for $n$ in their sequence, $Gamma(n+a)$ contains $2^(n_0-a+1)$ consecutive counts and meets all residues modulo that power of two. The interval starts at $c+2^a-1>=2^(n_0)$.

Neve, Pokrovskiy and Shapiro #cited("NPS")[Theorem 1.2 and §5] give the lower bound $2^(n-4 log(2) L^3)$ for all large $n$ and ask for the correct power of $log n$ in the exponent, which they place between one and three. @main answers this and gives the next term. Google DeepMind has released a #link("https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2609.21739")[Lean formalization of their Theorems 1.1 and 1.2].

For large $n$ the proof of #cited("NPS")[Theorem 4.1] also gives $rho(n)>=n-low(4 log(2) L^3)$. In their notation, inputs differing first in block $k$ give different counts modulo $2^(a_(k+1))$ #cited("NPS")[Claim 4.1.1, (2), pp. 6–7]. Thus all $2^(a_(w+1))$ inputs give distinct residues modulo $2^(a_(w+1))$, and $a_(w+1)>n-low(4 log(2)L^3)$.

Our construction builds on #cited("NPS")[Lemma 3.1 and §4]. They join blocks along a common clique, using offsets, groups of $2^p$ vertices and data vertices indexed by binary vectors. They set $2^ell$ consecutive digits with $2ell$ further vertices. Our blocks have one edge per bit and reuse the same addresses for many strings of digits. An exact correction follows in @interval-section.

Chan, Heilman and Panova #cited("CHP")[§6.7] ask how few vertices suffice for a given number of independent sets. Chan and Pak #cited("CP")[Examples 5.8, 5.9 and 5.11] use doubling and adding one for independent sets and order ideals. They also identify complements of independent sets with solutions of a monotone formula with two literals per clause. For clauses of at most two literals, Gorshkov and Tarasov #cited("GT")[Theorem 1, p. 8] realize every integer from 1 to $2^floor(n slash 2)$ as the number of solutions of a formula in which all $n$ variables are essential.

== Where the constant comes from
The two proofs count vertices on the same sequence of scales. For the upper bound, consider the leading $q$ or so digits of a count. If these digits have no short description, about $log_2 q$ vertices must first become relevant between the scales $q slash 2^s$ and $q$, where $2^s$ is close to $L slash u$. Successive scales require disjoint groups of vertices.

For the construction, about $log_2 q$ vertices suffice to give $q$ places distinct addresses. We use each address in about $2^s$ successive strings of $q$ digits. In both proofs the costs $log_2 q$ run through a range of length about $L$ in steps of $u-v+O(1)$. Summing this arithmetic progression gives $L^2 slash (2(u-v+O(1)))$.

== Finite topologies <topologies>
What do topologies have to do with clique counts? On a finite set write $x$ below $y$ if every open set containing $y$ contains $x$. The open sets are exactly those closed under passing to points below. A topology is $T_0$ if some open set distinguishes any given pair of distinct points. Then “below” is a partial order, and every partial order occurs. The maximal points of an open set determine it. They form an antichain, a set of pairwise incomparable points, and every antichain occurs. Thus open sets correspond to cliques of the graph that joins incomparable points.

Write $T_0(n)$ and $T(n)$ for the sets of possible numbers of open sets on $n$ points, first for $T_0$ topologies and then for all topologies. We take $n>=1$ unless otherwise stated. The initial runs start at $n+1$ and 2 respectively. Call the last integers in these runs $I_0(n)$ and $I_T (n)$. For each set take the largest $b$ for which it meets every residue class modulo $2^b$, giving $rho_0(n)$ and $rho_T (n)$ respectively.

#theorem[
  Put $L=log_2 n$, $u=log_2 L$ and $v=log_2 u$. Each of the six deficits
  $ & n-log_2 abs(T_0(n)), quad && n-log_2 I_0(n), quad && n-rho_0(n), \
    & n-log_2 abs(T(n)), quad && n-log_2 I_T (n), quad && n-rho_T (n) $
  has the same form as those in @main. It equals
  $ frac(L^2, 2(u-v+O(1))) quad (n arrow.r infinity). $
] <top>

The upper bounds on the sizes of the sets follow from @upper. For the lower bounds we need the new construction of orders in @orders, since the graphs of @addresses–@interval-section need not be incomparability graphs. @openset gives the proof. Lean verifies @top in #comparison("CliqueTopologies", public: true).

Let $f(n)$ be the least integer $k>=2$ that is not the number of open sets of a topology on $n$ points. Ragnarsson and Tenner prove $f(n)>2^(3(n-2) slash 4)$ for all $n$ #cited("RT")[Corollary 3.12] and write that “just how much further the function $f(n)$ can be increased is still an open question” #cited("RT")[p. 7]. They credit Vollert #cited("Vol") with the earlier bound $f(n)>=2^(n slash 2+1)$ #cited("RT")[p. 2]. Since $f(n)=I_T (n)+1$, @top gives
$ log_2 f(n)=n-frac(L^2, 2(u-v+O(1))) quad (n arrow.r infinity). $
For explicit bounds, @explicit-ranges starts at $n=515$ and gives, for example, $f(n)>2^(19 n slash 20)$ for $n>=3900$. Lean verifies these bounds using a list of plans. The stronger @window-ranges gives $f(n)>2^(199 n slash 200)$ for $n>=50809$ and a program to construct a topology with a requested count in this range. Lean verifies both tables, including the finite checks. The program itself is outside Lean.

The logarithmic estimates for $T_0(n)$ and $Gamma(n)$ agree through two terms. When do the sets themselves agree?

#theorem[
  For $n<=14$ the sets $T_0(n)$ and $Gamma(n)$ are equal. If $n>=15$, then the number $3821 dot 2^(n-15)$ is in $Gamma(n)$ and not in $T(n)$.
] <differ>

@difference proves equality through $n=14$ by constructing orders and enumerating graphs. For $n<=10$ equality already follows from earlier computations (@small-n). Flammenkamp #cited("Fla") had computed $T_0(n)$ up to $n=15$. His tables already give $3821 in.not T(15)$. We exhibit a graph with that count and show $3821 dot 2^i in.not T(15+i)$ for all $i>=0$ by finding the complements of all graphs on at most $15+i$ vertices with the scaled count. Apart from isolated vertices there are just four, each a cycle with trees attached. Two vertex deletions reduce the check to short lists of numbers. The exclusion is checked independently by two programs. @by-hand gives a family of other counts for $n>=1066$. Lean checks @differ by its own computations in #comparison("CliqueTopologySmall", public: true) and the proof for $n>=1066$ in #comparison("CliqueTopologyGap", public: true).

*Bipartite graphs.* How much freedom do these constructions need? An order has _height at most two_ if no three of its points form a chain. Directing the edges of a bipartite graph from one part to the other gives such an order, and every such order arises in this way. Its antichains are the independent sets of the graph. Let $B(n)$ be the set of numbers of independent sets of bipartite graphs on $n$ vertices, so $B(n) subset.eq T_0(n)$. The least element is $2^ceil(n slash 2)+2^floor(n slash 2)-1$, attained by a complete bipartite graph, since all subsets of either part are independent. Let $I_B (n)$ be the end of the initial run of $B(n)$ and $rho_B (n)$ the largest $b$ for which $B(n)$ meets every residue class modulo $2^b$.

#theorem[
  With $L$, $u$ and $v$ as in @main, each of the three deficits
  $ n-log_2 abs(B(n)), quad n-log_2 I_B (n), quad n-rho_B (n) $
  equals $L^2 slash (2(u-v+O(1)))$. The same holds if only connected bipartite graphs of diameter at most three are allowed.
] <bipartite>

We prove this in @two-levels. The theorem gives no size from which these runs are long. The explicit ranges below are for unrestricted graphs and orders.

How many counts do topologies miss? Among counts from $alpha 2^n$ upwards for fixed $0<alpha<=1 slash 8$, put $d=low(log_2(1 slash alpha))$. The fraction missed has order $n^(-2^(d-2))$ if $2^d alpha>3 slash 4$ and $1 slash n$ otherwise. In @upper-tail we allow $d$ to grow. We find exponentially many exceptions already among counts of size at least $2^n slash n$.

== Outline
@digits identifies the vertices that affect the leading digits. @scale chooses how many digits to keep, and @histogram counts the descriptions to prove @upper. For the opposite bound, @addresses–@blocks prescribe low digits and @interval-section corrects the count exactly. @proof-main combines the bounds. @examples gives finite examples and an application to cube sections.

@openset proves @top using the construction of orders in @orders, then gives explicit ranges, small cases and open questions. @difference proves the equality criterion @differ and estimates how many large counts are missed in @tail-law. @prescribe improves the finite ranges and writes several digits at once. @two-levels proves @bipartite.

= What affects the leading digits <digits>

#theorem[
  Let $L=log_2 n>=2$, $u=log_2 L$ and let $B>=8$ be an integer with $L<=B 2^(B-8)$. Put
  $ K=ceil(L slash B), quad a=ceil(max(6u,2K+u+4)). $
  If $a<=L$, then
  $ n-log_2 abs(Gamma(n)) >= frac((low(L)-a)^2, 2B)-2. $
  In particular, for integers $s>=16$ with $12 dot 2^s<=L<=s 2^s$,
  $ n-log_2 abs(Gamma(n)) >= frac((L-12 dot 2^s)^2, 2(s+8))-2. $
] <upper>

The last bound follows by taking $B=s+8$. Then $K<=2^s$ and $u<=2s$, so $a+1<=12 dot 2^s$. To prove the first bound we count the possible leading digits and allow every choice of the remaining digits. Put
$ D=low(frac((low(L)-a)^2,2B)). $
For $D=0$, $abs(Gamma(n))<=2^n$ suffices. Assume $D>=1$. The counts up to $2^(n-D)$ already fit in our bound. We will show that there are at most as many counts above this threshold.

== A clique and its exterior
Let $gamma(G)>2^(n-D)$. Take a largest clique $C$, let $W$ be the set of the other vertices and $w=abs(W)$. For a clique $S subset.eq W$ let $b(S)$ be the number of common neighbours of $S$ in $C$, with $b(emptyset)=abs(C)$. The cliques of $G$ that meet $W$ in $S$ correspond to the subsets of these neighbours. As $C$ is a largest clique, $b(S)+abs(S)<=abs(C)$. Hence
#eq[$ 2^(n-D) < gamma(G)=sum_(S subset.eq W "a clique") 2^(b(S)) <= sum_(S subset.eq W) 2^(abs(C)-abs(S)) = 2^n (3/4)^w, $] <erdos>
and $w<=3D$ because $(4 slash 3)^3>2$.

== An error of at most one carry <carry>
Suppose we want the leading digits down to place $n-q$, where $q<=n$. For $x in W$ let $d_x$ be the number of vertices in $C$ that miss $x$. A clique containing $x$ may use only the other $abs(C)-d_x$ vertices of $C$. If we discard the terms of @erdos involving any $x$ with $d_x>q$, each discarded term is at most $2^(abs(C)-q-1)$. Together the at most $2^w$ such terms contribute at most $2^(n-q-1)$. Thus the retained sum determines $low(gamma(G) slash 2^(n-q))$ up to one carry.

#lemma[At most $D$ vertices $x in W$ have $d_x>D+1$.] <expensive>
#proof[
  Suppose there are more. Take $q=D+1$. The retained sum counts cliques that avoid at least $D+1$ given vertices, so it is at most $2^(n-D-1)$. The omitted terms add at most $2^(n-D-2)$. This contradicts $gamma(G)>2^(n-D)$.
]

= One choice of scale <scale>
Increasing $q$ lets us save more digits, but brings more vertices into the retained sum. We seek a scale at which few vertices have just entered. Let $H_j$ count the $x in W$ with $d_x>2^j$. Start at $j_0=ceil(log_2 (D+1))$. As $D<=L^2 slash 16$, we have $2^(j_0)<=4D<=2^a$. By @expensive, $H_(j_0)<=D$.

Take the largest integer $j$ in $[j_0,low(L)]$ maximizing
$ 2B H_j+max(0,j-a)^2. $
The quadratic term starts only at $a$. Thus up through $a$ the sum is at most $2B D$, and at $low(L)>a$ it is at least $2B D$. Hence $m=j-a>0$. Put $q=2^j<=n$.

Comparing $j$ with $j-h$ for $0<=h<=j-j_0$ gives
#eq[$ 2B(H_(j-h)-H_j)<=m^2-max(0,m-h)^2<=2h m. $] <drop>
For integers $t>=0$ take $h=min(j-j_0,B+t)$. Since $m<=L<=B K$,
#eq[$ H_(j-min(j-j_0,B+t))-H_j<=m+K t. $] <window>

== Prices <prices>
Let $R$ consist of the retained vertices, those $x in W$ with $d_x<=q$. Order them by decreasing $d_x$. We can allow arbitrary subsets of the first $m$ vertices in a description. Give these vertices price zero, or all of $R$ if it is smaller. Divide the rest into consecutive blocks of $K$, with a possibly shorter last block. Give the vertices of block $t=0,1,dots$ price $t+1$. Write $p_x$ for the price of $x$. The next bound uses the fact that vertices with a high price miss few neighbours.

#lemma[We have $ F := sum_(x in R) p_x d_x<=q slash 32. $] <price-bound>
#proof[
  A vertex $x$ of block $t$ comes after at least $m+K t$ vertices of $R$ whose value of $d$ is at least $d_x$. If $d_x>2^(j-min(j-j_0,B+t))$, all of these and $x$ itself would be counted on the left of @window. Thus
  $ d_x<=2^(j_0)+q 2^(-B-t). $
  Every price is at most $w$, so the prices sum to at most $w^2$. The first term contributes at most $4D w^2<=36D^3<=L^6 slash 64<=q slash 64$, since $D<=L^2 slash 16$ and $a>=6u$. The second contributes at most $K q 2^(-B) sum_(t>=0)(t+1)2^(-t)=4K q 2^(-B)<=q slash 64$, since $K<=2^(B-8)$.
]

= Counting the descriptions <histogram>
For the edges between $C$ and $R$ it suffices to count how often each neighbourhood occurs. For each $A subset.eq R$ let $z_A$ count the vertices of $C$ that miss exactly $A$ within $R$. For a clique $S subset.eq R$,
$ b(S)=sum_(A inter S=emptyset) z_A. $
The histogram $(z_A)$ and the edges inside $R$ therefore determine the retained sum. Bonato, Brown, Kemkes and Prałat #cited("BBKP")[proof of Lemma 2.6, p. 5] use the same grouping to count independent sets in a graph with a given vertex cover. Charge a vertex of $C$ missing $A$ the price $c(A)=sum_(x in A)p_x$. Counting missed pairs from either side gives $sum_A z_A c(A)=F$.

#lemma[Fix $R$, its prices and $m$. Put $beta=L+1$. The number of histograms with $0<=z_A<=n$ and $sum_A z_A c(A)<=q slash 32$ is at most $ 2^(q slash 32+2 beta dot 2^(m+2K)). $] <histograms>
#proof[
  Weight a histogram by $2^(-sum_A z_A c(A))$. Each histogram we want has weight at least $2^(-q slash 32)$. Summing over all histograms gives $product_A sum_(i=0)^n 2^(-i c(A))$. A factor with $c(A)=0$ is $n+1<=2^beta<=e^beta$. For $c(A)>=1$ the factor is at most $1+2 dot 2^(-c(A))<=exp(beta 2^(-c(A)))$. At most $m$ vertices have price zero and at most $K$ have each positive price. Hence
  $ sum_A 2^(-c(A))=product_(x in R)(1+2^(-p_x))<=2^m exp(K sum_(i>=1)2^(-i))<=2^(m+2K). $
  Thus the product is at most $exp(beta 2^(m+2K))<=2^(2 beta 2^(m+2K))$.
]

#proof(of: [@upper])[
  Fix $m$. Give the size of $R$ and the edges within it in the order used in @prices. This determines the prices. Since $abs(R)<=3D$, at most $(n+1) 2^((3D)^2)$ choices suffice. Add the histogram, which satisfies @histograms by @price-bound. We can now recover the retained sum. Only the carry in @carry and the last $n-q$ bits remain to be specified. Thus the binary logarithm of the number of choices is at most
  $ beta+(3D)^2+q/32+2 beta 2^(m+2K)+n-q+1. $
  Here $2 beta 2^(m+2K)<=q slash 4$ since $a>=2K+u+4$. Also $(3D)^2+D+2 beta+1<=L^4<=q slash 4$ since $q>=L^6$. The sum is at most $n-D-beta$. There are at most $n+1<=2^beta$ choices of $m$, so at most $2^(n-D)$ clique counts exceed $2^(n-D)$. This gives $n-log_2 abs(Gamma(n))>=D-1$ as required.
]

= Naming places with subsets <addresses>
For the lower bound we want to prescribe binary digits of the clique count, starting at the lowest place. Take a clique $C$ of $m$ vertices, the _core_, and attach _blocks_ of further vertices. Keep different blocks nonadjacent so that their contributions add. Each block uses one set of $q$ addresses for $t$ strings of digits. Let $a,ell,t,g$ be integers with $ell>=0$, $t>=1$ and
#eq[$ q=2^ell, quad 2^g>=ell+1, quad a>=g>=1, quad a+(t+1)q+g-1<=m. $] <budget>
Our block uses $ell+2g+t$ vertices to control $t q$ consecutive places $a,dots,a+t q-1$. A selector chooses the string and an address chooses the place within it.

== Addresses that do not contain each other
The block consists of a clique $P$ and $t$ _selectors_ numbered $0,dots,t-1$. The selectors form an independent set and each sees all of $P$. In $P$ there are $ell$ _position_ vertices numbered $0,dots,ell-1$ and $g$ pairs of _check_ vertices.

For $0<=r<q$ write $r_0,dots,r_(ell-1)$ for the binary digits of $r$. In the _address_ $S_r subset.eq P$ include the positions $i$ with $r_i=0$. To prevent one address from containing another, record the number of included positions in binary. For each of its $g$ digits, include the member of the corresponding check pair that names the digit.

#lemma[If $S_r subset.eq S_(r')$ then $r=r'$.] <incomparable>
#proof[
  Both addresses contain one check from each pair, so their checks agree and they contain equally many positions. The inclusion of the positions is then an equality.
]

#figure(
  table(columns: (1fr, 1.3fr, 1fr, 1.2fr, 1.4fr), align: center,
    tcell[Address], tcell[Positions in it], tcell[Their number], tcell[Checks chosen], tcell[Missing weight],
    [$r=0$], [$ {0,1} $], [2], [10], [$0+2$],
    [$r=1$], [$ {1} $], [1], [01], [$1+2$],
    [$r=2$], [$ {0} $], [1], [01], [$2+2$],
    [$r=3$], [$emptyset$], [0], [00], [$3+2$],
  ),
  caption: [Addresses for $ell=g=2$. The missing weight adds $2^i$ for each omitted position $i$ and one for each omitted check. It equals $r+g$.],
) <address-table>

== Which core vertices see the block
We want the edge for $c_(i r)$ to control place $a+i q+r$. The offset supplies the part common to string $i$. The positions and checks supply the rest. Choose the following disjoint groups in the core, with the bits $c_(i r) in {0,1}$ free for $0<=i<t$ and $0<=r<q$.

#table(columns: (1.15fr, 1.05fr, 2.8fr), align: left,
  tcell[Group], tcell[Size], tcell[Neighbours in the block],
  [Offset], [$a-g+(t-1)q$], [All of $P$. Selector $i$ sees a fixed set of $a-g+i q$ vertices of this group.],
  [Position $i$], [$2^i$], [All selectors, and all of $P$ except position $i$.],
  [Each check], [$1$], [All selectors, and all of $P$ except that check.],
  [Data vertices], [$q$, one for each $r$], [The vertex for $r$ sees the address $S_r$ in $P$, and selector $i$ exactly when $c_(i r)=1$.],
)
The sizes add up to $a+(t+1)q+g-1<=m$. Other core vertices see nothing in the block. A different block may use the same core vertices for its own groups.

= One edge toggles one digit <toggle>
Only cliques containing a selector depend on the data, and no clique contains two selectors. Fix selector $i$ and the exact intersection $S$ of the clique with $P$. Any subset of the common core neighbours completes this clique, giving
$ 2^(b_i (S)+abs({r : S subset.eq S_r, c_(i r)=1})), $
where $b_i (S)$ counts the available core vertices outside the data group. It equals $a-g+i q$ plus the total weight of the positions and checks missing from $S$.

#lemma[
  Let $p=a+i q+r$. Changing the bit $c_(i r)$ from zero to one, with all other data fixed, changes $gamma$ by $2^p$ modulo $2^(p+1)$.
] <switch>
#proof[
  Only sets $S subset.eq S_r$ are affected. For $S=S_r$ the missing weight is $r+g$, so $b_i (S_r)=p$. By @incomparable no other data vertex sees all of $S_r$. This term doubles from $2^p$ to $2^(p+1)$.

  For a proper subset $S$ at least one further position or check is missing. Thus $b_i (S)>=p+1$ and the term vanishes modulo $2^(p+1)$ both before and after the change.
]

The places in one block are distinct for distinct pairs $(i,r)$ and fill $a,dots,a+t q-1$.

#corollary[
  Suppose the data bits of all blocks toggle distinct places filling $0,dots,b-1$ in the sense of @switch. Then the $2^b$ choices of data give all residues modulo $2^b$, and a given residue is reached by fixing one digit at a time from the lowest.
] <residues>
#proof[
  Contributions of different blocks add, since no clique meets two blocks. Take two different choices of data and let $p$ be the lowest place at which they differ. Flip that bit first and the others afterwards. The first step changes the count by $2^p$ modulo $2^(p+1)$ and the later ones by multiples of $2^(p+1)$. So the two counts differ modulo $2^b$. The same argument shows that bits at places $p$ and above do not affect the residue modulo $2^p$, which gives the second claim.
]

*Example.* Take a core of seven vertices, one further vertex that sees zero or one core vertices and so toggles place 0, and a block with $(a,ell,t,g)=(1,1,2,1)$. This is a graph on 13 vertices. With all data bits zero it has 396 cliques. Turning on the bit for place 1 gives $414=396+2+16$. The change is $2$ modulo $4$, although a higher digit changes as well.

= Fitting the blocks together <blocks>
The task now is to cover almost $m$ places without spending too many vertices outside the core. At each step we divide the bound on the number of uncovered places by $M$. Fix positive integers $s,g,N$ with $N<2^g$, and put $M=2^s$ and $e=2g+4M$. This $s$ is unrelated to the one in the special case of @upper.

#proposition[
  Let $g<=m<=2^N$. There is a family of graphs with a core of $m$ vertices and $k$ further vertices, whose data bits toggle the places $0,dots,b-1$, where
  $ m-b<=4M g, quad k<=g+low(frac(N(N+s+2e),2s)). $
  In each of them at most $k 2^(m+N+e)$ cliques meet the further vertices.
] <schedule>
#proof[
  Begin with $g$ pairwise nonadjacent vertices. Vertex $j$, for $0<=j<g$, sees $j$ or $j+1$ core vertices and nothing else. It contributes $2^j$ or $2^(j+1)$, so it toggles place $j$.

  Let $a$ be the first uncovered place and $r=m-a$ the remainder. Starting at $i=N$, keep $r<=2^i$. Stop if $r<=4M g$. Otherwise $2^i>4M g$, so $i>=s+2$ and $q=2^(i-s-2)>g$. We have $r<=4M q$ and want $r<=4q$ for the next step. If this already holds, skip the block. Otherwise add a block with
  $ ell=i-s-2, quad t=low(r slash q)-2. $
  Here $2<=t<=4M$ and $ell<N<2^g$. Reserving two strings in the choice of $t$ gives $(t+1)q+g-1<=r-q+g-1<r$, as required in @budget. The new remainder $r-t q$ lies in $[2q,3q)$. In either case it is now at most $4q=2^(i-s)$. Continue at $i-s$.

  A step at $i$ adds at most $ell+2g+t<=i+e$ vertices. Summing the identity
  $ i(i+s+2e)-(i-s)(i+2e)=2s(i+e) $
  over the steps bounds the total by $N(N+s+2e) slash (2s)$. Each clique that meets the further vertices meets exactly one group. There are at most $k$ groups, each with at most $N+e$ vertices, and a given nonempty part extends into the core in at most $2^m$ ways.
]

Enlarging the core by vertices that see no further vertex leaves the number of cliques that meet the further vertices unchanged.

= An interval of exact counts <interval-section>

#theorem[
  Let $s,g,N$ be positive integers with $N<2^g$ and $n<=2^N$. Put $e=2g+4 dot 2^s$ and
  $ P=N+e+2(N+s+2e+g+1)+1, quad Q=g+low(frac(N(N+s+2e),2s))+P+4 dot 2^s g+3. $
  If $Q+j<=n$, then every integer $y$ with $n<y<=2^j$ is the number of cliques of a graph on $n$ vertices.
] <interval>
#proof[
  Let $z=low(log_2 y)<=j$. We can spend at most $Q$ vertices beyond $z$. First realize $y$ with at most $n$ vertices, then increase the order without changing the count.

  *Small targets.* If $z<P+g$, take a clique on $z$ vertices. For each place $i<z$ where $y$ has a one, add a vertex adjacent only to $i$ vertices of the clique. It adds $2^i$ cliques. This uses at most $2z<=z+Q<=n$ vertices.

  *Large targets.* We will use a core of $z-1$ vertices but attach the blocks to just $m=z-P>=g$ of them. This leaves room to correct the high digits. Since $m<=n<=2^N$, @schedule and @residues let us choose the data so that the number $c$ of cliques meeting the further vertices satisfies $2^(z-1)+c equiv y$ modulo $2^b$. Put $omega=N+s+2e+g+1$. Then $k<=omega^2<=2^(2 omega)$ and
  $ c<=2^(m+N+e+2 omega)=2^(z-1). $
  Enlarge the core to $z-1$ vertices. The count is now $2^(z-1)+c<=2^z<=y$, and the gap to $y$ is a multiple of $2^b$ less than $2^(z+1)$. For each one in the gap at a place $b<=i<z$, add a vertex that sees exactly $i$ core vertices. A one at place $z$ takes two vertices that see the whole core. These vertices see nothing else. This gives exactly $y$ cliques at a cost of at most $z-b+2<=P+4 dot 2^s g+2$ correction vertices. The graph has at most $z+Q<=n$ vertices.

  *The exact order.* Suppose the graph has fewer than $n$ vertices. Since $y>n$, it has an edge $x x'$. Delete the edge and add a vertex whose neighbours are the common neighbours of $x$ and $x'$. The cliques $S union {x,x'}$ that disappear correspond to the new cliques $S union {x''}$, where $x''$ is the new vertex. The count is unchanged and the order grows by one #cited("EE")[p. 236]. Repeat until there are $n$ vertices.
]

*Example.* In the example of @toggle one choice of data gives 586 cliques, which is $2026$ modulo $32$. Enlarging the core from seven to nine vertices gives 970. The gap $1056=2^5+2^10$ takes three vertices of degrees 5, 9 and 9, for a graph on 18 vertices with 2,026 cliques. Four replacements give one on 22 vertices.

= Proof of the main theorem <proof-main>
*Lower bounds on the deficits.* Take $B=ceil(u-v)+9$ in @upper. For large $n$ we have $B>=u slash 2$, so $B 2^(B-8)>=L$. Thus $K=(1+o(1)) L slash u$ and $a=(2+o(1)) L slash u$. By @relate the bound for $n-log_2 abs(Gamma(n))$ holds also for $n-rho(n)$. It loses at most one for $n-log_2 I(n)$ since $I(n)<=n+abs(Gamma(n))$ and $n<=abs(Gamma(n))$ for large $n$ by the bound below. So each deficit $d$ satisfies
$ frac(L^2,2d)<=B (1-frac(2+o(1),u))^(-2)+o(1)<=u-v+14+o(1). $

*Upper bounds on the deficits.* In @interval take
$ s=low(u-v), quad N=ceil(L), quad g=ceil(u)+2. $
Then $n<=2^N$ and $N<2^g$. As $2^s<=L slash u$, we have $e=O(L slash u)$ and
$ Q=frac(N(N+s+2e),2s)+O(L)=frac(L^2,2s)+O(L^2/u^2)=frac(L^2,2(u-v+O(1))). $
For large $n$ the theorem with $j=n-Q$ gives $I(n)>=2^(n-Q)$, while $n<=2^(n-Q-1)$. So $Gamma(n)$ contains at least $2^(n-Q-1)$ consecutive integers. By @relate all three deficits are at most $Q+1$.

*The expansion.* Since $v^2=o(u)$,
$ frac(1,u-v+O(1))=1/u+v/u^2+O(1/u^2). $
This completes the proof of @main. #h(1fr)$square$

In fact for every $n>=4$, each of the nine deficits $d$ of @main and @top satisfies
#eq[$ abs(frac(L^2,2d)-(u-v))<=512, quad abs(d-frac(L^2,2u)-frac(L^2 v,2u^2))<=1024 L^2/u^2. $] <explicit>
We prove these bounds together in @proof-top. Asymptotically all nine satisfy
$ u-v-25/4+o(1)<=frac(L^2,2d)<=u-v+14+o(1). $
Indeed the upper estimate above carries over by @inclusions. For the lower estimate take $s=low(u-v)-4$, $N=ceil(L)$ and $g=ceil(u)$ in @order-interval. Then $e<=(5 slash 8+o(1)) L slash u$. By @proof-top, $d<=Q+1<=L^2(1+5/(4u)+o(1/u)) slash (2s)$, giving the claim.

= Examples, an application and limits <examples>

== Finite budgets <budgets>
For a given $n$ the blocks can be fitted more tightly than in @schedule. Suppose the blocks on $m<z$ core vertices cover the places $0,dots,b-1$ with $b<=m$, and put
$ E=sum ((1+t)2^(ell+2g)-1), quad X=sum (ell+2g+t), $
where both sums run over the blocks. A single vertex toggling one place contributes one to each sum. Thus $X$ counts the vertices outside the core and $E$ bounds the number of nonempty parts of a clique there. The two tests below ensure room for the contributions of the blocks and for the correction vertices, respectively. As in @interval they suffice for every $y>n$ with $low(log_2 y)=z$.
#eq[$ E 2^m<=2^(z-1), quad (z-1)+X+(z-b+2)<=n. $] <finite>
If $2z<=n$ the small construction suffices. That every $y$ with $n<y<=2^(n slash 2+1)$ occurs is already noted in #cited("EE")[p. 242]. For each column below, all integers above $n$ and below $2^(E_0)$ occur.

#align(center, table(columns: (90pt,)*4, align: center,
  [$n$], [512], [1,024], [1,153],
  [$E_0$], [382], [869], [997],
))

For $low(n slash 2)<z<E_0$ take $w=ceil(log_2 z)$, constant in each column at 9, 10 and 10 respectively. Put $m=z-5w$ and begin with four single vertices as in @schedule, so $a=X=E=4$. While $r=m-a>=32$, take the largest power of two $q<=r slash 4$, put $ell=log_2 q$, $t=low(r slash q)-2$ and $g=4$, add this block and increase $a$ by $t q$. This meets @budget since $8<=q<=128$ and the new remainder lies in $[2q,3q)$. Finish with $b=a$.

The test @finite holds for all these $z$, by direct evaluation. Lean checks the table. Larger exponents follow from @window-ranges by a longer construction.

The test @finite may allow larger $E_0$. The asymptotic formula gives little guidance here because $u-v$ grows very slowly.

== Sections of the cube <cube>
Every graph on $k$ vertices gives a linear map that keeps its $k$ inputs and adds the output $x_i+x_j$ for each pair of nonadjacent vertices $i,j$. A point of its graph has all coordinates in ${0,1}$ exactly when the inputs are the indicator of a clique. So $gamma(G)$ is the number of points of the cube on a real $k$-dimensional linear subspace. For $1<=y<=k$ one can use all sums of two of $y-1$ inputs and force the other inputs to zero by outputs $2x_i$. Hence every positive integer up to $I(k)$ is the size of such a section, and
$ k-log_2 I(k)=frac(L^2,2(u-v+O(1))) quad "with" L=log_2 k, u=log_2 L, v=log_2 u. $
The companion paper _How many different sizes can a cube section have?_ studies all sizes. Sections realize many integers that graphs do not, so the upper bound on $abs(Gamma(k))$ does not apply to them.

For $n=1153$ and $y=10^300+2026$ the construction gives a linear subspace of dimension 1,153 in $RR^28857$ with exactly $y$ points of the cube. To check the ambient dimension, use $z=996$ in @budgets, giving $m=946$, $b=924$. Arrange each block's core groups in table order, using prefixes for all offset choices, single vertices and corrections. With the core enlarged to 995 vertices and all bits zero there are 560,004 edges. Compute the initial count by @toggle. For nonempty $S$ the term without a selector is the same as that with selector $t-1$ seeing all data vertices. Work upwards as in @residues, turning on a bit exactly when the count disagrees with $y$ there. For bit $c_(i r)$ double just the terms with selector $i$ and $S subset.eq S_r$. This procedure adds 461 edges and leaves a gap of $4690357289287167919837 dot 2^924$. Its ones give 35 correction vertices of total degree 33,561.

The graph now has 1114 vertices. Number the core from 1 and replace the edges from 1 to $j+1$ for $j=1,dots,39$ in that order. The numbers of common neighbours are $1109,1108,1106$ and then $1108-j$ for $4<=j<=39$. Indeed the core gives $994-j$, the corrections 35 and the blocks 79. The four single vertices have degrees $0,1,3,4$ before replacement, and no new vertex sees 1. Each replacement adds the number of common neighbours less one to the edge count. This gives 636,424 edges, leaving $binom(1153,2)-636424=27704$ output pairs. A separate program counts the points from the pairs and the dimension alone and recovers $y$.

== Limits
@main leaves the bounded term open, and it may be different for the three quantities. The proof of @interval is constructive. With the choice of $s$, $N$ and $g$ in @proof-main each of the $O(log n)$ blocks has $O(log n)$ vertices, so the cliques of one block can be listed and a graph with a prescribed count $y$ can be found in time polynomial in $n$. We do not determine $I(n)$, and so not the first integer $I(n)+1$ that is missed, for any large $n$.

= Numbers of open sets of finite topologies <openset>
How much of the graph proof survives for topologies? The upper bound follows from the correspondence below. For the lower bound we need an interval of counts realized by orders on exactly $n$ points.

== Topologies and orders <orders-topologies>
An _order_ is a strict partial order on a finite set. An _antichain_ is a set of pairwise incomparable points, and the empty set counts as one. The _incomparability graph_ joins two points when neither lies below the other. Its cliques are the antichains. The following correspondence of topologies and orders is well known #cited("RT")[Lemmas 2.4, 2.6 and 2.10]. We include the short proof.

#proposition[
  For $n>=1$ the set $T_0(n)$ consists of the numbers of antichains of the orders on $n$ points, and
  $ T(n)=union.big_(i=1)^n T_0(i), quad T_0(n) subset.eq Gamma(n), quad T_0(n) union {2,dots,n+1} subset.eq T(n) subset.eq Gamma(n) union {2,dots,n}. $
] <inclusions>
#proof[
  Let $U_y$ be the intersection of the open sets containing $y$. It is open by finiteness. Write $x prec.eq y$ if $x in U_y$. This relation is reflexive and transitive. Since any open set containing $y$ contains $U_y$, and unions of the $U_y$ are open, the open sets are exactly the _down-sets_, those containing with $y$ every $x prec.eq y$. Conversely, the down-sets of a reflexive and transitive relation form a topology that recovers the relation.

  The topology is $T_0$ exactly when no two points lie in the same open sets, that is, when $prec.eq$ comes from an order. The maximal points of a down-set then form an antichain, and each antichain determines one down-set by taking all points below it, including its own points. This proves the first claim.

  In a topology on $n$ points, identify the points that lie in the same open sets. This gives a $T_0$ topology on $i$ points with $1<=i<=n$ and with equally many open sets. Conversely, in an order on $i<=n$ points one point can be replaced by $n-i+1$ points that lie in the same open sets. This proves the formula for $T(n)$. The antichains of an order are the cliques of its incomparability graph, so $T_0(n) subset.eq Gamma(n)$. A chain of $i$ points has $i+1$ antichains, so $T(n)$ contains $2,dots,n+1$.

  Finally let $y in T(n)$ with $y>n$. Then $y$ is the number of cliques of a graph on $i<=n$ vertices. As long as a graph with $y$ cliques has fewer than $n$ vertices, it has an edge, and the edge replacement in the proof of @interval adds a vertex without changing the count. So $y in Gamma(n)$.
]

Thus the initial run starts at 2 for $T(n)$ and at $n+1$ for $T_0(n)$, since the empty set and all singletons are antichains.

== An interval of sizes <order-interval-section>

#theorem[
  Let $s,g,N$ be positive integers with $N<=2^g$, and let $n<=2^N$. Put
  $ e & =2g+10 dot 2^s-9, \
    Q & =low(frac(N(N+s+2e),2s))+2(N+e)+(2s+1)(2s+3g+18)+412g+647. $
  Every integer $y>n$ with $low(log_2 y)+Q<=n$ is the number of antichains of an order on $n$ points.
] <order-interval>

It follows that $T_0(n)$ contains the full interval from $n+1$ to $2^(n-Q)$. For example, $s=1$, $g=4$ and $N=14$ give $Q=2828$. As in @interval, $e$ controls the extra cost per block and $Q$ the total cost beyond $low(log_2 y)$. The first term of $Q$ is unchanged in form. To see why the other costs differ, consider three obstacles to using @addresses–@interval-section in an order. We say a point _sees_ another if they are incomparable.

*Selectors.* In @addresses the selectors are pairwise nonadjacent. In an order they would form a chain. The data points of two addresses that miss a common check would lie on the same side of it, and the selectors missed by the two would then be nested segments at one end of the chain. So the data bits could not be chosen freely.

In @orders we use two selectors for each $i$ and make all selectors incomparable. The data point for $r$ sees just one of the two, chosen by $c_(i r)$. An antichain may now contain several selectors. Larger weights keep the contribution of every proper part of an address divisible by the required power of two.

*Blocks.* In @addresses different blocks can each use the whole core. To keep the blocks nonadjacent in an order, we put one above another. On each side of the core, a point of the farther block can see only core points that every point of the nearer block sees. Thus successive blocks on one side must use disjoint groups of core points. Each block needs about $q$ more core points than it has places. The next block makes up the difference from the opposite side.

*The number of points.* Edge replacement can destroy the order representation. A five-cycle with one chord is an incomparability graph. Replacing the chord as in @interval-section leaves an induced five-cycle, impossible in such a graph. To gain one point in @orders we instead replace a point that sees $i$ core points by two that each see $i-1$.

== Proof of the law for topologies <proof-top>
#proof(of: [@top and @explicit])[
  Let $d$ be any of the nine deficits and put $F=L^2 slash (2d)$, $X=L slash u$. If $M>=n$ and at most $M$ clique counts exceed $M$, then by @inclusions at most $M$ sizes in either topology set exceed it. All three cardinalities and all three endpoints are at most $2M$, and covering all residues modulo $2^b$ takes at least $2^b$ elements. Thus $d>=n-log_2 M-1$.

  *Bounding $F$ above.* A missing edge excludes a quarter of all subsets. Thus the only possible count above $3 dot 2^(n-2)$ is $2^n$, also for topologies by @inclusions. All counts start at 2 or higher, so the cardinalities and endpoints are at most $3 dot 2^(n-2)$. Hence $d>=log_2(4 slash 3)>2 slash 5$, giving $F<=500$ for $L<=20$.

  For $20<=L<=64$ take $M=2^(n-5)$. By @erdos a larger count has $w<=15$. Give $w$, the graph on $W$ and the histogram of @histogram with $R=W$. The binary logarithm of the number of choices is at most $4+15^2+2^15(L+1)<=2^L-5$, by comparison of values and derivatives at $L=20$. Hence $d>=4$ and $F<=512$.

  For $L>=64$ take $B=ceil(u-v)+9$ as in @proof-main. Here $u slash 2<=B<=u+10<=L slash 4$. Put $x=(a+1) slash L$ with $a$ as in @upper. We have
  $ x<=max(6u+2,2L slash B+u+7) slash L<=3 slash 5, quad B x<=10. $
  Indeed $(6u+2) slash 2^u$ and $(u+10)(6u+2) slash 2^u$ decrease from $u=6$, and $u+7<=(6u+2) slash 2$. Apply the count above $M=2^(n-D)>=n$ in the proof of @upper. Since $d>=D-1>=L^2(1-x)^2 slash (2B)-2$,
  $ F-B<=frac(2 B x + 4 B^2 slash L^2,(1-x)^2-4 B slash L^2)<160. $
  This proves $F<=u-v+512$ throughout. Using $1/(1+y)>=1-y$ with $y=(512-v) slash u$ gives $d>=(u+v)X^2 slash 2-256 X^2$.

  *Bounding $d$ above.* For $n>=16$ we have $d<=Q+1$ with any parameters of @order-interval. Indeed @small-orders gives at least $2^low(n slash 2)-n>=n$ consecutive sizes from $n+1$ in $T_0(n)$, and @order-interval gives at least $2^(n-Q)-n$. The larger bound is at least $2^(n-Q-1)$. Apply @inclusions and use the sizes $2,dots,n$ in $T(n)$ too.

  For $L<=16$ we may take $(s,g,N)=(1,4,16)$, giving $Q=2901$. So $d<=2902$ even including $n<16$. This is below $1024 X^2$ since $X=2^u slash u>=exp(1)log 2>7 slash 4$. Also $F>=u-v-512$ trivially.

  For $L>=16$ take $s=low(u-v)$, $g=ceil(u)$ and $N=ceil(L)$. Then $N<=2^g$, $4<=u<=X$, $u slash 3<=s<=u$, $g<=5u slash 4$, $N<=9L slash 8$ and $e<=12X$. For the lower bound on $s$ use $v<=u slash 2$ and, up to $u=6$, $s>=2$. Bounding each term in turn gives
  $ Q+1-frac(L^2,2s)&<= frac(N^2-L^2,2s)+N slash 2+N e slash s+2(N+e) \
    &quad +(2s+1)(2s+3g+18)+412g+648 \
    &<=(1+1+41+9+24+170)X^2. $
  Thus
  $ d<=frac(L^2,2s)+250 X^2, quad F>=frac(s,1+500s slash u^2)>=s-500>=u-v-501. $
  Finally $u-s<=v+1<=2 sqrt(u)$ for $u>=4$, so $u^2 slash s-u-v=(u-v-s)+(u-s)^2 slash s<=13$. This proves the other side of @explicit and hence @top.
]

== The first missing size and the least number of points <first-missing>
As in @topologies let $f(n)$ be the least integer $k>=2$ that is not the number of open sets of a topology on $n$ points. So $f(n)=I_T (n)+1$.

#corollary[
  With $L$, $u$ and $v$ as in @top,
  $ log_2 f(n)=n-frac(L^2,2(u-v+O(1))) quad (n arrow.r infinity). $
  For all $s,g,N,n$ and $Q$ as in @order-interval we have $f(n)>2^(n-Q)$.
] <first-size>
#proof[
  The first claim is @top for $I_T (n)$. Let $2<=y<=2^(n-Q)$. If $y<=n+1$, then $y in T(n)$ by @inclusions. If $y>n+1$, then $y in T_0(n)$ by @order-interval.
]

Let $m(k)$ be the least number of points of a topology with $k$ open sets. Ragnarsson and Tenner prove $m(k)<=4/3 low(log_2 k)+2$ #cited("RT")[Theorem 3.11]. The empty space gives $m(1)=0$. We bound the excess over $log_2 k$ from above for all large $k$ and from below for almost all $k$.

#corollary[
  Put $L=log_2 log_2 k$, $u=log_2 L$ and $v=log_2 u$. There is a constant $C$ such that for all large integers $z$ and all integers $k$ with $2^z<=k<2^(z+1)$
  $ m(k)<=log_2 k+frac(L^2,2(u-v-C)), $
  and all but at most $2^z slash z$ of these $k$ satisfy
  $ m(k)>=log_2 k+frac(L^2,2(u-v+C)). $
  Both bounds also hold for the least number of vertices of a graph with exactly $k$ cliques.
] <least-points>
#proof[
  *Upper bound.* Take $s$, $N$ and $g$ as in the proof of @top, but for the number $2z$ in place of $n$. They satisfy the conditions of @order-interval for every $n<=2z$. As $log_2 (2z)=L+O(1)$, the number $Q$ that belongs to them is $L^2 slash (2(u-v+O(1)))$. For large $z$ the number $n=z+Q$ is at most $2z$, and $2z<2^z<=k$. So @order-interval gives an order on $n$ points with $k$ antichains, and $m(k)<=z+Q<=log_2 k+Q$.

  *Lower bound.* By @main there is a constant $C'$ such that $n-log_2 abs(Gamma(n))>=phi(log_2 n)$ for all large $n$, where
  $ phi(x)=frac(x^2,2(log_2 x-log_2 log_2 x+C')). $
  This function increases for large $x$. We want so few counts at order $n$ that almost every target in $[2^z,2^(z+1))$ needs more points. Put $x=log_2 z$ and $n=low(z+phi(x)-x-1)$. For large $z$ we have $z<=n<=2z$, so
  $ log_2 abs(Gamma(n))<=n-phi(log_2 n)<=n-phi(x)<=z-x-1. $
  This says $abs(Gamma(n))<=2^z slash (2z)$, and $abs(T(n))<=abs(Gamma(n))+n<=2^z slash z$ for large $z$. By @inclusions, $T(n)$ consists of all $k>=2$ with $m(k)<=n$. So all but at most $2^z slash z$ of the integers $k$ with $2^z<=k<2^(z+1)$ satisfy
  $ m(k)>=n+1>z+phi(x)-x-1>log_2 k+phi(x)-x-2. $
  Here $x=L+O(1)$. As $phi(x) slash x^2$ is of order $1 slash log_2 x$, subtracting $x+2$ is again a bounded change of the denominator.

  *Graphs.* An order on $n$ points with $k$ antichains gives a graph on $n$ vertices with $k$ cliques, so the upper bound carries over. The numbers of cliques of the graphs with at least one and at most $n$ vertices also lie in $Gamma(n) union {2,dots,n}$, by the edge replacement. So the lower bound carries over as well.
]

The lower bound cannot hold for all $k$, since $m(2^i)=i$. For the least number $v(k)$ of vertices of a graph with $k$ independent sets, Chan, Heilman and Panova #cited("CHP")[§6.7, p. 14] ask in particular about $log v(k) slash log k$. This tends to zero already by the binary construction #cited("CP")[Example 5.8]. In fact $v(k)=(1+o(1))log_2 k$ by the interval of Erdős and Erné #cited("EE")[Theorem 2]. For almost all $k$, @least-points gives the excess over $log_2 k$ to two terms.

*Addition chains.* Let $a(k)$ be the least $r$ for which there is a sequence $1=x_0<x_1<dots<x_r=k$ in which each term after the first is the sum of two earlier terms, possibly equal. Ragnarsson and Tenner #cited("RT")[§6, p. 14] and Flammenkamp #cited("Fla") ask whether $m(k)<=a(k)$ for every $k$. Ragnarsson and Tenner credit Vollert with earlier work on the comparison. The review #cited("Vol")[fourth paragraph] reports a construction from star chains that counts chains in a poset. We get strict inequality for almost all $k$.

#corollary[
  Put $H=log_2 log_2 X$. As $X arrow.r infinity$, at most $2^(O(H^3))=X^(o(1))$ positive integers $k<=X$ satisfy $a(k)<=m(k)$.
] <addition-chains>
#proof[
  Take such a $k$ and a shortest chain of length $r=a(k)$. Put $D=H^2 slash log_2 H$. By @least-points, $r-log_2 k<=m(k)-log_2 k=O(D)$, allowing a constant for small $k$.

  We count steps that do not double, following Erdős #cited("Erd")[p. 78, (7) and the next paragraph]. If $x_i!=2x_(i-1)$ then $i>=2$ and $x_i<=x_(i-1)+x_(i-2)<=3x_(i-2)$. Of these indices at least half have the same parity, so their pairs of steps $i-1,i$ are disjoint. Each pair contributes at least $log_2(4 slash 3)$ to $r-log_2 k=sum_(i=1)^r (1-log_2 (x_i slash x_(i-1)))$, whose terms are nonnegative. Thus only $O(D)$ steps fail to double.

  Record $r$ and, for each such step, its position and the indices of its two summands. These determine the chain. Since $r=O(log X)$, each index and the length take $O(H)$ bits. The whole record takes $O(H D)=O(H^3 slash log_2 H)$ bits.
]

We can compare all doublings of $k$ at once using a bound from Blanchi's preprint #cited("Blan")[Theorem 8, p. 11]. For integers $z,s>=1$, at most $(C z)^s$ integers $2^z<=k<2^(z+1)$ have $a(2^h k)-h<=z+s$ for some integer $h>=0$, with $C$ absolute. By @least-points we can choose a single integer $s=(1/2+o(1))H^2 slash log_2 H$ with $m(k)<=low(log_2 k)+s$ for all $k<=X$. Adding $h$ points incomparable to each other and to the old order gives $m(2^h k)<=m(k)+h$. Thus for each remaining $k$ we have $m(2^h k)<a(2^h k)$ for every integer $h>=0$. Summing over $1<=z<=2^H$ and allowing for $k=1$ gives at most
$ 1+2^H (C 2^H)^s=2^((1/2+o(1))H^3 slash log_2 H) $
exceptions among the positive integers $k<=X$.

== Explicit ranges <ranges>
For moderate $n$ the errors in @explicit are too large to give useful intervals. We first give bounds from 515 points on.

#theorem[
  Put $r(n)=3 slash 4$ for $515<=n<736$, $r(n)=4 slash 5$ for $736<=n<1699$, $r(n)=9 slash 10$ for $1699<=n<3900$ and $r(n)=19 slash 20$ for $n>=3900$. For every $n>=515$, every integer $y>n$ with $low(log_2 y)<=r(n)n$ is the number of antichains of an order on $n$ points. Hence $f(n)>2^(r(n)n)$.
] <explicit-ranges>
#proof[
  Each rate $r(n)$ applies from a smaller number of points on in @window-ranges below, whose proof does not use this theorem. The integers from 2 to $n+1$ are in $T(n)$, and the larger ones below $2^(low(r(n)n)+1)$ are in $T_0(n)$. This gives the bound for $f(n)$.
]

For $515<=n<736$ the exponent exceeds that in #cited("RT")[Corollary 3.12] by $3 slash 2$. Although Ragnarsson and Tenner bound the minimum number of points, their construction also yields $y in T_0(n)$ for $4 low(log_2 y) slash 3+2<=n<y$ with a small modification given after @small-orders.

*Example.* There is an order on 515 points with exactly $10^116+2026$ antichains. This number is larger than $2^(3(n-2) slash 4)$ for $n=515$. A program builds such an order and counts its antichains again from the relation alone.

The table lists exponents $E_0$ for which every integer $n<y<2^(E_0)$ occurs as an antichain count on exactly $n$ points. They too follow from @window-ranges, and Lean checks a separate list of plans for them.

#align(center, table(columns: (52pt,)+(50pt,)*8, align: center,
  [$n$], [512], [1,024], [1,153], [2,048], [4,096], [8,192], [16,384], [65,536],
  [$E_0$], [381], [875], [992], [1,877], [3,908], [7,988], [16,152], [65,278],
  [$n-E_0$], [131], [149], [161], [171], [188], [204], [232], [258],
))

Other plans may give larger values. As $T_0(n) subset.eq Gamma(n)$, the same integers are clique counts. For $n=1024$ this improves the value 869 in @budgets to 875.

*Stronger ranges with a witness.* We save points by handling the last digits in groups (@prescribe). The first table below gives bounds for every $n$ from a threshold on. The second improves the individual $E_0$ above. The proof in @prescribe uses exact integer computations. Lean proves both tables using explicit witnesses.

#theorem[
  Let $n>=10$ and $z=low(log_2 y)$ for an integer $y>n$. Every such $y$ with $z<=r n$ occurs as the number of open sets of a $T_0$ topology on exactly $n$ points. Use any column with $n>=n_0$.
  #align(center, table(columns: (28pt,) + (44pt,)*9, align: center, inset: (x: 2pt),
    [$n_0$], [10], [216], [357], [468], [1,253], [3,210], [9,791], [22,153], [50,809],
    [$r$], [$2/3$], [$7/10$], [$3/4$], [$4/5$], [$9/10$], [$19/20$], [$49/50$], [$99/100$], [$199/200$],
  ))
  At the indicated values of $n$ all $y$ with $n<y<2^E$ occur.
  #align(center, table(columns: (52pt,)+(50pt,)*8, align: center,
    [$n$], [512], [1,024], [1,153], [2,048], [4,096], [8,192], [16,384], [65,536],
    [$E$], [412], [909], [1,036], [1,907], [3,926], [8,008], [16,182], [65,292],
    [$E-E_0$], [31], [34], [44], [30], [18], [20], [30], [14],
  ))
] <window-ranges>

For example, the range at 512 points includes $2^412-1$, a string of 412 ones in binary. Run `construct_order.py --points 512 --count 2^412-1` and pipe the resulting order to `verify_order.py` to recover both numbers from the order alone. The incomparability graph gives the same clique count. Forbidding each comparable pair by a clause with two negative literals gives a formula with 512 variables and that many solutions. @prescribe proves the bounds.

== Small numbers of points <small-n>
For $n<=15$ the sets $T_0(n)$ and $Gamma(n)$ are known exactly. The proof in @small-sets needs only two orders on three points for its main construction.

#align(center, table(columns: (47pt,)+(22pt,)*8+(27pt,)*3+(36pt,)*4, align: center, inset: (x: 2pt),
  [$n$], [1], [2], [3], [4], [5], [6], [7], [8], [9], [10], [11], [12], [13], [14], [15],
  [$abs(T_0(n))$], [1], [2], [4], [8], [16], [30], [55], [99], [178], [318], [573], [1,027], [1,848], [3,346], [6,091],
  [$abs(Gamma(n))$], [1], [2], [4], [8], [16], [30], [55], [99], [178], [318], [573], [1,027], [1,848], [3,346], [6,092],
  [$f(n)$], [3], [5], [7], [11], [19], [29], [47], [79], [127], [191], [379], [635], [1,267], [2,047], [3,583],
))

For $n<=14$ the two sets are equal. For $n=15$ they differ in one number, 3821. By @differ they differ for all larger $n$. Lean checks these statements and the table (@small-sets).

Erné and Stege #cited("ES")[abstract] report counting orders by their number of antichains for $n<=11$. In 2016 A. Flammenkamp #cited("Fla") tabulated the sizes of $T_0$ topologies through $n=15$. Our own computation agrees with his lists. Ayala #cited("Aya")[p. 14] tabulates labelled orders by their number of antichains for $1<=n<=15$ as part of his enumeration of orders and topologies on 19 points. By @inclusions each histogram has support $T_0(n)$, and the union of these supports through $n$ gives $T(n)$. His histogram for 15 points has 6091 entries and skips from 3820 to 3822.

The values $f(n)$ are in #cited("RT")[Table 2 and p. 2] for $n<=11$. For all $n<=15$ they are on Flammenkamp's page of tables, where the index is larger by one. The numbers $abs(Gamma(n))$ for $n<=9$ are in #cited("EE")[Table 2]. So for these $n$ the equality of the two sets follows from published numbers.

According to #cited("Vol")[review, third paragraph], permutation graphs already give all clique counts at $n=10$ but miss some at $n=11$. In a permutation diagram two segments cross exactly when the orders of their endpoints on the two lines disagree. The graph is therefore the incomparability graph of the intersection of those orders. Thus Vollert's result gives equality at 10. At 11 the wider class recovers all counts by @up-to-15.

The least number $m(k)$ of @first-missing is known for small $k$. Ragnarsson and Tenner #cited("RT")[Table 1] list it for $2<=k<=35$. They attribute values through 379 to a 1990 report by Erné and Stege #cited("RT")[p. 2]. Flammenkamp's #link("https://oeis.org/A137813/b137813.txt")[OEIS table A137813] goes up to $k=2790$. His #link("https://wwwhomes.uni-bielefeld.de/achim/m_n_15.txt")[table of 21 November 2016] #cited("Fla") gives every entry through $4966$, in particular $m(3821)=16$ on line 3824. The graph with 3821 cliques and the exclusion of $2^i dot 3821$ on $15+i$ points are in @all-scales.

For $2<=k<=100$, Veliz-Cuba and Wang #cited("VW")[§4, p. 8] used exhaustive search and the Chapel Hill Poset Atlas to find orders with $k$ antichains on $m(k)$ points. An order on $m$ points has at most $2^m$ antichains, so $m(k)>=ceil(log_2 k)$. For a product $k=q_1 dots.c q_l>=2$ of integers $q_i>=2$, disjoint chains on $q_i-1$ points give $m(k)<=sum_i (q_i-1)$. Veliz-Cuba and Wang #cited("VW")[Theorem 3.6 and Proposition 4.0.1] give the same bounds for the least number of variables in a conjunctive network with $k$ stable steady states. Monabbati and Torabi #cited("MT")[§3.2.1, Example 1] propose an integer program for $m(k)$ and report $m(8)=3$ and $m(15)=5$.

*Large sizes.* From $2^(n-2)$ on, $T_0(n)$ and $Gamma(n)$ agree for every $n$. Indeed @last-misses puts every exception above $35 slash 256$ of the full count at a fraction at most $8983 slash 65536<1 slash 4$. The reverse inclusion is in @inclusions. According to #cited("Vol")[review, second paragraph], Vollert showed that every attainable clique count from $2^(n-2)$ on already occurs for a permutation graph. This also gives a $T_0$ topology with the same count by the permutation diagram argument. Ragnarsson and Tenner #cited("RT")[p. 1] also report that he describes the sizes of topologies in this range. For $n>=16$ we can lower the threshold of agreement to just above $8983 dot 2^(n-16)$. By @beyond this count itself is missed, and @last-misses gives every exception in a larger range.

== How often do the sets differ near the top? <upper-tail>

Write $Gamma_n (alpha)=Gamma(n) inter [alpha 2^n,2^n]$. How many of these counts are missed by topologies? At $alpha=2^(-d)$ for fixed $d>=3$, the number missed and the total both grow as powers of $n$. We determine the two powers and compare the numbers also when $d$ grows with $n$.

#theorem[
  Fix $0<epsilon<=1 slash 4$. Let $d$ be an integer with $3<=d<=log_2 n$ and suppose
  $ (3 slash 4+epsilon)2^(-d)<=alpha<=2^(-d). $
  Put $N=2^d$ and $R=log_2(n slash N)$. Uniformly in this range, for all sufficiently large $n$,
  $ log_2 abs(Gamma_n (alpha) without T(n)) & = (3 N slash 4-1) R+O_epsilon (N), \
    log_2 abs(Gamma_n (alpha)) & = (N-1) R+O_epsilon (N). $
  The first estimate also holds with $T_0(n)$ in place of $T(n)$. Both logarithms have order $N(1+R)$. If $n slash N$ tends to infinity, a proportion tending to one of $Gamma_n (alpha)$ already occurs for orders of height at most two.
] <tail-law>

For example, at $d=3$ and $alpha=1 slash 8$, topologies miss a fraction $Theta(1 slash n^2)$ of the counts. At the other end of the range, $d=low(log_2 n)$ gives
$ abs(Gamma(n) without T(n))=2^(Theta(n)). $
In fact for any sequence $0<alpha<=1$ with $n alpha$ bounded, exponentially many counts in $Gamma_n (alpha)$ are missed. Take $d=low(log_2 n)-C$ with $C$ a fixed integer large enough that $2^(-d)>=alpha$. If $n alpha$ tends to infinity, even $abs(Gamma_n (alpha))=2^(o(n))$. Indeed take $d=max(3,ceil(log_2(1 slash alpha)))$ and use $N(1+R)=o(n)$ at threshold $2^(-d)$.

The factor $3 slash 4$ arises from one forbidden pair among $d$ vertices. It rules out a quarter of their subsets. The main difficulty is to make use of the remaining subsets while preventing any order from giving the same count. In @tail-proof through @tail-order we do this with three special vertices. Their cliques produce six separated groups of binary digits. Five of the groups force incompatible sizes for three sets of core points and their intersections.

The estimate for $abs(Gamma_n (alpha))$ and the use of random offsets to recover exponents are shared with the companion paper _How many different sizes can a cube section have?_ See its section _Counting at a variable density_. For fixed $d$ and $alpha$ in the range above, the order $n^(2^d-1)$ of $abs(Gamma_n (alpha))$ also follows from its fixed-density result. We give the uniform proof here to compare the counts with those for topologies.

For fixed $d$ the remaining thresholds give a different fraction. We prove this in @lower-thresholds-proof.

#theorem[
  Fix an integer $d>=3$ and $2^(-d-1)<alpha<=(3 slash 4)2^(-d)$. Put $N=2^d$. Then
  $ abs(Gamma_n (alpha))=Theta(n^(N-1)), quad
    abs(Gamma_n (alpha) without T(n))=Theta(n^(N-2)). $
  The second estimate holds also if we count all values missed by orders of height at most two.
] <lower-thresholds>

Thus for every fixed threshold $0<alpha<=1 slash 8$ we know the order of the fraction missed. Take $d=low(log_2(1 slash alpha))$. The fraction has order $1 slash n$ if $2^d alpha<=3 slash 4$ and $n^(-2^(d-2))$ otherwise. At $alpha=3 slash 32$ it has order $1 slash n$, compared with $1 slash n^2$ at $1 slash 8$. At the changeover a clique with one pair missing on the remaining $n-d$ vertices already contributes $3 dot 2^(n-d-2)$ cliques, enough to reach the threshold.

Between one eighth and one quarter there are two further changes. The larger one admits an exact description, proved in @two-exterior. Put
$ lambda_j=35 slash 256+23 slash 2^j quad (j>=16). $

#theorem[
  For every $n>=1$ the counts from $(35 slash 256) 2^n$ upwards in $Gamma(n)$ missed by $T(n)$ are exactly
  $ {lambda_j 2^n : 16<=j<=n}. $
  The same holds with $T_0(n)$.
] <last-misses>

Thus @beyond gives the largest missed count for every $n>=16$, since $lambda_16=8983 slash 65536$. For $n>=16$ there are $n-15$ exceptions at $35 slash 256$. At any fixed higher threshold their number eventually stabilizes.

#proposition[
  For fixed $1 slash 8<alpha<=1 slash 4$ the set $Gamma_n (alpha)$ has size $Theta(n^3)$. Both kinds of topology miss
  $ cases(
    Theta(n^2) & "if" alpha<=17 slash 128,
    Theta(n) & "if" 17 slash 128<alpha<=35 slash 256,
    O(1) & "if" alpha>35 slash 256.
  ) $
  At $alpha=17 slash 128$ the number missed is $(3 slash 2)n^2+O(n)$.
] <two-thresholds>

== One more point <one-more>
An order with $k$ antichains has at most $k-1$ points. When can we attain every size up to this limit, starting at $m(k)$?

#lemma[
  Write $D(x)$ for the set of points comparable to $x$, excluding $x$. Let $A$ be an antichain and let $t$ count the distinct maximal members of ${D(x):x in A}$ under inclusion. Without changing the number of antichains we can add any number of points from zero through $abs(A)-t$.
] <nested-pair>
#proof[
  Take distinct $a,b in A$ with $D(a) subset.eq D(b)$. Every point comparable to both is on the same side of both. Replace $a,b$ by a chain of three points. From bottom to top give them the lower sets of $a,b,b$ respectively among the remaining points and the upper sets of $b,b,a$. Keep all other comparisons.

  The lower sets are nested down-sets and the upper sets nested up-sets. No old point lies between chain points, and transitivity through the chain follows by way of $b$ in the old order. Thus we have an order.

  An antichain outside the pair has four extensions if it avoids $D(b)$ and one if it meets $D(a)$, before and after the change. Otherwise its points comparable to $b$ all lie on one side of $b$. It still has two extensions, with just one end of the chain available in place of $a$.

  Keep one representative for each maximal set. Pair each other point $a$ in turn with a representative $b$ whose set contains $D(a)$. Reuse the middle point as $b$. Its set is $D(b)$ with the two ends added. All other representatives and unprocessed points remain incomparable to the chain.
]

#theorem[
  Put $L=log_2 n$ and $c=sqrt(2 slash pi)$. For all sufficiently large $n$, if
  $ k in T(n), quad k>=frac(c 2^n,n sqrt(L)), $
  then $k in T_0(j)$ for every $m(k)<=j<k$. In particular $T(n)$ and $T_0(n)$ agree throughout this range of counts.
] <adding-points>
#proof[
  By @inclusions take an order on $r=m(k)<=n$ points with $k$ antichains. Since $n-O(L)<=log_2 k<=r$, @erdos applied to its incomparability graph leaves only $O(L)$ points outside a largest antichain $C$. Let $h$ count those comparable to more than $q=ceil(3L)$ points of $C$. By @carry at most $2^(r-q-1)$ antichains meet these $h$ points. The rest are subsets of just $r-h$ points. Hence
  $ k<=2^(r-h)+2^(r-q-1), quad 2^h<=frac(n sqrt(L),c-1 slash n), $
  since $n sqrt(L) 2^(-q-1)<=1 slash n$.

  Omit from $C$ all points comparable to any of the other exterior points. This leaves an antichain $A$ of size $n-O(L^2)$ whose sets $D(x)$ are subsets of a fixed $h$-element set. At most one of the distinct maximal sets can be an initial segment of a uniform random permutation of these $h$ points. For a set of size $s$ this has probability $1 slash binom(h,s)$.

  #block(breakable: false)[
    Put $u=log_2 L$ and $H=low(log_2 (n sqrt(L) slash (c-1 slash n)))=L+u slash 2+O(1)$. By monotonicity and Stirling's formula the number $t$ in @nested-pair satisfies
    $ t &<=binom(h,low(h slash 2))<=binom(H,low(H slash 2))=frac(c 2^H,sqrt(H))(1+O(1 slash H)) \
      &<=n sqrt(L slash H)(1+O(1 slash L))=n(1-frac(u,4L)+O(1 slash L)). $
  ]
  In the last step we expanded $(1+(H-L) slash L)^(-1 slash 2)$, with error $O(u^2 slash L^2)=o(1 slash L)$. Since $r+abs(A)=2n-O(L^2)$, we have $r+abs(A)-t>=n+(1-o(1)) n u slash (4L)>n+sqrt(n)$ for large $n$. Hence @nested-pair covers every $j$ through $n+sqrt(n)$ starting at $r$. For $n+sqrt(n)<j<k$ we have $j-n>sqrt(j) slash 2$, so @top gives $log_2 I_0(j)=j-o(sqrt(j))>n>=log_2 k$. As $k>=j+1$, the initial run contains $k$.
]

Since $alpha>3 slash (4n)$ in @tail-law, the two kinds of topology miss exactly the same counts there for large $n$.

== What is open <open>
*One more point.* Let $k in T_0(n)$ and $k>n+1$. Is $k in T_0(n+1)$? For graphs this holds by the edge replacement in @interval-section. For orders it holds for $n<=33$ by the finite argument in @small-sets and in the range of @adding-points. It holds for all $n$ if and only if $T(n)=T_0(n) union {2,dots,n}$ for all $n$.

*The difference of the two sets.* What proportion of all clique counts are missed by topologies? The exceptions are exponentially numerous by @tail-law. This still allows their proportion to tend to zero. For all counts together @main and @top only show that the sizes of $Gamma(n)$ and $T(n)$ agree up to a factor $2^(O(L^2 slash u^2))$.

*The bounded terms.* We do not know whether the terms $O(1)$ in @main and @top converge, or whether those for $T_0(n)$ and $Gamma(n)$ differ.

#show: appendices

= Orders with a prescribed number of antichains <orders>

We prove @order-interval by prescribing the low digits of an antichain count, then using the high digits to adjust both the count and the number of points. The finite bounds in @window-ranges also use this appendix. Write $gamma$ for the number of antichains, including the empty one. This is the clique count of the incomparability graph. We retain the notation of @addresses–@interval-section unless specified.

== Orders with a core <frames>
In a _frame_ the points of a finite _core_ $C$ are pairwise incomparable. Give each _further point_ $x$ a nonzero real _level_ $lambda(x)$ and a set $C_x subset.eq C$ of core points it _sees_. Among further points put $x<y$ exactly when $lambda(x)<lambda(y)$. The points of $C_x$ are incomparable to $x$. The remaining core points lie below $x$ if $lambda(x)>0$ and above $x$ if $lambda(x)<0$.

Positive and negative levels give the two _sides_ of the core. On the same side, call $x$ _nearer_ than $y$ if its level has smaller absolute value. To ensure transitivity require
#eq[$ C_y subset.eq C_x quad "whenever" x "is nearer than" y. $] <nested>

#lemma[
  The relation of a frame with @nested is an order. Its antichains are the sets $S union S'$, where $S$ consists of further points of one level and $S'$ of core points that every point of $S$ sees. Their number is
  $ gamma=2^(abs(C))+sum_R sum_(emptyset != S subset.eq R) 2^(abs(inter.big_(x in S) C_x)), $
  where $R$ runs through the sets of all further points of one level.
] <frame-count>
#proof[
  The relation is irreflexive. Let $x<y<z$. With all three points outside the core, compare levels. If $y$ belongs to the core, then $lambda(x)<0<lambda(z)$ and $x<z$. If $x$ belongs to the core, $lambda(y)>0$ and $y$ misses $x$. Only further points can lie above $y$, so $lambda(z)>lambda(y)$. By @nested, $z$ also misses $x$ and $x<z$. Reverse the argument if $z$ belongs to the core.

  Two further points are incomparable exactly when they have the same level. A further point and a core point are incomparable exactly when the first sees the second. This gives the antichains. For a given $S$ the points of $S'$ can be chosen freely among the core points that all of $S$ sees. For $S=emptyset$ these are all core points.
]

Thus each level replaces one block in @addresses. Its points form a clique in the incomparability graph, and no edges join different levels. The new constraint is @nested.

== Correction points and small targets <corrections>
Number the core points from 1 and let $[i]$ be the first $i$. A point alone on its level that sees $[i]$ and nothing else in the core adds $2^i$ antichains by @frame-count. Splitting a power into two halves lets us use one more point for the same count.

#lemma[
  Let a frame with a core of $kappa$ points satisfy @nested, and let $0<=b<=kappa$ be such that all points on one side see only points of $[b]$. Let $Delta$ be a multiple of $2^b$ with $2^(kappa+1)<=Delta<2^(kappa+3)$, and let $nu$ be an integer with
  $ kappa-b+7<=nu<=2^(kappa+1-b). $
  Then $nu$ further points can be added on this side such that @nested still holds and the number of antichains grows by $Delta$.
] <corrections-added>
#proof[
  We first write $Delta$ as a sum of $nu$ powers $2^i$ with $b<=i<=kappa$. Take $2^kappa$ as often as it fits, which is at most seven times, and then the binary digits of the rest. This sum has at most $7+kappa-b<=nu$ terms. As long as there are fewer than $nu<=Delta slash 2^b$ terms, one of them is larger than $2^b$, and we replace it by its two halves.

  Let $i_1<=dots<=i_nu$ be the exponents. Add points $x_1,dots,x_nu$, each alone on its level, such that $x_j$ sees exactly $[i_j]$. Let each of them be nearer than the one before it, and let all be nearer than the old points of this side. The old points see only points of $[b] subset.eq [i_1]$, so @nested still holds. By @frame-count the point $x_j$ adds $2^(i_j)$ antichains.
]

For small targets we can dispense with the frame. A new point above all others adds one antichain. A point incomparable to all others doubles the count. Ragnarsson and Tenner #cited("RT")[Proposition 3.3, pp. 7–8] use these operations to read $y$ from the left in binary and cite Vollert #cited("Vol") for this construction. With $w$ ones, this takes $low(log_2 y)+w-1$ points, a bound stated on Flammenkamp’s page of tables #cited("Fla") and implicit in #cited("Zha")[Appendix C.1, p. 49]. We show that every larger order below $y$ is possible too. At $y$ points the empty set and singletons already give too many antichains.

#proposition[
  Let $y>=1$ be an integer with $w$ binary digits one, and put $z=low(log_2 y)$. For every $n$ with $z+w-1<=n<=y-1$ there is an order on $n$ points with exactly $y$ antichains. In particular this holds whenever $2z<=n<y$.
] <small-orders>
#proof[
  Write $mu(y)=z+w-1$. We use induction on $y$. For $y=1$ take the empty order and for $y=2$ a single point.

  If $y>=3$ is odd, then $mu(y)=mu(y-1)+1$. Add a point above all others to the orders for $y-1$. This gives all $n$ from $mu(y)$ to $y-1$.

  If $y>=4$ is even, then $mu(y)=mu(y slash 2)+1$. Adding an incomparable point to the orders for $y slash 2$ covers $mu(y)<=n<=y slash 2$. Adding a point above all others to the orders for $y-1$ covers $mu(y-1)+1<=n<=y-1$.

  These intervals leave no gap if $mu(y-1)<=y slash 2$. For $y>=16$ use $mu(y-1)<=2 low(log_2 y)<=y slash 2$. For $y=4,6,dots,14$ the values $mu(y-1)=2,3,4,4,5,5$ are at most $y slash 2=2,3,4,5,6,7$.

  The last claim holds because $w<=z+1$.
]

*The Ragnarsson–Tenner construction on exactly $n$ points.* With $y,z,w$ as above and $y>=2$, Ragnarsson and Tenner use at most $4z slash 3+2$ points #cited("RT")[Theorem 3.11, pp. 11–12]. To obtain every $n$ with $4z slash 3+2<=n<y$ as claimed in @ranges, we vary the cost of reading the digits. Their algorithm groups some digits into triples beginning with one, at a cost of four points each, with a possible final pair beginning with one at a cost of three. Replace these groups from right to left by single-bit steps #cited("RT")[Proposition 3.3]. The cost rises by at most one except for $111$, where it rises from four to six. To spend five, write the first one by adding an incomparable point and then a greatest point. They form a two-point chain closed upwards, so #cited("RT")[Lemma 3.6] appends $11$ with three points. The suffix already uses single bits. Thus we obtain every cost up to $z+w-1$, and @small-orders covers the rest.

== One block <order-block>
A block will write $t$ consecutive digits at each of $q=2^ell$ addresses. Let $ell,t>=1$ and $g,h>=0$ be integers with $2^g>=ell$. The $ell+1+2g+2t$ points of the block constitute one whole level of the frame. The set $P$ consists of two _parity points_ numbered 0 and 1, $ell-1$ _positions_ numbered $1,dots,ell-1$, and $g$ pairs of _checks_. Number the remaining $2t$ points, the _selectors_, from 0 to $2t-1$. Pair $i$ consists of selectors $2i$ and $2i+1$ for $0<=i<t$.

For $0<=r<q$ with digits $r_0,dots,r_(ell-1)$, the _address_ $S_r subset.eq P$ uses parity point $r_0$ in place of position 0 of @addresses. Include the positions $i>=1$ with $r_i=0$. Their number is at most $ell-1<2^g$. Record it in binary by including one check per digit, the one naming its value.

The weights count core points. Parity points 0 and 1 have weights $3t$ and $2t$ respectively, position $i$ has weight $t 2^i$, and each check has weight $2t$. The _missing weight_ of $S subset.eq P$ is the sum outside $S$. Using a parity pair makes even the smallest weight at least $2t$.

#lemma[
  If $S_r subset.eq S_(r')$ then $r=r'$. The missing weight of $S_r$ is $t(r+2g+2)$. The missing weight of a proper subset of $S_r$ is larger by at least $2t$.
] <order-addresses>
#proof[
  Both addresses contain one parity point and one check from each pair. If $S_r subset.eq S_(r')$ then these agree, so $r_0=r'_0$ and both contain equally many positions. The inclusion of the positions is then an equality, and $r=r'$.

  Outside $S_r$ are the parity point $1-r_0$ of weight $2t+t r_0$, the positions $i>=1$ with $r_i=1$, whose weights add up to $t(r-r_0)$, and one check from each pair, together of weight $2t g$. The sum is $t(r+2g+2)$. Every point of $P$ has weight at least $2t$, which gives the last claim.
]

The data bit $c_(i r) in {0,1}$ chooses which member of selector pair $i$ sees data point $r$. Choose all these bits freely for $0<=i<t$ and $0<=r<q$. Use disjoint groups of core points as follows.

#table(columns: (1.45fr, 1.05fr, 2.5fr), align: left,
  tcell[Group], tcell[Size], tcell[Points of the block that see it],
  [Shift], [$h$], [All.],
  [Offset $j$, for $1<=j<=2t-1$], [$1$], [All of $P$, and the selectors with numbers $j,dots,2t-1$.],
  [Group of $p$, for each $p in P$], [The weight of $p$], [All except $p$.],
  [Data point $r$, for $0<=r<q$], [$1$], [The address $S_r$, and the selector $2i+c_(i r)$ for each $i$ with $0<=i<t$.],
)
The shift points are the first $h$ points of the core. The points of the other groups are the _active_ points of the block. They come directly after the shift points, in any fixed order, and their number is
#eq[$ (2t-1)+(5t+t(q-2)+4t g)+q=(t+1)q+t(4g+5)-1. $] <active>
The core points after them are seen by no point of the block.

#lemma[
  Let the block be a whole level of a frame satisfying @nested. Put $a=h+t(2g+3)-1$ and $p=a+t r+i$. Changing the bit $c_(i r)$ from zero to one, with all other data fixed, changes $gamma$ by $2^p$ modulo $2^(p+1)$.
] <order-switch>
#proof[
  First, the choice of data preserves @nested. The other levels constrain only the union and the intersection of the core sets seen from this level. Every active point is seen by some but not all points of the block for any data. Thus the union consists of shift and active points, and the intersection consists of shift points.

  An antichain meeting the block contains no further point outside it. Fix $S subset.eq P$ and a set $J$ of selectors, not both empty. Write $J_r$ for the set of selectors $2i+c_(i r)$ with $0<=i<t$. All of $J$ see exactly $"off"(J)$ offset points, where $"off"(J)$ is the smallest number in $J$ and $"off"(emptyset)=2t-1$. The table gives the following number of common core neighbours of $S union J$.
  #eq[$ h+"off"(J)+("missing weight of" S)+abs({r : S subset.eq S_r, J subset.eq J_r}). $] <seen>
  By @frame-count the block adds the sum of 2 to this power over all $S$ and $J$. The bit $c_(i r)$ matters only for terms with $S subset.eq S_r$ and $J != emptyset$.

  First take the full address $S=S_r$. By @order-addresses the last term in @seen is one for $J subset.eq J_r$ and zero otherwise. A one doubles the contribution, so summing over nonempty $J$ gives
  $ 2^(h+t(r+2g+2)) (sum_(J != emptyset) 2^("off"(J))+sum_(emptyset != J subset.eq J_r) 2^("off"(J))). $
  Only the second sum depends on the data. Group its terms by the least selector. Pair $i'$ contributes the selector $2i'+c_(i' r)$ to $J_r$. If this is the least member of $J$, the $t-1-i'$ later members of $J_r$ may each be included or omitted. Hence
  #eq[$ sum_(emptyset != J subset.eq J_r) 2^("off"(J))=sum_(i'=0)^(t-1) 2^(2i'+c_(i' r)) 2^(t-1-i')=2^(t-1) sum_(i'=0)^(t-1) 2^(i') (1+c_(i' r)). $] <written>
  Changing $c_(i r)$ from zero to one adds $2^(t-1+i)$ to this sum. The terms with $S=S_r$ grow by exactly $2^(h+t(r+2g+2)+t-1+i)=2^p$.

  Now let $S$ be a proper subset of $S_r$. By @order-addresses its missing weight is at least $t(r+2g+2)+2t$. So the term is divisible by $2^(a+t r+t+1)$, before and after the change. As $i<t$, it is divisible by $2^(p+1)$.
]

As in @toggle, the places fill $a,dots,a+t q-1$ exactly once. Their order has changed from $a+i q+r$ to $a+t r+i$. At a fixed address, @written gives $c_(0 r),dots,c_(t-1,r)$ as consecutive binary digits. This works because the choice within each selector pair leaves unchanged the number of subsets with least member in that pair.

*Example.* Take $ell=t=1$ and $g=h=0$. The block has two parity points and two selectors. The core consists of one offset point, three points for parity point 0, two for parity point 1 and the data points 0 and 1. Thus the order has 12 points and $a=2$. With both bits zero, the entries below count the core points seen by all of $S union J$.

#align(center, table(columns: (90pt,)*5, align: center,
  [], [$S=emptyset$], [$S={0}$], [$S={1}$], [$S={0,1}$],
  [$J=emptyset$], [8], [4], [5], [1],
  [$J={0}$], [7], [3], [4], [0],
  [$J={1}$], [6], [3], [4], [1],
  [$J={0,1}$], [5], [2], [3], [0],
))
Summing 2 raised to the sixteen entries gives 594 antichains. Turning on $c_(0 0)$ makes data point 0 see selector 1 instead of 0. In column $S={0}=S_0$ the entries 3 and 3 become 2 and 4, adding $2^2$ antichains. In column $S=emptyset$ the entries 7 and 6 change places. This gives 598. Turning on $c_(0 1)$ alone changes 4 and 4 in column $S={1}$ to 3 and 5 and gives 602. Both bits on give 702. The four counts are 2, 6, 10 and 14 modulo 16.

The block must fill its level in @order-switch. Adding a point on that level that sees the entire core doubles all four counts, since it can join any antichain. The first change is then $1196-1188=8$, zero modulo $8$.

== Plans <plans>
Each block has two intervals to fit into a plan. Its digit places must follow those of the preceding block. Its active core points must avoid those of the preceding block on the _same side_ (@sides).

On a core of $kappa$ points choose $0<=m<=kappa$. A _plan on $[m]$_ assigns the first $a_0$ places to single points, with $0<=a_0<=m$, then uses $K>=0$ blocks. Block $k$, for $1<=k<=K$, has parameters $ell_k,t_k,g_k$ with $2^(g_k)>=ell_k$ and $q_k=2^(ell_k)$. Its first place is $a_k$, its shift has size $h_k$, and $m_k$ is its last active point. Put $a_1=m_0=a_0$, $b=a_(K+1)$ and
$ a_(k+1)=a_k+t_k q_k, quad h_k=a_k-t_k (2g_k+3)+1, quad m_k=a_(k+1)+q_k+t_k (2g_k+2) quad (1<=k<=K). $
The first $h_k$ points supply the shift. Then @active gives the stated endpoint $m_k$, and @order-switch gives places $a_k,dots,a_(k+1)-1$. A plan is _admissible_ if
#eq[$ m_k<=m, quad h_k>=0 quad &(1<=k<=K), \ m_k<=h_(k+2) quad &(0<=k<=K-2), \ m_(K-1)<=b quad &(K>=1). $] <admissible>

Call the single points unit 0 and each block $k$ unit $k$. Give each block its own level. Point $x_j$ of unit 0, $0<=j<a_0$, has its own level and sees $[j]$ or $[j+1]$ according to one data bit. Put even units on the positive side and odd units on the negative side. Larger indices are nearer the core on each side, both for units and within unit 0.

The second line of @admissible ensures that every core point seen by a unit belongs to the shift of the next unit on that side. The third reserves one side for corrections. Always $b<=m$.

#lemma[
  For every choice of the data, an admissible plan gives a frame with @nested. Its $b$ data bits toggle the places $0,dots,b-1$ in the sense of @order-switch, one bit for each place. For every integer $y$ some choice of the data gives $gamma equiv y$ modulo $2^b$.
] <plan-frame>
#proof[
  The points of the unit $k$ see only points of $[m_k]$, and for $k>=1$ all of them see $[h_k]$. Let $x$ in the unit $k$ be nearer than $y$ in the unit $k'$. If $k=k'$, then $k=0$, and $y=x_j$ sees at most $[j+1]$ while $x$ sees at least this set. If $k>k'$, then $k$ and $k'$ have the same parity, and
  $ m_(k')<=h_(k'+2)<=m_(k'+2)<=dots<=h_k. $
  So $C_y subset.eq [m_(k')] subset.eq [h_k] subset.eq C_x$ in this case as well.

  The point $x_j$ adds $2^j$ or $2^(j+1)$ antichains, so its bit toggles the place $j$. For the blocks use @order-switch, where $a=a_k$. By @frame-count the contributions of the units add up, and the proof of @residues uses nothing else.
]

#let sides-figure = {
  let up = 21pt
  let low = 45pt
  let bar(from, to, dy, fill) = place(dx: from * 1%, dy: dy, rect(width: (to - from) * 1%, height: 13pt, fill: fill, stroke: none))
  let words(at, dy, body) = place(dx: at * 1%, dy: dy, text(size: 9pt, fill: aside, sans(body)))
  let light = rgb("#a8cbc7")
  let unit(h, a, a2, m, dy) = { bar(h, m, dy, light); bar(a, a2, dy, teal) }
  let tick(at, body) = {
    place(dx: at * 1%, dy: up + 13pt, line(angle: 90deg, length: 11pt, stroke: .6pt + ink))
    place(dx: at * 1% + if at < 100 { 2pt } else { -8pt }, dy: up + 14pt, text(size: 9pt, body))
  }
  block(width: 100%, height: 73pt, above: 10pt, below: 4pt, {
    unit(0, 0, 8, 8, up)
    unit(33, 36, 58, 65, up)
    unit(70, 73, 82, 86, up)
    unit(4, 8, 36, 48, low)
    unit(55, 58, 73, 78, low)
    place(dx: 82%, dy: low, rect(width: 18%, height: 13pt, fill: none, stroke: .6pt + teal))
    place(dy: up + 18.5pt, line(length: 100%, stroke: .5pt + linecol))
    tick(8, $a_1$)
    tick(36, $a_2$)
    tick(58, $a_3$)
    tick(73, $a_4$)
    tick(82, $b$)
    tick(90, $m$)
    tick(100, $kappa$)
    words(0, 7pt, [Unit 0])
    words(36, 7pt, [Block 2])
    words(73, 7pt, [Block 4])
    words(8, 62pt, [Block 1])
    words(58, 62pt, [Block 3])
    words(82, 62pt, [Corrections])
  })
}
#figure(sides-figure, kind: image, caption: [A plan with four blocks, drawn schematically. Dark bars show consecutive digit places. Light bars extend them to the full active intervals on the core. The excess at the right of a block faces the places of the next block on the opposite side. Bars on the same side are disjoint.]) <sides>

#proposition[
  Let an admissible plan on $[m]$ have $X$ further points, and let $z>=m+2$ be an integer such that for all data at most $2^(z-2)$ antichains meet them. If
  #eq[$ 2z+X-b+3<=n<=z-2+X+2^(z-1-b), $] <room>
  then every integer $y$ with $low(log_2 y)=z$ is the number of antichains of an order on $n$ points.
] <plan-to-order>
#proof[
  Use the plan on a core of $kappa=z-2>=m$ points. The core points after the first $m$ are seen by no further point. Let $c$ be the number of antichains that meet the further points. By @plan-frame we can choose the data such that $gamma=2^kappa+c equiv y$ modulo $2^b$. Put $Delta=y-2^kappa-c$. As $2^(kappa+2)<=y<2^(kappa+3)$ and $0<=c<=2^kappa$, this is a multiple of $2^b$ with $2^(kappa+1)<=Delta<2^(kappa+3)$.

  Add $nu=n-kappa-X$ correction points on the side that does not contain the unit $K$. The points on this side belong to the units $K-1,K-3,dots$ and see only points of $[m_(K-1)]$, because @admissible gives $m_k<=h_(k+2)<=m_(k+2)$. Moreover $m_(K-1)<=b$. If $K=0$, there are no points on this side. The condition @room says that $kappa-b+7<=nu<=2^(kappa+1-b)$. So @corrections-added applies. The new order has $kappa+X+nu=n$ points and $2^kappa+c+Delta=y$ antichains.
]

== A schedule <order-schedule>
To meet @room we need both a short list of points outside the core and few uncovered places. The next construction reduces the bound on the remainder in large steps, then uses smaller steps to keep @admissible valid. Fix positive integers $s,g,N$ with $N<=2^g$ and put $M=2^s$, $e=2g+10M-9$.

#proposition[
  Let $0<=m<2^N$. There is an admissible plan on $[m]$ with $g_k=g$ in all blocks, with $m-b<200(2g+3)$ and with $K<N$. Each of its blocks has at most $N+e+g+26$ points, and the number $X$ of all further points satisfies
  $ X<=10g+14+N+e+low(frac(N(N+s+2e),2s))+(2s+1)(2s+3g+18). $
] <order-plan>
#proof[
  Put $theta=20(2g+3)$. If $m<=10g+14$, take $a_0=m$ and no block. Otherwise take $a_0=10g+14$ and let $d_k=m-a_k$ count the places left at the start of block $k$. If $d_1<5$, take no block. Otherwise choose the largest nonnegative integer $ell_1$ with $5 dot 2^(ell_1)<=d_1$. If $2^(ell_1)<theta$, take no block. Otherwise use this $ell_1$ and $t_1=low(d_1 slash q_1)-4$. Since $5q_1<=d_1<10q_1$, we have $1<=t_1<=5$. Subtracting four leaves $4q_1<=d_2<5q_1$ places, the condition we maintain after each block.

  Now let the block $k$ be chosen, with $4q_k<=d_(k+1)<5q_k$. There are three cases.
  - If $2^(ell_k-s)>=(M-1)theta$, put $ell_(k+1)=ell_k-s$. We call this a _long step_.
  - Otherwise, if $2^(ell_k-1)>=theta$, put $ell_(k+1)=ell_k-1$. This is a _short step_.
  - Otherwise stop with $K=k$.
  After a step put $t_(k+1)=low(d_(k+1) slash q_(k+1))-4$. Then again $4q_(k+1)<=d_(k+2)<5q_(k+1)$. After a long step $q_k=M q_(k+1)$ and $4M-4<=t_(k+1)<=5M-5$. After a short step $4<=t_(k+1)<=5$.

  *Two inequalities.* The first bounds how far a block's active points extend beyond its digit places. For the first block and after a short step, $t_k<=5$ and $q_k>=theta$. After a long step, $t_k<=5(M-1)$ and $q_k>=(M-1)theta$. In all cases
  #eq[$ t_k (2g+3)<=q_k slash 4. $] <light>
  The second shows how many places the next block covers on the opposite side. For $1<=k<K$ we have $q_(k+1)<=q_k slash 2$, hence
  #eq[$ t_(k+1)q_(k+1)=d_(k+1)-d_(k+2)>4q_k-5q_(k+1)>=3/2 q_k. $] <heavy>

  *The plan is admissible.* We have $1<=ell_k<=ell_1<N<=2^g$, since $1<theta<=2^(ell_k)$ and $2^(ell_1)<m<2^N$. The conditions in @admissible follow from @light and @heavy. For $1<=k<=K$,
  $ m-m_k=d_(k+1)-q_k-t_k (2g+2)>=4q_k-q_k-1/4 q_k>0. $
  Since $t_1<=5$, we have $h_1=10g+15-t_1 (2g+3)>=0$. For $K>=2$,
  $ h_2-m_0=t_1 q_1-t_2 (2g+3)+1>q_1-1/4 q_2>0, $
  and for $1<=k<=K-2$,
  $ h_(k+2)-m_k & =t_(k+1)q_(k+1)-q_k-t_k (2g+2)-t_(k+2)(2g+3)+1 \
    & >3/2 q_k-q_k-1/4 q_k-1/16 q_k>0. $
  So $h_k>=m_(k-2)>=0$ for all $k>=2$. Finally $m_0=a_0<=b$, and for $K>=2$,
  $ b-m_(K-1)=t_K q_K-q_(K-1)-t_(K-1)(2g+2)>3/2 q_(K-1)-q_(K-1)-1/4 q_(K-1)>0. $

  *Places that are left.* If there is a block, then $m-b=d_(K+1)<5q_K$, and $q_K<2theta$ because no short step was possible. If there is no block and $m>b$, then $m-b=d_1$ and either $d_1<5$ or $d_1<10 dot 2^(ell_1)<10theta$. So $m-b<10theta=200(2g+3)$ in all cases.

  *Number of points.* The first block costs at most $N+e$ points. It and every block after a long step use $ell_k+1+2g+2t_k<=ell_k+e$ points since $2t_k<=10M-10$. As $ell_k$ decreases, once a long step fails the test it can never pass again. Thus long steps give $ell_1-s,ell_1-2s,dots$, all larger than $s$ since $(M-1)theta>M$. As in @blocks sum
  $ i(i+s+2e)-(i-s)(i+2e)=2s(i+e) $
  over these values $i=ell_k$. The sum telescopes, bounding the total cost of the blocks after long steps by $N(N+s+2e) slash (2s)$.

  Let the block $k$ come after a short step. Then no long step was possible, so $2^(ell_k+1-s)<(M-1)theta<M theta$ and
  $ theta<=2^(ell_k)<2^(2s-1)theta. $
  At most $2s$ integers $ell_k$ satisfy this. As $theta<2^(g+7)$, each of them is at most $2s+g+5$, and the block has at most $2s+3g+16$ points. Together these blocks have fewer than $(2s+1)(2s+3g+18)$ points. Adding $a_0<=10g+14$ gives the bound for $X$. We have also seen that a block has at most $N+e$ or at most $2s+3g+16$ points, and both are at most $N+e+g+26$. Finally, the $ell_k$ are different integers from 1 to $N-1$, so $K<N$.
]

== Proof of the interval theorem <order-interval-proof>
#proof(of: [@order-interval])[
  Let $z=low(log_2 y)$. So $z+Q<=n<y$. Put $P=N+e+2g+29$ and $m=z-2-P$.

  *Small targets.* If $m<0$, then $2z<z+P+2<=z+Q<=n$, and @small-orders gives the order.

  *Large targets.* Let $m>=0$. As $m<n<=2^N$, @order-plan gives an admissible plan on $[m]$. We check the hypotheses of @plan-to-order for it. The single points add fewer than $2^(m+1)$ antichains. A block has fewer than $2^(N+e+g+26)$ nonempty subsets, and each of them can be extended into the core in at most $2^m$ ways, because it sees only points of $[m]$. With $K+1<=N<=2^g$, the number of antichains that meet the further points is less than
  $ 2^(m+1)+K 2^(m+N+e+g+26)<=(K+1)2^(m+N+e+g+26)<=2^(m+P-3)=2^(z-5). $
  For the lower bound on $n$ in @room, note that $z-b=2+P+(m-b)<=P+200(2g+3)+1$. The bound for $X$ in @order-plan is $Q-P-200(2g+3)-4$. Hence
  $ 2z+X-b+3<=z+X+P+200(2g+3)+4<=z+Q<=n. $
  For the upper bound we have $n<=2^N<2^P<2^(z-1-m)<=2^(z-1-b)$. So @plan-to-order gives an order on $n$ points with $y$ antichains.
]

== Plans for a given number of points <certificates>
For fixed $n$ we can search for a plan one block at a time. To certify a plan for all targets of the same binary length, we need a sharper bound on the contribution of its blocks, uniform in the data.

#lemma[
  For any choice of data, at most
  $ (2t+1)2^(h+q+2t-1) product_(p in P) (1+2^(w(p))) $
  antichains meet the block, where $w(p)$ is the weight of $p$.
] <block-size>
#proof[
  Since the block fills its level, @frame-count and @seen bound this number by the sum of $2^(h+"off"(J)+W(S)+q)$ over all $S subset.eq P$ and all sets $J$ of selectors, where $W(S)$ is the missing weight of $S$. Each $p in P$ is in $S$ or not, so $sum_S 2^(W(S))=product_p (1+2^(w(p)))$. For $0<=j<=2t-1$ there are $2^(2t-1-j)$ sets $J$ with smallest member $j$. Together with $J=emptyset$ this gives $sum_J 2^("off"(J))=2^(2t-1)+2t dot 2^(2t-1)$.
]

For an admissible plan with $K>=1$ blocks put
#eq[$ U=2^(a_0+1)+sum_(k=1)^K (2t_k+1)2^(h_k+q_k+2t_k-1) product_p (1+2^(w_k (p))), $] <plan-size>
where $p$ runs through the $ell_k+1+2g_k$ points of the set $P$ of the block $k$, and $w_k (p)$ is the weight of $p$ there. A _certificate_ for a pair $(n,z)$ of positive integers is such a plan on $[m]$ with $X$ further points and
#eq[$ m<=z-2, quad U<=2^(z-2), quad 2z+X-b+3<=n<=z-2+X+2^(z-1-b). $] <certificate>

#proposition[
  If $(n,z)$ has a certificate, then every integer $y$ with $low(log_2 y)=z$ is the number of antichains of an order on $n$ points.
] <certified>
#proof[
  The single points add at most $sum_(j<a_0)2^(j+1)<2^(a_0+1)$ antichains. With @block-size, fewer than $U$ antichains meet the further points. Now @plan-to-order applies.
]

= Clique counts that no topology has <difference>

To prove @differ we must rule out _every_ order on at most $n$ points with the given count. We use @openset independently of @orders. A largest antichain leaves few points outside it when the count is large. This gives a family of examples in @by-hand and a finite search for any proposed example in @all-scales. For two counts covering all $n>=15$ we give a shorter test there, finding the possible graphs of forbidden pairs by two deletions. Their cycles rule out every order. The construction and graph recurrence in @small-sets give the exact sets up to 15 points. We then return to the three exterior points of @by-hand and use them to prove @tail-law, starting in @tail-proof.

== A largest antichain and the points outside it <largest-antichain>
Fix a largest antichain $C$, the _core_, in an order on $n$ points. Let $W$ be the other $w$ points. For $p in W$ write $N(p)$ for the core points comparable to $p$, those it misses. Put $N(S)=union.big_(p in S) N(p)$ and $d(S)=abs(N(S))$ for $S subset.eq W$. Each antichain $S$ in $W$ leaves $b(S)=abs(C)-d(S)$ core points available. Since $C$ is largest, $b(S)+abs(S)<=abs(C)$, or $d(S)>=abs(S)$. Applying @digits to the incomparability graph gives
#eq[$ gamma=sum_S 2^(abs(C)-d(S))<=2^n (3/4)^w, $] <by-antichains>
where $S$ runs through the antichains in $W$. This is @erdos. For any antichain $C$ the equality is in #cited("CE")[Theorem 3.2, p. 10]. The authors trace it to #cited("EE") and #cited("Vol").

Here is the extra restriction imposed by an order. Each $N(p)$ is nonempty by maximality of $C$. The point $p$ cannot lie above one core point and below another. Call it _upper_ if it lies above all of $N(p)$ and _lower_ if it lies below all of $N(p)$. Transitivity then requires the following rules for $p,p' in W$.
#eq[$ & "if" p<p' "and" p "is upper, then" p' "is upper and" N(p) subset.eq N(p'); \
  & "if" p<p' "and" p' "is lower, then" p "is lower and" N(p') subset.eq N(p); \
  & "if" p "is lower," p' "is upper and" N(p) inter N(p') "is not empty, then" p<p'. $] <sides-rules>
This follows from $c<p<p'$, from $p<p'<c$ and from $p<c<p'$ with $c in C$.

Call the order on $W$, the upper or lower mark at each point and the finite nonempty sets $N(p)$ a _system_ if they obey @sides-rules. A largest antichain of any order gives a system. Conversely those three rules suffice to reconstruct an order.

#lemma[
  Let a system be given, and let $C$ be a finite set that contains all sets $N(p)$ and no point of $W$. Keep the order on $W$, and put each upper point $p$ above the points of $N(p)$ and each lower point $p$ below them. This gives an order on $C union W$. In it $C$ is an antichain, $N(p)$ is the set of the points of $C$ that are comparable to $p$, and the number of antichains is $sum_S 2^(abs(C)-d(S))$, where $S$ runs through the antichains in $W$.
] <system-order>
#proof[
  The relation is irreflexive. Consider $x<y<z$. Transitivity holds within $W$. If $x in C$, then $y$ is upper and $x in N(y)$. The first rule in @sides-rules makes $z$ upper with $x in N(z)$. For $z in C$ use the second rule in reverse order. If $y in C$, then $x$ is lower and $z$ upper with $y in N(x) inter N(z)$. The third rule gives $x<z$. Two of the points cannot belong to $C$ since core points are incomparable and no point is both upper and lower.

  An antichain consists of an antichain $S$ in $W$ and an arbitrary subset of $C$ outside $N(S)$. This gives the count.
]

Here $C$ need not be a largest antichain of the new order.

We will read restrictions on the sets $N(p)$ from gaps in the binary expansion of the count. The next two lemmas bound how far a carry can travel in a sum of powers of two. Exponents are nonnegative integers and repetitions are allowed.

#lemma[
  If $r>=1$ powers of two add up to $2^e$, then all their exponents lie between $e-r+1$ and $e$.
] <powers>
#proof[
  Repeatedly merge two equal powers into the next higher power. The final powers are distinct, hence precisely the binary ones of the sum. Each original term belongs to one final power and its exponent increases by one at each merge involving it. Here there is only one final power and $r-1$ merges.
]

#lemma[
  Let $r>=1$ powers of two add up to $k$. Let $a>=0$ and $ell>=r-1$ be integers such that the binary digits of $k$ at the places $a,dots,a+ell-1$ are zero. Then there is an integer $p$ with $a<=p<=a+ell$ such that the terms smaller than $2^p$ add up to the remainder of $k$ modulo $2^a$.
] <cut>
#proof[
  Group the original terms by their final powers as in @powers. For a final one below place $a$ all the original exponents are below $a$. For any other final one the original exponents are at least $a+ell-(r-1)>=a$. Thus $p=a$ works.
]

== Large numbers of points <by-hand>
The graph below uses just three vertices outside a clique of size $m$. We separate the ones in its binary count by long runs of zeros, so that any order realizing the count on at most $m+3$ points must have the same core size and the same number of outside points.

#theorem[
  Let $m$ and $a_1>a_2>a_3>a_4>=27$ be integers. Suppose that any two of the numbers $a_1,a_2,a_3,a_4$ differ by at least 27, and that
  $ 2a_4>=a_1+5, quad m>=a_1+896, quad m>2a_1. $
  Put $n=m+3$. Then
  $ k=2^m+2^(a_1)+2^(a_2)+2^(a_3)+2^(a_4)+1 $
  is in $Gamma(n)$ and not in $T(n)$. It lies between $2^(n-3)$ and $2^(n-2)$.
] <hand>

The obstruction comes from the two ends $x,x'$ of a path $x,y,x'$ outside the clique. Each end sees core vertices that the other misses. In an order the two ends would be comparable, forcing their visible sets to be nested if they lie on the same side. On opposite sides, one end and $y$ would be incomparable across the core. They would have to miss disjoint sets, yet both miss more than half of the core. To rule out other realizations of the count we first recover the sizes of the core and exterior, then check the possible comparisons among the three points.

#proof[
  *The graph.* Take a clique $C$ of $m$ vertices and an induced path $x,y,x'$ outside it. Let $y$ see a set $Y$ of $a_2$ vertices in $C$, and let $x$ see $a_1$ vertices in $C$ outside $Y$. Let $x'$ see $a_4$ vertices in $Y$ and $a_3-a_4$ in $C$ outside $Y$. This is possible since $a_1+a_2<2a_1<m$ and $a_4<a_3<a_2<a_1$. The possible intersections of a clique with the path are $emptyset$, ${x}$, ${y}$, ${x'}$, ${x,y}$ and ${y,x'}$. Their contributions are respectively $2^m$, $2^(a_1)$, $2^(a_2)$, $2^(a_3)$, $1$ and $2^(a_4)$. They sum to $k$, with $2^m<k<2^m+2^(a_1+1)<=2^(m+1)$.

  *The terms of an order.* Suppose an order on $n'<=n$ points has $k$ antichains. In the notation of @largest-antichain, each antichain $S$ in $W$ gives a _term_ $2^(b(S))$, where $b(S)=abs(C)-d(S)$. We need a bound on the number of terms. By @by-antichains, $2^m<k<=2^(m+3)(3 slash 4)^w$. Thus $(4 slash 3)^w<8$, giving $w<=7$ and at most 128 terms. Also $2^(abs(C))<=k<2^(m+1)$ and $k<=2^(abs(C))(3 slash 2)^w<2^(abs(C)+5)$. Hence $m-4<=abs(C)<=m$.

  *High and low terms.* Put $R=k-2^m$. There are at least 895 zeros between places $a_1$ and $m$. By the proof of @cut the terms with exponents at most $a_1$ sum to $R$. Call these terms _low_ and the others _high_. The high terms sum to $2^m$, so their exponents are at least $m-127$ by @powers.

  *Two kinds of points.* Let $W_0$ be the set of the points $p in W$ for which the term of ${p}$ is high, and let $W_1$ be the set of the other points of $W$. For $p in W_0$ we have $d({p})=abs(C)-b({p})<=127$. An antichain $S subset.eq W_0$ therefore has $d(S)<=7 dot 127=889$ and $b(S)>=m-4-889>a_1$, so its term is high. An antichain $S$ with a point $p in W_1$ has $b(S)<=b({p})<=a_1$, so its term is low. Hence
  #eq[$ sum_(S subset.eq W_0) 2^(b(S))=2^m, quad sum_(S inter W_1 != emptyset) 2^(b(S))=R. $] <two-sums>
  The first sum counts antichains on $C union W_0$, so these points alone number at least $m$. Thus $abs(W_1)<=n'-m<=3$, and $R>0$ gives $abs(W_1)>=1$. Now $C$ is still a largest antichain on $C union W_0$, which has at most $m+3-abs(W_1)$ points. Apply @by-antichains again to get
  $ 2^m<=2^(m+3-abs(W_1))(3 slash 4)^(abs(W_0)), quad (4 slash 3)^(abs(W_0))<=2^(3-abs(W_1)). $
  For $abs(W_1)=1,2,3$ this bounds $abs(W_0)$ by 4, 2 and 0 respectively.

  *One or two points in $W_1$.* We show that these would give too few groups of exponents to account for the five ones in $R$. There are at most 16 antichains $S_0$ in $W_0$. By @two-sums and @powers their exponents are at least $m-15$, so $d(S_0)<=15$. Each low term comes from $S=S_0 union S_1$, with $S_1$ a nonempty antichain in $W_1$. Thus
  #eq[$ b(S_1)-15<=b(S)<=b(S_1). $] <near-by>
  There is one possible $S_1$ if $abs(W_1)=1$, and there are at most three if $abs(W_1)=2$. So the number of low terms is at most $16 dot 1$ in the first case and at most $4 dot 3$ in the second, hence at most 16.

  Group the low terms by their final powers as in @powers. The five groups sum to $1,2^(a_4),2^(a_3),2^(a_2),2^(a_1)$.

  Each group is nonempty, leaving at most $16-4=12$ terms in any one group. For a group summing to $2^i$, @powers puts the exponents between $i-11$ and $i$. Choose a term from each group. By @near-by its $S_1$ satisfies $i-11<=b(S_1)<=i+15$. There are five groups but at most three choices of $S_1$. The same $S_1$ therefore serves two groups with $i>i'$, forcing $i-11<=i'+15$ although $i-i'>=27$.

  *Three points in $W_1$.* Now $W=W_1$. The first sum in @two-sums reduces to $2^(abs(C))$, so $abs(C)=m$ and $n'=n$. At most seven nonempty antichains in $W$ supply the terms of $R$. Split them into the same five groups. Each has at most $7-4=3$ terms, so the exponents in a group summing to $2^i$ lie between $i-2$ and $i$. Exactly one exponent is 0, from the group summing to 1. All others are at least $a_4-2$.

  We first show that all points of $W$ are on one side. Let $p$ be lower and $p'$ upper. If they are incomparable, then $N(p)$ and $N(p')$ are disjoint by @sides-rules, so $d({p})+d({p'})<=m$ and $b({p})+b({p'})>=m$. But both exponents are at most $a_1<m slash 2$. So each lower point is comparable to each upper point. If there are points on both sides, then at most one pair in $W$ is incomparable. This gives at most four nonempty antichains, too few for five groups. So all points are on one side. After reversing the order, if necessary, they are all upper.

  For $p in W$ let $M(p)$ be the set of the points of $C$ outside $N(p)$. Then $b(S)$ is the number of common elements of the sets $M(p)$ with $p in S$. If $p<p'$, then $M(p') subset.eq M(p)$ by @sides-rules. With two or more comparable pairs in $W$ there are again at most four nonempty antichains. So there is at most one such pair. Let $W={p,p',p''}$.

  *One comparable pair, $p<p'$.* The nonempty antichains are ${p}$, ${p'}$, ${p''}$, ${p,p''}$ and ${p',p''}$. So each group is one term, and the five exponents are the numbers $a_1,a_2,a_3,a_4,0$ in some order. As $M(p') subset.eq M(p)$, the exponent of ${p',p''}$ is the least of the five. So it is 0, and $M(p')$ and $M(p) inter M(p'')$ are disjoint subsets of $M(p)$. Hence $b({p})>=b({p'})+b({p,p''})$. On the right are two different numbers among $a_1,a_2,a_3,a_4$. Their sum is at least $a_4+a_3>2a_4>a_1$. But $b({p})<=a_1$.

  *No comparable pair.* The exponent of $W$ is the least of all. So it is 0, and all other exponents are at least $a_4-2$. Now $M(p) inter M(p')$ and $M(p) inter M(p'')$ are disjoint subsets of $M(p)$. Hence $b({p})>=2(a_4-2)>=a_1+1$. But $b({p})<=a_1$.
]

#corollary[
  For every $n>=1066$ the number $2^(n-3)+2^167+2^140+2^113+2^86+1$ is in $Gamma(n)$ and not in $T(n)$. Moreover,
  $ abs(Gamma(n) without T(n))>=(1/3072-o(1))n^4 quad (n arrow.r infinity). $
] <many-missing>
#proof[
  The numbers 167, 140, 113 and 86 satisfy the conditions of @hand for every $m>=1063$. For the second claim let $m=n-3>=1792$. If $a_1<m slash 2$, then $a_1+896<=m$. So the conditions hold for all $a_1<m slash 2$ and all $a_2,a_3,a_4$ with $2a_4>=a_1+5$ and with differences of at least 27. For a given $a_1$ there are $(1+o(1))(a_1 slash 2)^3 slash 6$ such triples as $a_1 arrow.r infinity$. The sum of $a_1^3 slash 48$ over all $a_1<m slash 2$ is $(1+o(1))m^4 slash 3072$. Different choices give numbers $k$ with different binary digits.
]

This explicit family gives the quartic lower bound checked in Lean. For counts from $2^(n-3)$ upwards, @tail-law gives the sharp order $n^5$ for the number missed. It allows the last exponent, here fixed at zero, to vary too.

== The sets for at most 15 points <small-sets>
We construct orders first. Apart from putting smaller orders together, just one kind of order suffices. It has a core and four further points. A recurrence on degrees then tells us which graphs to examine for counts still missing.

*Four points outside a core.* Let $n>=6$, $m=n-4$. Begin with $m$ incomparable points and a disjoint order $P$ on ${1,2,3}$, either an antichain or with just the relation $1<2$. Above each core point place an arbitrary up-set of $P$, possibly empty. Thus when $1<2$, an up-set containing 1 also contains 2. For $S subset.eq P$ let $c(S)$ count the chosen up-sets disjoint from $S$, with repetitions. For each down-set $J$ of $P$ put
$ A_J=sum_(S subset.eq J "an antichain") 2^(c(S)). $
Add a point below precisely the points of $P without J$ and any $d$ core points whose up-sets are disjoint from $J$. This gives an order since $P without J$ is closed upwards and all points above those $d$ core points belong to $P without J$. The antichains avoiding the new point number $A_P$. Those containing it can use only $J$ in $P$ and must avoid those $d$ core points. We obtain
$ A_P + 2^(-d) A_J quad (0<=d<=c(J)). $

For example, take $n=6$, let $P$ be an antichain and use the two up-sets $emptyset,P$. For $J={2,3}$ and $d=1$ we get $A_P=4+7 dot 2=18$, $A_J=4+3 dot 2=10$ and $18+10 slash 2=23$. This is the first count missed by the two operations below.

Let $P_n$ consist of these counts. Try both choices of $P$, each multiset of $m$ up-sets, every $J$ and every indicated $d$. At $n=15$ the eight and six up-sets give $binom(18,7)+binom(16,5)=36192$ multisets in all. Put $P_n=emptyset$ for $n<6$.

Begin with $R_1={2}$. For $n=2,dots,15$ form
$ B_n=union.big_(1<=i<=low(n slash 2)) {x y,x+y-1 : x in R_i, y in R_(n-i)}, quad R_n=B_n union P_n. $
Putting the orders side by side or one above the other gives the two counts in $B_n$ #cited("RT")[Lemma 2.15]. Thus $R_n subset.eq T_0(n)$.

*Deleting a vertex of maximum degree.* Take the complement of a graph, so its edges are forbidden pairs. Write $A(B)$ for the number of independent sets on a subset $B$ of the vertices and $F(x)$ for the neighbours of $x$. Then
$ A(emptyset)=1, quad A(B)=A(B without {x})+A(B without ({x} union F(x))) quad (x in B). $
For orders this is #cited("RT")[Lemma 2.13]. If the forbidden pairs form a matching with $p$ edges the answer is $3^p 2^(abs(B)-2p)$.

Suppose the graph on $B$ has an edge and $x$ has maximum degree $d$. The two terms $a,b$ on the right satisfy
$ (1+d 2^(1-d)) b <= a <= 2^d b. $
Indeed deleting the neighbours of $x$ sends the $a$ sets to the $b$ sets with at most $2^d$ preimages each. Conversely, for each neighbour $y$ of $x$ we may adjoin $y$ to at least $2^(1-d)b$ of the $b$ sets. Deleting the at most $d-1$ other neighbours of $y$ from them leaves at least that many distinct sets. The resulting sets containing $y$ meet $F(x)$ only in $y$. These additions for different $y$ are disjoint.

For example, if $a+b>=11 dot 2^(abs(B)-7)$, deleting $x$ keeps at least $7 slash 11$ of the count. For $d<=3$ we have $a>=7b slash 4$, and for $d>=4$ we have $b<=2^(abs(B)-5)<=4(a+b) slash 11$.

*Which degrees can lead to a missing count?* Fix $2<=n<=15$ and suppose $Gamma(j)=R_j$ for $1<=j<n$. Put $R_0={1}$ for the empty graph. We seek a count outside $R_n$. If the forbidden graph has an isolated vertex its count is twice a member of $R_(n-1)$, which we can check directly.

Otherwise delete vertices of maximum degree until no edges remain. Reversing these deletions adds vertices of nondecreasing positive degrees, each of maximum degree at the time of addition. For a graph on $j$ vertices with count $a$, we first list the degrees that could come next, using only numbers.

Set $K_n (a)={n}$ if $n<a<=2^n$ and $a in.not R_n$, and $K_n (a)=emptyset$ otherwise. For $j=n-1,dots,1$ take $K_j (a)=emptyset$ unless $a in R_j$. For $a in R_j$ put $d in K_j (a)$ exactly when $1<=d<=j$ and
$ "some" b in R_(j-d) "satisfies" quad (1+d 2^(1-d)) b <= a <= 2^d b quad "and" quad d' >= d "for some" d' in K_(j+1) (a+b). $
Indeed adding a vertex with neighbour set $D$ of size $d$ adds $b=A(B without D)$, a count on $j-d$ vertices. The two bounds apply to the enlarged graph. The condition on $d'$ expresses the nondecreasing degrees, with $n$ at the end to mark a missing count. Thus by backward induction the lists allow every step leading to such a count.

*The graph recurrence.* Start with the edgeless graph on each $j$ with $1<=j<n$. From a graph on $B$ of size $j$ with count $a$, try each $D subset.eq B$ with $abs(D) in K_j (a)$.
+ Require that the new vertex with neighbours $D$ have maximum degree after addition, allowing ties. At $j+1=n$ also require $D$ to contain every isolated vertex of $B$.
+ Among vertices interchangeable by a transposition use only initial segments in $D$, in order of their labels. Such permutations give isomorphic extensions. Keep all other repetitions.
+ Count one extension for each choice passing these tests. Compute $a+A(B without D)$. At $j+1=n$ record the result if it lies outside $R_n$. Otherwise, when $j+1<n$, continue from the new graph.

#proposition[
  For $n<=14$ the sets $T_0(n)$ and $Gamma(n)$ are equal. The only element of $Gamma(15)$ that is not in $T_0(15)$ is 3821. For $n<=15$ the numbers $abs(T_0(n))$, $abs(Gamma(n))$ and $f(n)$ are those in the table of @small-n, and $T(n)=T_0(n) union {2,dots,n}$.
] <up-to-15>
#proof[
  Suppose $Gamma(j)=R_j$ for $1<=j<n$. Take a graph with count outside $R_n$ whose complement has no isolated vertex. Reverse maximum-degree deletions in the complement. The required degrees belong to $K_j (a)$ by the backward induction above. At each step permute interchangeable vertices to make the chosen neighbours initial segments, carrying the permutation through all later steps. Thus the recurrence reaches an isomorphic graph and records its count. Every recorded count in turn comes from a graph.

  We have $Gamma(1)=R_1={2}$. At each $n=2,dots,15$ check $2x in R_n$ for every $x in R_(n-1)$ and run the recurrence. The last two rows below count extensions at all steps together and at the final step alone.
  #block(breakable: false)[
    #align(center, table(columns: (75pt,)+(34pt,)*8+(43pt, 48pt), align: center, inset: (x: 1pt),
      [$n$], [6], [7], [8], [9], [10], [11], [12], [13], [14], [15],
      [$abs(P_n)$], [27], [49], [86], [150], [259], [451], [778], [1344], [2331], [4053],
      [$abs(P_n without B_n)$], [1], [1], [4], [5], [14], [34], [61], [115], [241], [491],
      [All steps], [0], [0], [0], [10], [186], [133], [772], [771], [2420], [10663],
      [Final step], [0], [0], [0], [2], [86], [39], [407], [393], [1059], [5890],
    ))
  ]
  For $n=14$ the numbers of final extensions at degrees $2,dots,10$ are $(12,0,3,92,163,387,220,182,0)$. For $n=15$ they are $(7,3,13,213,1242,2658,767,619,368)$. No other degrees occur at the final step in either case. Through $n=14$ no count is recorded, proving $Gamma(n)=R_n$ by induction. At $n=15$ four extensions give 3821, the only count recorded. Three give $3744+77$ and one gives $3776+45$.

  For example, start with 11 isolated vertices. Give vertices 12, 13 and 14 the earlier neighbours ${1}$, ${1,2,3}$ and ${1,4,5,6,7}$ respectively. The counts rise to 3072, 3584 and 3744. Now $K_(14)(3744)={2,4,6,7}$. Since vertex 14 already has degree five, only six and seven remain. Take $D={4,8,9,10,11,12}$, which includes all four isolated vertices. In $B without D$ the independent sets avoiding vertex 1 come from two stars with two and three leaves, giving $5 dot 9$ choices. Including 1 excludes both centres and gives $2^5$ more. Hence $b=77$.

  The four extensions prove $3821 in Gamma(15)$. To exclude $3821$ from $T(15)$, @beyond finds all graphs of forbidden pairs with this count on at most 15 points and rules out a transitive orientation of each. Hence $R_n subset.eq T_0(n) subset.eq Gamma(n)$ gives $T_0(n)=R_n$ throughout.

  The running union of the $R_n$ is $R_n union {2,dots,n}$ at every step. By @inclusions it equals $T(n)$. Its first gap from 2 gives $f(n)$ in @small-n. Counting the two sets $R_n$ and $Gamma(n)$ gives the other rows.
]

As independent checks, `exact_sets.cpp` enumerates orders from $ceil(2791 dot 2^(n-15))$ on and graphs from $ceil(3500 dot 2^(n-15))$ on. Its lists agree with the sets here in both ranges. The graph lists also agree with `connected_graphs.cpp`, which multiplies counts across components. The sets $T_0(n)$ agree with Flammenkamp's tables from 3 to 15 points (@small-n). Lean checks @up-to-15 in #comparison("CliqueTopologySmall", public: true) by a search of its own.

*Adding a point.* For $n<=33$ and $k>n+1$ we have
$ k in T_0(n) quad ==> quad k in T_0(n+1). $
Hence $T(n)=T_0(n) union {2,dots,n}$ through $n=34$ by @inclusions. The program `extension.cpp` checks the two bounds below, outside the Lean comparisons. Suppose $n<=33$ is the least value for which the implication fails, with witness $k$. Then $n>=15$ by @up-to-15. Put $H_n=low((7 slash 4)^(n-1))$ for $15<=n<=31$, $H_32=34823695$ and $H_33=68967951$. We will bound $k$ by $H_n$ and construct orders on $n+1$ points throughout the required interval.

In an order witnessing failure, incomparable points cannot have nested sets $D(x)$ by @nested-pair. In particular no $D(x)$ is empty. If $D(x)={y}$ then $D(y)={x}$, since any other neighbour of $y$ would give a nested pair with $x$. This separate chain multiplies the count of the remaining order by three. If the latter order is not a chain, it has more than $n-1$ antichains and we can enlarge it by minimality of $n$. Otherwise $k=3(n-1)<=H_n$. So in proving $k<=H_n$ we can assume $abs(D(x))>=2$ everywhere.

#block(breakable: false)[
  Let $M(r)=binom(r,low(r slash 2))$. Take $b$ subsets of an $r$-set, each of size at least two and none containing another. We have $b<=M(r)$ by the permutation argument of @adding-points. Write $b(S)$ for the number disjoint from $S$. For integers $0<=s<=r$ and $q>=0$, we bound $sum_(abs(S)=s) 2^(min(q,b(S)))$ from above by
  $ F_0 (r,b,q)&=2^(min(q,b)), \
    F_s (r,b,q)&=low(1/s max_d sum_(i=1)^r F_(s-1) (r-1,b-d_i,q)) quad (s>=1). $
  Use maximum zero for an empty list. Try nondecreasing integers $0<=d_1<=dots<=d_r<=b$ subject to
  $ sum_(j=1)^i d_j>=b-M(r-i) quad (1<=i<=r), quad sum_(j=1)^r d_j>=2b. $
]
Indeed, take $d_i$ to count sets containing point $i$, relabelling in increasing order of these counts. At most $M(r-i)$ sets miss the first $i$ points and each set meets at least two points. For $i in S$ keep only the $b-d_i$ sets missing $i$ and delete $i$ from the ground set and from $S$. Summing the inductive bounds counts each $S$ exactly $s$ times.

For a largest antichain $C$ of size $m=n-w$, apply this bound to the $m$ sets $D(x)$, $x in C$, on the $w$ exterior points. An exterior antichain $S$ of size $s$ has $b(S)$ core points available, so $b(S)<=m-s$. Capping the exponent in @by-antichains at $m-s$ therefore costs nothing. Including even the exterior subsets that are not antichains gives
$ k<=sum_(s=0)^(min(w,m)) F_s (w,m,m-s). $
For $w>=17$, @by-antichains gives $k<2^(n-7)<=H_n$. For $15<=n<=33$, $1<=w<=min(16,n-1)$ and $m<=M(w)$ the displayed bound is at most $H_n$. To check a maximum in $F_s$, append entries of $d$ one by one, enforcing the inequalities as we go. For each prefix length, last entry and prefix sum capped at $2b$, keep just the largest partial sum of the $F_(s-1)$ terms. Indeed once the prefix sum reaches $2b$ all later sum constraints hold automatically. The maxima over $w$ for $n=29,30,31$ are $5291535,9572703,17948175$, attained at $w=7,8,7$ respectively. For $n=32,33$ the maxima are $H_n$, both attained at $w=7$.

For the lower bound, let $J(y)$ record orders with $y$ antichains by their numbers of points. First take $n<=31$. Discard point counts above 32 and targets $y>H_31=19549761$. Start with $1 in J(2)$ and $i in J(y)$ for $y in P_i$, $6<=i<=18$, using the four-point construction above. In increasing order $y=2,dots,H_31$ make the following insertions for each $a in J(y)$.
- Insert $a+1$ in $J(y+1)$ and $J(y+2)$. A new point above the order adds one antichain. Above all but a chosen maximal point and incomparable to it, it adds two.
- For $2<=x<=y$ with $x y<=H_31$ and $J(x)$ nonempty, insert $a+min J(x)$ in $J(x y)$ by disjoint union.

All insertions go forwards, so $J(x)$ and $J(y)$ are final when used. Since we need only witnesses we may use just $min J(x)$ in the product rule. Each $J(y)$ fits in one 32-bit word, allowing shifts and unions. For $15<=n<=31$ the check gives $n+1 in J(y)$ for every $n+2<=y<=H_n$. For $n=29,30$ the first omissions starting at $n+2$ are $6856079,11658239$, and for $n=31$ there is none through $H_31$.

For $n=32,33$ repeat the check with limits 34 and $H_33$ in place of 32 and $H_31$ throughout. Make one extra insertion. When forming the disjoint union for $x y$, also insert $a+min J(x)+1$ in $J(x y+4)$ within these limits. Choose one maximal point from each order. The remaining points form a down-set. Put a new point above this down-set and incomparable to the chosen pair. Every subset of the pair can join the new point, giving exactly four new antichains.

Since $a+1<=y<=2^a$ for $a in J(y)$, a 32-bit word still suffices if its first bit represents $min(3,ceil(log_2 y))$ points. For $n=32$ the first omission from $n+2$ on is $41205239>H_32$. For $n=33$ there is none from 35 through $H_33$. Thus in every case $n+1 in J(k)$, contradicting failure at $k$.

== Every number of points from 15 on <all-scales>
*Two graphs.* Let $C={1,dots,11}$ be a clique and let $p_1,p_2,p_3,p_4$ be four more vertices. The vertex $p_1$ is not adjacent to $p_2$ and $p_3$, and all other pairs of the four are adjacent. Let $N(p)$ be the set of the vertices of $C$ to which $p$ is not adjacent, and let
$ N(p_1)={1}, quad N(p_2)={2,3}, quad N(p_3)={1,4,5,6}, quad N(p_4)={1,7,8,9,10,11}. $
The cliques of the four vertices are $emptyset$, ${p_1}$, ${p_2}$, ${p_3}$, ${p_4}$, ${p_1,p_4}$, ${p_2,p_3}$, ${p_2,p_4}$, ${p_3,p_4}$ and ${p_2,p_3,p_4}$. In this order they contribute to the sum in @erdos
$ 2^11+2^10+2^9+2^7+2^5+2^5+2^5+2^3+2^2+2^0=3821. $
So this graph on 15 vertices has 3821 cliques. For the second graph let $C={1,dots,12}$, keep the edges between the four vertices, and let
$ N(p_1)={1}, quad N(p_2)={1,2,3}, quad N(p_3)={4,5,dots,11}, quad N(p_4)={1,12}. $
The same ten cliques give
$ 2^12+2^11+2^9+2^4+2^10+2^10+2^1+2^8+2^2+2^0=8983. $
A new vertex that is adjacent to all others doubles the number of cliques. So $3821 dot 2^(n-15)$ is in $Gamma(n)$ for all $n>=15$, and $8983 dot 2^(n-16)$ is in $Gamma(n)$ for all $n>=16$.

*Systems for all numbers of points.* Does doubling preserve a missing count? It can fail. For example, 1383 is absent from $T(13)$ but $2 dot 1383$ belongs to $T_0(14)$. Flammenkamp's exclusion of 3821 at 15 points (@small-n) therefore leaves all larger orders to check. We include 15 in the argument below, which is independent of @small-sets. We remove the doubling exponent from the counting equation by dividing by the contribution of the core.

#proposition[
  Let $k_0>=2$, $n_0>=1$ and $i>=0$ be integers. The number $2^i k_0$ is in $T(n_0+i)$ if and only if there are an integer $delta>=0$ and a system on $w$ points for which the sets $N(p)$ have together at most $n_0+i-delta-w$ points and
  #eq[$ sum_S 2^(-d(S))=2^(w+delta-n_0)k_0, $] <scaled>
  where $S$ runs through the antichains of the system. In this case $delta$ and the system can be chosen such that also
  #eq[$ (4/3)^w 2^delta<=2^(n_0)/k_0 quad "and" quad d(S)>=abs(S) "for every antichain" S. $] <few-outside>
] <scales>
#proof[
  Let $2^i k_0$ be in $T(n_0+i)$. By @inclusions it is the number of antichains of an order on $n_0+i-delta$ points for some $delta>=0$. Take the system of a largest antichain $C$. Then $abs(C)=n_0+i-delta-w$, and @by-antichains, divided by $2^(abs(C))$, gives @scaled. The bound in @by-antichains says $2^i k_0<=2^(n_0+i-delta)(3 slash 4)^w$. This is the first part of @few-outside, and the second part was noted before @by-antichains.

  Conversely, let $delta$ and a system be given, and let $C$ be a set of $n_0+i-delta-w$ points that contains all sets $N(p)$. By @system-order we get an order on $n_0+i-delta$ points with $2^(n_0+i-delta-w) dot 2^(w+delta-n_0)k_0=2^i k_0$ antichains. It is not empty, because $2^i k_0>=2$. By @inclusions this number is in $T(n_0+i)$.
]

The exponent $i$ now affects only the room available for the sets $N(p)$. A finite test for all $i$ also follows from Zha #cited("Zha")[Lemma 5 and proof of Theorem 4, pp. 5–7]. For a fixed positive rational probability that a uniform random subset of a graph is independent, Zha gives a computable bound on the number of nonisolated vertices. In the graph of comparable pairs the required probability is $2^(delta-n_0)k_0$, leaving only finitely many $delta>=0$. For each such probability enumerate the graphs without isolated vertices that give it. A graph on $r$ vertices with a transitive orientation works whenever $r<=n_0+i-delta$, by adding isolated vertices. For our search we bound directly how many new core points the next set $N(p)$ can use.

#lemma[
  For given $k_0$ and $n_0$ there are only finitely many systems with @scaled and @few-outside for some $delta>=0$, up to renaming of the points. Let such a system be given on $W={1,dots,w}$ with $d_1<=dots<=d_w$, where $d_j=d({j})$. For $0<=s<w$ let $epsilon_s$ be the right side of @scaled minus the sum of $2^(-d(S))$ over all antichains $S subset.eq {1,dots,s}$. Then $epsilon_s>0$ and
  #eq[$ epsilon_s & <=(2^(w-s)-1)sum_S 2^(-max(d(S),d_(s+1))), \
    epsilon_s & <=sum_(j=1)^(w-s) binom(w-s,j) sum_S 2^(-max(abs(S)+j,d(S),d_(s+1))), $] <rest>
  where $S$ runs through the antichains in ${1,dots,s}$.
] <finite-search>
#proof[
  The antichains that are missing in the sum up to $s$ have the form $S union S'$ with an antichain $S subset.eq {1,dots,s}$ and a nonempty set $S' subset.eq {s+1,dots,w}$. One of them is ${s+1}$, so $epsilon_s>0$. The number $d(S union S')$ is at least $d(S)$ and at least $d_(s+1)$, and by @few-outside it is at least $abs(S)+abs(S')$. For each $S$ there are at most $2^(w-s)-1$ sets $S'$, and at most $binom(w-s,j)$ of them have $j$ elements. This gives @rest.

  By @few-outside there are finitely many pairs $(w,delta)$. For a given pair let the first $s$ points with their sets $N(p)$ be given. This fixes $epsilon_s$. The right sides of @rest tend to zero as $d_(s+1)$ grows, so there are finitely many possible values of $d_(s+1)$. Hence there are, up to renaming, finitely many ways to add the next point.
]

*The finite test.* We can check both exclusions by hand. Let $F$ be the graph of forbidden pairs, the complement of the graph whose cliques we count. For an order the forbidden pairs are the comparable pairs. Delete a vertex of maximum degree and repeat once, allowing ties at either step. We first list the possible counts on the remaining graph, then recover the two neighbourhoods.

Let $p(F)$ be the probability that a uniform random subset is independent and put $s(F)=128p(F)$. For a vertex $x$ of degree $D$ with neighbours $X$,
$ 2p(F)=p(F-x)+2^(-D)p(F-x-X). $
Deleting vertices relaxes the test on a random subset, increasing $p$ strictly if any edge disappears. Adding an isolated vertex doubles the count without changing $p$.

*Large probabilities.* If a graph has at least $h$ nonisolated vertices and maximum degree at most $d$, where $d>=2$, then $p<=S_d (h) slash 2^h$. Put $S_d (0)=1$, $S_d (1)=2$ and otherwise take the largest product of $2^(l-1)+1$ over parts $l$ of a partition of $h$ with $2<=l<=d+1$. Indeed, delete edges as long as no new isolated vertices arise. Every remaining edge has an end of degree one, so we have disjoint stars, giving these products. The ratio $S_d (h) slash 2^h$ decreases for $h>=2$. Shorten a part larger than two or replace two twos by a three to increase the product divided by $2^h$.

The numerator $S_d (h)$ increases with $h$. Enlarge a two to a three or split a part $l>=3$ into $2,l-1$. To fill the table try each first part, skipping any choice that leaves a remainder of one. The value $S_d (1)$ serves only as a bound.
#block(width: 100%, breakable: false)[
  #align(center, table(columns: (33pt,)+(26pt,)*10+(32pt,)*5, align: center, inset: (x: 1pt),
    [$d backslash h$], [2], [3], [4], [5], [6], [7], [8], [9], [10], [11], [12], [13], [14], [15], [16],
    [2, 3], [3], [5], [9], [15], [27], [45], [81], [135], [243], [405], [729], [1215], [2187], [3645], [6561],
    [4], [3], [5], [9], [17], [27], [51], [85], [153], [289], [459], [867], [1445], [2601], [4913], [7803],
    [5], [3], [5], [9], [17], [33], [51], [99], [165], [297], [561], [1089], [1683], [3267], [5445], [–],
    [6], [3], [5], [9], [17], [33], [65], [99], [195], [325], [585], [1105], [2145], [4225], [–], [–],
  ))
]

Identify graphs up to isolated vertices and relabelling. Write $P_i,C_i$ for paths and cycles on $i$ vertices, $A_i$ for a star with $i$ leaves and $M=P_2$. For maximum degree at most two and $s>39.9$ we obtain $L_3$ below without 41 and 46. Multiply the component probabilities, using the counts $3,5,8,13,21$ for $P_2,dots,P_6$ and $4,7,11$ for $C_3,C_4,C_5$. Longer components contain $P_7$ or are $C_6,C_7$, all too small in probability.

For maximum degree $b>=3$ write $2s=a+2^(-b)c$, using deletion at such a vertex. Here $s<=72$. If $s>60$ then $a>104$, so the deletion leaves no edge and the graph is $A_b$. For $b=3$ and $s>39.9$ both $a,c$ are in ${64,72,80,96,128}$ since $c>=a>63.8$. For $b>=4$ and $s>47$ we have $a>86$, so both are in ${96,128}$. Thus the following lists suffice.
$ L_3 quad (b<=3,s>39.9) &: quad 40,81 slash 2,41,42,44,45,46,48,50,52,54,56,60,64,72,80,96,128, \
  L_4 quad (b<=4,s>47) &: quad 48,50,51,52,54,56,60,64,68,72,80,96,128, \
  L_5 quad (b<=5,s>53) &: quad 54,56,60,64,66,68,72,80,96,128, \
  L_6 quad (b<=6,s>66) &: quad 68,72,80,96,128. $
In particular for any degree the intervals $(56,60)$ and $(68,72)$ are empty of values. At $s=54$ we have three disjoint edges or $M$ and $A_3$. At $s=56$ we have $C_4$, a triangle with one leaf or $A_3$ with one edge subdivided. Indeed with $b=3$ both entries require $a=96$, leaving just one edge, with zero, one or both ends joined to the deleted vertex. For $b>=4$ the possible values above 47 are $48+48 slash 2^b,48+64 slash 2^b,64+64 slash 2^b$.

*The degrees.* Take $(k,N)=(3821,15)$ or $(8983,16)$. Having $2^i k$ independent sets on $N+i-delta$ vertices for $delta>=0$ means exactly $p(F)=k slash 2^(N-delta)$. So $F$ has at least $N-delta$ nonisolated vertices by oddness of $k$. For $delta=2$ we get $s=3821 slash 64$ or $8983 slash 128$, in the two gaps above. Doubling once gives a value strictly between 96 and 128 or above 128, and further doublings exceed 128. For $delta=1$ the table of $S_5$ forces maximum degree at least six. After deleting such a vertex, $s$ would lie between $512k slash 2^N-2$ and $512k slash 2^N$, inside one of the two empty intervals.

Thus $delta=0$. Delete a vertex $x$ of maximum degree $D$, then a vertex $y$ of maximum degree $d$ in $H=F-x$, leaving $B$. By the first table $D>=D_0$ with $D_0=4,5$ respectively, and $H$ has edges since $p(H)<2k slash 2^N$. Write
$ p=p(H), quad q=p(H-X), quad r=s(B), quad m=N-1-D. $
We claim $H$ has fewer than $N-1$ nonisolated vertices. Throughout, use $S_3$ in place of $S_d$ when $d<3$. For $d<=5$ compare $p>=2k slash 2^N-2^(-D)$ with $S_d (N-1) slash 2^(N-1)$, recalling $D>=d$. For $d>=6$ two deletions give
$ 512k slash 2^N-384 slash 2^d <= r < 512k slash 2^N. $
For 3821 this leaves only $d=6$, $r=54,56$ by the empty intervals. Then $B$ has at most six nonisolated vertices. For 8983 it leaves $d=6$ with $B=A_4,A_5,A_6$ or $d=7$ with $B=A_4$. In every case adding $y$ restores at most $d+1$ nonisolated vertices, proving the claim.

#block(breakable: false)[
  Since isolated vertices do not affect $p$, its denominator divides $2^(N-2)$. Thus
  $ z=k-2^(N-1)p=2^m q $
  is an odd positive integer. As $q<=1$, we have $m>=0$, so $D<=N-1$ independently of $i$. The reduced denominator $2^m$ of $q$ forces at least $m$ nonisolated vertices in $H-X$. Using $p<=q$ and deleting $y$ gives
  $ 2^m p<= z<= S_d (m), quad r>=256(k-z) slash 2^(N-1)-128 slash 2^d. $
]
In bounding $z$ from above use $m<=N-1-max(d,D_0)$ since $S_d$ increases. For 3821 and $d=3,4,5,6$ this gives $r>39.9,47,53,56$ respectively. For instance the first lower bound is $(3821-243) slash 64-16=39.90625$. For 8983 and $d=3,4,5,6,7$ the same argument gives $r>39.9,47,53,66,68$ respectively, using $S_7 (8)=129$. This removes $d=6$ for 3821 and $d=7$ for 8983. Thus for $d>=3$ all induced subgraphs of $B$ have $s$ in $L_d$.

*Small degrees.* For $d<=3$ the bound $z<=S_3 (10)=243$ gives $p>S_3 (11) slash 2^11$ in both cases, so $H$ has at most ten nonisolated vertices. Put $a=1024p$. At $m=10$ all ten would survive in $H-X$, so $q=p$, impossible since $2^D+1$ would divide $k$ for $D=4,5$ respectively. For $m=0,dots,9$ the inequality $2^m a slash 1024 <= z=k-2^(N-11)a <= S_3 (m)$ gives the triples $(a,z,m)$
$ 3821 &: quad (231,125,9),(234,77,8),(235,61,8),(236,45,7),(238,13,5), \
  8983 &: quad (280,23,6). $
If $d<=2$, both $H$ and $H-X$ consist of paths and cycles. Every odd prime factor of $a$ or $z$ must divide a component count on at most ten vertices. The counts beyond those above are $34,55,89,144$ on paths and $18,29,47,76,123$ on cycles, by deletion. This rules out 236 and 280 by the factors 59 and 23, and 235 by 61. The factors 7 and 17 of 238 need at least $4+7$ vertices. For 231 the factors 3 and 7 need at least six vertices even when both come from $P_6$, and 11 needs five more. For 234 the factors 7 and 11 of 77 require $C_4$ and $C_5$, already giving denominator $2^9$ instead of $2^8$.

*Two deletions.* In $B$ let $T,U$ be the neighbours of $y,x$ respectively. Put
$ t=s(B-T), quad u=s(B-U), quad v=s(B-(T union U)). $
Then $r<=min(t,u)$, $max(t,u)<=v$ and
$ 256p=r+2^(-d)t, quad 256q=cases(2u & "if" x y "is an edge", u+2^(-j)v & "otherwise"), $
where in the second case $0<=j<=d$ is the degree of $y$ after deleting $x$ and its neighbours. These formulas include the vertices isolated in $B$, which have no effect on $r,t,u,v$ but can affect $j$. If $r=t$ then $T$ hits only isolated vertices, so $v=u$. Likewise $r=u$ implies $v=t$.

We first keep all possibilities for $r,t,z,m$ without choosing $T,U$. For $r,t in L_d$ with $r<=t$ compute
$ z=k-2^(N-9) (r+2^(-d)t), quad l=N-1-max(d,D_0). $
At $d=3$ match $8r+t=2a$ and $z$ to the six triples above. At $d>=4$ keep each $0<=m<=l$ with
$ ceil(frac(k,1+2^(N-1-m)))<=z<=S_d (m). $
Here the lower bound is $2^m p<=z$ with $p$ eliminated. First restricting to $1<=z<=S_d (l)$ leaves $25,9$ pairs for 3821 and $6,8,5$ for 8983, in increasing order of $d>=4$. Compare $z$ with the intervals above. Their lower endpoints for $m=0,dots,10$ are
$ 3821 &: quad 1,1,1,2,4,8,15,30,59,116,225, \
  8983 &: quad 1,1,2,3,5,9,18,35,70,139,273. $
At $d=3,r=52$ we have $B=P_5$. A proper induced subgraph has at most four vertices and is a union of paths, so $t=54,56,60$ are impossible. Put $Q=256q=2^(8-m)z$. At $m=10$ we list just $z$, with $t>=52$ for 3821 and $t>=64$ for 8983.

#block(width: 100%, breakable: false)[
  #align(center, table(columns: (36pt, 19pt, 84pt, 123pt, 173pt), align: center, inset: (x: 2pt, y: 3pt),
    [$k$], [$d$], [$z$, $m=10$], [$(r,t,z)$, $m=9$], [$(r,t,Q)$, $m<=8$],
    [3821], [3], [–], [–], [(50,72,90), (52,52,77)],
    [], [4], [237, 253, 269, 277, 285], [(54,54,149), (54,56,141), (54,60,125)], [(51,128,90), (54,72,77), (54,80,90), (56,56,104)],
    [], [5], [–], [(56,56,125), (56,60,117)], [(56,72,93), (56,80,77), (56,96,90)],
    [8983], [3], [–], [–], [(54,128,92), (60,80,92)],
    [], [4], [279], [(64,80,151)], [(64,96,92)],
    [], [5], [279], [(66,96,151)], [(66,128,92), (68,68,112)],
    [], [6], [–], [(68,68,143)], [(68,96,87), (68,128,92)],
  ))
]

*Using oddness.* Throughout the table $u,v$ are integers by $L_d$ and $u,v>=r$. For $m>=9$ the number $Q$ is nonintegral, so $x y$ is absent. Write $v=2^a b$ with $b$ odd. Comparing denominators in $Q=u+2^(-j)v$ gives
$ j=a+m-8<=d, quad z=2^(m-8)u+b. $
Thus $b equiv z mod 4$ since $u>=r>=54$ forces $u$ even at $m=9$. For 8983 we need $v>=64$ with $b equiv 3 mod 4$. Only $v=96$ qualifies, forcing $m=9,d=j=6$ and $u=(143-3) slash 2=70 in.not L_6$.

For 3821 we need $b equiv 1 mod 4$. At $m=10$ the only $v>=52$ with $a<=2$ are then 52 and 68. The former gives $u>=56>v$ and the latter gives $u$ odd and at least 55, outside $L_4$. At $m=9$ try $v=68,72$ for $d=4$ and $v=66,68,72,80$ for $d=5$. Requiring $u=(z-b) slash 2 in L_d$ and $r<=u<=v$ gives
$ (z,u,v)=(125,54,68), quad (125,60,80), quad (117,56,80). $
The first and last violate $r=u ==> t=v$. The middle one violates $r=t ==> u=v$.

*The last column.* Here $Q<2r$ so again $x y$ is absent and $j>=1$. When $r=t$ we have $u=v$ and $Q=u(1+2^(-j))$. Thus $2^j+1$ must divide $Q$, impossible for $77,104,112$ and $1<=j<=d$. Otherwise $t>=72$, so $v in {72,80,96,128}$. Group these entries by $Q$. For odd $Q$ we have $r>=54$, hence $u$ even. Since $j<=6$, the only odd integers $Q-u=2^(-j)v$ are $3,5,9$. Subtracting these from $77,87,93$ and looking up the results in $L_d$ leaves only $Q=77$ with $u=72,68$.

For $Q=90,92$ we have $u<=80$, so $10<=Q-u<=40$. Repeatedly halving the four possible values of $v$ gives just $10,12,16,18,20,24,32,36,40$ in this range. For $Q=92$ omit $36,40$ since $t>=80$ and $r>=54$. Each difference fixes $j,v$. Subtract from $Q$ and check $u in L_d$, $r<=u<=v$, $t<=v$, $j<=d$ and $r=u ==> t=v$ in each entry. Eight pairs remain, with the triples $(u,j,v)$ given below.

*Reading the remaining pairs.* In the following discussion omit isolated vertices of $B$ from $T,U$. As $x y$ is absent, $d-j$ counts the common neighbours of $x,y$. The omitted vertices adjacent to either of them are therefore forced up to relabelling. Add $d-j-abs(T inter U)$ common neighbours, then leaves to bring the degrees of $x,y$ to $D,d$. Any remaining vertices are isolated in $F$. We must still check which deletions on the nonisolated part of $B$ give the prescribed $t,u,v$.

- $r=50$ gives two disjoint $P_3$. For $t=72$ we must remove a leaf of each to leave two edges. The possibilities for $(u,j,v)$ are $(54,1,72),(72,2,72),(80,3,80)$. No induced subgraph gives 54. The second requires $U=T$, giving at least two common neighbours instead of one. The last needs a $P_3$ in the two edges left by $T$.
- $r=54$ gives three edges or $M$ and $A_3$. With $t=128$ we need $(60,2,128)$, impossible for three edges. In the other graph $T$ cannot use the centre, already of degree three, so covering all edges takes at least four vertices although $d=3$. For $t=72$ the triples are $(68,3,72),(72,4,80)$. There is no $A_4$ and three edges cannot leave a $P_3$. To get 72 on $M$ and $A_3$ one hits $M$ alone or removes two leaves of the star alone. Two such deletions together cannot leave just $P_3$.
  For $t=80$ we get $(80,3,80)$ with $D=7$. Here $T,U$ each remove the same leaf of $A_3$ and hit $M$. Since $d-j=1$, they take opposite ends of $M$.
- $r=56$. For $t=96$ we need $(66,2,96)$, requiring $A_5$ on six vertices, too many. For $t=80$ we get $(72,4,80)$ with $D=6$. Leaving 72 requires four vertices after a deletion, so $B$ is the subdivided star. Call the centre $c$, its neighbouring leaves $a,b$ and the other arm $c,f,e$. The only four vertices giving 72 induce $A_3$, so $U={e}$. To leave $P_3$ both before and after removing $e$, $T$ is ${e,a},{e,f}$ or ${f}$ up to symmetry.
- $r=60$ gives $P_3$ and $M$, with $t=80$. The triples are $(72,2,80),(80,3,96)$. Here $T$ hits only $M$. In the first case $U$ breaks $P_3$, so it cannot survive both deletions. In the second neither breaks it, so $v=80$ instead of 96.
- $r=64$ gives $P_4$ or $C_3$ with $t=96$. The triples are $(68,2,96),(80,3,96)$. Only the second is possible, with $D=9$, since 68 needs five vertices. Leaving $P_3$ rules out the triangle. Label the path $1,2,3,4$ so $U={1}$. Leaving one edge both before and after removing 1 gives $T={1,4},{1,2}$ or ${2}$.

#block(width: 100%, breakable: false)[
  Each resulting graph has one cycle with trees attached. Read these lists around the cycle, allowing rotation and reversal. At entry $a>=0$ attach $a$ leaves. At entry $-a<0$ attach one neighbour and give that neighbour $a$ leaves.
  #align(center, table(columns: (54pt, 52pt, 80pt, 150pt), align: center,
    [$k$], [$r$], [$T$], [Cycle with attachments],
    [3821], [54], [as above], [$(-2,2,0,0,5)$],
    [3821], [56], [${e,a}$], [$(-5,0,1,0,3)$],
    [3821], [56], [${e,f}$], [$(-5,-2,3)$],
    [3821], [56], [${f}$], [$(-2,0,4,0,3)$],
    [8983], [64], [${1,4}$], [$(-8,0,0,0,2)$],
    [8983], [64], [${1,2}$], [$(-8,-1,2)$],
    [8983], [64], [${2}$], [$(-1,0,7,0,2)$],
  ))
]

Here $d-j=1$ throughout. Only $T={f}$ and $T={2}$ require a new common neighbour $g$. For example, $T={f}$ gives the cycle $f,e,x,g,y$. The branch at $f$ consists of $c$ with its two leaves, while $x$ and $y$ have four and three leaves respectively.

Conversely, for $r=54,56,64$ these graphs have 15, 15 and 16 nonisolated vertices respectively. In the same order, substituting their neighbourhoods gives $2^(N-1)p+2^m q$ equal to $3776+45$, $3744+77$ and $8960+23$. Isolated vertices supply the factor $2^i$.

#theorem[
  For every $n>=15$ the number $3821 dot 2^(n-15)$ is in $Gamma(n)$ and not in $T(n)$. If $n>=16$, the same holds for the number $8983 dot 2^(n-16)$, which lies between $2^(n-3)$ and $2^(n-2)$.
] <beyond>
#proof[
  The two graphs at the start of @all-scales give membership in $Gamma(n)$. For membership in $T(n)$ we would need a transitive orientation of one of the seven graphs. On an induced five-cycle every vertex would have to be a source or a sink on the cycle, impossible for odd length. On a triangle the orientation must give a chain. Its middle vertex has a neighbour off the triangle adjacent to neither end. Either direction of that edge violates transitivity. This excludes all seven graphs and proves both assertions by @inclusions. Finally $2^13<8983<2^14$.
]

The programs `order_search.cpp` and `order_search_second.cpp` confirm both exclusions by searching systems directly, using the first and second bounds of @rest respectively. Lean checks @beyond by separate searches in #comparison("CliqueTopologySmall", public: true) and #comparison("CliqueTopologySearch", public: true). The seven-graph calculation is independent of these searches.

#proof(of: [@differ])[
  The first claim is in @up-to-15 and the second in @beyond.
]

As a test, both programs were run with $n_0=13$ for all 3584 odd $k_0$ from 1025 to 8191. They gave the same answers. By @scales the least $i$ with $2^i k_0 in T(13+i)$ can be read off from the systems that they find. It is 0 exactly for the elements $k_0$ of $T(13)$, which are known from the enumeration in @small-sets. For $k_0=1383$ and $k_0=1479$ it is 1, and both $2 dot 1383$ and $2 dot 1479$ are in $T_0(14)$ by that enumeration. For all other $k_0$ there is no system.

A second test does not use systems. With $theta=3821 slash 2^15$ the program `exact_sets.cpp` finds the elements of $T_0(n)$ from $theta 2^n$ on for all $n<=20$, in less than three minutes. They agree with @beyond for $n<=20$ and with the first test for $13+i<=20$.

== Counting the exceptions <tail-proof>

We prove @tail-law. Keep $d,N,R,alpha$ and $epsilon$ as in its statement.

*Upper bounds.* Take a graph on at most $n$ vertices with at least $alpha 2^n$ cliques. In the notation of @erdos, $w<=3(d+1)$. Call an exterior vertex expensive if it misses more than $d+r$ members of the largest clique $C$, where $r$ is a fixed integer with $2^(-r-1)<epsilon$. Terms involving expensive vertices total less than $epsilon 2^(n-d)$ by @carry. Deleting these vertices leaves more than $(3 slash 4)2^(n-d)$ cliques, so there were at most $d$ expensive vertices.

With at most $d-1$ expensive vertices we obtain at most
#eq[$ 2^(O_epsilon (d^3)) binom(n+N slash 2,N slash 2)<=2^((N slash 2)R+O_epsilon (N)) $] <few-expensive>
counts. Indeed record the graph on the exterior vertices and which are expensive. At most $3(d+1)(d+r)$ core vertices are missed by at least one of the other exterior vertices. For these list the entire exterior neighbourhoods, without names for the core vertices. The two lists together take $O_epsilon (d^3)$ bits. For the rest we need only a histogram of neighbourhoods among the expensive vertices. There are at most $N slash 2$ entries with sum at most $n$, giving the binomial bound by adding a slack entry. This information suffices by @erdos. Use $binom(a,b)<=(e a slash b)^b$ and $d^3=O(N)$.

With $d$ expensive vertices the graph left by deleting them must be complete on $m=n-d$ vertices. A missing edge would leave at most $(3 slash 4)2^m$ cliques, and a missing vertex at most $2^(m-1)$. Thus $abs(C)=m$ and the exterior consists of the $d$ expensive vertices. Its cliques give at most $N-1$ exponents besides the fixed term $2^m$ in @erdos. If the exterior is itself a clique we have an incomparability graph of an order of height at most two. Simply put the missed core vertices below each exterior vertex. Otherwise at least one pair is forbidden and the bound on the number of exponents besides the fixed one drops to $3 N slash 4-1$.

For either bound $b$ the number of multisets of at most $b$ exponents from 0 through $m$ is $binom(m+1+b,b)<=2^(b R+O(N))$. Together with @few-expensive this proves both upper bounds, even if we count as exceptions all values missed by orders of height at most two.

For fixed $d$ the two upper bounds also follow from Zha's projection lemma #cited("Zha")[Lemma 5, pp. 5–6]. In the graph of forbidden pairs on $n$ vertices a uniform random subset is independent with probability at least $c=(3 slash 4+epsilon)2^(-d)$. By the lemma there is a set $V$ of bounded size such that a uniform random subset of $V$ contains none of the intersections $e inter V$ with probability at least $c$, where $e$ runs through the forbidden pairs. Thus every pair meets $V$, and the $t$ points of $V$ with neighbours outside it must all be absent for this event to occur. Hence $t<=d$. If $t<d$, record the graph on $V$ and the multiplicities of the $2^t$ possible neighbourhoods of vertices outside $V$ as in @histogram. Their sum is $n-abs(V)$, giving $O_(d,epsilon)(n^(2^t-1))$ counts. If $t=d$, any forbidden pair avoiding those $d$ points would reduce the probability to at most $(3 slash 4)2^(-d)$. Deleting them therefore leaves a clique in the original graph, and the preceding count by exponents applies.

== Recovering the exponents <tail-encoding>

Let $h>=0$ be an integer, $q=2^h$ and $[h]={0,dots,h-1}$, empty for $h=0$. Let $cal(F)$ be a family of at most six sets with $emptyset in cal(F)$. We will make a count with one sum of powers of two for each $S in cal(F)$. Within such a sum we must recover the labels of the powers even though addition may have introduced carries.

Fix an integer $B>=4$. For $U in cal(F)$ and $J subset.eq [h]$ choose integers $0<=c_(U J)<B$, fixing only $c_(emptyset [h])=0$. Given nonnegative integer offsets $u_i$ for $i in [h]$, put
#eq[$ e_(S A)=sum_(i in A) u_i+sum_(U in cal(F), U supset.eq S) sum_(J subset.eq A) c_(U J)
    quad (A subset.eq [h]). $] <tail-sums>
Write $Z_S=sum_(A subset.eq [h]) 2^(e_(S A))$, omitting the term $A=[h]$ in the row $S=emptyset$.

#lemma[
  There are offsets with $sum_i u_i<=4096 B q$ giving at least
  $ B^(abs(cal(F)) q-1) 2^(-O(q)) $
  different tuples $(Z_S)$. We may require that $1$ plus the number of binary ones of $Z_emptyset$ exceeds $q slash 2$.
] <tail-words>
#proof[
  Take the $u_i$ independently uniform among the integers from 0 through $low(1024 B q (3 slash 4)^i)$. Their sum has the stated bound. Fix the data. In one row call two terms close if their exponents differ by less than $B$. If $i$ is the first index distinguishing $A$ and $A'$, condition on every offset but $u_i$. The difference is a constant plus or minus $u_i$, so the probability of closeness is at most $(4 slash 3)^i slash (512 q)$. There are at most $q^2 slash 2^(i+2)$ unordered pairs first differing at $i$. The expected number of close pairs over all rows is at most
  $ 6 sum_(i>=0) frac(q^2,2^(i+2)) frac((4 slash 3)^i,512 q) < q slash 64. $
  By Markov's inequality and averaging over the tables, we can fix offsets for which at least half the tables have at most $q slash 32$ close pairs. Retain just those tables.

  Combine equal powers in each row until only the binary ones remain, making each sum the parent of its two summands. Read the roots in increasing order of exponent, known from $Z_S$. At each node read one bit, 0 for a leaf and 1 to read two children recursively, each with exponent one less. This recovers the multiset of leaf exponents. With $s$ terms and $j$ roots there were $s-j$ additions, so we read $2s-j<2q$ bits per row, zero for an empty row.

  Read $(S,A)$ by decreasing $abs(S)$, then increasing $abs(A)$, with a fixed order for ties. Only $c_(S A)$ remains unknown in @tail-sums, so the exponent lies in a known interval of $B$ integers. Sort the remaining occurrences in this interval in increasing order. Record a 1 for each smaller entry and a 0 for the first copy of the required exponent. Remove that copy and subtract the known sum to obtain $c_(S A)$.

  Each 1 counts a later term close to the present one, so each pair is counted at most once. Thus the ranks cost at most $6q+q slash 32$ bits in all. Including the trees and padding to $19q$ bits gives at most $2^(19q)$ retained tables per tuple, proving the bound.

  At most $q slash 16$ terms are in close pairs. In any tree with $s>=2$ leaves, their exponents lie from the root exponent minus $s-1$ through the root exponent minus one by @powers. The leaves outside close pairs have exponents separated by at least four places. There are at most $ceil((s-1) slash 4)<=s slash 2$ of these in the tree. Thus at most $q slash 8$ terms belong to trees with more than one leaf. In the empty row at least $q-1-q slash 8$ terms survive alone, as required.
]

== A graph with one forbidden exterior pair <tail-graph>

Assume $n slash N$ is sufficiently large. Take $m=n-d$, $ell=low(m slash 100)$ and $B=low(ell slash (20000 N))$, so $B>=4$ and $log_2 B=R-O(1)$. We use @tail-words twice. Write $P=sum_i u_i$ and reserve $D=6 B q$ core vertices for data. In both applications $q<=N$, so
$ P+D+N<ell slash 2. $

*All counts.* Take $h=d$ and $cal(F)={emptyset}$. Use a core clique on $m$ vertices and an exterior clique on $[h]$. For each $i$ take a disjoint group of $u_i$ core vertices missed only by $i$. In the reserve use $c_(emptyset J)$ vertices missed by exactly $J$. All remaining core vertices miss the entire exterior. A nonempty exterior subset with complement $A$ has $e_(emptyset A)$ common core neighbours. Hence the count is $2^m+Z_emptyset$. These are antichain counts for orders of height at most two, giving the lower bound for all clique counts.

*Exceptions.* Take $h=d-3$. Use as exterior a clique on $[h]$ and a path $x,y,z$, with every edge between the two parts. Take $cal(F)$ to be the six cliques of the path. Use the following disjoint parts of a core clique of size $m$.
- On $94 ell$ vertices let $y$ see $50 ell$ of them. Let $x$ see $46 ell$ of these and $28 ell$ outside them. Let $z$ see $10 ell$ of the $50 ell$ and all $44 ell$ outside them. Every member of $[h]$ sees all $94 ell$ vertices.
- Use $P$ core vertices in groups as in the first construction, with the new values of $h$ and $u_i$. All three path vertices see these vertices.
- In the reserve use $c_(U J)$ vertices seeing exactly $U$ on the path and exactly $[h] without J$ in $[h]$. Unused vertices of the reserve see no exterior vertex.
- All remaining core vertices see exactly $[h]$ in the exterior.

Write $a_S$ for the number of common neighbours in the first part for a nonempty path clique $S$, using the vertices as subscripts. Thus
$ (a_x,a_z,a_y,a_(x y),a_(y z))=(74,54,50,46,10)ell. $
Set $a_emptyset=m-P-D$. An exterior clique meeting the path in $S$ and $[h]$ in the complement of $A$ has $a_S+e_(S A)$ common core neighbours, except for the empty clique which has $m$. Thus the count is
#eq[$ 2^m+sum_(S in cal(F)) 2^(a_S) Z_S. $] <six-rows>
Each $Z_S$ uses only places 0 through $P+D+h<ell slash 2$. Also the exponents in $Z_emptyset$ are at most $P+D-q$ since the reserve has at least $q$ unused vertices. Thus $2^(a_emptyset) Z_emptyset<=q 2^(m-q)<2^m$. The six sums occupy disjoint ranges and the count recovers all six $Z_S$. Retain only tuples with the extra property of @tail-words, so the top range including $2^m$ has more than $q slash 2$ ones. When $d=3$ we have $h=0$, $q=1$ and $Z_emptyset=0$. The lemma gives at least
$ 2^((6q-1)R-O(q)) $
different counts, with $6q=3 N slash 4$.

== Three exterior points in an order <tail-order>

Suppose an order with a largest antichain $C$ of size $m$ and $d$ exterior points has one of the retained counts in @six-rows. Write $M(A)=C without N(A)$ for the core points seen by every member of an exterior antichain $A$, and $b(A)=abs(M(A))$. As in @by-antichains we sum at most $N$ powers $2^(b(A))$. Consider the six bands of radius $ell$ about
$ m, quad 74 ell, quad 54 ell, quad 50 ell, quad 46 ell, quad 10 ell. $
In @six-rows the top ones lie from $m-P-D$ to $m$, including $m$. Each lower row is positive with ones from $a_S$ to $a_S+P+D+h$. Group the powers of the order by their final ones as in @tail-words. Each exponent is at most $N-1$ places below its final one by @powers. Since $h<=N$ and $P+D+N<ell slash 2$, each group lies in the band of its final one and every band is used.

*Three points.* Let $U$ be the exterior points whose singleton terms are in the top band. Adding one of them to an antichain lowers the exponent by at most $ell$, too little to cross a gap of at least $2ell$. Thus the antichains in $U$ give terms in the top band. Any other exterior point forces a lower band. The top band has at most $2^(abs(U))$ terms and more than $q slash 2=2^(h-1)$ ones by @tail-words, so $abs(U)>=h$.

Delete the members of $U$ from each antichain one at a time. At each step the exponent increases by at most $ell$ and stays in its band. Thus the five lower bands require five distinct nonempty antichains on at most $d-h=3$ remaining points. There must be three points. Two comparable pairs would leave only the three singletons and at most one pair.

Two sets of size at least $45ell$ inside a set of size at most $75ell$ intersect in at least $15ell$ points, above the bottom band. We use this twice.

*One comparable pair.* There would be exactly five nonempty antichains on the three points, one for each band below the top. The singletons are in distinct middle bands since each occurs in an incomparable pair with smaller exponent. An incomparable pair on opposite sides of $C$ must miss disjoint sets by @sides-rules. Its exponent would be the sum of its singleton exponents minus $m$. Without the band at $74ell$ this gives at most $(55+51-100)ell<9ell$. With it we get at least $(73+45-100)ell-99>11ell$ and at most $(75+55-100)ell<45ell$, also impossible. The two incomparable pairs connect the three points, so all three are on one side.

By @sides-rules label the comparable pair $v,w$ so that $M({w}) subset.eq M({v})$, and let $t$ be the third point. Then $M({w,t})$ has least size, in the bottom band. Yet it is the intersection of $M({w})$ and $M({v,t})$, two sets of middle sizes inside $M({v})$.

*No comparable pair.* The triple has least exponent, in the bottom band. At most one pair can be in a middle band. Indeed two such pairs share a point, so their visible sets lie inside that point's visible set and intersect in the visible set of the triple, again impossible.

Thus the three singletons and one pair give the four middle bands, each once. The largest is a singleton since a pair has exponent at most that of either member. Take this singleton and another with which it forms a bottom-band pair. Their visible sets have union of size at least $(73+45-11)ell=107ell>m$.

#proof(of: [@tail-law, conclusion])[
  Each retained count of @six-rows in $T(n)$ must come from an order on at most $n$ points by @inclusions. The upper bound argument and @tail-order leave only the counts of @few-expensive. Since $3 N slash 4-1-N slash 2>=N slash 8$ for $N>=8$, these account for less than half the constructed counts once $n slash N$ is sufficiently large in terms of $epsilon$. This proves the lower bound for exceptions, even if we also discard all counts realizable by graphs on fewer than $n$ vertices. The upper bounds show that the proportion missed by orders of height at most two tends to zero when $n slash N$ tends to infinity.

  To cover bounded $n slash N$, choose a fixed large integer $C$ so the lower bound just proved gives a logarithm at least $N$ for exceptions whenever $R>=C$ at threshold $2^(-d)$. For $R<C$ and sufficiently large $n$, use $d-C>=3$ at threshold $2^(C-d)$. This gives a logarithm at least $N slash 2^C$. Together with the large-$R$ estimates this gives order $N(1+R)$ throughout. For bounded $R$ both logarithms and both main terms are $O(N)$, giving the stated additive errors too.
]

== The change at three quarters <lower-thresholds-proof>

#proof(of: [@lower-thresholds])[
  *Upper bounds.* Use the cutoff in @tail-proof with $epsilon>0$ so small that $2^d alpha>1 slash 2+2 epsilon$. With at most $d-1$ expensive vertices @few-expensive still gives $O(n^(N slash 2))$ possibilities. Otherwise deleting the expensive vertices leaves more than $(1 slash 2+epsilon)2^(n-d)$ cliques. So there were exactly $d$ such vertices and the graph had $n$ vertices. Write $E$ for the set deleted.

  The forbidden pairs on the remaining $n-d$ vertices form disjoint stars and isolated vertices. Jou #cited("Jou")[Lemma 2.1 and Theorem 2.2, p. 2013] gives the full classification above one half. Li #cited("Li")[Lemma 2.3 and Table 1, pp. 6–7] goes down to a strict cutoff of $25 slash 64$ for comparability graphs. His proof also applies to general graphs. Here we need only the star structure. Indeed a triangle or a path on four vertices would already exclude half the subsets, and a connected graph without either is a star or an isolated vertex. The number of vertices in the stars is bounded in terms of $alpha,d$. Each star with $j>=1$ leaves contributes a factor $1 slash 2+2^(-j-1)<=3 slash 4$ to the fraction of subsets that are cliques, and the product exceeds $1 slash 2+epsilon$.

  Say that adjacent vertices see each other. Call the isolated vertices of this forbidden-pair graph free. For $A subset.eq E$ let $z_A$ count the free vertices seeing exactly $A$ in $E$. These $N$ entries with fixed sum, the stars with their neighbourhoods in $E$ and the graph on $E$ give $O(n^(N-1))$ possible counts. If $E$ is not a clique, there are only $O(n^(3 N slash 4-1))$ counts. For each nonempty clique $S$ of $E$ we need only
  $ e_S=sum_(A supset.eq S) z_A, $
  since its contribution is $2^(e_S)$ times the number of choices on the stars.

  Suppose $E$ is a clique. For a star with centre seeing $B subset.eq E$ and a leaf seeing $A subset.eq E$, change the leaf to see $A inter B$. At the same time change a free vertex seeing $A inter B$ to see $A$. This preserves the count for each $S subset.eq E$. If $S subset.eq B$ neither change affects availability. Otherwise the centre is unavailable and the leaf and free vertex simply exchange roles. Do this for every leaf using distinct free vertices.

  Finally exchange each centre’s neighbourhood in $E$ with that of another free vertex seeing all of $E$. Whenever this changes availability no leaf of that star is available, so again the count is unchanged. Now the centres and $E$ together form a clique, as do all other vertices together. Put each member of the first clique above the members of the second it misses. This gives an order of height at most two with the same count. The exchanges can fail only if some $z_A$ is less than the bounded number of vertices in the stars. This gives $O(n^(N-2))$ counts, proving the upper bounds. The lower bound for all counts follows from @tail-law at $2^(-d)$.

  *One forbidden pair.* Take $E$ a clique on $d$ vertices and leave just one forbidden pair outside $E$. Its ends see $U,V subset.eq E$. In addition to the fixed term $3 dot 2^(n-d-2)$ each nonempty $S subset.eq E$ contributes
  $ (1+bold(1)_(S subset.eq U)+bold(1)_(S subset.eq V))2^(e_S). $
  Call a nonempty $S$ marked when $S subset.eq U inter V$. Write its contribution as $3 dot 2^(r_S)$ if marked and $2^(r_S)$ otherwise. Thus $r_S=e_S+1$ when exactly one end sees all of $S$, and $r_S=e_S$ otherwise.

  Take $E=P union {x,y}$ with $abs(P)=d-2$, and let $U=P union {x}$ and $V=P union {y}$. Set $z_P=0$. Then
  #eq[$ r_P-r_U-r_V+r_E=z_P-2=-2. $] <four-exponents>
  Choose the other entries so that $r_E,r_U,r_V$ in this order are the three smallest unmarked exponents. Put $H=3(d+1)(d+3)$. Require all $r_S<n slash 3$, separated from each other by more than $H+d$.

  There are $Theta(n^(N-2))$ choices. For example put $t=n slash (100 N)$. For $E,U,V$ choose the entries in $[t,2t),[2t,3t),[4t,5t)$ respectively, and for every other nonempty set except $P$ in $[6t,7t)$. Fill the rest with $z_emptyset$. Every unmarked set besides $E,U,V$ lacks a member $p$ of $P$ and so receives at least $z_(E without {p})$ in addition to $z_E$. Each forbidden near equality costs only $O(n^(N-3))$ choices since for two distinct sets a vertex $i$ distinguishing them gives coefficient $plus.minus 1$ at $z_(E without {i})$ in the difference. The count recovers the marked and unmarked exponents as pairs of consecutive ones and single ones. Given their labels we recover every $e_S$, hence all entries by descending inclusion. There are only boundedly many labellings.

  *Why an order fails.* Suppose an order on at most $n$ points gives such a count. Call an exterior point expensive if it misses more than $d+2$ members of a largest antichain. Here a point sees those incomparable to it. By @carry, deleting all expensive points removes at most $2^(n-d-3)$ antichains, leaving more than $(5 slash 8)2^(n-d)$. So at most $d$ points were deleted.

  The remaining order has at most $H$ nonisolated points. Indeed by @by-antichains there were at most $3(d+1)$ exterior points, and each one left misses at most $d+2$ core points. Hence each antichain of expensive points contributes $c dot 2^e$ for some $1<=c<=2^H$, where $e$ counts the available isolated points.

  A binary one at place $j$ requires some such contribution with $j-H-d<=e<=j$. Higher terms do not affect it and the at most $2^d$ lower terms would sum to less than $2^j$. The lowest ones of our $N$ groups, including the fixed term, are separated by more than $H+d$ places. Thus all $d$ expensive points are present and incomparable, with one contribution per group.

  The remaining order must have $n-d$ points and exactly one comparable pair. Two pairs would leave at most $(5 slash 8)2^(n-d)$ antichains, and no pair would give $2^(n-d)$, exceeding our count. Indeed the constructed count is $3 dot 2^(n-d-2)+O_d (2^(n slash 3))$. Thus we again have the formula for one forbidden pair. Every contribution is one or two consecutive powers. Their starting places are separated by more than two places, by applying the same digit argument with $2$ in place of $H$ to the first one in each group. So no powers merge and the marked and unmarked lists are unchanged.

  Write $E$ for the $d$ deleted points in this representation. Each sees fewer than $n slash 3$ free points. So any two miss a common free point and must be on the same side of the free points they miss. Reverse the order so they lie above. None can lie below either end of the forbidden pair, since that would make a free point comparable to an end. Thus the sets of points in $E$ seen by the ends are nested by transitivity.

  Denote the smaller by $P'$ and the larger by $Q'$. There are $2^(d-2)-1$ marked groups, so $abs(P')=d-2$. Write $U',V'$ for its two immediate supersets in $E$. In this representation
  $ r_(P')-r_(U')-r_(V')+r_E>=z_(P')-1>=-1, $
  since the terms increased by one are those for subsets of $Q'$ that are not subsets of $P'$. Yet $r_(P')$ is the least marked exponent and $r_E$ the least unmarked one by inclusion. The other two are distinct unmarked exponents above $r_E$. Hence the left side is at most the value $-2$ in @four-exponents, a contradiction.
]

== The last missing counts <two-exterior>

Write $A(F)$ for the number of independent sets of the graph $F$ of forbidden pairs, and $p(F)=2^(-abs(V(F)))A(F)$ as in @all-scales. Say a point _sees_ another if their pair is allowed. To give an order it suffices to orient the forbidden pairs transitively. The #release-file("scripts/clique_counts/high_tail.py")[program `high_tail.py`] reproduces the finite calculations below.

#lemma[
  If deleting two vertices $x,y$ leaves a graph $K$ with $p(K)>17 slash 32$, then $A(F)$ is the number of antichains of an order on the same number of points.
] <short-remainder>
#proof[
  As in @lower-thresholds-proof the nonisolated part $J$ of $K$ is empty, a star on $t=1,2,3$ leaves or two disjoint edges. Group the last possibility with $t=3$, since in both cases there are nine choices on four vertices. The empty case is direct. If $x y$ is allowed put both above their misses. Otherwise put $x<y$, with $x$ below its misses and $y$ above its misses in $K$.

  Call the isolated vertices of $K$ free. Write $z,a,b,w$ for their numbers seen by neither, just $x$, just $y$ and both. For sets $U,V$ in $J$ seen by $x,y$ respectively, put
  $ X=A(J[U]), quad Y=A(J[V]), quad Z=A(J[U inter V]), $
  taking $Z=0$ if $x y$ is forbidden. Besides the fixed term $A(K)$ the count has the three terms
  $ X 2^(a+w), quad Y 2^(b+w), quad Z 2^w. $
  For $Z=0$ we may nest the two sets seen among the free points, keeping their sizes. Exchange labels so $a>=b$. Remove the $w$ points seen by both, to be restored as isolated points. Thus $b=0$ if $Z=0$.

  Reserve one point of each remaining nonempty type. For the moment use only the reserved points, so $a,b,z$ are zero or one. Record the sum of the three terms and also the first term if $a=1$ and the second if $b=1$. The latter terms are the ones that double each time we restore a point of that type. Restoring a point of type $z$ changes only the fixed term.

  Try both choices for $x y$ and all $U,V$, using either $J$ at $t=3$. The following table counts distinct records. The entry applies for each $z=0,1$.
  $ mat(delim: #none, t, (a,b)=(0,0), (1,0), (1,1);
    1, 7,14,10; 2,13,35,31; 3,22,87,88) $
  All records occur for orders, by the following finite check. Repeat the same loops for the order, now assigning each reserved point any of the four types. Compute the record using the new terms, retaining the same positions in the record as before. Try both directions for each edge of $J$ and of $x y$ if present. Put each of $x,y$ above or below all its misses in $K$, independently. Keep the record if every directed path of length two has its shortcut and the same test passes upon adding one point of each original nonempty type separately. Subtracting the kept records from each required list leaves the empty set. This suffices for any multiplicities. A directed path of length two cannot have two free endpoints since each of $x,y$ is entirely above or entirely below its misses in $K$.

  We will use one more case of the same check. With four leaves, $x y$ forbidden and each of $x,y$ missing at least one free point, nesting gives $b=0$ and $z>=1$. The required lists at $z=1$ have 26 and 81 entries for $a=0,1$. Both are covered using the four-leaf star again, still trying both choices for $x y$ in the order.
]

#proof(of: [@last-misses])[
  *Removing one vertex.* Equality at the lower endpoint is possible only for $n>=8$. A four-point chain and a four-point order with two points below two, in disjoint union, give $5 dot 7=35$ antichains. Add isolated points as needed.

  Take $p(F)>35 slash 256$. Remove all isolated vertices, writing $F$ again for the graph left on $m$ points. Each removed point contributes a factor two. For $m<=15$ the result follows from @up-to-15 and the trivial empty case, since $3821 slash 2^15<35 slash 256$. Suppose $m>=16$. Delete a vertex $x$ of maximum degree $D$, and let $H$ be the nonisolated part of what remains. Write $h=abs(V(H))$, $d$ for its maximum degree, taken as zero if empty, and $U$ for the vertices of $H$ seen by $x$. Every point isolated by this deletion was a leaf at $x$. Thus
  $ D=m-1-abs(U), quad A(F)=2^(m-1-h) A(H)+A(H[U]). $

  By the table of $S_d$ in @all-scales, $D>=5$ since $7803 slash 2^16<35 slash 256$. If $d>=8$, deleting a vertex of degree $d$ after $x$ gives
  $ p(K)>=4 p(F)-2^(1-D)-2^(-d)>17 slash 32. $
  Then @short-remainder applies. Also $p(K)>=9 slash 16$ by the list in that lemma, so $p(F)>=9 slash 64>lambda_16$.

  *The short list.* For $d<=7$ the deletion identity of @all-scales gives
  $ 128 p(H)>35-128 dot 2^(-max(5,d)). $
  Enumerate graphs without isolates having maximum degree $d$ and satisfying this inequality. To do so let $L(c,e)$ list graphs without isolates with $128p>c$ and maximum degree at most $e$, starting at the displayed cutoff with $e=max(d,2)$. Keep only degree exactly $d$ at the end.

  Take an empty list for $c>=128$. For $e=2$ try multisets of at most four paths on two through seven vertices or cycles on three through six vertices, including the empty multiset. Indeed five edges in separate components, an eight-vertex path or a seven-cycle already gives $128 p<=31$. Otherwise start with $L(c,e-1)$. For each graph in $L(2c-128 dot 2^(-e),e)$ choose any subset of at most $e$ vertices of degree below $e$. Add a vertex joined to that subset and give it new leaves to bring its degree up to $e$. Always enforce the requested cutoff. The recursion terminates since $c>=31$ and $e>=3$ in this step. Deleting a maximum-degree vertex shows completeness, since the points it isolates were precisely the new leaves.

  For each $H$ try all $U subset.eq V(H)$. Let $m_0$ be the least $m>=16$ for which $D=m-1-abs(U)$ is at least five and at least every degree in $H$ after increasing the degree of each point outside $U$ by one. The table gives the number of graphs with repetitions, largest $h$, number of transitive orientations in total and number of choices of $(H,U)$ passing
  $ r=2^14 p(H), quad B=A(H[U]), quad r+B 2^(15-m_0)>4480. $
  Here $h<=14$, so $r$ is integral. The last test is necessary since $A(F)=r 2^(m-15)+B$ and $4480 slash 2^15=35 slash 256$.
  #align(center, table(columns: (auto,) * 9, align: center, inset: (x: 4pt, y: 2pt),
    [$d$],[0],[1],[2],[3],[4],[5],[6],[7],
    [Graphs],[1],[4],[31],[238],[156],[164],[205],[77],
    [Largest $h$],[0],[8],[9],[9],[10],[12],[14],[13],
    [Orientations],[1],[30],[212],[814],[460],[470],[474],[210],
    [Passing],[1],[340],[1712],[8576],[13728],[28880],[37854],[51364],
  ))

  *Using an up-set.* For every listed graph $H'$ and every transitive orientation try every up-set $U'$. Tabulate $(r',B',h')$ as above, without applying the last test. For each passing choice seek
  $ r'=r, quad B=2^q B', quad q>=0, quad h'+q<m_0. $
  Indeed, add $m-1-h'$ isolated points to $H'$ and include $q$ of them in the up-set. Put $x$ above the complement and incomparable to the up-set. This gives the required count on $m$ points for every $m>=m_0$.

  There are 5657 distinct triples $(r',B',h')$ in the up-set table and 2292 distinct passing triples $(r,B,m_0)$. The search fails exactly for
  $ (4432,132,16), quad (4448,66,16), quad (4480,23,16). $
  For these finite tests try all edge directions and require all two-step shortcuts. A set is an up-set when no edge points out of it. Count independent sets on a subset by deleting one point and adding the count after also deleting its neighbours, starting with one on the empty set.

  Only $m=16$ works in the first two cases. The first count is $8996=2(17 dot 33 dot 8+10)$. Take disjoint stars of four and five leaves with centres above the leaves, and three isolated points. Put a new point above all four leaves of the first star, three of the second and the isolated points. The first centre and the remaining two-leaf star give $2 dot 5$ choices with the new point. The second count is $8962=2(35 dot 128+1)$. Put two points above five, add seven isolated points and then a point above all fourteen. In both constructions one more isolated point supplies the outer factor two.

  *Exactly the exceptions.* The last triple gives $lambda_m 2^m$ for every $m>=16$. For a graph giving this count take a path $a,b,c,d$, two isolated points $e,f$ and a point joined to $c,d,e,f$. This gives $8 dot 4+3=35$ independent sets and deleting $d$ leaves $5 dot 4+3=23$. Add $x$ joined to $d$ and to $m-8$ new leaves. Add $n-m$ isolates for the count on $n$ points.

  Conversely suppose an order on $n$ points gives $lambda_j 2^n$ for $16<=j<=n$. After removing isolates we have $m>=j$ since $lambda_j$ has reduced denominator $2^j$. We have already excluded $d>=8$. From
  $ (r-4480)2^(m-15)+B=23 dot 2^(m-j) $
  we have $B=2^(m-j)(23-(r-4480)2^(j-15))$. The parentheses are odd. Thus the odd part $b$ of $B$ satisfies $23-b=(r-4480)2^(j-15)$. Checking all $(H,U)$ in the same list gives only $(r,B)=(4480,23)$. For $r!=4480$ just test whether $(23-b) slash (r-4480)$ is a power of two at least two. Since $m-1>h$, the vertex $x$ has a leaf, forcing $x$ above all its neighbours or below all. Reverse if necessary to put it above. Thus $U$ is an up-set of the induced order on $H$, contrary to the failed search for $(4480,23,16)$ with $q=0$.

  An order on $n-delta$ points with the same count would have probability $2^delta lambda_j$. For $delta>=3$ this exceeds one. For $delta=2$ it is strictly between $17 slash 32$ and $9 slash 16$, impossible by the list of stars. For $delta=1$ a degree of at least seven would on deletion give probability between $4 lambda_j-2^(-7)$ and $4 lambda_j$, in that same gap. With maximum degree at most six the nonisolated part is in our list of graphs $H$, hence has at most fourteen points, contradicting the denominator $2^(j-1)$. This proves both claims by @inclusions.
]

#proof(of: [@two-thresholds])[
  The upper bounds in @lower-thresholds-proof work for $d=2$ and give $O(n^3)$ counts with $O(n^2)$ missed. For the cubic lower bound put two adjacent vertices outside a clique and give them $u,v$ neighbours there with $w$ common neighbours. Taking $0<w<u<v<n slash 3$, the count $2^(n-2)+2^u+2^v+2^w$ determines all three choices.

  For $alpha>17 slash 128$ all but $O(n)$ counts occur for orders. In the notation of the previous proof, if $d$ is large enough in terms of $alpha$ then $4 alpha-3 dot 2^(-d)>17 slash 32$ and @short-remainder applies. Otherwise $h$ is bounded since $p(H)>=alpha$ and a matching of size $l$ gives $p(H)<=(3 slash 4)^l$. The endpoints of a maximal matching meet all edges. They and their neighbours include all $h$ points, so $h<=2l(d+1)$. Thus $H,U$ have boundedly many possibilities and there are at most $n+1$ choices for $m$. Now @last-misses gives both estimates above $17 slash 128$.

  *Four leaves.* Take $alpha=17 slash 128$. We may ignore $d<16$ at a cost of $O(n)$ counts. Deleting $x$ and then a maximum-degree vertex $y$ leaves $p(K)>=4 alpha-3 dot 2^(-16)>33 slash 64$. By @short-remainder the only case left is a four-leaf star and $f$ free vertices. Each of $x,y$ misses at least ten free vertices, so by the last check of that lemma we may assume $x,y$ see each other. None of the free vertices sees both since we removed all isolates.

  If both see the centre or neither sees it, put both above all their misses, with the centre above the leaves in the first case and below them in the second. Otherwise label so $x$ sees the centre and $i$ leaves, $y$ just $j$ leaves, with $l$ common leaves. Write $a,b$ for the numbers of free vertices seen by $x,y$ respectively and $g=f-a-b$. The terms beyond $17 dot 2^f$ are
  $ (2^i+1)2^a, quad 2^v, quad 2^l, quad
     v=b+j, quad s=a+v-l-f=j-l-g<=4-i. $
  If $i=4$ put the centre below the leaves and both points above their misses. If $s=4-i$, then $g=0$ and $y$ sees every leaf missed by $x$. Put the centre above the leaves, $x$ above its misses and $y$ below its misses.

  In the following constructions keep $x,y$ incomparable and above their misses. For $i=0$ and $s<4$ put the centre below the leaves and let both miss it. Give $x,y$ disjoint visible sets of sizes $a+1,v$ among the $f+4$ other points, possible since $a+1+v=f+s+1$.

  For $0<i<4$ and $s<=0$ put the centre above the leaves. If $a>=l$ keep the star choices of $x$ and let $y$ see nothing on the star. Give them $a,v$ visible free points with $l$ common. If $a=l-1$ let $y$ see just the centre and use $a,v-1,l-1$ instead. Both unions have size $f+s$. If $a<=l-2$ the first and third terms together give $9,13,17$ or $26$. For $9,17$ let both see nothing on the star and give them disjoint visible free sets of sizes $3,v$ or $4,v$, respectively. For $13 dot 2^e$, $e=0,1$, let $x$ see the centre and one leaf and $y$ see nothing on the star. Use free sizes $2+e,v,e$. All these choices fit since $v<=f-6$.

  *Three families.* This leaves exactly $(i,s)=(1,1),(1,2),(2,1)$. Put $u=a-l$, $V=v-l$ and restore all isolated vertices. The count is
  #eq[$ 17 dot 2^(n-7)+2^w ((2^i+1)2^u+2^V+1), quad w=n-7-u-V+s. $] <three-families>
  Since $u,V>=-4$ and $w>=0$, each family gives at most $n^2 slash 2+O(n)$ counts.

  Conversely take $u,V>200$, $abs(u-V)>200$ and $w>=0$. Use $w$ isolates, $a=u$, $b=V-s$, $g=0$ and let $y$ see just $s$ leaves missed by $x$ on the star. This gives @three-families above the threshold. The four groups of binary ones start at $w,u+w,V+w,n-7$, with all gaps greater than 190. The two ones at distance $i$ single out $u+w$. Thus shapes and positions recover $i,u,V,w$ and hence $s$. Thus the three families give $(3 slash 2)n^2+O(n)$ distinct counts.

  In any order on at most $n$ points with this count, delete exterior points missing more than seven points of a largest antichain. By @carry this removes at most $2^(n-8)$ antichains, leaving more than $(33 slash 64)2^(n-2)$. Hence at most two points were deleted. The digit argument of @lower-thresholds-proof with the bound $3 dot 3 dot 8$ on nonisolated points forces two incomparable deleted points and one contribution per group. The remaining $n-2$ points have antichain fraction above $33 slash 64$ and below $9 slash 16$ by the gaps. Thus their comparable pairs are exactly a four-leaf star. The contributions have factors at most 17, so we can again read the separated groups without carries.

  In this order write $a',b',c'$ for the numbers of free points seen by the two deleted points and by both, $X,Y,Z$ for their factors on the star, and $g'=n-7-a'-b'+c'$. The pair gives the smallest contribution by inclusion, hence $Z 2^(c')=2^w$. Label so $X 2^(a')=(2^i+1)2^(u+w)$. Thus $x$ sees the centre and $i$ leaves, $a'=u+w$, and $y$ either sees the centre alone or misses it. We have
  $ s=(u+w)+(V+w)-w-(n-7)=log_2(Y slash Z)-g'. $
  So $y$ misses the centre and sees at least one leaf missed by $x$.

  Both miss free points. Reverse so $x$ lies above its missed free points, hence also above its missed leaves since they are incomparable to the free points. The centre must lie above the leaves since $x$ sees it. If $y$ lay above its missed free points it would lie above the centre and all leaves. Thus $x,y$ are on opposite sides and cannot both miss any point. This forces $g'=0$ and $y$ sees every leaf missed by $x$, giving $s=4-i$, impossible.
]

= Constructing and checking a requested count <prescribe>

A single point on its own level contributes one power of two by @frame-count. On a shared level every nonempty subset contributes a power. This lets us write a long string of ones with few points. For a topology with $y$ open sets on exactly $n$ points we also need to spend _more_ points without changing the sum.

== Four points for nine digits <short-levels>
Call $w$ consecutive core points after a prefix of length $j$ a _window_. On consecutive levels on one side, farthest first, let each point see the prefix and a subset of the window. By @frame-count the prefix multiplies the contribution by $2^j$. Once we finish the window, all its core points enter the prefix of the next window. This ensures @nested.

Write $H(v)$ for the number of ones in the binary expansion of $v$. The following cost bound $C(w)$ allows four points for each additional nine digits. Its initial values account for one exception at width nine. Put $C(0)=0$ and
$ (C(1),dots,C(9))=(1,2,2,3,3,4,4,4,5), quad C(w+9)=4+C(w) quad (w>=1). $

#lemma[
  Given an integer $0<=v<2^w$, a window can contribute $2^j v$ with any prescribed number of further points from $min(C(w),H(v))$ through $H(v)$. With $j=0$ the only $v<512$ missing for a nine-point window with at most four further points is $507$. The exclusion concerns levels on one side.
] <window-lemma>
#proof[
  It suffices to take $j=0$. A single one in place $i$ costs one point seeing the first $i$ core points. Putting these singletons on successive levels gives the upper endpoint.

  *Short windows.* Write a subset of the window as a binary mask, with the first position worth 1. For one level with masks $M_1,dots,M_s$, the contribution is
  $ V(M_1,dots,M_s)= sum_(emptyset != I subset.eq [s]) 2^(abs(inter.big_(i in I) M_i)). $
  Here mask intersections are bitwise and the bars count ones. For $w<=8$ each $v$ with $H(v)>C(w)$ has a level with $s=C(w)$ and $V=v$. For $w=9$ and $H(v)>4$ there is one with $s=4$, except for $507$. With $w=10$ we have
  $ V(29,1006,1008,992)=507, quad V(511,764,892,896)=1019. $
  One can tabulate the sums by adding columns in nondecreasing order of their masks on the $s$ points, through length nine. Start every summand of $V$ at one. A column doubles the summands whose index sets it contains. Stop at sums of 512 or more.

  A smaller check uses the two largest masks on nine columns. Record a value below 512 at every width from the size of the union of the masks through nine. Columns outside the union do nothing. The two largest masks have sizes $8>=a>=b>=0$ and overlap $max(0,a+b-9)<=c<=b$. Record $2^a$ for one point and $p=2^a+2^b+2^c$ for two, with union sizes $a$ and $h=a+b-c$. Skip $p>=512$.

  #block(breakable: false)[
    The four cells outside both masks, in just the first, in just the second and in both have sizes $g=(9-h,a-c,b-c,c)$. Let $x=(i,j,k,l)$ list how many points the third mask takes from these cells in order, with $0<=x<=g$ coordinatewise and $i+j+k+l<=b$. By the four choices of earlier masks it adds
    $ F(x)=2^l (2^(i+j+k)+2^j+2^k+1). $
    Record $p+F(x)$ with union size $h+x_1$. Try the same vectors $y$ for the fourth mask, with $y<=x$ in lexicographic order. Their intersection has vector $z$ with
    $ max(0,x+y-g)<=z<=min(x,y) $
    coordinatewise, and all these choices are possible independently in each cell. The four-point value and union size are
    $ p+F(x)+F(y)+F(z), quad h+x_1+y_1-z_1. $
  ]
  This gives 51,905 pairs $(x,y)$ and 97,263 triples $(x,y,z)$ over all $a,b,c$. For $w=3,dots,9$ there are respectively $1,1,6,7,29,93,256$ words with $H(v)>min(4,C(w))$. At $s=min(4,C(w))$ only $507$ at width nine is missing from the records.

  For $507$ alone one can skip the loop over $z$. Oddness forces $z_4=0$ since otherwise all four masks have a common point. Compare $507-p-F(x)-F(y)$ with $F$ at the least and greatest permitted $z$ with that restriction. Only two pairs pass. For $(a,b,c)=(8,6,5)$ and $(8,7,6)$ they have $x=(0,1,1,4)$ and $(0,1,0,3)$ respectively, both with $y=(0,1,0,0)$. Both need $F(z)=5$, whereas $z$ is zero or $(0,1,0,0)$, giving 4 or 6.

  *Intermediate costs.* To spend one or more extra points, separate the lowest one at place $i$ as a singleton. The remaining $w-i-1$ places must give $floor(v slash 2^(i+1))$. Induction applies since $C$ is nondecreasing. This gives five points for $507$ at width nine. In the two width-ten examples the remaining word is $253$ or $509$ at width nine, respectively, both available with four points. Thus we also get every intermediate cost starting from four in these examples and at width nine away from $507$.

  *Long windows.* For $w>=10$ read the low nine digits. Only the word $507$ requires a tenth digit. The ten-digit value is then $507$ or $1019$, both covered above. Thus the low part always costs at most four points and leaves width at most $w-9$. The total cost is at most $4+C(w-9)=C(w)$. The available costs add as integer intervals, and their upper endpoints, the two binary weights, add to $H(v)$. This proves the first claim.

  *Why look ahead?* A split among several levels gives at most eight powers, with equality only for three points and a singleton. Since $507$ has eight ones, the exponents must be $0,1,3,4,5,6,7,8$ without repetition. By @nested the singleton exponent is 0 or 8. Among the three other masks, the triple intersection is the least remaining exponent and the two largest are mask sizes.

  If the singleton gives 0, the two largest masks have sizes 8 and 7. The third contains two pair intersections of sizes at least 3 and 4 meeting in one point. Thus it has size 6, leaving pair sizes 3, 4, 5 and union size $8+7+6-3-4-5+1=10$. If the singleton gives 8, the triple intersection is empty. Write $7,6,u$ for the mask sizes. The pairs sum to $26-(13+u)=13-u$, giving union size $2u<=8$. But $u>=1+3=4$. The pair sizes must be 1, 3 and 5, and the last two need a common mask of size at least eight.

  As a check, start $V_(w,s)$ with the one-level values below 512, of sizes $9,90,343,496$ for $w=9$, $s=1,dots,4$. In increasing order $s=2,dots,4$, for each $0<=w<=9$ insert in $V_(w,s)$ all
  $ u+2^h u'<512, quad u in V_(h,a), quad u' in V_(w-h,s-a), quad 0<=h<=w, quad 1<=a<s. $
  Indeed take $h$ to be the size of the union seen by the farthest level and permute that union to the front. Conversely the prefix rule allows every combination. At width nine the four sizes become $9,94,368,507$. The union, with zero for no points, misses only $507$.
]

== The point budget <point-budget>
#proposition[
  Let $z=low(log_2 y)$ and $y>n>=1$. An order on $n$ points with $y$ antichains exists if either of the following holds.
  + $z+min(C(z),H(y)-1)<=n$.
  + A plan satisfies @certificate with the lower bound on $n$ replaced by
    $ z+X+5+C(z-2-b)<=n. $
] <reduced-cost>
#proof[
  *Without a plan.* If $n-z>=H(y)-1$, use @small-orders. Otherwise $y-2^z>=H(y)-1>n-z$. Take a core of size $z$. Apply @window-lemma to the $z$ lower digits of $y$ with exactly $n-z$ further points.

  *With a plan.* Use @plan-to-order up to the correction. Write $D=kappa-b$, where $kappa=z-2$. We have
  $ Delta=2^b (v+2^D u), quad 0<=v<2^D, quad 2<=u<=7. $
  The $D$ places of $v$ form a window after the first $b$ core points on the side opposite the last block. Use @window-lemma on new levels nearer the core than all old levels on that side, followed by $u$ singletons seeing the whole core. We may spend any number of points from $u+min(C(D),H(v))$ to $u+H(v)$. The lower endpoint is at most $7+C(D)<=n-kappa-X$.

  At the upper endpoint all points can be singletons. Splitting powers in two and sorting the resulting prefixes then lets us spend up to $Delta slash 2^b>=2^(D+1)$ points, enough by the upper bound in @certificate.
]

#proof(of: [@window-ranges])[
  For $2z<=n$ use @small-orders. Suppose $2z>n$.

  *Finite check.* For $10<=n<=2^17$ use @finite-plans below. For every required $z$ it gives either $z+C(z)<=n$ or a plan meeting the second condition of @reduced-cost.

  *Larger orders.* For $n>2^17$ we give a single rule for choosing blocks. Put $N=ceil(log_2 n)$, $g=ceil(log_2 N)$, $P=N+4g+40$ and $m=z-2-P$. Take $a_0=10g+14$, $R=2^(g+1)$ and $d=m-a_0$. Here $N>=18$ and $d>=5R$ since $z>2^(N-2)$, $g<=N slash 3$ and $2^g<2N$. Start with the largest power $q<=d slash 5$ of two. Use $ell=log_2 q$ and
  $ t=low(d slash q)-4, quad d <- d-t q. $
  Halve $q$ and repeat, ending after $q=R$. After a step $4q<=d<5q$, so $1<=t<=5$ initially and $4<=t<=5$ thereafter.

  We check @admissible. The first $h$ is nonnegative. After each block the unwritten part of $[m]$ has length at least $4q$, more than $q+t(2g+2)$. For two consecutive blocks, the second writes at least $2q$ places, with $q$ the earlier value of $2^ell$ in this pair. This covers the first overhang $q+t(2g+2)$ and leaves at least $5(2g+3)$ places for any next initial shift, since $q>=2 R>=5(4g+5)$. If there is a second block, the first writes at least $q_1>=2R>=5(2g+3)$ places, enough for $h_2>=m_0$. Thus also $m_(K-1)<=b$.

  In @plan-size each product is at most $2^(sum_p w_k (p)+ell_k+1+2g)$. Using @active and $m_k<=m$, each block term is at most $11 dot 2^(m+N+1+2g)$. With fewer than $N$ blocks this gives $U<=2^(m+P)=2^(z-2)$. Since $b<=m$, the upper bound on $n$ holds as well.

  *Cost of corrections.* The final remainder is less than $5R$, so $D<P+5R$. As $ell$ decreases from at most $N-3$ to $g+1$,
  $ X<=10g+14+sum_(i=g+1)^(N-3)(i+11+2g). $
  For $N=18$, $X<=379$, $D<398$ and $C(D)<=178$, so $X+5+C(D)<=562$. For $N>=19$ use $C(D)<=D$, $g<=N slash 3$ and $2^g<2N$. Bounding the sum by $N^2 slash 2+N(11+2g)$ gives
  $ X+5+C(D) <= frac(7N^2,6)+39N+59 <= 2^(N-1) slash 200. $
  The second inequality holds at 19, and the polynomial less than doubles at each step. In both cases $X+5+C(D)<=n slash 200<=n-z$. Apply @reduced-cost.
]

== Writing one word at a time <writing-words>
The program `construct_order.py` sets $t$ digits at a time by separating the fixed and variable parts of each block's contribution. In @seen let $W(S)$ be the missing weight and put $I(S)={r:S subset.eq S_r}$ and $I_J={r in I:J subset.eq J_r}$. For the contribution of the data points put
$ D(I)=sum_J 2^("off"(J)) (2^(abs(I_J))-1). $
For the contribution of one block, start with the value
$ 2^(h+2t-1) ((2t+1)product_(p in P)(1+2^(w(p)))-2^(W(emptyset)+q)). $
Add $2^(h+W(S)) D(I(S))$ for each $S$ with $I(S)!=emptyset$. The product first replaces $2^(abs(I_J))$ by 1 in @seen. The additions restore that factor. The subtraction removes exactly the term $S=J=emptyset$, including its data contribution.

The key case is a full address, where $I(S_r)={r}$. Write its $t$ bits as the word $d_r=sum_(i=0)^(t-1) 2^i c_(i r)$. Then
$ D({r})=2^(t-1) (2^(t+1)-1+d_r). $
The empty $J$ contributes $2^(2t-1)$. With least selected pair $i$ there are $2^(t-i-1)$ choices of higher selectors in $J subset.eq J_r$, each of weight $2^(2i+c_(i r))$. This proves the formula. Multiplying by $2^(h+W(S_r))$ gives the address contribution $2^(a+t r) (2^(t+1)-1+d_r)$. Thus at its own $t$ places the address adds $d_r-1$ modulo $2^t$.

Start with the core, the zero settings of the single points and the starting values of _all_ blocks. If this starting count is $B$, set the single points to the low $a_0$ bits of $y-B$, adding the least nonnegative residue of $y-B$ modulo $2^(a_0)$ to $B$. Process the blocks in order, grouping proper subsets within each block by $W(S)=t(j+2g+2)$.

Before writing $d_r$ add all pending groups through $j=r+1$. These depend only on words through $j-2<=r-1$ by @order-addresses. All later groups and addresses vanish modulo $2^(a+t r+t)$. Hence if $B$ is the current count, choose
$ d_r equiv floor(frac(y-B,2^(a+t r)))+1 mod 2^t, quad 0<=d_r<2^t, $
and add the full address term. This fixes all $t$ places together. Include any remaining groups at the end of the block. At most one member of each check pair and one parity point can occur, leaving only $2^(ell-1) 3^(g+1)$ candidate sets $S$. This bound counts sets only. The cost also depends on the integer sizes and on evaluating $D$.

*Recount.* The output lists only the core size and the levels on each side with their masks. The separate `verify_order.py` tests @nested and evaluates @frame-count. On a level it branches on excluding or including each point, intersecting with its mask only on inclusion. A core point that all remaining choices allow gives a factor of two.

For large levels the program can group choices before counting. For example, if $p$ alone misses $j$ core points, excluding $p$ gives $2^j$ choices there and including it gives one. For a small group left at the end, store together the subsets that allow the same core points outside their own groups of free points. Weight them by the number of choices inside. These are just two ways of summing @frame-count. The program can also write the minimal open neighbourhoods or the forbidden pairs of @cube. Neither the requested count nor the data bits enter this check.

== Generating the finite certificates <finite-plans>

For the finite check of @window-ranges, where $n<=2^17$, we need one admissible plan of sufficiently low cost at each required $z$ unless the construction without a plan applies. We may discard any candidates as long as the surviving records cover the range. We generate plans from left to right, using just the last two active endpoints to test extensions and the last block to bound @plan-size.

We need only $n<2z$. To find the least required $n$ at each $z$, take $max(n_0,ceil(z slash r))$ for each rate $r$ starting at $n_0$. The rates only increase. Include also each of the eight individual $n$ with $z<E$. Discard candidates above $2^17$ or at least $2z$. Take the least remaining candidate $N_z$. It exists for exactly $6<=z<=Z$ with $Z=130416$.

#block(breakable: false)[
  *Generating plans.* Try all blocks $4<=ell<=15$, $1<=t<=5$, with $q=2^ell$ and $g=ceil(log_2 ell)$. Write
  $ c=t(2g+3)-1, quad d=t q, quad R=q+t(2g+2), quad x=ell+1+2g+2t. $
]
A block writes $d$ places at a cost of $x$ points. Its active interval extends $c$ places to the left and $R$ to the right of them. For a plan ending in this block store $(b,L,R,X)$ with $L=min(55,b-m_(K-1))$, $R=m_K-b$ and $X$ the total number of further points.

Discard entries with $b+R+6>Z$. For each other entry add $(L,R,X)$ to the list at $b$. If $t>=2$ for the last block, also record $(b,X)$ at index $b+R+6$.

+ For each block with $t<=2$ set $a_0=c$ and enter $(c+d,min(55,d),R,c+x)$.
+ Process lists in increasing order of $b$. Keep the distinct triples for which no other triple has at least as large $L$ and at most as large $R$ and $X$. From each kept triple try every block, using primes for its parameters. If $c'<=L$ and $d'>=R$, enter
  $ (b+d', min(55,d'-R),R',X+x'). $

Indeed $c'<=L$ gives $m_(K-1)<=h_(K+1)$ as $c'<55$, and $d'>=R$ gives $m_K<=a_(K+2)$. These are exactly the new restrictions in @admissible when $m$ is the last endpoint. Increasing $L$ or decreasing $R$ preserves all continuations, and each step increases both $b$ and the last endpoint.

*Why six places suffice.* Put $alpha=2^(-t)$. Dividing the summand for block $k$ in @plan-size by $2^(m_k)$ gives
$ (2t+1) product_(p in P)(1+2^(-w(p))) <= (2t+1)(1+alpha^3)(1+alpha^2)^9 slash (1-alpha^2). $
Indeed $g<=4$ and the position factors multiply to $(1-alpha^q) slash (1-alpha^2)$. Twice the right side, rounded up, gives $68,19,17,19,23$ for $t=1,dots,5$. Thus the ratio is at most 34 and at a recorded last block at most $23 slash 2$. Successive endpoints from $m_0$ on differ by at least $R>=22$ for the incoming block. All earlier terms including $2^(a_0+1)$ therefore total at most $34 dot 2^(m_K) slash (2^22-1)$. Hence $U<=2^(m_K+4)<=2^(z-2)$ at every $z$ from the record index on. Also $z-1-b>=27$, so the upper bound on $n$ in @certificate holds throughout.

*Reading the records.* Let $A_z$ be the minimum cost over the records of index at most $z$. Use $z+5+X+C(z-2-b)$ from @reduced-cost, also allowing $z+C(z)$ without a plan. Thus one can scan the indices once. Keep the least $X-4 low(b slash 9)$ for each remainder $j$ of $b$ modulo 9 and add $z+5+C(z-2-j)$, since $z-2-b>0$.

*A shorter check.* Start only with blocks satisfying $t<=2$ and $a_0=c in {8,10,17}$. At each $b$ record all eligible entries before discarding any triples. Replace the comparison of triples in step 2 by keeping only the lexicographically least $(X,R,-L)$ for each value of $low(log_2 R)$. Discarding a triple can prevent later extensions. Each recorded plan still certifies its cost. We keep 228,621 triples for extension. The records give $A_z<=N_z$ throughout, with 28 equalities. This shorter search is outside the Lean comparisons.

*The full search.* Without these restrictions the lists retain 1,337,778 triples, with at most 48 at any one $b$. Here $A_z<N_z$ at 130,383 values of $z$ and $A_z=N_z$ at the other 28. Since $A_z<=N_z$ throughout, the plans suffice. Saving the choices at each step recovers a plan whenever one is needed.

= Two levels suffice <two-levels>

To prove @bipartite we put all blocks of @order-block on one level. A set may now meet several blocks. We arrange that every row outside a block sees either all or none of what matters there, so that the other rows multiply the effect of a data bit by a known power of two.

Describe a bipartite graph by a matrix with one part as rows and the other as columns. An entry one stands for a missing edge, and we say that the row _sees_ the column. For a nonempty set $S$ of rows let $N(S)$ be the set of columns seen by all of $S$. A graph with $R$ rows and $c$ columns has $2^R+2^c-1+D$ independent sets, where
$ D=sum_(S != emptyset) (2^(abs(N(S)))-1) $
is the _mixed count_, the number of those meeting both parts. Rows and columns of zeros leave $D$ unchanged. For a constant $C$ put $phi_C (x)=x^2 slash (2(log_2 x-log_2 log_2 x-C))$, an increasing function for large $x$.

#proposition[
  There is a constant $C$ such that for all large integers $z$ every integer $2^z<=D<2^(z+1)$ is the mixed count of a matrix with at most $phi_C (log_2 z)$ rows and at most $z-1$ columns.
] <mixed>

#proof(of: [@bipartite])[
  *Lower bounds on the deficits.* Taking complements gives $B(n) subset.eq Gamma(n)$. Moreover $2^(rho_B (n))<=abs(B(n))$ and $I_B (n)<2^(ceil(n slash 2)+1)+abs(B(n))$. Use @main for $abs(Gamma(n))$.

  *Upper bounds.* Let $r=ceil(phi_C (log_2 n))+1$ and take an integer $n slash 2<=c<=n-r$. Every integer $0<=D<2^c$ is the mixed count of a matrix with $n-c$ rows and $c$ columns, including a row and a column of zeros. For $D>=2^(z_0)$ with a suitable constant $z_0$ this follows from @mixed with $z=low(log_2 D)<=c-1$. For smaller $D$ use $D$ rows, each seeing one column of its own. Thus all integers from $2^c+2^(n-c)-1$ through $2^(c+1)+2^(n-c)-2$ occur. Going from $c$ to $c+1$ we leave no gap. Hence the initial run extends from its minimum at $c=ceil(n slash 2)$ through $2^(n-r)$. Since $r=o(n)$, the minimum is below $2^(n-r-1)$ for large $n$. Thus the run contains $2^(n-r-1)$ consecutive integers, giving every residue modulo $2^(n-r-1)$ and bounding all three deficits by $r+1$. The vertices of the zero row and column are adjacent to the whole other part, so the graphs are connected with diameter at most three.
]

By @mixed the upper bound on $m(k)$ in @least-points also holds for the least order of a bipartite graph with $k$ independent sets. For $2^z<=k<2^(z+1)$ take $z-1$ columns and $ceil(phi_C (log_2 z))$ rows. Writing $R$ for this row count, the required mixed count is $D=k-2^(z-1)-2^R+1$. Since $R=o(z)$, we have $z-2<=low(log_2 D)<=z$ for large $z$. Apply @mixed at $low(log_2 D)$ and pad with zero rows and columns.

== The rows <one-level-rows>

*Switches.* Let a row see $i$ columns seen elsewhere and, according to one data bit, a _private_ column that no other row sees. The bit adds exactly $2^i$ to $D$, since the private column lies in $N(S)$ only if $S$ consists of this row.

*Blocks.* The points of a block become rows and its core points columns.

#lemma[
  Let each data column of a block with shift $h$ be seen by exactly $H$ rows outside the block, and let each of these rows see every column seen from the block. Changing $c_(i r)$ from zero to one, with all other data fixed, changes $D$ by $2^p$ modulo $2^(p+1)$, where $p=H+h+t(2g+3)-1+t r+i$.
] <joint-switch>
#proof[
  Only sets $S=S' union T$ matter whose rows all see data column $r$ before or after the change. Here $S'$ is a nonempty set of rows of the block and $T$ any set of the $H$ rows. Since $N(S)=N(S')$, the change is $2^H$ times that for the block alone, given by @order-switch.
]

*Nested rows.* Let $nu$ rows see the first $a+x_1,dots,a+x_nu$ columns, where $0<=x_1<=dots<=x_nu$. Grouping the nonempty sets of these rows by their first member gives
#eq[$ sum_(S != emptyset) 2^(abs(N(S)))=2^a sum_(j=1)^nu 2^(nu-j+x_j). $] <nested-sum>

#lemma[
  Let $nu>=1$ and let $2^nu<=V<2^(3nu slash 2)$ be a multiple of $2^nu$. Then $V=sum_(j=1)^nu 2^(nu-j+x_j)$ for some integers $0<=x_1<=dots<=x_nu<=nu$.
] <nested-digits>
#proof[
  Let $m=low(log_2 V)$ and let $f_1<dots<f_o$ be the places of the other ones of $V$. Put $w=m+1+o-nu$. As $nu<=m<=(3nu-1) slash 2$ and $o<=m-nu$, we have $1<=w<=2m+1-2nu<=nu$. The powers of two with exponents
  $ f_1,dots,f_o, quad m-1,m-2,dots,w, quad w $
  add up to $V$, and there are $nu$ of them. Set the $j$-th exponent equal to $nu-j+x_j$. An exponent exceeds the next by at most one, so the $x_j$ are nondecreasing. The first exponent is at least $nu-1$ and the last is $w<=nu$.
]

== The arrangement <one-level-proof>

#proof(of: [@mixed])[
  Let $z$ be large, $L=log_2 z$, $u=log_2 L$ and $v=log_2 u$. Put
  $ s=low(u-v), quad M=2^s, quad N=ceil(L), quad g=ceil(log_2 N), quad G=2g+3, quad mu=N G-1, quad m=z-6mu. $
  Then $M<=L slash u$, $M G=O(L)$ and $mu=O(L u)$. Let $2^lambda$ be the least power of two with $2^lambda>=27G$. We write digits at the places $0,dots,m+mu-1$, using data columns and private columns, and reach the higher places with nested rows. Number the columns other than private ones from 1 to $m+mu-1$ and let $[i]$ be the first $i$ of them.

  *Low places.* For $0<=i<mu$ use a switch that sees $[i]$. Then take a block with $(ell,t,g,h)=(g,N,g,0)$. Its $2^g$ data columns are private to the block and its other columns come first in our numbering. By @joint-switch with $H=0$ it writes the places from $mu$ up to but excluding $a_1=mu+N 2^g$. Apart from private columns, all these rows see only columns among the first $O(L^2)$.

  *Main blocks.* Put $d_1=m-a_1$ and let $ell_1$ be the largest integer with $5 dot 2^(ell_1)<=d_1$ and $ell_1 equiv lambda mod s$. Use blocks $k=1,dots,K$ with $ell_k=ell_1-(k-1)s$, ending at $ell_K=lambda$, with the above $g$ (note $ell_k<=L<=N<=2^g$) and
  $ q_k=2^(ell_k), quad t_k=low(d_k slash q_k)-4, quad d_(k+1)=d_k-t_k q_k, quad a_(k+1)=a_k+t_k q_k. $
  Then $4q_k<=d_(k+1)<5q_k$ and $1<=t_k<=5M-5$. Block $k$ is to write the places $a_k,dots,a_(k+1)-1$. Put $b=a_(K+1)$.

  *High places.* For $b<=i<m+mu$ use a switch that sees $[i]$. There are $sigma=mu+d_(K+1)$ of these, and $mu<=sigma<=2mu$ since $d_(K+1)=O(u)$. Finally take $nu=12mu$ nested rows seeing $[b-nu+x_j]$, where $0<=x_1<=dots<=x_nu<=nu$.

  *Size.* There are at most $(m+mu-1)+mu+2^g+sigma<z$ columns. Block $k$ has $w_k=ell_k+1+2g+2t_k=ell_k+O(L slash u)$ rows. The $ell_k<=L$ decrease in steps of $s$ and there are $O(L slash u)$ of them, so
  $ sum_(k=1)^K w_k<=frac(L^2,2s)+O(L^2/u^2). $
  The other rows number $O(L u)$. This gives the bound $phi_C (L)$.

  *Position of the blocks.* We let $H_k=sigma+nu+sum_(j>k) w_j$, less one if $k<K$. This will be the number $H$ of @joint-switch. The _base_ of a block consists of its columns other than data columns. To write the required places, the shift must have size $h_k$ and the base must end at column $E_k$, where
  $ h_k=a_k-H_k-t_k G+1, quad E_k=a_(k+1)-H_k+t_k (2g+2), $
  by @active. Put $e_K=E_K$ and $e_k=max(E_k,h_(k+1))$ for $k<K$. Directly after the shift $[h_k]$ comes the group of its last position $ell_k-1$, of size $t_k q_k slash 2$. The data columns of block $k$ are the $q_k$ columns after $[e_k]$. We claim $0<=h_1<=dots<=h_K$ and
  #eq[$ e_k+q_k & <=h_(k+1)+t_(k+1) q_(k+1) slash 2 quad && (1<=k<K), \
    h_k+t_k q_k slash 2 & <=h_(k+1) quad && (1<=k<K), \
    e_K+q_K & <=b-nu. $] <one-level-fit>
  Indeed $a_1>=N^2$, while $H_1+t_1 G<=L^2 slash (2s)+O(L^2 slash u^2)$. For $k<K$ we have $q_k>=M 2^lambda>=27M G$, $H_(k+1)<=H_k$ and
  $ t_(k+1) q_(k+1)=d_(k+1)-d_(k+2)>4q_k-5q_(k+1)>=11/4 q_k. $
  So $E_k-h_(k+1)<(t_k+t_(k+1))G<10M G<3/8 q_k$, which proves the first inequality. Also $h_(k+1)-h_k>=t_k q_k-t_(k+1)G>t_k q_k-q_k slash 2>=t_k q_k slash 2$, which gives the second inequality and shows that the $h_k$ increase. The last one says $q_K+t_K (2g+2)<=sigma$, true since the left side is $O(L)$.

  *Outside rows.* Fix $k$. By @one-level-fit every column seen from an earlier block lies in $[E_k]$, so its rows miss the data columns of block $k$. So do the rows for low places, since $e_1>=q_1>z slash (6M)$ and $e_k>=E_k>=e_1$ for $k>1$. The row of block $k+1$ for its last position misses them too, as they lie in its group. All other rows of that block see $[h_(k+1)]$ and this group, hence everything seen from block $k$. So do all rows of later blocks, whose shifts contain $[h_(k+2)]$, and the rows for high places, which see $[b-nu]$. This leaves $H_k$ rows that see the data columns, and @joint-switch applies. Hence the data bits toggle the places $0,dots,m+mu-1$, one bit for each place.

  *The exact count.* With $R$ rows we need $sum_(S != emptyset) 2^(abs(N(S)))=Y$ for $Y=D+2^R-1$. Let $A$ be the part of this sum without the sets that contain a nested row and otherwise only high switches. High switches see all columns seen by nested rows, so by @nested-sum these sets give $2^(b-nu+sigma)$ times the sum in @nested-digits. A set with a nested row and a row of a block or a low switch sees only columns of $[b-nu]$, whatever the $x_j$. So $A$ does not depend on them. The omitted part does not depend on the data, so each data bit changes $A$ and the whole sum by the same amount.

  We have $A<2^z$. Indeed the sets consisting only of high switches contribute less than $2^(sigma+m+mu)<=2^(m+3mu)$ and the sets with a row for low places $2^(O(L^2))$. Otherwise let $k$ be the first main block that $S$ meets. There are fewer than $2^(w_k+H_k+1)$ such sets and each sees at most $e_k+q_k$ columns. By definition of $e_k$ and $H_k<=H_(k+1)+w_(k+1)$ the exponents add up to at most $a_(k+1)+q_k+O(L)<=m+O(L)$. Sum over the $K<=L$ blocks.

  As in the proof of @residues choose the data with $A equiv Y$ modulo $2^(m+mu)$. Then $Delta=Y-A$ is a positive multiple of $2^(m+mu)$ less than $2^(z+2)$. Since $b+sigma=m+mu$, the number $V=Delta slash 2^(b-nu+sigma)$ is a multiple of $2^nu$ less than $2^(nu+5mu+2)<=2^(3nu slash 2)$. Now @nested-digits provides the $x_j$.
]

#verification[
#lean-intro

*Checked in Lean.* #comparison("CliqueCounts", public: true) has six statements. `second_order` gives both parts of @explicit for the three deficits of @main and all sufficiently large $n$. `leading` gives the three limits of the deficit times $u slash L^2$, all equal to one half. `few_counts` is the special case of @upper with $s>=16$, starting at $L=786432$. `interval` is @interval with the same constants. `first_gap` and `full_width` confirm that the definitions of $I(n)$ and $rho(n)$ mean what @intro says.

#comparison("CliqueExamples", public: true) has eleven statements. Two give @main and its expansion, four cover the examples on 3, 13, 18 and 22 vertices and the edge replacement, three give @finite, the small construction and the table in @budgets, and two give the map in @cube and the subspace of dimension 1,153.

#comparison("CliqueConstruction", public: true) has two statements on running time. One fixed program in a small language of arithmetic on natural numbers finds a graph for every $n,y$ in @interval. The other statement gives a program for the asymptotic range $n<y<=2^(n-D(n))$ with $D(n)$ satisfying @explicit for all large $n$. In each case the cost is at most $5 dot 10^7 n^5 b^6$ steps for $n>=1$ and $0<=y<=2^n$, where $b$ is the number of binary digits of $n$. The cost counts the digits read, with a square for multiplication and division and an extra charge for the result of a shift. #comparison("CliqueSteps", public: true) has fifteen statements on @addresses, @toggle and @blocks. They include @incomparable, @switch, @residues and @schedule, the group sizes, the formula at one selector and the arithmetic of one step.

Two more comparisons carry the running time over to Turing machines in the sense of Mathlib. #comparison("CliqueSimulation", public: true) has one statement. For every program of the language and every fixed number of inputs, a machine runs it in time polynomial in the cost and the length of the input. #comparison("CliqueMachine", public: true) has five statements on the encodings, the machines for unary and binary $n$, the lower bound and the asymptotic range. In either encoding one fixed machine reads $n$ and $y$ and writes the adjacency matrix of a graph with exactly $y$ cliques for all $n,y$ in @interval, in time polynomial in $n$. The time cannot be polynomial in the binary input length because the matrix has $n^2$ entries. These machines have several stacks. The polynomial is not given explicitly.

Twelve comparisons are on finite topologies. #comparison("CliqueTopologies", public: true) has five statements covering @top, @inclusions, @order-interval, @first-size and the extrema defining $I_0(n)$, $I_T (n)$, $rho_0(n)$, $rho_T (n)$ and $f(n)$ for $n>=1$. #comparison("CliqueOrderRanges", public: true) has two, @explicit-ranges and the table after it. #comparison("CliqueLeastPoints", public: true) has two, @least-points for topologies and graphs and the existence of both minima for every $k>=1$. #comparison("CliqueOrderSteps", public: true) has eleven, the ten numbered statements of @orders and @active. In @order-switch and @block-size the block occupies an entire level as required by `IsBlock`.

Five more belong to @difference. #comparison("CliqueTopologyGap", public: true) has three, @hand and both claims of @many-missing. #comparison("CliqueTopologySmall", public: true) has two, @up-to-15 with the table of @small-n, and @differ. The second part of @differ is the claim of @beyond on $3821 dot 2^(n-15)$ for all $n>=15$. #comparison("CliqueTopologySearch", public: true) has one, the claim on $8983 dot 2^(n-16)$ for all $n>=16$. #comparison("CliqueTopologyEleven", public: true) has one, the part of @up-to-15 for $n<=11$, which takes less computation. #comparison("CliqueSystemSteps", public: true) has seven, one each for @system-order, @powers, @cut and @scales, two for @finite-search and one covering @by-antichains and @sides-rules.

The last three concern @window-ranges and @prescribe. #comparison("CliqueWindowRanges", public: true) has two statements, one for each table of @window-ranges. #comparison("CliqueWindows", public: true) has four, both claims of @window-lemma and both cases of @reduced-cost. The second case in Lean also allows a plan with no blocks. #comparison("CliqueWriting", public: true) has eight on @writing-words. Four give the starting value and additions for a whole block, the contribution of a full address, the groups of proper subsets with the words on which they depend, and the number of candidate sets. Three show that the current count before a word depends only on earlier choices, that the rule can be followed for every target $y$, and that for the corresponding frame the final value counts its antichains and agrees with $y$ modulo $2^b$. The last gives the recount by excluding or including each point of a level.

*In the companion paper.* Three statements of #comparison("CubeSections", public: true) are relevant here and are counted there. For @cube, `graph_sections` says that every clique count on $k$ vertices is the size of a linear section of dimension $k$. `initial_sizes` gives all positive sizes up to a bound with the same two terms in its deficit as $I(k)$. The graph part of `growth` gives $abs(Gamma_n (alpha))=Theta(n^(2^d-1))$ for fixed $d$ and fixed $2^(-d-1)<alpha<=2^(-d)$.

*Proved only on paper.* The general bound in @upper and the extension of @explicit to all nine deficits for every $n>=4$ have no Lean comparison. The extension results @nested-pair and @adding-points have no Lean comparison. The uniform estimates of @tail-law, including the comparison with topologies and the assertion about orders of height at most two, have no Lean comparison. The proof in @tail-proof through @tail-order, including @tail-words, is on paper only. It uses @powers and @by-antichains, which have comparisons. @bipartite and all of @two-levels have written proofs only. Lean has the block of @order-switch, on which they rest, but neither several blocks on one level nor @mixed. The results on missed counts in @lower-thresholds, @last-misses and @two-thresholds, including @four-exponents, @short-remainder and @three-families, have no Lean comparison. The quartic lower bound in @many-missing does not give the fifth power at $alpha=1 slash 8$.

The comparisons omit @expensive, @price-bound, @histograms and the displays @erdos, @drop and @window leading to @upper. The same holds for the minimality of $n+1$ in $Gamma(n)$, the inequalities @relate and the construction for $1<=y<=k$ in @cube. For finite topologies the comparisons cover the numbered results other than @bipartite, @mixed, @joint-switch, @nested-digits, @explicit, @addition-chains, @tail-law, @lower-thresholds, @last-misses, @two-thresholds, @short-remainder, @nested-pair, @adding-points and @tail-words. They omit most remarks of @openset and the examples of @orders and @difference, such as 1383 in @all-scales. They do state the least elements $n+1$ and 2 of $T_0(n)$ and $T(n)$ and the identity $f(n)=I_T (n)+1$. The two ways to group choices in the recount at the end of @writing-words are outside the comparisons, as is the correctness of `construct_order.py` and `verify_order.py`.

*Differences.* The program of `CliqueConstruction` chooses its own parameters, so its graph may differ from the one in the proof. In Lean an order is a relation $<=$ together with its strict part $<$, and antichains are defined with $<=$. In the paper an order is the strict relation $<$. For the term $o(1)$ in @many-missing Lean states that for every $epsilon>0$ and all large $n$ there are at least $(1 slash 3072-epsilon)n^4$ such numbers. Some proofs differ from those in the text. For @up-to-15 Lean does not build all orders and graphs. It finds all clique counts from $f(n)$ on by a search, with a proof that the search misses none, and it gives an order for each clique count except 3821. For $12<=n<=15$ this search goes only through the graphs without a vertex that is adjacent to all others, because every other graph has twice as many cliques as some graph on $n-1$ vertices. It also uses a bound on the number of independent sets that is not in this paper. For the two numbers in @beyond it searches through the systems of @all-scales in a different way from the two programs, again with a proof that no system is missed. That 3821 is not in $T(15)$, which @up-to-15 needs, also comes from this search, and not from a list of all orders on 15 points. @powers is derived from @cut, and the second claim of @many-missing comes from an explicit family of numbers. For the exclusion of 507 in @window-lemma Lean has a search of its own, with a proof that it misses no case.

*Computed.* The paper gives the inputs and recurrences for the finite checks in @budgets, @small-sets, @all-scales, @two-exterior, @short-levels and @finite-plans. In @two-exterior the short remainders and the list of bounded-degree graphs require computation. The degree recurrence in @small-sets shortens the enumeration compared with the accompanying programs. The proof of the exact sets still requires computation. The two exclusions in @all-scales can be checked by hand. The programs in #release-file("scripts/clique_counts/README.md")[`scripts/clique_counts`] use exact integers. Programs first found the graph examples and the table in @budgets. For the subspace of dimension 1,153 Lean checks the data they supplied.

For @up-to-15 and the table in @small-n, two of the four runs of `exact_sets.cpp` used by `exact_sets.py` suffice. `connected_graphs.cpp` gives the same graph lists. For @beyond the programs `order_search.cpp` and `order_search_second.cpp` agree with the finite test in @all-scales on both exclusions. Lean proves @up-to-15 and @beyond, hence @differ, independently of these computations. It checks lists of clique counts and orders generated separately. The classification of the seven graphs is outside the supplied programs and the Lean comparisons.

The finite extension through 33 points in @small-n uses `extension.cpp`. The four-cell count for 507 and the shorter plan search are reproduced by `windows.py` and `short_plans.py`. These calculations have no separate Lean comparisons.

For @explicit-ranges and its table, Lean and `order_ranges.py` check the same list of plans. These plans satisfy @certificate, so @certified applies. The program `orders.py` builds and recounts the example on 515 points. For @window-ranges, Lean and `order_windows.py` check 394 levels, and Lean and `window_ranges.py` check the 618 intervals used by the constructor. The exhaustive option of `order_windows.py` also checks the exclusion of 507. These witnesses suffice without repeating the search for plans in @finite-plans. The counts of retained triples and ties there are outside the comparisons. The constructor and recount in @prescribe demonstrate the bounds. Other checks in the folder are tests. The programs that found the plans for @explicit-ranges and the lists for the Lean proof of @up-to-15 are outside the folder. The Lean proofs require no assumption that any program in these computations is correct.

#lean-checks(statements: 88, "CliqueCounts", "CliqueExamples", "CliqueConstruction", "CliqueSteps", "CliqueSimulation", "CliqueMachine", "CliqueTopologies", "CliqueOrderRanges", "CliqueLeastPoints", "CliqueOrderSteps", "CliqueTopologyGap", "CliqueTopologySmall", "CliqueTopologySearch", "CliqueTopologyEleven", "CliqueSystemSteps", "CliqueWindowRanges", "CliqueWindows", "CliqueWriting")
]

#ai-disclosure(
  read: 40, of: 88,
  written: [@bipartite on bipartite graphs and the results on counts missed by topologies in @tail-law, @lower-thresholds, @last-misses and @two-thresholds have written proofs only. So have the explicit bounds @explicit for every $n>=4$ and the results on adding points in @nested-pair and @adding-points.],
)

#references()
