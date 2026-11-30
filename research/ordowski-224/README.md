# Two results on Ordowski’s square-residue conjecture

Let $A(n)$ be the number of distinct squares modulo $n$, including zero. Thomas Ordowski conjectures that for $n>1$, the congruence $n^2\equiv1\pmod{A(n)(A(n)-1)}$ holds exactly when $n$ is an odd prime. [OEIS A000224](https://oeis.org/A000224)

**Results.**

1. For every fixed nonnegative integer $k$, only finitely many composite integers with at most $k$ distinct prime factors can satisfy the congruence.
2. The conjecture holds for every integer with at most two distinct prime factors, including arbitrary products $p^e q^f$ of powers of distinct primes.

The first result uses a subsequence argument. The second reduces the problem to a finite search with explicit bounds and verifies that search using exact rational and integer arithmetic. Earlier work treated individual prime powers and products of two distinct primes to the first power. [Earlier Ordowski analysis](https://github.com/umaia1234/agentic-conjectures/blob/96ea0039d9dc3a1940b9d5ec1cbe616ed58d1da2/problems/oeis-a000224/DETAILS.md)

## Counting the residues

For coprime moduli, the Chinese remainder theorem identifies their squares with the product of their two sets of squares. Hence $A$ is multiplicative. For an odd prime $p$, the squaring map on the units modulo $p^t$ has kernel $\{1,-1\}$. Indeed $p^t\mid(x-1)(x+1)$, and the two factors have no common odd prime divisor. The image therefore has $\varphi(p^t)/2$ elements.

A nonzero square of valuation $2j<e$ modulo $p^e$ is $p^{2j}$ times a square unit modulo $p^{e-2j}$, giving

$$
A(p^e)=1+\frac12\sum_{j=0}^{\lfloor(e-1)/2\rfloor}\varphi(p^{e-2j}).
$$

The geometric sum gives

$$
2(p+1)A(p^e)=p^{e+1}+c(p,e),\qquad
c(p,e)=
\begin{cases}
2p+1 & e\text{ odd},\\
p+2 & e\text{ even}.
\end{cases}
$$

In particular $A(p^e)=\lfloor p^{e+1}/(2(p+1))\rfloor+1$, since $0<c(p,e)<2(p+1)$. Also $A(p^e)\le(p^e+1)/2$, with equality exactly when $e=1$. The ratio

$$
R(p,e)=\frac{p^e}{A(p^e)}
= \frac{2(p+1)/p}{1+c(p,e)/p^{e+1}}
$$

lies between $3/2$ and $3$. It tends to $2(p+1)/p$ as $e\to\infty$ with $p$ fixed, and to $2$ as $p\to\infty$ uniformly for $e\ge1$. The latter convergence follows from $0<c(p,e)\le2p+1$. These residue-counting formulas and the prime and even cases appear in earlier work. [Finch and Sebah](https://arxiv.org/abs/math/0604465), [Earlier Ordowski analysis](https://github.com/umaia1234/agentic-conjectures/blob/main/problems/oeis-a000224/DETAILS.md)

## Proof of finiteness

For $k=0$ there are no composites to consider.

For even $n>1$, the factor $A(n)(A(n)-1)$ is even, while $n^2-1$ is odd. Suppose instead that an increasing sequence $n_j\to\infty$ of odd composites satisfies the conjectured congruence, with at most $k$ distinct prime factors each. Pass to a subsequence with a fixed number $s\le k$ of prime factors, and write

$$
n_j=\prod_{i=1}^s p_{i,j}^{\,e_{i,j}},\qquad p_{1,j}<\dots<p_{s,j}.
$$

By extracting finitely many further subsequences, each prime coordinate is either constant or tends to infinity. At every constant prime coordinate, extract again so the exponent is either constant or tends to infinity. This uses the fact that a sequence of positive integers has a value occurring infinitely often or has a subsequence tending to infinity.

Write $A_j=A(n_j)$ and $\rho_j=n_j/A_j$. Multiplicativity and $R(p,e)\le3$ imply $A_j\ge n_j/3^s$, so $A_j\to\infty$. The product formula for $\rho_j$ gives a positive rational limit $\rho$. Each coordinate contributes one of the following three factors.

| Prime and exponent along the subsequence | Factor in $\rho$ |
| --- | --- |
| Prime tends to infinity | $2$ |
| Prime $p$ fixed and exponent tends to infinity | $2(p+1)/p$ |
| Prime $p$ and exponent $e$ fixed | $p^e/A(p^e)$ |

For each $j$ the congruence makes $Q_j=(n_j^2-1)/(A_j(A_j-1))$ an integer. Moreover,

$$
Q_j=\frac{\rho_j^2-A_j^{-2}}{1-A_j^{-1}}\longrightarrow \rho^2.
$$

A convergent sequence of integers is eventually constant, so $\rho^2$ is an integer. A rational number whose square is an integer is itself an integer, by writing it in lowest terms. Thus $\rho=m$ is a positive integer and eventually $Q_j=m^2$.

If some fixed prime has exponent tending to infinity, take the largest such prime $p$. Its factor contributes $p$ in the denominator. Each numerator from a smaller prime $q$ with exponent tending to infinity is $2(q+1)$, which is coprime to $p$ because $p$ and $q$ are odd and $q+1<p$. Numerators from the other fixed-exponent factors are powers of primes distinct from $p$, and each moving prime contributes a numerator of $2$. Thus the denominator retains $p$ after cancellation. This contradicts $\rho$ being an integer.

At least one prime coordinate must therefore tend to infinity. If $s=1$, then $m=2$ and the eventual equation $Q_j=4$ gives $n_j^2=(2A_j-1)^2$, hence $n_j=2A_j-1$. This contradicts the strict inequality $A(p^e)<(p^e+1)/2$ for composite prime powers.

If $s\ge2$, then $\rho\ge(3/2)^s>2$, so $m\ge3$. The eventual equation $Q_j=m^2$ becomes

$$
\bigl(m(2A_j-1)-2n_j\bigr)\bigl(m(2A_j-1)+2n_j\bigr)=m^2-4.
$$

The right side is fixed and positive. The first factor must be a positive integer, while the second is at least $2n_j$ and grows without bound. This is a contradiction, completing the proof.

## The case of at most two distinct prime factors

Let $A=A(n)>1$, $R=n/A$ and $K=(n^2-1)/(A(A-1))$. Suppose in a range of inputs we have a lower bound $n\ge n_0$, a lower bound $A\ge B>1$, and bounds $L\le R\le U$. Since $A\le n<n^2$ and $A/(A-1)$ decreases with $A$,

$$
L^2<K<U^2\frac{B}{B-1}.
$$

Any integer inside this open interval is a candidate for $K$. If a candidate is a square $m^2>4$, the factorization in the finiteness proof gives $2n\le m^2-4$, so the candidate is impossible whenever $2n_0>m^2-4$. This inequality is also verified in Lean.

For fixed $p$ and $e\ge E$, take $n_0=p^E$, $B=A(p^E)$, and

$$
L=\frac{2(p+1)p^E}{p^{E+1}+2p+1},\qquad U=\frac{2(p+1)}p.
$$

The lower bound on $A$ holds because reduction from squares modulo $p^e$ to squares modulo $p^E$ is surjective. For any odd prime $p\ge P$ and $e\ge1$, use $n_0=P$, $B=(P+1)/2$, $L=2P/(P+1)$ and $U=2(P+1)/P$. For a product of two coprime powers, multiply the respective bounds, since both $A$ and $R$ are multiplicative on coprime inputs.

The verifier uses the following exhaustive cases.

- **One odd prime.** For $p^e$ with $p\ge11,e\ge2$, the strict inequality $A(p^e)<(p^e+1)/2$ gives $R>2$. Also $R\le24/11$ and $A\ge121/3$, so $4<K<5$. For $p=3,5,7$, the exponent tail $e\ge12$ is excluded by the fixed-prime bounds. The verifier checks the other 30 exponents directly.
- **Two odd primes $p<q$.** Apply the large-prime bounds with $P=101$ to both primes to exclude $p\ge101$. For each prime $p<101$, apply the large-prime bounds with $P=7168$ to exclude $q\ge7168$, splitting the first exponent into exact values $1$ through $11$ and the tail beginning at $12$.
- **Remaining two-prime inputs.** The verifier enumerates the 21,660 pairs $p<101$, $p<q<7168$. For every such pair it checks all boxes having one or both exponents at least $12$ with the fixed-prime bounds. It also checks the remainder directly for all 2,620,860 pairs of exponents from $1$ through $11$.

For every composite covered, the interval checks rule out all possible quotients, or direct calculation gives a nonzero remainder. Even inputs fail by parity. For an odd prime $p$, $A(p)=(p+1)/2$ gives $p^2-1=4A(p)(A(p)-1)$. These cases prove the conjecture up through two distinct prime factors.

Run the exact-arithmetic verifier with

~~~sh
python3 verify-at-most-two-primes.py
~~~

The general conjecture for three or more distinct prime factors remains open. The whole finite search and the subsequence argument are given here in ordinary mathematics. The Lean contribution verifies multiplicativity, the odd-prime and even cases, and the square-quotient bound.

OpenAI Codex assisted with the mathematical arguments, proof writing, Lean development, and exact-arithmetic checks.
