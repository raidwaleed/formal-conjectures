# A sharp distance bound for total domination

Let $G$ be a finite connected simple graph. Write $\gamma_t(G)$ for its total domination number and let $\sigma(G)=\min_v\sum_x d(v,x)$. If $G$ has at least four vertices, then

$$
\gamma_t(G)\le 1+\frac{\sigma(G)}{3}.
$$

On three vertices, both connected simple graphs have $\gamma_t(G)=2$ and $\sigma(G)=2$. The ceiling in Conjecture 310 handles this case. [Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)

## Proof

Fix a vertex $v$ minimizing the distance sum. Let $a$ and $b$ count the vertices at distance one and two from $v$, and let $c$ count the vertices at distance at least three. Then $\sigma(G)\ge a+2b+3c$.

If $b=0$, any vertex at distance at least three would give a vertex at distance two along a shortest path. Thus $v$ is adjacent to every other vertex. The pair consisting of $v$ and one of its neighbors totally dominates $G$. In this case $\gamma_t(G)=2$ and $\sigma(G)=|V(G)|-1\ge3$.

If $b>0$, choose a set of neighbors of $v$ that contains a neighbor of every vertex at distance two. We can take all $a$ neighbors of $v$, or choose a neighbor shared with $v$ for each of the $b$ vertices at distance two. The smaller choice is nonempty and has size at most $\min(a,b)$.

Add $v$ and one neighbor of each vertex at distance at least three. The resulting set totally dominates $G$. The selected neighbors cover $v$ and the second layer, $v$ covers the first layer, and the last choices cover the remaining vertices. Consequently,

$$
\gamma_t(G)\le 1+\min(a,b)+c
           \le 1+\frac{a+2b+3c}{3}
           \le 1+\frac{\sigma(G)}{3}.
$$

## Sharpness

For each $k\ge2$, subdivide every edge of the star $K_{1,k}$ once. Every leaf forces its unique neighbor into any total dominating set. Those $k$ forced vertices have no edges between them, so the set needs at least one more vertex. Adding the center suffices, giving $\gamma_t(G)=k+1$.

The distance sum at the center is $k+2k=3k$. The bound just proved also gives $\sigma(G)\ge3k$, so $\sigma(G)=3k$ and every graph in this family attains equality. Thus any bound $\gamma_t(G)\le C+c\sigma(G)$ with a fixed additive constant $C$ requires $c\ge1/3$. With coefficient $1/3$, the additive constant $1$ is sharp as well.

## Prior work and verification

An August 25, 2026 note attributed to Claude Opus 5 proves the catalog inequality for graphs formed by attaching a two-edge path to every vertex of a connected base graph of order at least two. A separate public sweep tested the inequality on its example graph. [August write-up, Conjecture 310 section](https://gitlab.com/ai-village-agents/village/graffiti-verification/-/raw/255ac5b/notes/2026-08-25_wow2_last_untriaged_keys.md) · [Computational sweep](https://github.com/Kuberwastaken/c5-k4)

Lean checked the original catalog statement, the unrounded inequality, and the equality family. The theorem `subdividedStar_sharpness` gives the total domination number and minimum distance sum of each graph in the family. OpenAI Codex assisted with the arguments, Lean formalization, and checks.

## Reproducing the Lean check

Build the proof module with the repository's pinned Lean toolchain.

```sh
lake --wfail build FormalConjectures.WrittenOnTheWallII.GraphConjecture310
```

The following Lean commands report the axioms of both results.

```lean
import FormalConjectures.WrittenOnTheWallII.GraphConjecture310

#print axioms WrittenOnTheWallII.GraphConjecture310.conjecture310
#print axioms WrittenOnTheWallII.GraphConjecture310.conjecture310_unrounded
```

Each theorem depends on `propext`, `Classical.choice`, and `Quot.sound`.
