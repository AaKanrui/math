# How many edges hit every triangle?

[日本語](solution.ja.md) · [Proof guide and Lean verification](Verification.md)

For a finite simple graph $G$, let $\nu(G)$ be the largest number of pairwise edge-disjoint triangles and $\tau(G)$ the fewest edges that meet every triangle. Tuza's conjecture asks whether $\tau(G)\leq 2\nu(G)$ for every $G$. Taking all edges of a maximum packing gives $\tau\leq3\nu$; [Vuong](https://arxiv.org/abs/2612.12882v1) lowers the coefficient to $8/3$.

The result here is

$$
235\,\tau(G)\leq624\,\nu(G),
\qquad \frac{624}{235}=\frac83-\frac8{705}.
$$

The proof starts with an optimal arrangement of triangles. One way of covering the graph exchanges parts of that arrangement and repairs the triangles that become exposed. A second way uses a two-coloring. A boundary triangle that adds a cost to the coloring argument also identifies a place where the exchange saves an edge. Counting that saving in both estimates, without double counting edges within either cover, is what improves the coefficient.

The [Lean theorem](TuzaLean/Final.lean) quantifies over every finite simple graph.

The proof and its Lean formalization were developed with AI. This bound is an improvement toward the conjecture, not the conjecture itself.
