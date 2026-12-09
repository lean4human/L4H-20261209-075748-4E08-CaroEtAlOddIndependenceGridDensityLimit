# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Caro, Petruševski, Škrekovski and Tuza’s Conjecture 28 on odd independence density in integer grids

## Original statement

    For each positive integer $d$, let $G_{d;\infty}$ be the Cartesian product of $d$ doubly infinite paths on the vertex set $\mathbb Z^d$. Let $\varrho_{\mathrm{od}}(G_{d;\infty})$ be its odd independence density. Decide whether the following conjecture holds as $d$ tends to infinity through the positive integers.
    
    $$\lim_{d\to\infty}\varrho_{\mathrm{od}}(G_{d;\infty})=\frac{1}{3}.$$

## Source or original work

    Yair Caro, Mirko Petruševski, Riste Škrekovski and Zsolt Tuza. The odd independence number of graphs, II: Finite and infinite grids and chessboard graphs. arXiv:2510.01897v1 (2 October 2025). §6.1, Conjecture 28, p. 26. The density is defined in the paragraph immediately preceding Proposition 13 on p. 10.

## Definitions and assumptions

    Two grid vertices are adjacent if they differ by $1$ in absolute value in exactly one coordinate and agree in the others. An odd independent set $S$ is an independent set such that every vertex outside $S$ has either zero or an odd number of neighbors in $S$. For a positive integer $n$ and $a\in\mathbb Z^d$, put $B_n(a)=a+\{0,\ldots,n-1\}^d$. The density is $\sup_S\limsup_{n\to\infty}\sup_{a\in\mathbb Z^d}|S\cap B_n(a)|/n^d$, where $S$ ranges over all odd independent sets of the grid.
