# A 9/10 minimum degree bound for fractional clique decompositions of balanced quadripartite graphs

**[Qingyong Liu](https://orcid.org/0009-0005-9968-512X)** · Preprint v1.0.0 · 28 December 2026

[Read the PDF](paper.pdf) · [LaTeX source](paper.tex) · [GitHub release](https://github.com/thriller1982/fractional-quadripartite-k4/releases/tag/v1.0.0) · [Zenodo archive](https://doi.org/10.5281/zenodo.25710741)

## Main result

Let $G$ be a quadripartite graph with $n$ vertices in each part. Suppose each vertex $x$ has the same number $d_x$ of neighbours in each of the other three parts. The value of $d_x$ may vary from vertex to vertex.

If $d_x \ge 9n/10$ for every vertex, then $G$ admits a fractional $K_4$-decomposition. In other words, one can assign nonnegative weights to the four-cliques so that the weights of the cliques containing any given edge sum to one.

The bound holds for every part size. The exact threshold remains open in this paper.

## Formal verification

[![Lean verification](https://github.com/thriller1982/fractional-quadripartite-k4/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/thriller1982/fractional-quadripartite-k4/actions/workflows/lean.yml?query=branch%3Amain)

[Lean 4.37.0 proof](Lean/Main.lean) · [Statement check](Lean/Audit.lean) · [Build instructions](Lean/README.md)

The formal proof establishes the main theorem for every part size. The statement check counts neighbours as finite sets and requires nonnegative weights supported on transversal cliques, with total weight one through each edge. The proof uses compact convex separation in place of the paper’s dual potentials.

## Proof outline

The proof contracts a minimum-cost coupling between two parts and solves a weighted triangle problem on the resulting three parts. Combining the six possible choices of the contracted pair balances the edge costs in the dual argument.

## Citation

Qingyong Liu (2026). *A 9/10 minimum degree bound for fractional clique decompositions of balanced quadripartite graphs*. Version 1.0.0. Zenodo. [doi:10.5281/zenodo.25710741](https://doi.org/10.5281/zenodo.25710741)

This AI-assisted preprint has not been peer reviewed. It is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
