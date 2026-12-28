# Lean proof of the 9/10 bound

[Main.lean](Main.lean) proves the main theorem of the
[quadripartite preprint](../paper.pdf) in Lean 4.37.0.

For every part size $n$, suppose each vertex has the same degree into
each of the other three parts and this degree is at least $9n/10$.
The degree may vary between vertices. There is a nonnegative real weight
on each transversal four-clique such that the weights through every edge
sum to one.

- [Quadripartite.fractionalK4](Main.lean) states the result directly for a
  weight function on all transversal tuples. It proves that nonzero
  weights occur only on cliques.
- [Quadripartite.nineTenths](Main.lean) proves the original
  [Target ℝ](Quadripartite.lean), with a finite list of weighted cliques.
  Both formulations include the empty graph.

## Verification

From this directory, with the toolchain specified in [lean-toolchain](lean-toolchain)
and the pinned dependencies in [lake-manifest.json](lake-manifest.json), run

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean > audit.log
python3 audit.py audit.log
```

[GitHub Actions](../.github/workflows/lean.yml) builds the project and
checks [the axiom reports](Audit.lean) for both theorem statements and
the supporting results. The allowed dependencies are `propext`,
`Classical.choice` and `Quot.sound`.

## Proof guide

The formal proof uses compact convex separation to combine insertions.
This replaces the minimum-cost dual potentials in the written argument.
The result concerns the stated upper bound. It does not determine the
exact threshold or certify every intermediate claim in the PDF.

1. [Capacity](Capacity.lean), [Link](Link.lean), [Bounds](Bounds.lean)
   and [Insertion](Insertion.lean) establish the finite transportation
   and link estimates.
2. [Estimates](Estimates.lean) and [Rectangle](Rectangle.lean) prove
   the capacity conditions for the contracted graph.
3. [Projection](Projection.lean), [Triangle](Triangle.lean) and
   [Density](Density.lean) construct a triangle measure with all three
   prescribed pair projections.
4. [Blocks](Blocks.lean) and [Quad](Quad.lean) expand that measure
   back to four parts. [Rotate](Rotate.lean) handles all six choices
   of the contracted pair.
5. [Six](Six.lean) combines the insertions using the general assembly
   theorem in [Gluing](Gluing.lean), based on [Separation](Separation.lean)
   and [Repair](Repair.lean). [Main](Main.lean) specializes the result
   to the graph in [Quadripartite](Quadripartite.lean).

The alternative edge-indexed reductions in [Reduction](Reduction.lean),
[Gluing](Gluing.lean) and [Marginals](Marginals.lean) are also checked.
The final proof uses all vertex pairs, assigning zero target mass to
nonedges.
