# Lean verification in progress

This branch contains proof components for the quadripartite preprint. The
full 9/10 theorem is still open in this formalization. A successful job
checks the declarations in Audit.lean only.

Use Lean 4.37.0 with the pinned Mathlib commit in lake-manifest.json.
From this directory run

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean > audit.log
python3 audit.py audit.log
```

- Quadripartite defines the graph and the goal. It proves the final
  arithmetic of the first cut criterion and both cost summations.
- Link proves the scalar implication from the two rectangle estimates
  of Section 3, with masses expressed in thousandths.
- Capacity proves the real capacitated transportation criterion by
  minimizing squared row and column errors on the capacity box.
- Separation and Repair show how a family of corrections by pair
  couplings suffices to recover exact loads. This avoids choosing dual
  vertex potentials.

The graph-dependent construction of the corrections, including the
weighted degree bounds and compatible insertions, is not yet verified.

Bounds proves the scalar cap inequality in Section 2. Reduction converts
incidence loads to a decomposition and states the remaining coupling
hypothesis explicitly in decompose_of_repair.

Insertion proves the weighted rectangular transport criterion, the
Section 2 cut implication given the required density estimates, the
weighted link estimate of Section 3, and a rational 453/1000 insertion
bound for the 560/1000 marginal hypothesis in Section 4.

Gluing proves the exact decomposition conditional on SixInsertions.
The auxiliary matrices have prescribed sums along rows and columns.
Marginals checks that the extra swapped-row condition makes them symmetric.
The implication from DenseBalanced to SixInsertions is still missing.

Projection verifies insertion scaling, the projections onto the two
remaining pairs, and explicit rational shares for the three links.
Marginals also derives the required edge sums and a uniform bound on
individual clique weights from the prescribed vertex masses. The
construction of those measures under the degree hypothesis remains open.

Triangle and Density prove the tripartite measure theorem from Section 4.
The proof combines three insertions by compact convex separation. The
result triangleMeasure checks all three pair marginals simultaneously.
