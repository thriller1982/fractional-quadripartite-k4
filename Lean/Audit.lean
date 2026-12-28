module
import Gluing
import Marginals
import Projection
import Triangle
import Density
import Estimates
import Rectangle
import Blocks
import Quad
import Rotate
import Six
public import Main
import Insertion
import Bounds
import Reduction
import Quadripartite
import Link
import Capacity
import Separation
import Repair

#print axioms Quadripartite.capacityCut
#print axioms Quadripartite.threeCosts
#print axioms Quadripartite.sixCosts
#print axioms Quadripartite.squareLower
#print axioms Quadripartite.linkRemainder
#print axioms Quadripartite.linkCombine
#print axioms Quadripartite.largeLinkCut
#print axioms Quadripartite.smallLinkCut
#print axioms Quadripartite.transport
#print axioms Quadripartite.attainable

#print axioms Quadripartite.repair
#print axioms Quadripartite.realize

#print axioms Quadripartite.decompose_of_load
#print axioms Quadripartite.decompose_of_repair

#print axioms Quadripartite.capSlack
#print axioms Quadripartite.columnDeficit
#print axioms Quadripartite.averageDeficit
#print axioms Quadripartite.rowFloor
#print axioms Quadripartite.insertionCut

#print axioms Quadripartite.transportWeighted
#print axioms Quadripartite.rectangleRows
#print axioms Quadripartite.insertBound
#print axioms Quadripartite.regularInsertion
#print axioms Quadripartite.weightedInsertion
#print axioms Quadripartite.incidentTransport

#print axioms Quadripartite.glue
#print axioms Quadripartite.assemble
#print axioms Quadripartite.allowance_total
#print axioms Quadripartite.decomposition_of_six

#print axioms Quadripartite.coupling_symmetry

#print axioms Quadripartite.projectLink
#print axioms Quadripartite.shrinkLink
#print axioms Quadripartite.shareBounds
#print axioms Quadripartite.margins_of_vertices
#print axioms Quadripartite.six_of_vertex_masses

#print axioms Quadripartite.triLoad
#print axioms Quadripartite.triLines
#print axioms Quadripartite.joinTriangle

#print axioms Quadripartite.Regular.joint
#print axioms Quadripartite.extension
#print axioms Quadripartite.regularExtension
#print axioms Quadripartite.weightedExtension
#print axioms Quadripartite.triangleMeasure

#print axioms Quadripartite.limitSlack
#print axioms Quadripartite.rowScalar
#print axioms Quadripartite.columnScalar
#print axioms Quadripartite.capPoint
#print axioms Quadripartite.capRow
#print axioms Quadripartite.capColumn

#print axioms Quadripartite.capRectangle
#print axioms Quadripartite.capAverage
#print axioms Quadripartite.capRegular

#print axioms Quadripartite.Across.special
#print axioms Quadripartite.bridgePair
#print axioms Quadripartite.oppositeMass

#print axioms Quadripartite.contractFour

#print axioms Quadripartite.sixProjections
#print axioms Quadripartite.oneInsertion

#print axioms Quadripartite.jointSystem

#print axioms Quadripartite.edgeDegree
#print axioms Quadripartite.denseSystem
#print axioms Quadripartite.tupleDecomposition
#print axioms Quadripartite.nineTenths
#print axioms Quadripartite.fractionalK4

-- Check the paper's statement directly, using neighbour sets and
-- a raw adjacency table, independently of the definitions in Target.
namespace Quadripartite
open Finset

public theorem paperStatement (n : ℕ) (adj : Fin 4 → Fin n → Fin 4 → Fin n → Bool)
    (symm : ∀ i x j y, adj i x j y = adj j y i x)
    (within : ∀ i x y, adj i x i y = false)
    (degrees : ∀ i x, ∃ d : ℕ, 9*n ≤ 10*d ∧ ∀ j, j ≠ i →
      (univ.filter (fun y => adj i x j y = true)).card = d) :
    ∃ w : (Fin 4 → Fin n) → ℝ, (∀ t, 0 ≤ w t) ∧
      (∀ t, w t ≠ 0 → ∀ i j, i ≠ j → adj i (t i) j (t j) = true) ∧
      ∀ i x j y, adj i x j y = true →
        (∑ t : Fin 4 → Fin n, if t i = x ∧ t j = y then w t else 0) = 1 := by
  apply fractionalK4 (Graph.mk adj symm within)
  intro i x
  obtain ⟨d,hd,h⟩ := degrees i x
  refine ⟨d,hd,fun j hj => ?_⟩
  change ((List.finRange n).filter (adj i x j)).length = d
  have eq : ((List.finRange n).filter (adj i x j)).toFinset =
      univ.filter (fun y => adj i x j y = true) := by ext; simp
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _),eq,h j hj]

end Quadripartite
#print axioms Quadripartite.paperStatement
