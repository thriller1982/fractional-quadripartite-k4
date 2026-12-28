module
public import Blocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Quadripartite
open Finset Classical
@[expose] public section
noncomputable section
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

set_option maxHeartbeats 1400000

structure Quad (m E F G H K : X → X → ℝ) (w : X → X → X → X → ℝ) : Prop where
  nn : ∀ x y z l, 0 ≤ w x y z l
  first : ∀ x y, ∑ z, ∑ l,w x y z l = m x y
  last : ∀ z l, ∑ x, ∑ y,w x y z l = K z l/6
  xz : ∀ x z, ∑ y, ∑ l,w x y z l ≤ 5/24*E x z
  yz : ∀ y z, ∑ x, ∑ l,w x y z l ≤ 5/24*F y z
  xl : ∀ x l, ∑ y, ∑ z,w x y z l ≤ 5/24*G x l
  yl : ∀ y l, ∑ x, ∑ z,w x y z l ≤ 5/24*H y l

theorem contractFour {D u : ℝ} (hu : 0 < u)
    {P Q R S : Block X D} (hp : ∀ x,P.base.mass x = u) (hq : ∀ y,Q.base.mass y = u)
    (hr : ∀ z,R.base.mass z = u) (hs : ∀ l,S.base.mass l = u)
    {E F G H K : X → X → ℝ} (e : Across P R E) (f : Across Q R F)
    (g : Across P S G) (h : Across Q S H) (k : Across R S K)
    (m : X → X → ℝ) (hm0 : ∀ x y, 0 ≤ m x y)
    (hm1 : ∀ x, u*(∑ y,m x y) = P.b x/6)
    (hm2 : ∀ y, u*(∑ x,m x y) = Q.b y/6) :
    ∃ w, Quad m E F G H K w := by
  have hd := P.dpos
  let M := fun x y => (6*u*u/D)*m x y
  have hm : Joint P.s Q.s 1 M := by
    refine ⟨fun x y => mul_nonneg (div_nonneg (mul_nonneg
      (mul_nonneg (by norm_num) hu.le) hu.le) hd.le) (hm0 x y),?_,?_⟩
    · intro x; unfold M; rw [← mul_sum,P.h.mass,hp,one_mul]
      field_simp; linarith [hm1 x]
    · intro y; unfold M; rw [← mul_sum,Q.h.mass,hq,one_mul]
      field_simp; linarith [hm2 y]
  obtain ⟨A,ha,hA⟩ := capRegular (e.profile (paired M hm) Prod.fst (leftMean M hm))
    (f.profile (paired M hm) Prod.snd (rightMean M hm)) R.h
  obtain ⟨B,hb,hB⟩ := capRegular (g.profile (paired M hm) Prod.fst (leftMean M hm))
    (h.profile (paired M hm) Prod.snd (rightMean M hm)) S.h
  obtain ⟨v,hv,va,vb,vc⟩ := triangleMeasure ha hb k.special
  obtain ⟨ax,ay⟩ := bridgePair M hm e f _ hA
  obtain ⟨bx,by'⟩ := bridgePair M hm g h _ hB
  let c := D/(78/100*6*u*u)
  have hc : 0 < c := div_pos hd (mul_pos (mul_pos (by norm_num) hu) hu)
  have eq (t : ℝ) : c*(0.975/D*(u*u*t)) = 5/24*t := by
    unfold c; field_simp; ring
  refine ⟨fun x y z l => c*v (x,y) z l,⟨fun x y z l => mul_nonneg hc.le (hv _ _ _),?_,?_,?_,?_,?_,?_⟩⟩
  · intro x y; simp_rw [← mul_sum,va,ha.joint.row]
    change c*(78/100*M x y) = _
    unfold M c; field_simp
  · intro z l
    have h1 := vc z l
    rw [Fintype.sum_prod_type,oppositeMass,hr,hs] at h1
    simp_rw [← mul_sum]; rw [h1]; unfold c; field_simp
  · intro x z; simp_rw [← mul_sum,va]; apply (mul_le_mul_of_nonneg_left (ax x z) hc.le).trans_eq
    rw [hp,hr,eq]
  · intro y z; simp_rw [← mul_sum,va]; apply (mul_le_mul_of_nonneg_left (ay y z) hc.le).trans_eq
    rw [hq,hr,eq]
  · intro x l; simp_rw [← mul_sum,vb]; apply (mul_le_mul_of_nonneg_left (bx x l) hc.le).trans_eq
    rw [hp,hs,eq]
  · intro y l; simp_rw [← mul_sum,vb]; apply (mul_le_mul_of_nonneg_left (by' y l) hc.le).trans_eq
    rw [hq,hs,eq]

#print axioms contractFour
end
end
end Quadripartite
