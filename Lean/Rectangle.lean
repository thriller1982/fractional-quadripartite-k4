module
public import Estimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Quadripartite
open Finset Classical
@[expose] public section
noncomputable section
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

set_option maxHeartbeats 1000000

structure Tilt (r s : Law Z) (b : Z → ℝ) (D : ℝ) : Prop where
  range : 0.9 ≤ D ∧ D ≤ 1
  bounds : ∀ z, 0.9 ≤ b z ∧ b z ≤ 1
  mean : ∑ z, r.mass z*b z = D
  mass : ∀ z, s.mass z = r.mass z*b z/D

variable {p : Law X} {r s : Law Z} {b : Z → ℝ} {D : ℝ}
variable (I J : Profile p r D b)

def feeR (a : X) (z : Z) := (I.deg a*I.miss a z/b z+slack (I.deg a)/D)/2
def feeC (a : X) (z : Z) := (b z*(I.miss a z/I.deg a)+slack (b z)/D)/2

theorem fees (h : Tilt r s b D) (a : X) (z : Z) :
    0 ≤ feeR I a z ∧ 0 ≤ feeC I a z ∧
      I.miss a z+(slack (I.deg a)+slack (b z))/(2*D) ≤ feeR I a z+feeC I a z := by
  have hi : 0 < I.deg a := by linarith [(I.bounds a).1]
  have hb : 0 < b z := by linarith [(h.bounds z).1]
  have hd : 0 < D := by linarith [h.range.1]
  unfold feeR feeC
  refine ⟨div_nonneg (add_nonneg (div_nonneg (mul_nonneg hi.le (I.missRange a z).1) hb.le)
    (div_nonneg (slackNonneg (I.bounds a).1) hd.le)) (by norm_num),
    div_nonneg (add_nonneg (mul_nonneg hb.le (div_nonneg (I.missRange a z).1 hi.le))
      (div_nonneg (slackNonneg (h.bounds z).1) hd.le)) (by norm_num),?_⟩
  have h1 : 2*I.miss a z ≤ I.deg a*I.miss a z/b z+b z*(I.miss a z/I.deg a) := by
    field_simp
    nlinarith [mul_nonneg (I.missRange a z).1 (sq_nonneg (I.deg a-b z))]
  have eq : (slack (I.deg a)+slack (b z))/(2*D) =
      (slack (I.deg a)/D+slack (b z)/D)/2 := by ring
  rw [eq]; linarith

theorem feeRow (h : Tilt r s b D) (a : X) :
    ∑ z, s.mass z*feeR I a z ≤ 0.05 := by
  have hd : 0 < D := by linarith [h.range.1]
  have eq (z : Z) : s.mass z*feeR I a z =
      I.deg a/(2*D)*(r.mass z*I.miss a z)+slack (I.deg a)/(2*D)*s.mass z := by
    have hb : 0 < b z := by linarith [(h.bounds z).1]
    unfold feeR; rw [h.mass]; field_simp
  simp_rw [eq]; rw [sum_add_distrib,← mul_sum,← mul_sum,I.row,s.total]
  unfold slack; field_simp; linarith [h.range.1]

theorem feeCol (h : Tilt r s b D) (z : Z) :
    ∑ a, p.mass a*feeC I a z ≤ 0.05 := by
  have hd : 0 < D := by linarith [h.range.1]
  have eq (a : X) : p.mass a*feeC I a z =
      b z/2*(p.mass a*(I.miss a z/I.deg a))+slack (b z)/(2*D)*p.mass a := by
    unfold feeC; ring
  simp_rw [eq]; rw [sum_add_distrib,← mul_sum,← mul_sum,I.col,p.total]
  unfold slack; field_simp; linarith [h.range.1]


theorem capRectangle (h : Tilt r s b D) (U : Finset X) (V : Finset Z) :
    (∑ a ∈ U,p.mass a)*(∑ z ∈ V,s.mass z)-((∑ a ∈ U,p.mass a)+(∑ z ∈ V,s.mass z))/10 ≤
      ∑ a ∈ U, ∑ z ∈ V, weighted p s (capD I J) a z := by
  let R := fun a z => feeR I a z + feeR J a z
  let C := fun a z => feeC I a z + feeC J a z
  have pt (a : X) (z : Z) : 1-capD I J a z ≤ R a z+C a z := by
    have h1 := (fees I h a z).2.2
    have h2 := (fees J h a z).2.2
    have h3 := limitSlack h.range.1 (I.bounds a).1 (I.bounds a).2 (J.bounds a).1
      (J.bounds a).2 (h.bounds z).1 (h.bounds z).2
    have h4 : (slack (I.deg a)+slack (J.deg a)+2*slack (b z))/(2*D) =
        (slack (I.deg a)+slack (b z))/(2*D)+(slack (J.deg a)+slack (b z))/(2*D) := by ring
    have h5 : limit D (max (I.deg a) (J.deg a)) (b z) ≤ 1 := min_le_left _ _
    unfold capD R C
    nlinarith [allowLow I J a z,mul_nonneg (sub_nonneg.mpr (allowRange I J a z).2) (sub_nonneg.mpr h5)]
  have hr (a : X) : ∑ z ∈ V,p.mass a*s.mass z*R a z ≤ p.mass a*0.1 := by
    simp_rw [mul_assoc]; rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (p.pos a)
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ V) (fun z _ _ =>
      mul_nonneg (s.pos z) (add_nonneg (fees I h a z).1 (fees J h a z).1))).trans ?_
    simp_rw [mul_add,sum_add_distrib]; linarith [feeRow I h a,feeRow J h a]
  have hc (z : Z) : ∑ a ∈ U,p.mass a*s.mass z*C a z ≤ s.mass z*0.1 := by
    simp_rw [mul_comm (p.mass _) (s.mass z),mul_assoc]; rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (s.pos z)
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun a _ _ =>
      mul_nonneg (p.pos a) (add_nonneg (fees I h a z).2.1 (fees J h a z).2.1))).trans ?_
    simp_rw [mul_add,sum_add_distrib]; linarith [feeCol I h z,feeCol J h z]
  have hsum := sum_le_sum (s := U) fun a _ => sum_le_sum (s := V) fun z _ =>
    mul_le_mul_of_nonneg_left (pt a z) (mul_nonneg (p.pos a) (s.pos z))
  simp only [mul_sub,mul_one,mul_add,sum_sub_distrib,sum_add_distrib] at hsum
  have r1 := sum_le_sum (s := U) fun a _ => hr a
  have c1 := sum_le_sum (s := V) fun z _ => hc z
  rw [sum_comm,← sum_mul] at c1
  rw [← sum_mul] at r1
  have he : ∑ a ∈ U, ∑ z ∈ V,p.mass a*s.mass z = (∑ a ∈ U,p.mass a)*(∑ z ∈ V,s.mass z) := by
    simp_rw [← mul_sum,← sum_mul]
  unfold weighted; linarith

theorem epsTotal (h : Tilt r s b D) (V : Finset Z) :
    D*(∑ z ∈ V, s.mass z*eps I z) ≤ 0.1*(D-0.9) := by
  have hd : 0 < D := by linarith [h.range.1]
  have hp (a : X) := (extraRange (I.bounds a).1 (I.bounds a).2).1
  have h1 (z : Z) : s.mass z*eps I z ≤
      ∑ a,p.mass a*extra (I.deg a)*(r.mass z*I.miss a z) := by
    rw [h.mass,eps,← mul_assoc,div_mul_cancel₀ _ hd.ne',mul_sum]
    refine sum_le_sum fun a _ => ?_
    have ht := mul_le_mul_of_nonneg_left (h.bounds z).2
      (mul_nonneg (r.pos z) (mul_nonneg (p.pos a) (mul_nonneg (hp a) (I.missRange a z).1)))
    linarith
  have h2 (a : X) : ∑ z ∈ V, p.mass a*extra (I.deg a)*(r.mass z*I.miss a z) ≤
      0.1*(p.mass a*extra (I.deg a)) := by
    rw [← mul_sum,mul_comm (0.1:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (p.pos a) (hp a))
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ V)
      (fun z _ _ => mul_nonneg (r.pos z) (I.missRange a z).1)).trans ?_
    rw [I.row]; linarith [(I.bounds a).1]
  rw [← le_div_iff₀' hd,mul_div_assoc,← I.mean,mul_sum]
  refine (sum_le_sum (fun z _ => h1 z)).trans ?_
  rw [sum_comm]; exact sum_le_sum (fun a _ => h2 a)

theorem capAverage (h : Tilt r s b D) (V : Finset Z) (hv : 0.78 ≤ ∑ z ∈ V,s.mass z) :
    0.782*(∑ z ∈ V,s.mass z) ≤ ∑ z ∈ V, cols (weighted p s (capD I J)) z := by
  have hd : 0 < D := by linarith [h.range.1]
  let L := fun z => D*(1-∑ a,p.mass a*capD I J a z)
  have col (z : Z) : s.mass z*L z = D*(s.mass z-cols (weighted p s (capD I J)) z) := by
    unfold cols weighted L
    simp_rw [mul_comm (p.mass _) (s.mass z),mul_assoc]
    rw [← mul_sum]; ring
  have he : ∑ z ∈ V,s.mass z*L z =
      D*((∑ z ∈ V,s.mass z)-∑ z ∈ V,cols (weighted p s (capD I J)) z) := by
    simp_rw [col,← mul_sum,sum_sub_distrib]
  have hh (z : Z) := (capColumn I J h.range.1 h.range.2 z (h.bounds z).1 (h.bounds z).2).2
  apply (mul_le_mul_iff_right₀ hd).mp
  rcases le_total D 0.925 with hk|hk
  · have h1 := sum_le_sum (s := V) fun z _ => mul_le_mul_of_nonneg_left ((hh z).1 hk) (s.pos z)
    rw [he] at h1
    simp only [mul_add,sum_add_distrib,← sum_mul] at h1
    have h2 : 0.9*((∑ z ∈ V,s.mass z*eps I z)+(∑ z ∈ V,s.mass z*eps J z)) ≤ 0.2*(D-0.9) := by
      have nn (K : Profile p r D b) := sum_nonneg (s := V) fun z _ =>
        mul_nonneg (s.pos z) (epsBound K h.range.1 z).1
      nlinarith [epsTotal I h V,epsTotal J h V,mul_nonneg (sub_nonneg.mpr h.range.1) (add_nonneg (nn I) (nn J))]
    nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hk),mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr h.range.1)]
  · have h1 := sum_le_sum (s := V) fun z _ => mul_le_mul_of_nonneg_left ((hh z).2 hk) (s.pos z)
    rw [he,← sum_mul] at h1
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ ∑ z ∈ V,s.mass z by linarith)]


theorem capRegular (h : Tilt r s b D) :
    ∃ A : X → Z → ℝ, Regular p s (78/100) A ∧
      ∀ a z, weighted p s A a z ≤ weighted p s (capD I J) a z := by
  have hd : 0 < D := by linarith [h.range.1]
  let U := weighted p s (capD I J)
  have hnn (a : X) (z : Z) : 0 ≤ U a z := by
    have hm : 0 < max (I.deg a) (J.deg a) := lt_of_lt_of_le
      (by linarith [(I.bounds a).1]) (le_max_left _ _)
    exact mul_nonneg (mul_nonneg (p.pos a) (s.pos z)) (mul_nonneg (allowRange I J a z).1
      (le_min zero_le_one (div_nonneg (mul_nonneg (by norm_num) hd.le)
        (mul_nonneg hm.le (by linarith [(h.bounds z).1])))))
  have hub (a : X) (z : Z) : U a z ≤ p.mass a*s.mass z :=
    mul_le_of_le_one_right (mul_nonneg (p.pos a) (s.pos z))
      ((mul_le_of_le_one_right (allowRange I J a z).1 (min_le_left _ _)).trans (allowRange I J a z).2)
  have hr (a : X) : 782/1000*p.mass a ≤ rows U a := by
    have he (z : Z) : U a z = p.mass a/D*(r.mass z*(b z*capD I J a z)) := by
      unfold U weighted; rw [h.mass]; ring
    unfold rows; simp_rw [he]; rw [← mul_sum]
    have hh := mul_le_mul_of_nonneg_left (capRow I J h.range.1 h.range.2 h.bounds h.mean a)
      (div_nonneg (p.pos a) hd.le)
    exact le_trans (by field_simp; linarith) hh
  have hc (z : Z) : 78/100*s.mass z ≤ cols U z := by
    have hh := (capColumn I J h.range.1 h.range.2 z (h.bounds z).1 (h.bounds z).2).1
    have aux : 0.78 ≤ ∑ a,p.mass a*capD I J a z := by
      apply (mul_le_mul_iff_right₀ hd).mp; linarith
    unfold cols U weighted
    simp_rw [mul_comm (p.mass _) (s.mass z),mul_assoc]; rw [← mul_sum]
    linarith [mul_le_mul_of_nonneg_left aux (s.pos z)]
  obtain ⟨v,⟨hv,hvu⟩,hrv,hcv⟩ := incidentTransport p.mass s.mass p.total s.total
    p.pos s.pos U hnn hub hr hc (fun V hk => by
      have hh := capAverage I J h V (by linarith); unfold U; linarith) (capRectangle I J h)
  let A := fun a z => if p.mass a*s.mass z = 0 then (78/100 : ℝ) else v a z/(p.mass a*s.mass z)
  have he (a : X) (z : Z) : weighted p s A a z = v a z := by
    unfold weighted A; split
    next h0 => rw [h0,zero_mul]; exact le_antisymm (hv a z) ((hvu a z).trans ((hub a z).trans_eq h0))
    next h0 => exact mul_div_cancel₀ _ h0
  refine ⟨A,⟨?_,?_,?_,?_⟩,fun a z => (he a z).le.trans (hvu a z)⟩
  · intro a z; unfold A; split
    · norm_num
    · exact div_nonneg (hv a z) (mul_nonneg (p.pos a) (s.pos z))
  · intro a z; unfold A; split
    · norm_num
    next hn =>
      exact (div_le_one (lt_of_le_of_ne (mul_nonneg (p.pos a) (s.pos z)) (Ne.symm hn))).mpr ((hvu a z).trans (hub a z))
  · intro a
    by_cases hz : p.mass a = 0
    · simp [A,hz,← sum_mul,s.total]
    apply mul_left_cancel₀ hz
    rw [mul_sum,mul_comm (p.mass a) (78/100)]
    simp_rw [← mul_assoc]
    change ∑ z, weighted p s A a z = _
    simp_rw [he]; exact congrFun hrv a
  · intro z
    by_cases hz : s.mass z = 0
    · simp [A,hz,← sum_mul,p.total]
    apply mul_left_cancel₀ hz
    rw [mul_sum,mul_comm (s.mass z) (78/100)]
    simp_rw [← mul_assoc,mul_comm (s.mass z) (p.mass _)]
    change ∑ a, weighted p s A a z = _
    simp_rw [he]; exact congrFun hcv z

#print axioms capRectangle
#print axioms capAverage
#print axioms capRegular
end
end
end Quadripartite
