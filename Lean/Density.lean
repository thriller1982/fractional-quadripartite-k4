module
public import Triangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Quadripartite
open Finset Classical
@[expose] public section
noncomputable section
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

structure Regular (p : Law X) (q : Law Y) (t : ℝ) (A : X → Y → ℝ) : Prop where
  pos : ∀ x y, 0 ≤ A x y
  bound : ∀ x y, A x y ≤ 1
  row : ∀ x, ∑ y, q.mass y*A x y = t
  col : ∀ y, ∑ x, p.mass x*A x y = t

def weighted (p : Law X) (q : Law Y) (A : X → Y → ℝ) (x : X) (y : Y) :=
  p.mass x*q.mass y*A x y

variable {p : Law X} {q : Law Y} {r : Law Z} {t : ℝ}
    {A : X → Y → ℝ} {B : X → Z → ℝ} {C : Y → Z → ℝ}

theorem Regular.flip (h : Regular p q t A) : Regular q p t (fun y x => A x y) :=
  ⟨fun y x => h.pos x y, fun y x => h.bound x y, h.col,h.row⟩

theorem Regular.joint (h : Regular p q t A) : Joint p q t (weighted p q A) := by
  refine ⟨fun x y => mul_nonneg (mul_nonneg (p.pos x) (q.pos y)) (h.pos x y),?_,?_⟩
  · intro x; unfold weighted; simp_rw [mul_assoc]; rw [← mul_sum,h.row,mul_comm]
  · intro y; unfold weighted
    simp_rw [show ∀ x,p.mass x*q.mass y*A x y = q.mass y*(p.mass x*A x y) from fun x => by ring]
    rw [← mul_sum,h.col,mul_comm]

def paired (M : X → Y → ℝ) (h : Joint p q 1 M) : Law (X × Y) :=
  ⟨fun a => M a.1 a.2,fun a => h.pos _ _,by
    rw [Fintype.sum_prod_type]; simp_rw [h.row,one_mul]; exact p.total⟩

theorem leftMean (M : X → Y → ℝ) (h : Joint p q 1 M) (f : X → ℝ) :
    ∑ a, (paired M h).mass a*f a.1 = ∑ x, p.mass x*f x := by
  rw [Fintype.sum_prod_type]; simp [paired,← sum_mul,h.row]

theorem rightMean (M : X → Y → ℝ) (h : Joint p q 1 M) (f : Y → ℝ) :
    ∑ a, (paired M h).mass a*f a.2 = ∑ y, q.mass y*f y := by
  rw [Fintype.sum_prod_type,sum_comm]; simp [paired,← sum_mul,h.col]

theorem divSum (f : X → ℝ) (s : ℝ) : (∑ x, f x)/s = ∑ x, f x/s := by
  simp_rw [div_eq_mul_inv,sum_mul]

theorem extension (p : Law X) (q : Law Y) (r : Law Z) (t s : ℝ) (ht : 0 < t)
    (hs : 2*t ≤ s) (B : X → Z → ℝ) (C : Y → Z → ℝ)
    (ins : ∀ M, Joint p q 1 M → ∃ v : X × Y → Z → ℝ, 0 ≤ v ∧
      (∀ x y z, v (x,y) z ≤ M x y*r.mass z*B x z) ∧
      (∀ x y z, v (x,y) z ≤ M x y*r.mass z*C y z) ∧
      rows v = (fun a => s*M a.1 a.2) ∧ cols v = (fun z => s*r.mass z)) :
    ExtendsPair p q r t (weighted p r B) (weighted q r C) := by
  intro N hn
  let M := fun x y => N x y/t
  have hm : Joint p q 1 M := by
    refine ⟨fun x y => div_nonneg (hn.pos x y) ht.le,?_,?_⟩
    · intro x; unfold M; rw [← divSum,hn.row,one_mul,mul_comm,mul_div_cancel_right₀ _ ht.ne']
    · intro y; unfold M; rw [← divSum,hn.col,one_mul,mul_comm,mul_div_cancel_right₀ _ ht.ne']
  obtain ⟨v,hv,hb,hc,hr,hl⟩ := ins M hm
  obtain ⟨w,⟨hw,hwv⟩,hw1,hw2⟩ := shrinkLink (fun a : X × Y => M a.1 a.2)
    r.mass v v (2*t) s (by linarith) (by linarith) hs hv le_rfl hr hl
  obtain ⟨h1,h2,h3,_,_,h4⟩ := projectLink p.mass q.mass r.mass M B C w (2*t)
    (funext fun x => (hm.row x).trans (one_mul _)) (funext fun y => (hm.col y).trans (one_mul _))
    hw1 hw2 (fun x y z => (hwv _ _).trans (hb x y z)) (fun x y z => (hwv _ _).trans (hc x y z))
  refine ⟨fun x y z => w (x,y) z/2,fun x y z => div_nonneg (hw _ _) (by norm_num),?_,?_,?_,?_⟩
  · intro x y; rw [← divSum,h1]; unfold M; field_simp
  · intro x z; rw [← divSum]; exact div_le_div_of_nonneg_right (h2 x z) (by norm_num)
  · intro y z; rw [← divSum]; exact div_le_div_of_nonneg_right (h3 y z) (by norm_num)
  · intro z; simp_rw [← divSum]; have h := h4 z; rw [Fintype.sum_prod_type] at h; linarith

theorem regularExtension (hb : Regular p r (78/100) B) (hc : Regular q r (78/100) C) :
    ExtendsPair p q r (78/100*(29/100)) (weighted p r B) (weighted q r C) := by
  apply extension p q r _ (453/1000) (by norm_num) (by norm_num)
  intro M hm
  let P := paired M hm
  let U := fun a : X × Y => fun z => P.mass a*r.mass z*min (B a.1 z) (C a.2 z)
  have nn (a : X × Y) (z : Z) := mul_nonneg (P.pos a) (r.pos z)
  have lo (a : X × Y) (z : Z) : P.mass a*r.mass z*B a.1 z + P.mass a*r.mass z*C a.2 z -
      P.mass a*r.mass z ≤ U a z := by
    unfold U
    rw [← mul_add,← mul_sub_one]
    exact mul_le_mul_of_nonneg_left (le_min (by linarith [hc.bound a.2 z])
      (by linarith [hb.bound a.1 z])) (nn a z)
  have hr (a : X × Y) : 560/1000*P.mass a ≤ rows U a := by
    refine le_trans ?_ (sum_le_sum fun z _ => lo a z)
    rw [sum_sub_distrib,sum_add_distrib]
    simp_rw [mul_assoc]; rw [← mul_sum,← mul_sum,← mul_sum,hb.row,hc.row,r.total]; linarith
  have hl (z : Z) : 560/1000*r.mass z ≤ cols U z := by
    refine le_trans ?_ (sum_le_sum fun a _ => lo a z)
    rw [sum_sub_distrib,sum_add_distrib]
    simp_rw [mul_right_comm (P.mass _) (r.mass z) (B _ z),mul_right_comm (P.mass _) (r.mass z) (C _ z)]
    rw [← sum_mul,← sum_mul,← sum_mul,P.total,leftMean M hm (fun x => B x z),
      rightMean M hm (fun y => C y z),hb.col,hc.col]; linarith
  obtain ⟨v,⟨hv,hvu⟩,h1,h2⟩ := regularInsertion P.mass r.mass P.total r.total P.pos r.pos U
    (fun a z => mul_nonneg (nn a z) (le_min (hb.pos _ _) (hc.pos _ _)))
    (fun a z => mul_le_of_le_one_right (nn a z) ((min_le_left _ _).trans (hb.bound _ _))) hr hl
  exact ⟨v,hv,fun x y z => (hvu _ _).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (nn (x,y) z)),
    fun x y z => (hvu _ _).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (nn (x,y) z)),h1,h2⟩


structure Special (q : Law Y) (r : Law Z) (C : Y → Z → ℝ) (f : Y → ℝ) (g : Z → ℝ)
    (e : ℝ) : Prop where
  reg : Regular q r (78/100) C
  mean1 : ∑ y, q.mass y*f y = e
  mean2 : ∑ z, r.mass z*g z = e
  range : 0 ≤ e ∧ e ≤ 1/10
  left : ∀ y, 0 ≤ f y ∧ f y ≤ 1
  right : ∀ z, 0 ≤ g z ∧ g z ≤ 1
  cap : ∀ y z, (1-e)*(90/78*C y z) ≤ (1-f y)*(1-g z)

variable {f : Y → ℝ} {g : Z → ℝ} {e : ℝ}

theorem Special.flip (h : Special q r C f g e) : Special r q (fun z y => C y z) g f e :=
  ⟨h.reg.flip,h.mean2,h.mean1,h.range,h.right,h.left,fun z y => (h.cap y z).trans_eq (mul_comm _ _)⟩

theorem weightedExtension (hb : Regular p r (78/100) B) (hc : Special q r C f g e) :
    ExtendsPair p q r (78/100*(71/200)) (weighted p r B) (weighted q r C) := by
  apply extension p q r _ (78/90*(64/100)) (by norm_num) (by norm_num)
  intro M hm
  let P := paired M hm
  let S := fun y z => 90/78*C y z
  have hs (y : Y) (z : Z) : 0 ≤ S y z := mul_nonneg (by norm_num) (hc.reg.pos y z)
  have sr (y : Y) : ∑ z, r.mass z*S y z = 9/10 := by
    unfold S; simp_rw [mul_left_comm (r.mass _) (90/78)]
    rw [← mul_sum,hc.reg.row]; norm_num
  have sc (z : Z) : ∑ y, q.mass y*S y z = 9/10 := by
    unfold S; simp_rw [mul_left_comm (q.mass _) (90/78)]
    rw [← mul_sum,hc.reg.col]; norm_num
  obtain ⟨v,⟨hv,hvu⟩,hr,hl⟩ := weightedInsertion P.mass r.mass (fun a => f a.2) g
    (fun a z => B a.1 z) (fun a z => S a.2 z) e P.total r.total
    ((rightMean M hm f).trans hc.mean1) hc.mean2 hc.range.1 hc.range.2 P.pos r.pos
    (fun a => (hc.left a.2).1) (fun a => (hc.left a.2).2)
    (fun z => (hc.right z).1) (fun z => (hc.right z).2)
    (fun a z => hc.cap a.2 z) (fun a z => hb.pos a.1 z) (fun a z => hb.bound a.1 z)
    (fun a z => hs a.2 z) (fun a => hb.row a.1) (fun a => sr a.2)
    (fun z => (leftMean M hm (fun x => B x z)).trans (hb.col z))
    (fun z => (rightMean M hm (fun y => S y z)).trans (sc z))
  have lim (x : X) (y : Y) (z : Z) :
      78/90*v (x,y) z ≤ M x y*r.mass z*(B x z*C y z) := by
    refine (mul_le_mul_of_nonneg_left (hvu (x,y) z) (by norm_num : (0:ℝ) ≤ 78/90)).trans_eq ?_
    change 78/90*(M x y*r.mass z*(B x z*(90/78*C y z))) = _
    ring
  have nn (x : X) (y : Y) (z : Z) := mul_nonneg (hm.pos x y) (r.pos z)
  refine ⟨fun a z => 78/90*v a z,fun a z => mul_nonneg (by norm_num) (hv a z),
    fun x y z => (lim x y z).trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (hb.pos x z) (hc.reg.bound y z)) (nn x y z)),
    fun x y z => (lim x y z).trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (hc.reg.pos y z) (hb.bound x z)) (nn x y z)),?_,?_⟩
  · funext a
    change ∑ z, 78/90*v a z = 78/90*(64/100)*P.mass a
    rw [← mul_sum,show ∑ z, v a z = 64/100*P.mass a from congrFun hr a,mul_assoc]
  · funext z
    change ∑ a, 78/90*v a z = 78/90*(64/100)*r.mass z
    rw [← mul_sum,show ∑ a, v a z = 64/100*r.mass z from congrFun hl z,mul_assoc]

theorem triangleMeasure (ha : Regular p q (78/100) A) (hb : Regular p r (78/100) B)
    (hc : Special q r C f g e) :
    ∃ w : X → Y → Z → ℝ, (∀ x y z, 0 ≤ w x y z) ∧
      (∀ x y, ∑ z, w x y z = weighted p q A x y) ∧
      (∀ x z, ∑ y, w x y z = weighted p r B x z) ∧
      (∀ y z, ∑ x, w x y z = weighted q r C y z) := by
  have flipW {U V : Type} [Fintype U] [Fintype V] (u : Law U) (v : Law V) (D : U → V → ℝ) :
      weighted v u (fun j i => D i j) = fun j i => weighted u v D i j := by
    funext j i; unfold weighted; rw [mul_comm (v.mass j)]
  apply joinTriangle p q r _ _ _ ha.joint hb.joint hc.reg.joint (weightedExtension hb hc)
  · rw [← flipW q r C]; exact weightedExtension ha hc.flip
  · rw [← flipW p q A,← flipW p r B]; exact regularExtension ha.flip hb.flip

#print axioms regularExtension
#print axioms weightedExtension
#print axioms triangleMeasure
end
end
end Quadripartite
