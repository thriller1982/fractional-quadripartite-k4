module
public import Rectangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Quadripartite
open Finset Classical
@[expose] public section
noncomputable section
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

set_option maxHeartbeats 1200000
variable {D : ℝ}

structure Block (X : Type) [Fintype X] (D : ℝ) where
  base : Law X
  s : Law X
  b : X → ℝ
  h : Tilt base s b D

structure Across (P : Block X D) (Q : Block Y D) (E : X → Y → ℝ) : Prop where
  bin : ∀ x y, E x y = 0 ∨ E x y = 1
  row : ∀ x, ∑ y, Q.base.mass y*E x y = P.b x
  col : ∀ y, ∑ x, P.base.mass x*E x y = Q.b y

variable {P : Block X D} {Q : Block Y D} {R : Block Z D} {E : X → Y → ℝ}

theorem Block.pos (P : Block X D) (x : X) : 0 < P.b x := by linarith [(P.h.bounds x).1]
theorem Block.dpos (P : Block X D) : 0 < D := by linarith [P.h.range.1]

theorem Block.mean (P : Block X D) :
    ∑ x,P.s.mass x*extra (P.b x) = (D-0.9)/D := by
  have eq (x : X) : P.s.mass x*extra (P.b x) =
      (P.base.mass x*P.b x-0.9*P.base.mass x)/D := by
    have hd := P.dpos
    have hb := P.pos x
    rw [P.h.mass]; unfold extra; field_simp
  simp_rw [eq]; rw [← divSum,sum_sub_distrib,← mul_sum,P.h.mean,P.base.total,mul_one]

theorem Across.flip (h : Across P Q E) : Across Q P (fun y x => E x y) :=
  ⟨fun y x => h.bin x y,h.col,h.row⟩

theorem Across.missing (h : Across P Q E) (y : Y) :
    ∑ x,P.s.mass x*((1-E x y)/P.b x) = (1-Q.b y)/D := by
  have eq (x : X) : P.s.mass x*((1-E x y)/P.b x) =
      (P.base.mass x-P.base.mass x*E x y)/D := by
    have hd := P.dpos
    have hb := P.pos x
    rw [P.h.mass]; field_simp
  simp_rw [eq]; rw [← divSum,sum_sub_distrib,P.base.total,h.col]

def Across.profile (h : Across P Q E) (p : Law Z) (f : Z → X)
    (hf : ∀ u : X → ℝ, ∑ a,p.mass a*u (f a) = ∑ x,P.s.mass x*u x) :
    Profile p Q.base D Q.b where
  deg a := P.b (f a)
  miss a y := 1-E (f a) y
  bounds a := P.h.bounds (f a)
  binary a y := by rcases h.bin (f a) y with k|k <;> simp [k]
  row a := by simp_rw [mul_sub,mul_one]; rw [sum_sub_distrib,Q.base.total,h.row]
  col y := (hf (fun x => (1-E x y)/P.b x)).trans (h.missing y)
  mean := (hf (fun x => extra (P.b x))).trans P.mean

def opposite (P : Block X D) (Q : Block Y D) (E : X → Y → ℝ) (x : X) (y : Y) :=
  78/100*D*E x y/(P.b x*Q.b y)

theorem Across.opRow (h : Across P Q E) (x : X) :
    ∑ y,Q.s.mass y*opposite P Q E x y = 78/100 := by
  have eq (y : Y) : Q.s.mass y*opposite P Q E x y = 78/100/P.b x*(Q.base.mass y*E x y) := by
    have hd := P.dpos
    have hx := P.pos x
    have hy := Q.pos y
    rw [Q.h.mass]; unfold opposite; field_simp
  simp_rw [eq]; rw [← mul_sum,h.row,div_mul_cancel₀ _ (P.pos x).ne']

theorem Across.special (h : Across P Q E) :
    Special P.s Q.s (opposite P Q E) (fun x => extra (P.b x)) (fun y => extra (Q.b y))
      ((D-0.9)/D) := by
  have hd := P.dpos
  have he (x : X) := extraRange (P.h.bounds x).1 (P.h.bounds x).2
  have hf (y : Y) := extraRange (Q.h.bounds y).1 (Q.h.bounds y).2
  refine ⟨⟨?_,?_,h.opRow,?_⟩,P.mean,Q.mean,⟨div_nonneg (by linarith [P.h.range.1]) hd.le,
    (div_le_iff₀ hd).mpr (by linarith [P.h.range.2])⟩,
    fun x => ⟨(he x).1,by linarith [(he x).2]⟩,fun y => ⟨(hf y).1,by linarith [(hf y).2]⟩,?_⟩
  · intro x y
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd.le)
      (by rcases h.bin x y with k|k <;> simp [k])) (mul_pos (P.pos x) (Q.pos y)).le
  · intro x y
    apply (div_le_one (mul_pos (P.pos x) (Q.pos y))).mpr
    have hk := mul_le_mul (P.h.bounds x).1 (Q.h.bounds y).1 (by norm_num) (P.pos x).le
    rcases h.bin x y with k|k <;> rw [k] <;> linarith [P.h.range.2]
  · intro y; simpa only [opposite,mul_comm (Q.b y) (P.b _)] using h.flip.opRow y
  · intro x y
    have hx := P.pos x
    have hy := Q.pos y
    unfold opposite extra
    field_simp
    rcases h.bin x y with k|k <;> rw [k] <;> linarith

theorem oppositeMass (P : Block X D) (Q : Block Y D) (E : X → Y → ℝ) (x : X) (y : Y) :
    weighted P.s Q.s (opposite P Q E) x y =
    78/100/D*(P.base.mass x*Q.base.mass y*E x y) := by
  have hd := P.dpos
  have hx := P.pos x
  have hy := Q.pos y
  unfold weighted opposite; rw [P.h.mass,Q.h.mass]; field_simp


def bridge (M : X → Y → ℝ) (hm : Joint P.s Q.s 1 M)
    {A : X → Z → ℝ} {B : Y → Z → ℝ} (ha : Across P R A) (hb : Across Q R B) :=
  capD (ha.profile (paired M hm) Prod.fst (leftMean M hm))
    (hb.profile (paired M hm) Prod.snd (rightMean M hm))

theorem bridgeBound (M : X → Y → ℝ) (hm : Joint P.s Q.s 1 M)
    {A : X → Z → ℝ} {B : Y → Z → ℝ} (ha : Across P R A) (hb : Across Q R B)
    (x : X) (y : Y) (z : Z) :
    weighted (paired M hm) R.s (bridge M hm ha hb) (x,y) z ≤
      M x y * (0.975*R.base.mass z*A x z/P.b x) := by
  have hx := P.pos x
  have hz := R.pos z
  have hd := R.dpos
  let u := max (P.b x) (Q.b y)
  have hu : P.b x ≤ u := le_max_left _ _
  have hu0 := hx.trans_le hu
  change M x y*R.s.mass z*((1-(1-A x z))*(1-(1-B y z))*limit D u (R.b z)) ≤ _
  rw [sub_sub_cancel,sub_sub_cancel,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hm.pos x y)
  rcases ha.bin x z with h|h
  · simp [h]
  rw [h,one_mul,mul_one]
  have hl : B y z*limit D u (R.b z) ≤ 0.975*D/(P.b x*R.b z) := by
    rcases hb.bin y z with k|k
    · rw [k,zero_mul]; exact div_nonneg (mul_nonneg (by norm_num) hd.le) (mul_pos hx hz).le
    rw [k,one_mul]
    exact (min_le_right _ _).trans (div_le_div_of_nonneg_left
      (mul_nonneg (by norm_num) hd.le) (mul_pos hx hz) (mul_le_mul_of_nonneg_right hu hz.le))
  refine (mul_le_mul_of_nonneg_left hl (R.s.pos z)).trans_eq ?_
  rw [R.h.mass]; field_simp

theorem bridgePair (M : X → Y → ℝ) (hm : Joint P.s Q.s 1 M)
    {A : X → Z → ℝ} {B : Y → Z → ℝ} (ha : Across P R A) (hb : Across Q R B)
    (V : X × Y → Z → ℝ)
    (hv : ∀ a z, V a z ≤ weighted (paired M hm) R.s (bridge M hm ha hb) a z) :
    (∀ x z, ∑ y,V (x,y) z ≤ 0.975/D*(P.base.mass x*R.base.mass z*A x z)) ∧
    (∀ y z, ∑ x,V (x,y) z ≤ 0.975/D*(Q.base.mass y*R.base.mass z*B y z)) := by
  have hd := R.dpos
  constructor
  · intro x z
    refine (sum_le_sum fun y _ => (hv (x,y) z).trans (bridgeBound M hm ha hb x y z)).trans_eq ?_
    have hx := P.pos x
    rw [← sum_mul,hm.row,P.h.mass]; field_simp
  · intro y z
    have hm' : Joint Q.s P.s 1 (fun y x => M x y) := ⟨fun y x => hm.pos x y,hm.col,hm.row⟩
    have he (x : X) : V (x,y) z ≤ weighted (paired _ hm') R.s (bridge _ hm' hb ha) (y,x) z := by
      refine (hv (x,y) z).trans_eq ?_
      simp only [weighted,paired,bridge,capD,allowed,Across.profile,max_comm (P.b x) (Q.b y),
        mul_comm (1-(1-A x z)) (1-(1-B y z))]
    refine (sum_le_sum fun x _ => (he x).trans (bridgeBound _ hm' hb ha y x z)).trans_eq ?_
    have hy := Q.pos y
    rw [← sum_mul,hm.col,Q.h.mass]; field_simp

#print axioms Across.special
#print axioms bridgePair
end
end
end Quadripartite
