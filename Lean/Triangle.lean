module
public import Projection
public import Gluing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Quadripartite
open Finset Classical
@[expose] public section
noncomputable section
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

structure Law (X : Type) [Fintype X] where
  mass : X → ℝ
  pos : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

structure Joint (p : Law X) (q : Law Y) (t : ℝ) (M : X → Y → ℝ) : Prop where
  pos : ∀ x y, 0 ≤ M x y
  row : ∀ x, ∑ y, M x y = t*p.mass x
  col : ∀ y, ∑ x, M x y = t*q.mass y

def ExtendsPair (p : Law X) (q : Law Y) (r : Law Z) (t : ℝ)
    (A : X → Z → ℝ) (B : Y → Z → ℝ) :=
  ∀ M, Joint p q t M → ∃ w : X → Y → Z → ℝ, (∀ x y z, 0 ≤ w x y z) ∧
    (∀ x y, ∑ z, w x y z = M x y) ∧
    (∀ x z, ∑ y, w x y z ≤ A x z/2) ∧
    (∀ y z, ∑ x, w x y z ≤ B y z/2) ∧
    (∀ z, ∑ x, ∑ y, w x y z = t*r.mass z)

abbrev TriE (X Y Z : Type) := (X × Y) ⊕ (X × Z) ⊕ (Y × Z)

def coord (A : X → Y → ℝ) (B : X → Z → ℝ) (C : Y → Z → ℝ) : TriE X Y Z → ℝ
  | .inl (x,y) => A x y
  | .inr (.inl (x,z)) => B x z
  | .inr (.inr (y,z)) => C y z

def triInc (a : X × Y × Z) : TriE X Y Z → ℝ :=
  coord (fun x y => if a.1 = x ∧ a.2.1 = y then 1 else 0)
    (fun x z => if a.1 = x ∧ a.2.2 = z then 1 else 0)
    (fun y z => if a.2.1 = y ∧ a.2.2 = z then 1 else 0)

theorem triLoad (w : X → Y → Z → ℝ) :
    loads triInc (fun a => w a.1 a.2.1 a.2.2) =
    coord (fun x y => ∑ z, w x y z) (fun x z => ∑ y, w x y z)
      (fun y z => ∑ x, w x y z) := by
  funext e
  rcases e with ⟨x,y⟩ | (⟨x,z⟩ | ⟨y,z⟩) <;>
    simp [loads, triInc, coord, Fintype.sum_prod_type, ite_mul, ite_and]

abbrev Lines (X Y Z : Type) := (X ⊕ Y) ⊕ (X ⊕ Z) ⊕ (Y ⊕ Z)

def line : Lines X Y Z → Finset (TriE X Y Z)
  | .inl (.inl x) => univ.image fun y => .inl (x,y)
  | .inl (.inr y) => univ.image fun x => .inl (x,y)
  | .inr (.inl (.inl x)) => univ.image fun z => .inr (.inl (x,z))
  | .inr (.inl (.inr z)) => univ.image fun x => .inr (.inl (x,z))
  | .inr (.inr (.inl y)) => univ.image fun z => .inr (.inr (y,z))
  | .inr (.inr (.inr z)) => univ.image fun y => .inr (.inr (y,z))

theorem triLines (A : X → Y → ℝ) (B : X → Z → ℝ) (C : Y → Z → ℝ)
    (m : TriE X Y Z → ℝ) :
    HasMargins line m (coord A B C) ↔
      (∀ x, ∑ y, m (.inl (x,y)) = ∑ y, A x y) ∧
      (∀ y, ∑ x, m (.inl (x,y)) = ∑ x, A x y) ∧
      (∀ x, ∑ z, m (.inr (.inl (x,z))) = ∑ z, B x z) ∧
      (∀ z, ∑ x, m (.inr (.inl (x,z))) = ∑ x, B x z) ∧
      (∀ y, ∑ z, m (.inr (.inr (y,z))) = ∑ z, C y z) ∧
      (∀ z, ∑ y, m (.inr (.inr (y,z))) = ∑ y, C y z) := by
  simp only [HasMargins, Sum.forall, line, and_assoc]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))
  all_goals
    apply forall_congr'
    intro i
    rw [sum_image (by simp [Set.InjOn]),sum_image (by simp [Set.InjOn])]
    rfl

private theorem jointBound {p : Law X} {q : Law Y} {t : ℝ} {M : X → Y → ℝ}
    (h : Joint p q t M) (x : X) (y : Y) : M x y ≤ t := by
  calc
    _ ≤ ∑ j, M x j := single_le_sum (fun j _ => h.pos _ j) (mem_univ y)
    _ ≤ ∑ i, ∑ j, M i j := single_le_sum (fun i _ => sum_nonneg (fun j _ => h.pos i j)) (mem_univ x)
    _ = t := by simp_rw [h.row]; rw [← mul_sum,p.total,mul_one]

theorem joinTriangle (p : Law X) (q : Law Y) (r : Law Z)
    (A : X → Y → ℝ) (B : X → Z → ℝ) (C : Y → Z → ℝ)
    (a : Joint p q (78/100) A) (b : Joint p r (78/100) B) (c : Joint q r (78/100) C)
    (ha : ExtendsPair p q r (78/100*(71/200)) B C)
    (hb : ExtendsPair p r q (78/100*(71/200)) A (fun z y => C y z))
    (hc : ExtendsPair q r p (78/100*(29/100)) (fun y x => A x y) (fun z x => B x z)) :
    ∃ w : X → Y → Z → ℝ, (∀ x y z, 0 ≤ w x y z) ∧
      (∀ x y, ∑ z, w x y z = A x y) ∧ (∀ x z, ∑ y, w x y z = B x z) ∧
      (∀ y z, ∑ x, w x y z = C y z) := by
  let d := coord (fun x y => 71/200*A x y) (fun x z => 71/200*B x z) (fun y z => 29/100*C y z)
  have hd : 0 ≤ d := by
    rintro (⟨x,y⟩ | (⟨x,z⟩ | ⟨y,z⟩))
    · exact mul_nonneg (by norm_num : (0:ℝ) ≤ 71/200) (a.pos x y)
    · exact mul_nonneg (by norm_num : (0:ℝ) ≤ 71/200) (b.pos x z)
    · exact mul_nonneg (by norm_num : (0:ℝ) ≤ 29/100) (c.pos y z)
  have cover : ∀ e : TriE X Y Z, ∃ i, e ∈ line i := by
    rintro (⟨x,y⟩ | (⟨x,z⟩ | ⟨y,z⟩))
    · exact ⟨.inl (.inl x),by simp [line]⟩
    · exact ⟨.inr (.inl (.inl x)),by simp [line]⟩
    · exact ⟨.inr (.inr (.inl y)),by simp [line]⟩
  suffices H : ∃ w ∈ Set.Icc (0 : X × Y × Z → ℝ) (fun _ => 1),
      loads triInc w = coord A B C by
    obtain ⟨w,hw,he⟩ := H
    rw [triLoad (fun x y z => w (x,y,z))] at he
    exact ⟨fun x y z => w (x,y,z), fun x y z => hw.1 (x,y,z),
      fun x y => congrFun he (.inl (x,y)),fun x z => congrFun he (.inr (.inl (x,z))),
      fun y z => congrFun he (.inr (.inr (y,z)))⟩
  apply glue triInc line cover _ d hd
  intro m hm hm'
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := (triLines _ _ _ _).mp hm'
  simp only [← mul_sum,a.row,a.col,b.row,b.col,c.row,c.col] at h1 h2 h3 h4 h5 h6
  have ma : Joint p q (78/100*(71/200)) (fun x y => m (.inl (x,y))) :=
    ⟨fun _ _ => hm _, fun x => by rw [h1]; ring,fun y => by rw [h2]; ring⟩
  have mb : Joint p r (78/100*(71/200)) (fun x z => m (.inr (.inl (x,z)))) :=
    ⟨fun _ _ => hm _, fun x => by rw [h3]; ring,fun z => by rw [h4]; ring⟩
  have mc : Joint q r (78/100*(29/100)) (fun y z => m (.inr (.inr (y,z)))) :=
    ⟨fun _ _ => hm _, fun y => by rw [h5]; ring,fun z => by rw [h6]; ring⟩
  obtain ⟨u,hu,ua,ub,uc,uz⟩ := ha _ ma
  obtain ⟨v,hv,vb,va,vc,vy⟩ := hb _ mb
  obtain ⟨w,hw,wc,wa,wb,wx⟩ := hc _ mc
  let W := fun x y z => u x y z + v x z y + w y z x
  refine ⟨fun t => W t.1 t.2.1 t.2.2,⟨fun t => add_nonneg (add_nonneg (hu _ _ _) (hv _ _ _)) (hw _ _ _),?_⟩,?_,?_⟩
  · rintro ⟨x,y,z⟩
    have hi := (single_le_sum (s := univ) (f := u x y) (fun i _ => hu x y i) (mem_univ z)).trans
      ((ua x y).le.trans (jointBound ma x y))
    have hj := (single_le_sum (s := univ) (f := v x z) (fun i _ => hv x z i) (mem_univ y)).trans
      ((vb x z).le.trans (jointBound mb x z))
    have hk := (single_le_sum (s := univ) (f := w y z) (fun i _ => hw y z i) (mem_univ x)).trans
      ((wc y z).le.trans (jointBound mc y z))
    change u x y z + v x z y + w y z x ≤ 1
    linarith
  · rw [triLoad W,triLines]
    simp only [W,coord,sum_add_distrib,a.row,a.col,b.row,b.col,c.row,c.col]
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro x; rw [sum_comm (f := fun y z => v x z y)]
      simp_rw [ua,vb,ma.row,mb.row,wx]; ring
    · intro y; rw [sum_comm (f := fun x z => w y z x)]
      simp_rw [ua,wc,ma.col,mc.row,vy]; ring
    · intro x; rw [sum_comm (f := fun z y => u x y z),sum_comm (f := fun z y => w y z x)]
      simp_rw [ua,vb,ma.row,mb.row,wx]; ring
    · intro z; rw [sum_comm (f := fun x y => w y z x)]
      simp_rw [vb,wc,mb.col,mc.col,uz]; ring
    · intro y; rw [sum_comm (f := fun z x => u x y z),sum_comm (f := fun z x => v x z y)]
      simp_rw [ua,wc,ma.col,mc.row,vy]; ring
    · intro z; rw [sum_comm (f := fun y x => u x y z),sum_comm (f := fun y x => v x z y)]
      simp_rw [vb,wc,mb.col,mc.col,uz]; ring
  · rw [triLoad W]
    rintro (⟨x,y⟩ | (⟨x,z⟩ | ⟨y,z⟩)) <;> simp only [W,coord,sum_add_distrib]
    · linarith [ua x y,va x y,wa y x]
    · linarith [ub x z,vb x z,wb z x]
    · linarith [uc y z,vc z y,wc y z]

#print axioms joinTriangle
end
end
end Quadripartite
