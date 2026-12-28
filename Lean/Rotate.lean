module
public import Quad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Quadripartite
open Finset Classical
@[expose] public section
noncomputable section
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

set_option maxHeartbeats 1600000

def i₀ (j : Fin 6) : Part := if j.val < 3 then 0 else if j.val < 5 then 1 else 2
def i₁ (j : Fin 6) : Part := if j = 0 then 1 else if j = 1 ∨ j = 3 then 2 else 3
def i₂ (j : Fin 6) : Part := i₀ ⟨5-j.val,by omega⟩
def i₃ (j : Fin 6) : Part := i₁ ⟨5-j.val,by omega⟩

theorem ordered : ∀ j, i₀ j ≠ i₁ j ∧ i₀ j ≠ i₂ j ∧ i₀ j ≠ i₃ j ∧
    i₁ j ≠ i₂ j ∧ i₁ j ≠ i₃ j ∧ i₂ j ≠ i₃ j := by decide

theorem allParts : ∀ j i, i = i₀ j ∨ i = i₁ j ∨ i = i₂ j ∨ i = i₃ j := by decide

theorem allPairs : ∀ a b : Part, a ≠ b → ∃ j, (a = i₀ j ∧ b = i₁ j) ∨ (b = i₀ j ∧ a = i₁ j) := by
  decide

def mkPoint (j : Fin 6) (x y z l : X) (i : Part) : X :=
  if i = i₀ j then x else if i = i₁ j then y else if i = i₂ j then z else l

def deposit (j : Fin 6) (w : X → X → X → X → ℝ) (t : Part → X) :=
  ∑ x,∑ y,∑ z,∑ l, if mkPoint j x y z l = t then w x y z l else 0

def pm (v : (Part → X) → ℝ) (a b : Part) (x y : X) :=
  ∑ t, if t a = x ∧ t b = y then v t else 0

def vm (v : (Part → X) → ℝ) (a : Part) (x : X) :=
  ∑ t, if t a = x then v t else 0

theorem pmRow (v : (Part → X) → ℝ) (a b : Part) (x : X) :
    ∑ y,pm v a b x y = vm v a x := by
  unfold pm vm; rw [sum_comm]
  exact sum_congr rfl fun t _ => by by_cases h : t a = x <;> simp [h]

theorem pmSymm (v : (Part → X) → ℝ) (a b : Part) (x y : X) :
    pm v a b x y = pm v b a y x := by simp [pm,and_comm]

theorem depositPair (j : Fin 6) (w : X → X → X → X → ℝ) (a b : Part) (i k : X) :
    pm (deposit j w) a b i k =
    ∑ x,∑ y,∑ z,∑ l, if mkPoint j x y z l a = i ∧ mkPoint j x y z l b = k then w x y z l else 0 := by
  unfold pm deposit
  have aux (f : X → ℝ) (P : Prop) [Decidable P] :
      (if P then ∑ x,f x else 0) = ∑ x,if P then f x else 0 := by by_cases h : P <;> simp [h]
  simp_rw [aux]
  rw [sum_comm]; apply sum_congr rfl; intro x _
  rw [sum_comm]; apply sum_congr rfl; intro y _
  rw [sum_comm]; apply sum_congr rfl; intro z _
  rw [sum_comm]; apply sum_congr rfl; intro l _
  rw [sum_eq_single_of_mem (mkPoint j x y z l) (mem_univ _)]
  · simp
  · intro t _ ht; simp [Ne.symm ht]

theorem sixProjections (j : Fin 6) (w : X → X → X → X → ℝ) (i k : X) :
    pm (deposit j w) (i₀ j) (i₁ j) i k = (∑ z,∑ l,w i k z l) ∧
    pm (deposit j w) (i₂ j) (i₃ j) i k = (∑ x,∑ y,w x y i k) ∧
    pm (deposit j w) (i₀ j) (i₂ j) i k = (∑ y,∑ l,w i y k l) ∧
    pm (deposit j w) (i₁ j) (i₂ j) i k = (∑ x,∑ l,w x i k l) ∧
    pm (deposit j w) (i₀ j) (i₃ j) i k = (∑ y,∑ z,w i y z k) ∧
    pm (deposit j w) (i₁ j) (i₃ j) i k = (∑ x,∑ z,w x i z k) := by
  obtain ⟨a,b,c,d,e,f⟩ := ordered j
  simp [depositPair,mkPoint,Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm e,Ne.symm f,
    ite_and]


structure System (X : Type) [Fintype X] where
  D : ℝ
  u : ℝ
  hu : 0 < u
  P : Part → Block X D
  uniform : ∀ i x,(P i).base.mass x = u
  E : Part → Part → X → X → ℝ
  symm : ∀ a b x y, E a b x y = E b a y x
  edges : ∀ a b, a ≠ b → Across (P a) (P b) (E a b)

def agrees (a b i j : Part) := (a = i ∧ b = j) ∨ (a = j ∧ b = i)

instance (a b i j : Part) : Decidable (agrees a b i j) := by unfold agrees; infer_instance

theorem alternatives : ∀ j k : Fin 6, j ≠ k →
    (j.val+k.val = 5 ∧ i₀ k = i₂ j ∧ i₁ k = i₃ j) ∨
    (j.val+k.val ≠ 5 ∧ (agrees (i₀ k) (i₁ k) (i₀ j) (i₂ j) ∨
      agrees (i₀ k) (i₁ k) (i₁ j) (i₂ j) ∨ agrees (i₀ k) (i₁ k) (i₀ j) (i₃ j) ∨
      agrees (i₀ k) (i₁ k) (i₁ j) (i₃ j))) := by decide

variable (S : System X)

theorem systemRow (a b : Part) (hab : a ≠ b) (x : X) :
    S.u*(∑ y,S.E a b x y) = (S.P a).b x := by
  simpa only [S.uniform,← mul_sum] using (S.edges a b hab).row x

theorem systemCol (a b : Part) (hab : a ≠ b) (y : X) :
    S.u*(∑ x,S.E a b x y) = (S.P b).b y := by
  simpa only [S.uniform,← mul_sum] using (S.edges a b hab).col y

theorem swapBound (v : (Part → X) → ℝ) {a b i k : Part} (h : agrees a b i k)
    (lim : ∀ x y, pm v i k x y ≤ 5/24*S.E i k x y) (x y : X) :
    pm v a b x y ≤ 5/24*S.E a b x y := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact lim x y
  · rw [pmSymm,S.symm]; exact lim y x

theorem oneInsertion (j : Fin 6) (m : X → X → ℝ) (hm : ∀ x y, 0 ≤ m x y)
    (hr : ∀ x, S.u*(∑ y,m x y) = (S.P (i₀ j)).b x/6)
    (hc : ∀ y, S.u*(∑ x,m x y) = (S.P (i₁ j)).b y/6) :
    ∃ v : (Part → X) → ℝ, 0 ≤ v ∧
      (∀ a x,S.u*vm v a x = (S.P a).b x/6) ∧
      ∀ k x y, pm v (i₀ k) (i₁ k) x y ≤ allowance j k*S.E (i₀ k) (i₁ k) x y+
        if j = k then m x y else 0 := by
  obtain ⟨_,a,b,c,d,e⟩ := ordered j
  obtain ⟨w,h⟩ := contractFour S.hu (S.uniform _) (S.uniform _) (S.uniform _) (S.uniform _)
    (S.edges _ _ a) (S.edges _ _ c) (S.edges _ _ b) (S.edges _ _ d) (S.edges _ _ e) m hm hr hc
  let v := deposit j w
  have first (x y : X) : pm v (i₀ j) (i₁ j) x y = m x y :=
    (sixProjections j w x y).1.trans (h.first x y)
  have last (z l : X) : pm v (i₂ j) (i₃ j) z l = S.E (i₂ j) (i₃ j) z l/6 :=
    (sixProjections j w z l).2.1.trans (h.last z l)
  refine ⟨v,?_,?_,?_⟩
  · intro t
    exact sum_nonneg fun x _ => sum_nonneg fun y _ => sum_nonneg fun z _ => sum_nonneg fun l _ =>
      by split; exact h.nn x y z l; exact le_rfl
  · intro i x
    rcases allParts j i with rfl|rfl|rfl|rfl
    · rw [← pmRow _ _ (i₁ j)]; simp_rw [first]; exact hr x
    · rw [← pmRow _ _ (i₀ j)]; simp_rw [pmSymm v (i₁ j),first]; exact hc x
    · rw [← pmRow _ _ (i₃ j)]; simp_rw [last]; rw [← divSum,← mul_div_assoc,systemRow S _ _ e]
    · rw [← pmRow _ _ (i₂ j)]; simp_rw [pmSymm v (i₃ j),last]
      rw [← divSum,← mul_div_assoc,systemCol S _ _ e]
  · intro k x y
    by_cases hj : j = k
    · subst k; simp [allowance,first]
    rw [ite_eq_right hj,add_zero]
    rcases alternatives j k hj with ⟨hk,h0,h1⟩|⟨hk,ha⟩
    · rw [h0,h1,last]; simp [allowance,hj,hk]; linarith
    simp only [allowance,ite_eq_right hj,ite_eq_right hk]
    rcases ha with ha|ha|ha|ha
    · exact swapBound S v ha (fun x z => (sixProjections j w x z).2.2.1.le.trans (h.xz x z)) x y
    · exact swapBound S v ha (fun y z => (sixProjections j w y z).2.2.2.1.le.trans (h.yz y z)) x y
    · exact swapBound S v ha (fun x l => (sixProjections j w x l).2.2.2.2.1.le.trans (h.xl x l)) x y
    · exact swapBound S v ha (fun y l => (sixProjections j w y l).2.2.2.2.2.le.trans (h.yl y l)) x y

#print axioms oneInsertion
end
end
end Quadripartite
