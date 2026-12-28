module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

open Finset
namespace Quadripartite
@[expose] public section
noncomputable section
open Classical

variable {X Y : Type} [Fintype X] [Fintype Y]

def rows (v : X → Y → ℝ) (i : X) : ℝ := ∑ j, v i j
def cols (v : X → Y → ℝ) (j : Y) : ℝ := ∑ i, v i j

def objective (r : X → ℝ) (c : Y → ℝ) (v : X → Y → ℝ) :=
  (∑ i, (r i - rows v i)^2) + ∑ j, (c j - cols v j)^2

private theorem change_one {α : Type} [Fintype α]
    (f g : α → ℝ) (a : α) (h : ∀ i, i ≠ a → f i = g i) :
    ∑ i, f i = (∑ i, g i) + (f a - g a) := by
  rw [← add_sum_erase _ f (mem_univ a), ← add_sum_erase _ g (mem_univ a)]
  have he : ∑ i ∈ univ.erase a, f i = ∑ i ∈ univ.erase a, g i :=
    sum_congr rfl fun i hi => h i (mem_erase.mp hi).1
  rw [he]
  ring

private theorem variation (r : X → ℝ) (c : Y → ℝ) (v : X → Y → ℝ)
    (i : X) (j : Y) (t : ℝ) :
    objective r c (fun a b => if a=i ∧ b=j then v a b + t else v a b) =
      objective r c v + 2*t*(t-((r i-rows v i)+(c j-cols v j))) := by
  let w := fun a b => if a=i ∧ b=j then v a b + t else v a b
  have hR : rows w i = rows v i + t := by
    unfold rows
    rw [change_one (w i) (v i) j (by intro a ha; simp [w, ha])]
    simp [w]
  have hC : cols w j = cols v j + t := by
    unfold cols
    rw [change_one (fun a => w a j) (fun a => v a j) i (by intro a ha; simp [w, ha])]
    simp [w]
  have row := change_one (fun a => (r a-rows w a)^2) (fun a => (r a-rows v a)^2)
    i (by intro a ha; simp [rows,w,ha])
  have col := change_one (fun b => (c b-cols w b)^2) (fun b => (c b-cols v b)^2)
    j (by intro b hb; simp [cols,w,hb])
  change objective r c w = _
  unfold objective
  rw [row,col,hR,hC]
  ring

private theorem box_opt (U : X → Y → ℝ) (r : X → ℝ) (c : Y → ℝ) (hu : 0 ≤ U) :
    ∃ v : X → Y → ℝ, (0 ≤ v ∧ v ≤ U) ∧
      ∀ i j, (0 < (r i-rows v i)+(c j-cols v j) → v i j = U i j) ∧
             ((r i-rows v i)+(c j-cols v j) < 0 → v i j = 0) := by
  have hc : Continuous (objective r c) := by
    unfold objective rows cols
    fun_prop
  obtain ⟨v, hv, hmin⟩ := (isCompact_Icc (a := (0 : X → Y → ℝ)) (b := U)).exists_isMinOn
    ⟨0, le_rfl, hu⟩ hc.continuousOn
  refine ⟨v, hv, fun i j => ?_⟩
  let d := (r i-rows v i)+(c j-cols v j)
  have step (t : ℝ) (hl : 0 ≤ v i j + t) (hh : v i j + t ≤ U i j) :
      0 ≤ 2*t*(t-d) := by
    have h : (fun a b => if a=i ∧ b=j then v a b + t else v a b) ∈ Set.Icc 0 U := by
      constructor
      · intro a b
        change 0 ≤ if a=i ∧ b=j then v a b+t else v a b
        split
        · next h => obtain ⟨rfl,rfl⟩ := h; exact hl
        · exact hv.1 a b
      · intro a b
        change (if a=i ∧ b=j then v a b+t else v a b) ≤ U a b
        split
        · next h => obtain ⟨rfl,rfl⟩ := h; exact hh
        · exact hv.2 a b
    have he : objective r c v ≤ objective r c (fun a b => if a=i ∧ b=j then v a b+t else v a b) := hmin h
    rw [variation] at he
    exact (le_add_iff_nonneg_right _).mp he
  have lo : 0 ≤ v i j := hv.1 i j
  have hi : v i j ≤ U i j := hv.2 i j
  constructor
  · intro hd
    change 0 < d at hd
    by_contra hn
    obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hd (sub_pos.mpr (lt_of_le_of_ne hi hn)))
    obtain ⟨h1,h2⟩ := lt_min_iff.mp ht'
    exact (not_lt_of_ge (step t (by linarith) (by linarith)))
      (mul_neg_of_pos_of_neg (by linarith) (by linarith))
  · intro hd
    change d < 0 at hd
    by_contra hn
    obtain ⟨t, ht, ht'⟩ := exists_between (max_lt hd (neg_neg_of_pos (lt_of_le_of_ne lo (Ne.symm hn))))
    obtain ⟨h1,h2⟩ := max_lt_iff.mp ht
    exact (not_lt_of_ge (step t (by linarith) (by linarith)))
      (mul_neg_of_neg_of_pos (by linarith) (by linarith))

/-- Rectangular cuts suffice for transport under arbitrary real capacities.
The second set is written as the sink-side columns. -/
theorem transport (U : X → Y → ℝ) (r : X → ℝ) (c : Y → ℝ) (hu : 0 ≤ U)
    (total : ∑ i, r i = ∑ j, c j)
    (cut : ∀ A : Finset X, ∀ B : Finset Y,
      ∑ i ∈ A, r i - ∑ j ∈ Bᶜ, c j ≤ ∑ i ∈ A, ∑ j ∈ B, U i j) :
    ∃ v : X → Y → ℝ, (0 ≤ v ∧ v ≤ U) ∧ rows v = r ∧ cols v = c := by
  obtain ⟨v,hv,stationary⟩ := box_opt U r c hu
  let A := univ.filter (fun i => rows v i < r i)
  let D := univ.filter (fun j => c j < cols v j)
  have ha (i : X) : i ∈ A ↔ rows v i < r i := by simp [A]
  have hd (j : Y) : j ∈ D ↔ c j < cols v j := by simp [D]
  have full : ∑ i ∈ A, ∑ j ∈ Dᶜ, U i j = ∑ i ∈ A, ∑ j ∈ Dᶜ, v i j := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    exact ((stationary i j).1 (by
      have := (ha i).mp hi
      have := mt (hd j).mpr (mem_compl.mp hj)
      linarith)).symm
  have empty : ∑ i ∈ Aᶜ, ∑ j ∈ D, v i j = 0 := by
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
    exact (stationary i j).2 (by
      have := mt (ha i).mpr (mem_compl.mp hi)
      have := (hd j).mp hj
      linarith)
  have key := cut A Dᶜ
  rw [compl_compl,full] at key
  have hr : ∑ i ∈ A, rows v i = (∑ i ∈ A, ∑ j ∈ D, v i j) +
      ∑ i ∈ A, ∑ j ∈ Dᶜ, v i j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (sum_add_sum_compl D (v i)).symm
  have hc : ∑ j ∈ D, cols v j = ∑ i ∈ A, ∑ j ∈ D, v i j := by
    unfold cols
    rw [sum_comm, ← sum_add_sum_compl A (fun i => ∑ j ∈ D, v i j), empty, add_zero]
  have hr' : ∑ i ∈ A, rows v i ≤ ∑ i ∈ A, r i :=
    sum_le_sum fun i hi => ((ha i).mp hi).le
  have hc' : ∑ j ∈ D, c j ≤ ∑ j ∈ D, cols v j :=
    sum_le_sum fun j hj => ((hd j).mp hj).le
  have h1 (i : X) : r i ≤ rows v i := by
    by_contra! h
    have hh : ∑ k ∈ A, rows v k < ∑ k ∈ A, r k :=
      sum_lt_sum_of_nonempty ⟨i,(ha i).mpr h⟩ fun k hk => (ha k).mp hk
    linarith
  have h2 (j : Y) : cols v j ≤ c j := by
    by_contra! h
    have hh : ∑ k ∈ D, c k < ∑ k ∈ D, cols v k :=
      sum_lt_sum_of_nonempty ⟨j,(hd j).mpr h⟩ fun k hk => (hd k).mp hk
    linarith
  have ht : ∑ i, rows v i = ∑ j, cols v j := sum_comm
  refine ⟨v,hv,funext fun i => ?_,funext fun j => ?_⟩
  · by_contra hn
    have := sum_lt_sum (s := univ) (fun k _ => h1 k)
      ⟨i,mem_univ i,lt_of_le_of_ne (h1 i) (Ne.symm hn)⟩
    linarith [sum_le_sum (s := univ) (fun k _ => h2 k)]
  · by_contra hn
    have := sum_lt_sum (s := univ) (fun k _ => h2 k)
      ⟨j,mem_univ j,lt_of_le_of_ne (h2 j) hn⟩
    linarith [sum_le_sum (s := univ) (fun k _ => h1 k)]

#print axioms transport
end
end
end Quadripartite
