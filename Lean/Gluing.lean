module
public import Reduction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

namespace Quadripartite
open Finset
@[expose] public section
noncomputable section
open Classical
variable {E T F : Type} [Fintype E] [Fintype T]

/-- A finite family of prescribed marginal sums. -/
def HasMargins (B : F → Finset E) (u v : E → ℝ) :=
  ∀ i, ∑ e ∈ B i, u e = ∑ e ∈ B i, v e

private theorem marginsCompact (B : F → Finset E) (cover : ∀ e, ∃ i, e ∈ B i)
    (b : E → ℝ) :
    IsCompact {m : E → ℝ | 0 ≤ m ∧ HasMargins B m b} := by
  have hclosed : IsClosed {m : E → ℝ | HasMargins B m b} := by
    unfold HasMargins
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
  apply IsCompact.of_isClosed_subset
    (isCompact_Icc (a := (0 : E → ℝ)) (b := fun _ => ∑ e, |b e|))
  · exact isClosed_Ici.inter hclosed
  intro m hm
  refine ⟨hm.1,fun e => ?_⟩
  obtain ⟨i,hi⟩ := cover e
  calc
    m e ≤ ∑ j ∈ B i, m j := single_le_sum (fun j _ => hm.1 j) hi
    _ = ∑ j ∈ B i, b j := hm.2 i
    _ ≤ ∑ j ∈ B i, |b j| := sum_le_sum (fun j _ => le_abs_self _)
    _ ≤ ∑ j, |b j| := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)


/-- It suffices to realize approximate loads with exact marginal sums
and one-sided error controlled by an arbitrary auxiliary coupling. -/
theorem glue (A : T → E → ℝ) (B : F → Finset E) (cover : ∀ e, ∃ i, e ∈ B i)
    (b d : E → ℝ) (hd : 0 ≤ d) (U : T → ℝ)
    (construct : ∀ m : E → ℝ, 0 ≤ m → HasMargins B m d →
      ∃ w ∈ Set.Icc (0 : T → ℝ) U, HasMargins B (loads A w) b ∧
        ∀ e, loads A w e ≤ b e + m e) :
    ∃ w ∈ Set.Icc (0 : T → ℝ) U, loads A w = b := by
  apply realize A U _ (marginsCompact B cover d) ⟨d,hd,fun _ => rfl⟩ b
  intro m hm
  obtain ⟨w,hw,hwB,cap⟩ := construct m hm.1 hm.2
  refine ⟨w,hw,fun e => b e + m e - loads A w e,⟨?_,?_⟩,fun e => by ring⟩
  · exact fun e => sub_nonneg.mpr (cap e)
  · intro i
    rw [sum_sub_distrib, sum_add_distrib, hwB i, hm.2 i]
    ring

/-- A checkable criterion for assembling finitely many insertions.
All contributions have been scaled to sum to the target marginals.
The designated coordinate receives at most m e, and all others together
have a budget of b e. -/
theorem assemble {J : Type} [Fintype J] [DecidableEq J] (A : T → E → ℝ) (B : F → Finset E)
    (cover : ∀ e, ∃ i, e ∈ B i) (b d : E → ℝ) (hd : 0 ≤ d)
    (u : J → T → ℝ) (budget : J → E → ℝ) (label : E → J)
    (hbudget : ∀ e, ∑ j, budget j e ≤ b e)
    (marg : J → E → ℝ) (hmarg : ∀ e, ∑ j, marg j e = b e)
    (construct : ∀ m : E → ℝ, 0 ≤ m → HasMargins B m d → ∀ j,
      ∃ w ∈ Set.Icc (0 : T → ℝ) (u j), HasMargins B (loads A w) (marg j) ∧
        ∀ e, loads A w e ≤ budget j e + if j = label e then m e else 0) :
    ∃ w : T → ℝ, 0 ≤ w ∧ loads A w = b := by
  suffices h : ∃ w ∈ Set.Icc (0 : T → ℝ) (fun t => ∑ j, u j t), loads A w = b by
    obtain ⟨w,hw,h⟩ := h
    exact ⟨w,hw.1,h⟩
  apply glue A B cover b d hd
  intro m hm hmd
  choose w hw hwB hwcap using construct m hm hmd
  let W := fun t => ∑ j, w j t
  have he (e : E) : loads A W e = ∑ j, loads A (w j) e := by
    unfold loads W
    simp_rw [mul_sum]
    rw [sum_comm]
  refine ⟨W,⟨fun t => sum_nonneg (fun j _ => (hw j).1 t),
    fun t => sum_le_sum (fun j _ => (hw j).2 t)⟩,?_,?_⟩
  · intro i
    simp_rw [he]
    rw [sum_comm]
    calc
      _ = ∑ j, ∑ e ∈ B i, marg j e := sum_congr rfl (fun j _ => hwB j i)
      _ = _ := by rw [sum_comm]; simp_rw [hmarg]
  · intro e
    rw [he]
    have h := sum_le_sum (s := univ) (fun j _ => hwcap j e)
    rw [sum_add_distrib] at h
    simpa using h.trans (add_le_add (hbudget e) le_rfl)

#print axioms glue
#print axioms assemble


-- Label the unordered pairs 01,02,03,12,13,23 in that order.
def pairLabel (i j : Part) : Fin 6 :=
  if min i j = 0 then
    if max i j = 1 then 0 else if max i j = 2 then 1 else 2
  else if min i j = 1 then if max i j = 2 then 3 else 4
  else 5

def allowance (j k : Fin 6) : ℝ :=
  if j = k then 0 else if j.val + k.val = 5 then 1/6 else 5/24

theorem allowance_total (k : Fin 6) : ∑ j, allowance j k = 1 := by
  fin_cases k <;> norm_num [Fin.sum_univ_succ, allowance]

variable {n : Nat} (G : Graph n)

def edgeLabel (e : G.Edge) := pairLabel e.val.1 e.val.2.2.1

/-- Each row contains edges between the same ordered pair of parts
having a specified first endpoint. We include columns and rows with
one edge reversed so that every admissible coupling is symmetric. -/
def fiber (e : G.Edge) (mode : Fin 3) : Finset G.Edge :=
  univ.filter fun a =>
    let row := e.val.1 = a.val.1 ∧ e.val.2.1 = a.val.2.1 ∧ e.val.2.2.1 = a.val.2.2.1
    let col := e.val.1 = a.val.1 ∧ e.val.2.2.1 = a.val.2.2.1 ∧ e.val.2.2.2 = a.val.2.2.2
    let rev := a.val = (e.val.2.2.1,e.val.2.2.2,e.val.1,e.val.2.1)
    if mode = 0 then row else if mode = 1 then col else (row ∧ a ≠ e) ∨ rev

def families (k : G.Edge × Fin 3) := fiber G k.1 k.2

/-- The outstanding graph-dependent construction. A single insertion has
one sixth of the target vertex marginals. -/
def SixInsertions : Prop :=
  ∃ u : Fin 6 → G.Copy → ℝ, ∀ m : G.Edge → ℝ, 0 ≤ m →
    HasMargins (families G) m (fun _ => 1/6) → ∀ j : Fin 6,
    ∃ w ∈ Set.Icc (0 : G.Copy → ℝ) (u j),
      HasMargins (families G) (loads (incidence G) w) (fun _ => 1/6) ∧
      ∀ e, loads (incidence G) w e ≤ allowance j (edgeLabel G e) +
        if j = edgeLabel G e then m e else 0

theorem decomposition_of_six (h : SixInsertions G) : G.Decomposes ℝ := by
  obtain ⟨u,hu⟩ := h
  have cover (e : G.Edge) : ∃ i, e ∈ families G i :=
    ⟨(e,0),by simp [families, fiber]⟩
  obtain ⟨w,hw,he⟩ := assemble (incidence G) (families G) cover (fun _ => 1)
    (fun _ => 1/6) (fun e => by change (0 : ℝ) ≤ 1/6; norm_num)
    u (fun j e => allowance j (edgeLabel G e)) (edgeLabel G)
    (fun e => (allowance_total _).le)
    (fun _ _ => 1/6) (by intro e; norm_num) hu
  exact decompose_of_load G w hw he

#print axioms decomposition_of_six
end
end
end Quadripartite
