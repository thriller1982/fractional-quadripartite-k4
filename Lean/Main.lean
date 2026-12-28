module
public import Six
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Quadripartite
open Finset Classical
@[expose] public section
noncomputable section
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

variable {n : ℕ}

def edge (G : Graph n) (a b : Part) (x y : Fin n) : ℝ := if G.adj a x b y then 1 else 0

theorem esymm (G : Graph n) (a b : Part) (x y : Fin n) :
    edge G a b x y = edge G b a y x := by unfold edge; rw [G.symm]

theorem ebin (G : Graph n) (a b : Part) (x y : Fin n) :
    edge G a b x y = 0 ∨ edge G a b x y = 1 := by unfold edge; split <;> simp

theorem edgeDegree (G : Graph n) (a b : Part) (x : Fin n) :
    ∑ y,edge G a b x y = (G.degree a x b : ℝ) := by
  have eq (L : List (Fin n)) :
      (L.map (edge G a b x)).sum = ((L.filter (G.adj a x b)).length : ℝ) := by
    induction L with
    | nil => simp
    | cons y l ih =>
      simp only [List.map_cons,List.sum_cons,ih,List.filter_cons]
      cases h : G.adj a x b y <;> simp [edge,h,add_comm]
  have h : (List.finRange n).toFinset = univ := by ext; simp
  rw [← h, List.sum_toFinset _ (List.nodup_finRange n)]
  exact eq _

theorem pmFin (v : Tuple4 n → ℝ) (i j : Part) (x y : Fin n) :
    pm v i j x y = ∑ t : Tuple4 n, if t i = x ∧ t j = y then v t else 0 := by
  unfold pm; apply sum_congr rfl; intro t _; split <;> simp_all

theorem tupleDecomposition (G : Graph n) (v : Tuple4 n → ℝ) (hv : 0 ≤ v)
    (he : ∀ a b,a ≠ b → ∀ x y,pm v a b x y = edge G a b x y) : G.Decomposes ℝ := by
  have h0 (t : Tuple4 n) (hn : ¬G.Clique t) : v t = 0 := by
    unfold Graph.Clique at hn
    push Not at hn
    obtain ⟨i,j,hij,h⟩ := hn
    have hh : v t ≤ pm v i j (t i) (t j) := by
      have hx := single_le_sum (s := univ)
        (f := fun s : Tuple4 n => if s i = t i ∧ s j = t j then v s else 0)
        (fun s _ => by split; exact hv s; exact le_rfl) (mem_univ t)
      simpa [pmFin] using hx
    rw [he i j hij] at hh
    exact le_antisymm (by simpa [edge,h] using hh) (hv t)
  let U : Finset (Tuple4 n) := univ.filter G.Clique
  refine ⟨U.toList.map (fun t => (t,v t)),?_,?_⟩
  · intro p hp
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
    exact ⟨(mem_filter.mp (mem_toList.mp ht)).2,hv t⟩
  · intro i x j y h
    have hij : i ≠ j := by rintro rfl; rw [G.within] at h; contradiction
    unfold load
    rw [List.map_map,Finset.sum_map_toList]
    have hh := he i j hij x y
    rw [show edge G i j x y = 1 by simp [edge,h]] at hh
    refine Eq.trans ?_ hh
    rw [pmFin]
    simp only [Function.comp_apply]
    apply sum_subset (subset_univ U)
    intro t ht hn
    have hnc : ¬ G.Clique t := fun h => hn (mem_filter.mpr ⟨ht,h⟩)
    simp [h0 t hnc]


set_option maxHeartbeats 1400000

theorem denseSystem (G : Graph n) (hg : G.DenseBalanced) (hn : 0 < n) :
    ∃ S : System (Fin n), S.E = edge G := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let u : ℝ := 1/n
  have hu : 0 < u := div_pos zero_lt_one hn'
  have one : (n:ℝ)*u = 1 := by unfold u; field_simp
  have total : ∑ _ : Fin n,u = 1 := by simpa using one
  let base : Law (Fin n) := ⟨fun _ => u,fun _ => hu.le,total⟩
  unfold Graph.DenseBalanced at hg
  choose d hd he using hg
  let b := fun i x => u*(d i x : ℝ)
  have row (i j : Part) (h : i ≠ j) (x : Fin n) :
      ∑ y,u*edge G i j x y = b i x := by rw [← mul_sum,edgeDegree,he i x j h.symm]
  have col (i j : Part) (h : i ≠ j) (y : Fin n) :
      ∑ x,u*edge G i j x y = b j y := by
    simp_rw [esymm G i j]; exact row j i h.symm y
  have bounds (i : Part) (x : Fin n) : 0.9 ≤ b i x ∧ b i x ≤ 1 := by
    constructor
    · have h : 9*(n:ℝ) ≤ 10*(d i x : ℝ) := by exact_mod_cast hd i x
      unfold b; linarith [mul_le_mul_of_nonneg_left h hu.le]
    · obtain ⟨j,hj⟩ : ∃ j : Part,i ≠ j := (show ∀ i : Part,∃ j : Part,i ≠ j by decide) i
      rw [← row i j hj,← total]
      exact sum_le_sum fun y _ => mul_le_of_le_one_right hu.le
        (by rcases ebin G i j x y with h|h <;> simp [h])
  let D := ∑ x,u*b 0 x
  have mean (i : Part) : ∑ x,u*b i x = D := by
    by_cases h : i = 0
    · subst i; rfl
    unfold D
    simp_rw [← row i 0 h,← col i 0 h,mul_sum]
    rw [sum_comm]
  have range : 0.9 ≤ D ∧ D ≤ 1 := by
    have lo := sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left (bounds 0 x).1 hu.le
    have hi := sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left (bounds 0 x).2 hu.le
    rw [← sum_mul,total,one_mul] at lo
    simp only [mul_one,total] at hi
    exact ⟨lo,hi⟩
  have hd0 : 0 < D := by linarith [range.1]
  let s : Part → Law (Fin n) := fun i => ⟨fun x => u*b i x/D,
    fun x => div_nonneg (mul_nonneg hu.le (by linarith [(bounds i x).1])) hd0.le,
    by rw [← divSum,mean,div_self hd0.ne']⟩
  let P : Part → Block (Fin n) D := fun i =>
    ⟨base,s i,b i,⟨range,bounds i,mean i,fun _ => rfl⟩⟩
  exact ⟨⟨D,u,hu,P,fun _ _ => rfl,edge G,esymm G,
    fun i j h => ⟨ebin G i j,row i j h,col i j h⟩⟩,rfl⟩

/-- Balanced quadripartite graphs of partite minimum degree at least
nine tenths of the part size admit fractional transversal K4 decompositions. -/
theorem nineTenths : Target ℝ := by
  intro n G hg
  by_cases hn : 0 < n
  · obtain ⟨S,hS⟩ := denseSystem G hg hn
    obtain ⟨v,hv,he⟩ := jointSystem S
    rw [hS] at he
    exact tupleDecomposition G v hv he
  · refine ⟨[],by simp,?_⟩
    intro i x; exact (hn (Nat.zero_lt_of_lt x.isLt)).elim

/-- Direct formulation with a weight function on all transversal tuples.
Its support consists of cliques, and every edge has total weight one. -/
theorem fractionalK4 (G : Graph n)
    (h : ∀ i x, ∃ d : ℕ, 9*n ≤ 10*d ∧ ∀ j, j ≠ i →
      ((List.finRange n).filter (G.adj i x j)).length = d) :
    ∃ w : (Fin 4 → Fin n) → ℝ, (∀ t, 0 ≤ w t) ∧
      (∀ t, w t ≠ 0 → ∀ i j, i ≠ j → G.adj i (t i) j (t j) = true) ∧
      ∀ i x j y, G.adj i x j y = true →
        (∑ t : Fin 4 → Fin n, if t i = x ∧ t j = y then w t else 0) = 1 := by
  by_cases hn : 0 < n
  · obtain ⟨S,hS⟩ := denseSystem G h hn
    obtain ⟨w,hw,he⟩ := jointSystem S
    rw [hS] at he
    refine ⟨w,fun t => hw t,?_,?_⟩
    · intro t ht i j hij
      by_contra hne
      have hs := single_le_sum (s := univ)
        (f := fun a : Tuple4 n => if a i = t i ∧ a j = t j then w a else 0)
        (fun a _ => by split; exact hw a; exact le_rfl) (mem_univ t)
      rw [← pmFin,he i j hij] at hs
      exact ht (le_antisymm (by simpa [edge,hne] using hs) (hw t))
    · intro i x j y hij
      have hnij : i ≠ j := by rintro rfl; rw [G.within] at hij; contradiction
      rw [← pmFin,he i j hnij]; simp [edge,hij]
  · refine ⟨fun _ => 0,fun _ => le_rfl,fun _ h0 => (h0 rfl).elim,?_⟩
    intro i x; exact (hn (Nat.zero_lt_of_lt x.isLt)).elim

#print axioms fractionalK4
#print axioms denseSystem
#print axioms tupleDecomposition
#print axioms nineTenths
end
end
end Quadripartite
