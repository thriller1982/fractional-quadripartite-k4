module
public import Capacity
public import Bounds
public import Link
public import Quadripartite
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Quadripartite
open Finset
public noncomputable section
open Classical
variable {X Y : Type} [Fintype X] [Fintype Y]

theorem transportWeighted (p : X → ℝ) (q : Y → ℝ) (a : ℝ)
    (hp : ∑ i, p i = 1) (hq : ∑ j, q j = 1) (U : X → Y → ℝ) (hn : 0 ≤ U)
    (cut : ∀ A : Finset X, ∀ B : Finset Y,
      a*((∑ i ∈ A, p i)+(∑ j ∈ B, q j)-1) ≤ ∑ i ∈ A, ∑ j ∈ B, U i j) :
    ∃ v : X → Y → ℝ, (0 ≤ v ∧ v ≤ U) ∧
      rows v = (fun i => a*p i) ∧ cols v = (fun j => a*q j) := by
  apply transport U _ _ hn
  · rw [← mul_sum, ← mul_sum, hp, hq]
  intro A B
  rw [← mul_sum, ← mul_sum]
  have h : ∑ j ∈ B, q j + ∑ j ∈ Bᶜ, q j = 1 := (sum_add_sum_compl B q).trans hq
  linarith [cut A B, congrArg (fun z => a*z) h]

omit [Fintype X] in
theorem rectangleRows (p : X → ℝ) (q : Y → ℝ) (t : ℝ) (hq : ∑ j, q j = 1)
    (U : X → Y → ℝ) (hub : ∀ i j, U i j ≤ p i*q j)
    (hr : ∀ i, t*p i ≤ rows U i) (A : Finset X) (B : Finset Y) :
    (∑ i ∈ A, p i)*((∑ j ∈ B, q j)+t-1) ≤ ∑ i ∈ A, ∑ j ∈ B, U i j := by
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  have hc := sum_le_sum (s := Bᶜ) (fun j _ => hub i j)
  rw [← mul_sum] at hc
  have he : ∑ j ∈ B, q j + ∑ j ∈ Bᶜ, q j = 1 := (sum_add_sum_compl B q).trans hq
  have hu := (sum_add_sum_compl B (U i)).symm
  have hi := hr i
  unfold rows at hi
  linarith [congrArg (fun z => p i*z) he]

theorem insertBound (x y : ℝ) (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    (453/1000 : ℝ)*(x+y-1) ≤ x*(y+560/1000-1) := by
  have H := insertionCut (1000*x) (1000*y) (by linarith) (by linarith) (by linarith)
  linarith

/-- A rational replacement for the square-root insertion mass in Section 4.
U already includes the two vertex probabilities. Zero-mass atoms are allowed. -/
theorem regularInsertion (p : X → ℝ) (q : Y → ℝ)
    (hp : ∑ i, p i = 1) (hq : ∑ j, q j = 1)
    (hp0 : ∀ i, 0 ≤ p i) (hq0 : ∀ j, 0 ≤ q j)
    (U : X → Y → ℝ) (hn : 0 ≤ U) (hub : ∀ i j, U i j ≤ p i*q j)
    (hr : ∀ i, 560/1000*p i ≤ rows U i) (hc : ∀ j, 560/1000*q j ≤ cols U j) :
    ∃ v : X → Y → ℝ, (0 ≤ v ∧ v ≤ U) ∧
      rows v = (fun i => 453/1000*p i) ∧ cols v = (fun j => 453/1000*q j) := by
  apply transportWeighted p q _ hp hq U hn
  intro A B
  rcases le_total (∑ i ∈ A, p i) (∑ j ∈ B, q j) with h|h
  · have h1 : ∑ j ∈ B, q j ≤ 1 := by
      rw [← hq]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hq0 j)
    exact (insertBound _ _ (sum_nonneg fun i _ => hp0 i) h h1).trans
      (rectangleRows p q _ hq U hub hr A B)
  · have h1 : ∑ i ∈ A, p i ≤ 1 := by
      rw [← hp]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hp0 i)
    rw [sum_comm, add_comm (∑ i ∈ A, p i)]
    exact (insertBound _ _ (sum_nonneg fun j _ => hq0 j) h h1).trans
      (rectangleRows q p _ hp (fun j i => U i j)
        (fun j i => (hub i j).trans_eq (mul_comm _ _)) hc B A)

#print axioms regularInsertion


private theorem orderedLink (x y f g e I : ℝ)
    (he : 0 ≤ e) (he' : e ≤ 1/10)
    (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y)
    (hf : 0 ≤ f) (hf' : f ≤ e) (hg : 0 ≤ g) (hg' : g ≤ e)
    (p : 9/10*x*(1-e)-(x-f)*(122/100-y-e+g) ≤ (1-e)*I)
    (q : 9/10*y*(1-e)-(y-g)*(122/100-x-e+f) ≤ (1-e)*I) :
    64/100*(x+y-1) ≤ I := by
  apply le_of_mul_le_mul_left _ (show 0 < 1-e by linarith)
  rcases le_total x (576/1000) with h|h
  · have s := smallLinkCut (1000*x) (1000*y) (1000*e) (1000000000*((1-e)*I))
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith [mul_nonneg hx (sub_nonneg.mpr hg'),
        mul_nonneg hf (show 0 ≤ 122/100-y-e+g by linarith)])
    linarith
  · have s := largeLinkCut (500*(x+y)) (500*(y-x)) (500*(f+g)) (500*(g-f))
      (1000*e) (1000000000*((1-e)*I)) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    linarith

omit [Fintype X] in
private theorem weightedRows (p : X → ℝ) (q : Y → ℝ) (f : X → ℝ) (g : Y → ℝ)
    (P S : X → Y → ℝ) (e : ℝ) (hq : ∑ j, q j = 1)
    (eg : ∑ j, q j*g j = e) (hp0 : ∀ i, 0 ≤ p i) (hq0 : ∀ j, 0 ≤ q j)
    (hf : ∀ i, f i ≤ 1) (hg : ∀ j, 0 ≤ g j)
    (hub : ∀ i j, (1-e)*S i j ≤ (1-f i)*(1-g j))
    (hP : ∀ i j, P i j ≤ 1)
    (hr : ∀ i, ∑ j, q j*P i j = 78/100)
    (hs : ∀ i, ∑ j, q j*S i j = 9/10) (A : Finset X) (B : Finset Y) :
    9/10*(∑ i ∈ A, p i)*(1-e) -
      ((∑ i ∈ A, p i)-(∑ i ∈ A, p i*f i))*
        (122/100-(∑ j ∈ B, q j)-e+(∑ j ∈ B, q j*g j)) ≤
      (1-e)*(∑ i ∈ A, ∑ j ∈ B, p i*q j*(P i j*S i j)) := by
  have oq : (∑ j ∈ Bᶜ, q j*(1-g j)) = 1-(∑ j ∈ B, q j)-e+(∑ j ∈ B, q j*g j) := by
    simp only [mul_sub, mul_one, sum_sub_distrib]
    linarith [sum_add_sum_compl B q, sum_add_sum_compl B (fun j => q j*g j)]
  rw [mul_sum, sum_mul, ← sum_sub_distrib, sum_mul, ← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro i _
  let a := p i*(1-f i)
  have ha : 0 ≤ a := mul_nonneg (hp0 i) (sub_nonneg.mpr (hf i))
  have outside : (1-e)*p i*(∑ j ∈ Bᶜ, q j*S i j) ≤
      a*(∑ j ∈ Bᶜ, q j*(1-g j)) := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun j _ => ?_
    unfold a
    linarith [mul_le_mul_of_nonneg_left (hub i j) (mul_nonneg (hp0 i) (hq0 j))]
  rw [oq] at outside
  have inside : (1-e)*p i*(∑ j ∈ B, q j*S i j) -
      (1-e)*(∑ j ∈ B, p i*q j*(P i j*S i j)) ≤ a*(22/100) := by
    have hh : (∑ j ∈ B, q j*(1-P i j)) ≤ 22/100 := by
      apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ B)
        (fun j _ _ => mul_nonneg (hq0 j) (sub_nonneg.mpr (hP i j))))
      simp only [mul_sub, mul_one, sum_sub_distrib]
      linarith [hr i]
    apply le_trans _ (mul_le_mul_of_nonneg_left hh ha)
    rw [mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun j _ => ?_
    have h := (hub i j).trans (mul_le_of_le_one_right (sub_nonneg.mpr (hf i))
      (show 1-g j ≤ 1 by linarith [hg j]))
    unfold a
    linarith [mul_le_mul_of_nonneg_left h
      (mul_nonneg (mul_nonneg (hp0 i) (hq0 j)) (sub_nonneg.mpr (hP i j)))]
  have ht : (∑ j ∈ B, q j*S i j)+(∑ j ∈ Bᶜ, q j*S i j) = 9/10 :=
    (sum_add_sum_compl B _).trans (hs i)
  unfold a at inside outside
  linarith [congrArg (fun u => (1-e)*p i*u) ht]



/-- Section 3, with f and g as deficit coordinates and with the
probability factors included in the output matrix. -/
theorem weightedInsertion (p : X → ℝ) (q : Y → ℝ) (f : X → ℝ) (g : Y → ℝ)
    (P S : X → Y → ℝ) (e : ℝ) (hp : ∑ i, p i = 1) (hq : ∑ j, q j = 1)
    (ef : ∑ i, p i*f i = e) (eg : ∑ j, q j*g j = e)
    (he : 0 ≤ e) (he' : e ≤ 1/10)
    (hp0 : ∀ i, 0 ≤ p i) (hq0 : ∀ j, 0 ≤ q j)
    (hf : ∀ i, 0 ≤ f i) (hf' : ∀ i, f i ≤ 1)
    (hg : ∀ j, 0 ≤ g j) (hg' : ∀ j, g j ≤ 1)
    (hub : ∀ i j, (1-e)*S i j ≤ (1-f i)*(1-g j))
    (h0 : ∀ i j, 0 ≤ P i j) (hP : ∀ i j, P i j ≤ 1) (hS : ∀ i j, 0 ≤ S i j)
    (hr : ∀ i, ∑ j, q j*P i j = 78/100)
    (hs : ∀ i, ∑ j, q j*S i j = 9/10)
    (hr' : ∀ j, ∑ i, p i*P i j = 78/100)
    (hs' : ∀ j, ∑ i, p i*S i j = 9/10) :
    ∃ v : X → Y → ℝ, (0 ≤ v ∧ v ≤ fun i j => p i*q j*(P i j*S i j)) ∧
      rows v = (fun i => 64/100*p i) ∧ cols v = (fun j => 64/100*q j) := by
  apply transportWeighted p q _ hp hq _ (fun i j =>
    mul_nonneg (mul_nonneg (hp0 i) (hq0 j)) (mul_nonneg (h0 i j) (hS i j)))
  intro A B
  have a := weightedRows p q f g P S e hq eg hp0 hq0 hf' hg hub hP hr hs A B
  have b := weightedRows q p g f (fun j i => P i j) (fun j i => S i j) e hp ef hq0 hp0 hg' hf
    (fun j i => (hub i j).trans_eq (mul_comm _ _)) (fun j i => hP i j) hr' hs' B A
  rw [sum_comm (s := B) (t := A)] at b
  simp_rw [mul_comm (q _) (p _)] at b
  have xp : 0 ≤ ∑ i ∈ A, p i := sum_nonneg fun i _ => hp0 i
  have yp : 0 ≤ ∑ j ∈ B, q j := sum_nonneg fun j _ => hq0 j
  have xu : ∑ i ∈ A, p i ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun i _ _ => hp0 i)).trans_eq hp
  have yu : ∑ j ∈ B, q j ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun j _ _ => hq0 j)).trans_eq hq
  have fp : 0 ≤ ∑ i ∈ A, p i*f i := sum_nonneg fun i _ => mul_nonneg (hp0 i) (hf i)
  have gp : 0 ≤ ∑ j ∈ B, q j*g j := sum_nonneg fun j _ => mul_nonneg (hq0 j) (hg j)
  have fu : ∑ i ∈ A, p i*f i ≤ e :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ A)
      (fun i _ _ => mul_nonneg (hp0 i) (hf i))).trans_eq ef
  have gu : ∑ j ∈ B, q j*g j ≤ e :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ B)
      (fun j _ _ => mul_nonneg (hq0 j) (hg j))).trans_eq eg
  rcases le_total (∑ i ∈ A, p i) (∑ j ∈ B, q j) with h|h
  · exact orderedLink _ _ _ _ _ _ he he' xp yu h fp fu gp gu a b
  · rw [add_comm (∑ i ∈ A, p i)]
    exact orderedLink _ _ _ _ _ _ he he' yp xu h gp gu fp fu b a

#print axioms weightedInsertion


omit [Fintype X] in
private theorem avgRectangle (p : X → ℝ) (q : Y → ℝ) (t : ℝ) (hq : ∑ j, q j = 1)
    (U : X → Y → ℝ) (hub : ∀ i j, U i j ≤ p i*q j)
    (A : Finset X) (B : Finset Y) (hr : t*(∑ i ∈ A, p i) ≤ ∑ i ∈ A, rows U i) :
    (∑ i ∈ A, p i)*((∑ j ∈ B, q j)+t-1) ≤ ∑ i ∈ A, ∑ j ∈ B, U i j := by
  have hc : (∑ i ∈ A, ∑ j ∈ Bᶜ, U i j) ≤ (∑ i ∈ A, p i)*(∑ j ∈ Bᶜ, q j) := by
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    exact sum_le_sum fun j _ => hub i j
  have he : ∑ j ∈ B, q j + ∑ j ∈ Bᶜ, q j = 1 := (sum_add_sum_compl B q).trans hq
  have ht : ∑ i ∈ A, rows U i = (∑ i ∈ A, ∑ j ∈ B, U i j)+∑ i ∈ A, ∑ j ∈ Bᶜ, U i j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (sum_add_sum_compl B (U i)).symm
  linarith [congrArg (fun z => (∑ i ∈ A, p i)*z) he]

private theorem cutReal (x y I : ℝ) (hxy : x ≤ y) (hy : y ≤ 1)
    (d : x*(y+78/100-1) ≤ I) (h : x*y-(x+y)/10 ≤ I)
    (a : 78/100 ≤ x → x*(y+782/1000-1) ≤ I) :
    78/100*(x+y-1) ≤ I := by
  have hh := capacityCut (1000*x) (1000*y) (1000000*I) (by linarith)
    (by linarith) (by linarith) (by linarith) (by intro hx; linarith [a (by linarith)])
  linarith

/-- Section 2. Given the deficit and marginal estimates, produce an
actual joint mass with both prescribed marginals. -/
theorem incidentTransport (p : X → ℝ) (q : Y → ℝ)
    (hp : ∑ i, p i = 1) (hq : ∑ j, q j = 1)
    (hp0 : ∀ i, 0 ≤ p i) (hq0 : ∀ j, 0 ≤ q j)
    (U : X → Y → ℝ) (hn : 0 ≤ U) (hub : ∀ i j, U i j ≤ p i*q j)
    (hr : ∀ i, 782/1000*p i ≤ rows U i) (hc : ∀ j, 78/100*q j ≤ cols U j)
    (avg : ∀ B : Finset Y, 78/100 ≤ ∑ j ∈ B, q j →
      782/1000*(∑ j ∈ B, q j) ≤ ∑ j ∈ B, cols U j)
    (deficit : ∀ A : Finset X, ∀ B : Finset Y,
      (∑ i ∈ A, p i)*(∑ j ∈ B, q j) - ((∑ i ∈ A, p i)+(∑ j ∈ B, q j))/10 ≤
      ∑ i ∈ A, ∑ j ∈ B, U i j) :
    ∃ v : X → Y → ℝ, (0 ≤ v ∧ v ≤ U) ∧
      rows v = (fun i => 78/100*p i) ∧ cols v = (fun j => 78/100*q j) := by
  apply transportWeighted p q _ hp hq U hn
  intro A B
  rcases le_total (∑ i ∈ A, p i) (∑ j ∈ B, q j) with h|h
  · have yu : ∑ j ∈ B, q j ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hq0 j)).trans_eq hq
    exact cutReal _ _ _ h yu
      (rectangleRows p q _ hq U hub (fun i => by linarith [hr i,hp0 i]) A B)
      (deficit A B) (fun _ => rectangleRows p q _ hq U hub hr A B)
  · have xu : ∑ i ∈ A, p i ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hp0 i)).trans_eq hp
    have ht : ∀ j i, U i j ≤ q j*p i := fun j i => (hub i j).trans_eq (mul_comm _ _)
    rw [sum_comm, add_comm (∑ i ∈ A, p i)]
    apply cutReal _ _ _ h xu (rectangleRows q p _ hp (fun j i => U i j) ht hc B A)
    · rw [sum_comm, mul_comm, add_comm (∑ j ∈ B, q j)]
      exact deficit A B
    · intro hh
      exact avgRectangle q p _ hp (fun j i => U i j) ht B A (avg B hh)

#print axioms incidentTransport
end
end Quadripartite
