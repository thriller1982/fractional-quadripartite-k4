module
public import Rotate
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

abbrev Cell (X : Type) := Fin 6 × X × X

def strips (i : Fin 6 × X × Bool) : Finset (Cell X) :=
  if i.2.2 then univ.image (fun y => (i.1,i.2.1,y)) else univ.image (fun x => (i.1,x,i.2.1))

def cellInc (t : Part → X) (e : Cell X) : ℝ :=
  if t (i₀ e.1) = e.2.1 ∧ t (i₁ e.1) = e.2.2 then 1 else 0

theorem cellLoad (v : (Part → X) → ℝ) (j : Fin 6) (x y : X) :
    loads cellInc v (j,x,y) = pm v (i₀ j) (i₁ j) x y := by
  simp [loads,cellInc,pm,ite_mul]

theorem stripSums (m b : Cell X → ℝ) : HasMargins strips m b ↔
    (∀ j x, ∑ y,m (j,x,y) = ∑ y,b (j,x,y)) ∧ (∀ j y, ∑ x,m (j,x,y) = ∑ x,b (j,x,y)) := by
  constructor
  · intro h; constructor
    · intro j x; have hh := h (j,x,true)
      simp only [strips,ite_true] at hh
      rw [sum_image (by simp [Set.InjOn]),sum_image (by simp [Set.InjOn])] at hh
      exact hh
    · intro j y; have hh := h (j,y,false)
      simp only [strips,Bool.false_eq_true,ite_false] at hh
      rw [sum_image (by simp [Set.InjOn]),sum_image (by simp [Set.InjOn])] at hh
      exact hh
  · rintro ⟨hr,hc⟩ ⟨j,x,b⟩
    cases b <;> simp only [strips,Bool.false_eq_true,ite_false,ite_true] <;>
      rw [sum_image (by simp [Set.InjOn]),sum_image (by simp [Set.InjOn])]
    · exact hc _ _
    · exact hr _ _

variable (S : System X)

theorem jointSystem :
    ∃ v : (Part → X) → ℝ, 0 ≤ v ∧ ∀ a b, a ≠ b → ∀ x y, pm v a b x y = S.E a b x y := by
  let T : Cell X → ℝ := fun e => S.E (i₀ e.1) (i₁ e.1) e.2.1 e.2.2
  let d : Cell X → ℝ := fun e => T e/6
  have hd : 0 ≤ d := by
    rintro ⟨j,x,y⟩
    change 0 ≤ S.E (i₀ j) (i₁ j) x y/6
    rcases (S.edges _ _ (ordered j).1).bin x y with h|h <;> rw [h] <;> norm_num
  have cover : ∀ e : Cell X, ∃ i, e ∈ strips i := by
    rintro ⟨j,x,y⟩; exact ⟨(j,x,true),by simp [strips]⟩
  have hr (j : Fin 6) (x : X) : S.u*(∑ y,d (j,x,y)) = (S.P (i₀ j)).b x/6 := by
    unfold d T; rw [← divSum,← mul_div_assoc,systemRow S _ _ (ordered j).1]
  have hc (j : Fin 6) (y : X) : S.u*(∑ x,d (j,x,y)) = (S.P (i₁ j)).b y/6 := by
    unfold d T; rw [← divSum,← mul_div_assoc,systemCol S _ _ (ordered j).1]
  suffices h : ∃ v : (Part → X) → ℝ, 0 ≤ v ∧ loads cellInc v = T by
    obtain ⟨v,hv,he⟩ := h
    have h1 (j : Fin 6) (x y : X) : pm v (i₀ j) (i₁ j) x y = S.E (i₀ j) (i₁ j) x y :=
      (cellLoad v j x y).symm.trans (congrFun he (j,x,y))
    refine ⟨v,hv,fun a b h x y => ?_⟩
    obtain ⟨j,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := allPairs a b h
    · exact h1 j x y
    · rw [pmSymm,S.symm,h1]
  apply assemble cellInc strips cover T d hd (fun _ _ => 1/S.u)
    (fun j e => allowance j e.1*T e) Prod.fst (fun e => by rw [← sum_mul,allowance_total,one_mul])
    (fun _ => d) (fun e => by simp [d]; ring)
  intro m hm hmd j
  obtain ⟨hmr,hmc⟩ := (stripSums m d).mp hmd
  obtain ⟨v,hv,hvm,hpm⟩ := oneInsertion S j (fun x y => m (j,x,y))
    (fun x y => hm (j,x,y)) (fun x => by rw [hmr,hr]) (fun y => by rw [hmc,hc])
  refine ⟨v,⟨hv,?_⟩,(stripSums _ _).mpr ⟨?_,?_⟩,?_⟩
  · intro t
    have h0 : v t ≤ vm v 0 (t 0) := by
      have ht := single_le_sum (s := univ) (f := fun a : Part → X => if a 0 = t 0 then v a else 0)
        (fun a _ => by split; exact hv a; exact le_rfl) (mem_univ t)
      simpa [vm] using ht
    apply h0.trans
    rw [le_div_iff₀' S.hu,hvm]; linarith [((S.P 0).h.bounds (t 0)).2]
  · intro k x; simp_rw [cellLoad,pmRow]
    exact mul_left_cancel₀ S.hu.ne' ((hvm _ _).trans (hr k x).symm)
  · intro k y; simp_rw [cellLoad,pmSymm v (i₀ k),pmRow]
    exact mul_left_cancel₀ S.hu.ne' ((hvm _ _).trans (hc k y).symm)
  · rintro ⟨k,x,y⟩
    rw [cellLoad]
    by_cases h : j = k
    · subst k; exact hpm j x y
    · simpa only [T,ite_eq_right h] using hpm k x y

#print axioms jointSystem
end
end
end Quadripartite
