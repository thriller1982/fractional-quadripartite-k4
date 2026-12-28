module
public import Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Quadripartite
open Finset Classical
@[expose] public section
noncomputable section
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

set_option maxHeartbeats 1400000

def slack (b : ℝ) := 9/100-(1-b)*b
def limit (D m b : ℝ) := min 1 (0.975*D/(m*b))
def extra (a : ℝ) := 1-0.9/a

theorem slackNonneg {a : ℝ} (h : 0.9 ≤ a) : 0 ≤ slack a := by
  unfold slack; nlinarith

theorem extraRange {a : ℝ} (h : 0.9 ≤ a) (k : a ≤ 1) : 0 ≤ extra a ∧ extra a ≤ 0.1 := by
  have ha : 0 < a := by linarith
  unfold extra
  constructor
  · exact sub_nonneg.mpr ((div_le_one ha).mpr h)
  · have := (le_div_iff₀ ha).mpr (show 0.9*a ≤ 0.9 by linarith)
    linarith

theorem limitSlack {D i j b : ℝ} (hd : 0.9 ≤ D)
    (hi : 0.9 ≤ i) (hi' : i ≤ 1) (hj : 0.9 ≤ j) (hj' : j ≤ 1)
    (hb : 0.9 ≤ b) (hb' : b ≤ 1) :
    1-limit D (max i j) b ≤ (slack i+slack j+2*slack b)/(2*D) := by
  let m := max i j
  have lo : 0.9 ≤ m := hi.trans (le_max_left _ _)
  have up : m ≤ 1 := max_le hi' hj'
  have h : slack m ≤ slack i + slack j := by
    unfold m; rcases le_total i j with h|h
    · rw [max_eq_right h]; linarith [slackNonneg hi]
    · rw [max_eq_left h]; linarith [slackNonneg hj]
  have he : (1000000*D*(1-limit D m b) = 0 ∨
      1000000*D*(1-limit D m b)*(1000*m*(1000*b)) =
        1000*(1000*D)*(1000*m*(1000*b)-975*(1000*D))) := by
    unfold limit
    rcases le_total 1 (0.975*D/(m*b)) with h|h
    · left; rw [min_eq_left h]; ring
    · right; rw [min_eq_right h]
      have hm : 0 < m := by linarith
      have hb0 : 0 < b := by linarith
      field_simp; ring
  have hh := capSlack (1000*D) (1000*m) (1000*b) _ (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) he
  apply (le_div_iff₀ (by linarith : 0 < 2*D)).mpr
  change (1-limit D m b)*(2*D) ≤ _
  unfold slack at *
  linarith

theorem rowScalar {D m u I : ℝ} (hd : 0.9 ≤ D) (hd' : D ≤ 1)
    (hm : 0.9 ≤ m) (_hm' : m ≤ 1) (hu : m-0.1 ≤ u)
    (h : ∀ a t : ℝ, 0 ≤ t → t ≤ 1 → a ≤ 0.9 → a+0.1*t ≤ 0.975*D/m →
      a*u+t*(D-1+0.1*u) ≤ I) : 0.782*D ≤ I := by
  have h0 : 0 < m := by linarith
  by_cases k : 0.975*D/m < 0.9
  · have hi := h (0.975*D/m) 0 (by norm_num) (by norm_num) k.le (by linarith)
    have hh : 0.88 ≤ u/m := (le_div_iff₀ h0).mpr (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ 0.975*D)
    rw [← mul_div_assoc,mul_comm (0.975*D) u,mul_div_assoc] at hmul
    nlinarith
  have h1 := h 0.9 0 (by norm_num) (by norm_num) le_rfl (by linarith)
  by_cases hh : D ≤ 0.92
  · linarith
  let t := max 0 (0.95-11*(m-0.9))
  have ht : 0 ≤ t := le_max_left _ _
  have hc : 0.9+0.1*t ≤ 0.975*D/m := by
    unfold t
    rcases le_total 0 (0.95-11*(m-0.9)) with h2|h2
    · rw [max_eq_right h2]
      apply (le_div_iff₀ h0).mpr
      nlinarith [sq_nonneg (m-0.903)]
    · rw [max_eq_left h2]; linarith
  have h2 := h 0.9 t ht (max_le (by norm_num) (by linarith)) le_rfl hc
  have h3 : 0.95-11*(m-0.9) ≤ t := le_max_right _ _
  have h4 := mul_le_mul_of_nonneg_left (show D-0.92 ≤ D-1+0.1*u by linarith) ht
  have h5 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ D-0.92 by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hd')]


def theta (D b : ℝ) := max 0 (10*(1-0.975*D/b))

theorem columnScalar {D b E L : ℝ} (hd : 0.9 ≤ D) (hd' : D ≤ 1)
    (hb : 0.9 ≤ b) (_hb' : b ≤ 1) (he : 0 ≤ E)
    (he1 : E ≤ 2*(D-0.9)) (he2 : E ≤ 0.2*(1-b))
    (hl : L ≤ 0.18 ∨ (theta D b ≤ 1 ∧
      L ≤ 1.8*(1-b)+2*theta D b*(D-0.9)+(1-theta D b)*E)) :
    L ≤ 0.22*D ∧ (D ≤ 0.925 → L ≤ 0.18+0.5*(D-0.9)+E) ∧
      (0.925 ≤ D → L ≤ 0.2) := by
  rcases hl with h | ⟨ht,h⟩
  · constructor; linarith
    constructor <;> intro <;> linarith
  let t := theta D b
  have ht0 : 0 ≤ t := le_max_left _ _
  have hb0 : 0 < b := by linarith
  have basic : L ≤ 2*(1-b)+2*t*(D-0.9-0.1*(1-b)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr he2)]
  have large (hk : 0.925 ≤ D) : L ≤ 0.2 := by
    have htb : t*b ≤ 10*(b-0.9) := by
      unfold t theta
      rcases le_total 0 (10*(1-0.975*D/b)) with hl|hl
      · rw [max_eq_right hl]; nlinarith [div_mul_cancel₀ (0.975*D) hb0.ne']
      · rw [max_eq_left hl]; linarith
    nlinarith [mul_nonneg ht0 (sub_nonneg.mpr hd')]
  refine ⟨?_,?_,large⟩
  · by_cases hk : 0.925 ≤ D
    · linarith [large hk]
    by_cases hs : D ≤ 0.91
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr he1)]
    have htb : t ≤ max 0 (0.25-65/6*(D-0.9))+12*(b-0.9) := by
      unfold t theta
      apply max_le
      · linarith [le_max_left (0:ℝ) (0.25-65/6*(D-0.9))]
      have hb1 : 10*(1-0.975*D/b) ≤ 0.25-65/6*(D-0.9)+12*(b-0.9) := by
        have hmul : 0.975*D/b*b = 0.975*D := div_mul_cancel₀ _ hb0.ne'
        apply (mul_le_mul_iff_left₀ hb0).mp
        nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 0.925-D by linarith),sq_nonneg (b-0.9)]
      linarith [le_max_right (0:ℝ) (0.25-65/6*(D-0.9))]
    have hq := mul_le_mul_of_nonneg_right htb (show 0 ≤ D-0.91 by linarith)
    have mid : L ≤ 0.2+2*max 0 (0.25-65/6*(D-0.9))*(D-0.91) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 0.925-D by linarith),
        mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 1-t from sub_nonneg.mpr ht)]
    rcases le_total 0 (0.25-65/6*(D-0.9)) with h2|h2
    · rw [max_eq_right h2] at mid
      nlinarith [sq_nonneg (13000*(D-0.9)-149)]
    · rw [max_eq_left h2] at mid; linarith
  · intro hk
    have htb : t ≤ 0.25+12*(b-0.9) := by
      unfold t theta
      apply max_le (by linarith)
      apply (mul_le_mul_iff_left₀ hb0).mp
      nlinarith [div_mul_cancel₀ (0.975*D) hb0.ne',sq_nonneg (b-0.9)]
    nlinarith [mul_le_mul_of_nonneg_right htb (sub_nonneg.mpr hd),
      mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hk),mul_nonneg ht0 he]


theorem capPoint {D b i j : ℝ} (hd : 0.9 ≤ D) (hb : 0.9 ≤ b)
    (hi : 0.9 ≤ i) (hi' : i ≤ 1) (hj : 0.9 ≤ j) (hj' : j ≤ 1)
    (hc : 0.9 ≤ 0.975*D/b) :
    1-limit D (max i j) b ≤ theta D b*(extra i+extra j) := by
  have pos : 0 ≤ theta D b := le_max_left _ _
  have haux (m : ℝ) (hm : 0.9 ≤ m) (hm' : m ≤ 1) :
      1-limit D m b ≤ theta D b*extra m := by
    have hp : 0 < m := by linarith
    have hb0 : 0 < b := by linarith
    have ht : 10*(1-0.975*D/b) ≤ theta D b := le_max_right _ _
    have hs := mul_le_mul_of_nonneg_right ht (extraRange hm hm').1
    unfold limit
    rcases le_total 1 (0.975*D/(m*b)) with ht1|ht1
    · rw [min_eq_left ht1]; linarith [mul_nonneg pos (extraRange hm hm').1]
    rw [min_eq_right ht1]
    refine le_trans ?_ hs
    apply (mul_le_mul_iff_left₀ hp).mp
    have hh : 0.975*D/(m*b)*m = 0.975*D/b := by field_simp
    have he : extra m*m = m-0.9 := by unfold extra; rw [sub_mul,one_mul,div_mul_cancel₀ _ hp.ne']
    rw [sub_mul,hh,mul_assoc,he]
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hm')]
  rcases le_total i j with h|h
  · rw [max_eq_right h]; exact (haux j hj hj').trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (extraRange hi hi').1) pos)
  · rw [max_eq_left h]; exact (haux i hi hi').trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (extraRange hj hj').1) pos)

structure Profile (p : Law X) (r : Law Z) (D : ℝ) (b : Z → ℝ) where
  deg : X → ℝ
  miss : X → Z → ℝ
  bounds : ∀ a, 0.9 ≤ deg a ∧ deg a ≤ 1
  binary : ∀ a z, miss a z = 0 ∨ miss a z = 1
  row : ∀ a, ∑ z, r.mass z*miss a z = 1-deg a
  col : ∀ z, ∑ a, p.mass a*(miss a z/deg a) = (1-b z)/D
  mean : ∑ a, p.mass a*extra (deg a) = (D-0.9)/D

variable {p : Law X} {r : Law Z} {D : ℝ} {b : Z → ℝ}
variable (I J : Profile p r D b)

def allowed (a : X) (z : Z) := (1-I.miss a z)*(1-J.miss a z)
def capD (a : X) (z : Z) := allowed I J a z*limit D (max (I.deg a) (J.deg a)) (b z)
def eps (z : Z) := D*∑ a, p.mass a*(extra (I.deg a)*I.miss a z)

theorem Profile.missRange (a : X) (z : Z) : 0 ≤ I.miss a z ∧ I.miss a z ≤ 1 := by
  rcases I.binary a z with h|h <;> rw [h] <;> norm_num

theorem allowRange (a : X) (z : Z) : 0 ≤ allowed I J a z ∧ allowed I J a z ≤ 1 := by
  unfold allowed
  rcases I.binary a z with h|h <;> rcases J.binary a z with k|k <;> rw [h,k] <;> norm_num

theorem allowLow (a : X) (z : Z) : 1-I.miss a z-J.miss a z ≤ allowed I J a z := by
  unfold allowed; nlinarith [mul_nonneg (I.missRange a z).1 (J.missRange a z).1]

theorem epsBound (hd : 0.9 ≤ D) (z : Z) :
    0 ≤ eps I z ∧ eps I z ≤ D-0.9 ∧ eps I z ≤ 0.1*(1-b z) := by
  have h0 : 0 < D := by linarith
  have h1 (a : X) := (extraRange (I.bounds a).1 (I.bounds a).2)
  unfold eps
  refine ⟨mul_nonneg h0.le (sum_nonneg fun a _ => mul_nonneg (p.pos a)
    (mul_nonneg (h1 a).1 (I.missRange a z).1)),?_,?_⟩
  · rw [← le_div_iff₀' h0,← I.mean]
    exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (h1 a).1 (I.missRange a z).2) (p.pos a)
  · rw [← le_div_iff₀' h0,mul_div_assoc,← I.col,mul_sum]
    apply sum_le_sum
    intro a _
    rw [mul_left_comm (0.1:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (p.pos a)
    have hp : 0 < I.deg a := by linarith [(I.bounds a).1]
    rw [← mul_div_assoc,le_div_iff₀ hp,mul_right_comm]
    have he : extra (I.deg a)*I.deg a ≤ 0.1 := by
      unfold extra; rw [sub_mul,div_mul_cancel₀ _ hp.ne']; linarith [(I.bounds a).2]
    exact mul_le_mul_of_nonneg_right he (I.missRange a z).1

theorem missSum (hd : 0.9 ≤ D) (z : Z) :
    D*(∑ a, p.mass a*I.miss a z) = 0.9*(1-b z)+eps I z := by
  have h0 : 0 < D := by linarith
  have h : ∀ a, I.miss a z = 0.9*(I.miss a z/I.deg a)+extra (I.deg a)*I.miss a z := by
    intro a; unfold extra; ring
  have hh : ∑ a, p.mass a*I.miss a z =
      0.9*(∑ a, p.mass a*(I.miss a z/I.deg a))+∑ a, p.mass a*(extra (I.deg a)*I.miss a z) := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun a _ => by linarith [congrArg (p.mass a * ·) (h a)]
  rw [hh,I.col]; unfold eps; field_simp


theorem capColumn (hd : 0.9 ≤ D) (hd' : D ≤ 1) (z : Z) (hb : 0.9 ≤ b z) (hb' : b z ≤ 1) :
    let L := D*(1-∑ a, p.mass a*capD I J a z)
    L ≤ 0.22*D ∧ (D ≤ 0.925 → L ≤ 0.18+0.5*(D-0.9)+(eps I z+eps J z)) ∧
      (0.925 ≤ D → L ≤ 0.2) := by
  obtain ⟨i1,i2,i3⟩ := epsBound I hd z
  obtain ⟨j1,j2,j3⟩ := epsBound J hd z
  apply columnScalar hd hd' hb hb' (add_nonneg i1 j1) (by linarith) (by linarith)
  have h0 : 0 < D := by linarith
  have hb0 : 0 < b z := by linarith
  have mi := missSum I hd z
  have mj := missSum J hd z
  by_cases hc : 0.9 ≤ 0.975*D/b z
  · right
    refine ⟨max_le (by norm_num) (by linarith),?_⟩
    let t := theta D (b z)
    have ht : 0 ≤ t := le_max_left _ _
    have point (a : X) : 1-capD I J a z ≤ I.miss a z+J.miss a z+
        t*(extra (I.deg a)+extra (J.deg a)-extra (I.deg a)*I.miss a z-extra (J.deg a)*J.miss a z) := by
      have ei := (extraRange (I.bounds a).1 (I.bounds a).2).1
      have ej := (extraRange (J.bounds a).1 (J.bounds a).2).1
      have v := capPoint hd hb (I.bounds a).1 (I.bounds a).2 (J.bounds a).1 (J.bounds a).2 hc
      unfold capD allowed
      rcases I.binary a z with h|h <;> rcases J.binary a z with k|k <;>
        rw [h,k] <;> unfold t at * <;> nlinarith [mul_nonneg ht ei,mul_nonneg ht ej]
    have hsum := sum_le_sum (s := univ) fun a _ => mul_le_mul_of_nonneg_left (point a) (p.pos a)
    simp only [mul_add,mul_sub,mul_one,mul_left_comm (p.mass _) t, sum_sub_distrib,
      sum_add_distrib,p.total,← mul_sum,I.mean,J.mean] at hsum
    have hD := mul_le_mul_of_nonneg_left hsum h0.le
    have hmean : D*((D-0.9)/D) = D-0.9 := mul_div_cancel₀ _ h0.ne'
    unfold eps at *
    change _ ≤ 1.8*(1-b z)+2*t*(D-0.9)+(1-t)*_
    linarith [congrArg (t * ·) hmean]
  · left
    have hlarge : 0.975 < b z := by
      rw [not_le,div_lt_iff₀ hb0] at hc; linarith
    have point (a : X) : 0.87*(1-I.miss a z-J.miss a z) ≤ capD I J a z := by
      let m := max (I.deg a) (J.deg a)
      have hm : 0 < m := lt_of_lt_of_le (by linarith [(I.bounds a).1]) (le_max_left _ _)
      have hm1 : m ≤ 1 := max_le (I.bounds a).2 (J.bounds a).2
      have ht : 0.87 ≤ limit D m (b z) := le_min (by norm_num) ((le_div_iff₀
        (mul_pos hm hb0)).mpr (by nlinarith [mul_le_of_le_one_right hm.le hb']))
      rw [mul_comm]
      exact mul_le_mul (allowLow I J a z) ht (by norm_num) (allowRange I J a z).1
    have hsum := sum_le_sum (s := univ) fun a _ => mul_le_mul_of_nonneg_left (point a) (p.pos a)
    simp only [mul_left_comm (p.mass _) (0.87:ℝ),mul_sub,mul_one,sum_sub_distrib,p.total,
      ← sum_mul,← mul_sum] at hsum
    linarith [mul_le_mul_of_nonneg_left hsum h0.le]


theorem capRow (hd : 0.9 ≤ D) (hd' : D ≤ 1) (hb : ∀ z, 0.9 ≤ b z ∧ b z ≤ 1)
    (hm : ∑ z, r.mass z*b z = D) (a : X) :
    0.782*D ≤ ∑ z, r.mass z*(b z*capD I J a z) := by
  let m := max (I.deg a) (J.deg a)
  have low : 0.9 ≤ m := (I.bounds a).1.trans (le_max_left _ _)
  have high : m ≤ 1 := max_le (I.bounds a).2 (J.bounds a).2
  have hu : m-0.1 ≤ ∑ z, r.mass z*allowed I J a z := by
    have h := sum_le_sum (s := univ) fun z _ => mul_le_mul_of_nonneg_left (allowLow I J a z) (r.pos z)
    simp only [mul_sub,mul_one,sum_sub_distrib,r.total,I.row,J.row] at h
    unfold m; rw [sub_le_iff_le_add]; exact max_le
      (by linarith [(J.bounds a).1]) (by linarith [(I.bounds a).1])
  apply rowScalar hd hd' low high hu
  intro c t ht ht' hc hct
  have point (z : Z) : c*allowed I J a z+t*(b z-1+0.1*allowed I J a z) ≤ b z*capD I J a z := by
    have hb0 : 0 < b z := by linarith [(hb z).1]
    have hm0 : 0 < m := by linarith
    have ha : allowed I J a z = 0 ∨ allowed I J a z = 1 := by
      unfold allowed
      rcases I.binary a z with h|h <;> rcases J.binary a z with k|k <;> simp [h,k]
    unfold capD
    rcases ha with h|h
    · rw [h]; nlinarith [mul_nonneg ht (sub_nonneg.mpr (hb z).2)]
    rw [h,one_mul]
    have hlim : b z*limit D m (b z) = min (b z) (0.975*D/m) := by
      unfold limit
      rw [mul_min_of_nonneg _ _ hb0.le,mul_one]
      congr 1; field_simp
    rw [hlim]
    apply le_min
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr (hb z).1)]
    · nlinarith [mul_nonneg ht (sub_nonneg.mpr (hb z).2)]
  have h := sum_le_sum (s := univ) fun z _ => mul_le_mul_of_nonneg_left (point z) (r.pos z)
  simp only [mul_left_comm (r.mass _) c,mul_left_comm (r.mass _) t,mul_left_comm (r.mass _) (0.1:ℝ),
    mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,r.total,hm] at h
  linarith

#print axioms capRow
#print axioms capColumn
end
end
end Quadripartite
