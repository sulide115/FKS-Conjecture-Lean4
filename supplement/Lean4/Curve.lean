import Scalar
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace FKS

def alpha (j b : ℝ) := if b ≤ 1/2 then 2*b/j else 1-2*(1-b)*(1-1/j)
def curve (i j u b : ℝ) := u*((C i + m i)/(1+u-u*b) - m i*alpha j b)
def allowed (u b : ℝ) : Prop := 0 ≤ b ∧ b ≤ 1 ∧ u*b ≤ 1
def endpoint (u b : ℝ) : Prop :=
  b = 0 ∨ (b = 1/2 ∧ u ≤ 2) ∨ (b = 1 ∧ u ≤ 1) ∨ (b = 1/u ∧ 1 ≤ u)

lemma mpos {i : ℝ} (hi : 2 ≤ i) : 0 < m i := by
  have ha : 0 ≤ A i := div_nonneg (by linarith) (Qpos _).le
  exact add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (Cpos i).le ha)

lemma alphaHalf {j : ℝ} (hj : 2 ≤ j) : alpha j (1/2) = 1/j := by
  unfold alpha
  rw [if_pos le_rfl]
  ring

lemma alphaHi {j x : ℝ} (hj : 2 ≤ j) (hx : 1/2 ≤ x) :
    alpha j x = 1-2*(1-x)*(1-1/j) := by
  rcases hx.eq_or_lt with h|h
  · rw [←h,alphaHalf hj]; ring
  · rw [alpha,if_neg (not_le.mpr h)]
lemma alp_le {j b : ℝ} (hj : 2 ≤ j) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    0 ≤ alpha j b ∧ alpha j b ≤ b := by
  have jp : 0 < j := by linarith
  unfold alpha
  split
  · exact ⟨by positivity,(div_le_iff₀ jp).mpr (by nlinarith)⟩
  · have hl : 0 ≤ 1/j := by positivity
    have hh : 1/j ≤ 1/2 := by rw [div_le_iff₀ jp]; linarith
    constructor <;> nlinarith

lemma convex_end {P a b c u M N : ℝ} (hp : 0 ≤ P)
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 1) (hu : 0 < u) :
    let f := fun x => P/(1+u-u*x) - (M*x+N)
    f b ≤ f a ∨ f b ≤ f c := by
  let D := fun x => 1+u-u*x
  have da : 0 < D a := by unfold D; nlinarith
  have db : 0 < D b := by unfold D; nlinarith
  have dc : 0 < D c := by unfold D; nlinarith
  let f := fun x => P/D x - (M*x+N)
  have diff (x y : ℝ) (dx : 0 < D x) (dy : 0 < D y) :
      f y - f x = (y-x)*(P*u/(D x*D y)-M) := by
    unfold f
    field_simp
    all_goals unfold D; ring
  change f b ≤ f a ∨ f b ≤ f c
  by_contra! h
  have h1 := sub_pos.mpr h.1
  have h2 := sub_neg.mpr h.2
  rw [diff a b da db] at h1
  rw [diff b c db dc] at h2
  have h3 := pos_of_mul_pos_right h1 (sub_nonneg.mpr hab)
  have h4 := neg_of_mul_neg_right h2 (sub_nonneg.mpr hbc)
  have hh : P*u/(D a*D b) ≤ P*u/(D b*D c) :=
    div_le_div_of_nonneg_left (mul_nonneg hp hu.le) (mul_pos db dc)
      (by rw [mul_comm (D a)];apply mul_le_mul_of_nonneg_left _ db.le;unfold D;nlinarith)
  linarith

lemma to_end {i j u b : ℝ} (hi : 2 ≤ i) (hj : 2 ≤ j) (hu : 0 < u)
    (hb : allowed u b) : ∃ a, endpoint u a ∧ curve i j u b ≤ curve i j u a := by
  obtain ⟨h0,h1,h2⟩ := hb
  have h3 : b ≤ 1/u := (le_div_iff₀ hu).mpr (by linarith)
  have hp := (add_pos (Cpos i) (mpos hi)).le
  have lo (a : ℝ) (ha : a ≤ 1/2) : curve i j u a =
      u*((C i+m i)/(1+u-u*a)-((2*m i/j)*a+0)) := by
    rw [curve,alpha,if_pos ha]; ring
  have high' (a : ℝ) (ha : 1/2 ≤ a) : curve i j u a =
      u*((C i+m i)/(1+u-u*a)-(2*m i*(1-1/j)*a+m i*(2/j-1))) := by
    rw [curve,alphaHi hj ha]; ring
  by_cases hs : b ≤ 1/2
  · let z := min (1/2:ℝ) (1/u)
    have hz : z ≤ 1/2 := min_le_left _ _
    have he : endpoint u z := by
      by_cases h : u ≤ 2
      · rw [show z = 1/2 by exact min_eq_left ((le_div_iff₀ hu).mpr (by linarith))]
        exact Or.inr (Or.inl ⟨rfl,h⟩)
      · rw [show z = 1/u by exact min_eq_right ((div_le_iff₀ hu).mpr (by linarith))]
        exact Or.inr (Or.inr (Or.inr ⟨rfl,by linarith⟩))
    rcases convex_end (M:=2*m i/j) (N:=0) hp h0 (show b ≤ z from le_min hs h3)
      (by linarith) hu with ht|ht
    · refine ⟨0,Or.inl rfl,?_⟩
      rw [lo b hs,lo 0 (by norm_num)]
      exact mul_le_mul_of_nonneg_left ht hu.le
    · refine ⟨z,he,?_⟩
      rw [lo b hs,lo z hz]
      exact mul_le_mul_of_nonneg_left ht hu.le
  · let z := min 1 (1/u)
    have hz : z ≤ 1 := min_le_left _ _
    have bz : b ≤ z := le_min h1 h3
    have he : endpoint u z := by
      by_cases h : u ≤ 1
      · rw [show z = 1 by exact min_eq_left ((le_div_iff₀ hu).mpr (by linarith))]
        exact Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))
      · rw [show z = 1/u by exact min_eq_right ((div_le_iff₀ hu).mpr (by linarith))]
        exact Or.inr (Or.inr (Or.inr ⟨rfl,by linarith⟩))
    rcases convex_end (M:=2*m i*(1-1/j)) (N:=m i*(2/j-1)) hp (le_of_not_ge hs) bz hz hu with ht|ht
    · refine ⟨1/2,Or.inr (Or.inl ⟨rfl,by nlinarith⟩),?_⟩
      rw [high' b (by linarith),high' (1/2) le_rfl]
      exact mul_le_mul_of_nonneg_left ht hu.le
    · refine ⟨z,he,?_⟩
      rw [high' b (by linarith),high' z (by linarith)]
      exact mul_le_mul_of_nonneg_left ht hu.le
end FKS

