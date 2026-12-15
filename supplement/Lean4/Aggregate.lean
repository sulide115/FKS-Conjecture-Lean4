import Gain
import Threshold
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
namespace FKS
variable {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]

open scoped Classical
variable [DecidableEq E]

def marg (B : E → Finset V) (x : E → ℝ) (e : E) := x e / c (size B e)
def tax (B : E → Finset V) (r a : E → ℝ) (f : E) :=
  ∑ e ∈ nb B f, r e * gain B a e f
def total (B : E → Finset V) (x a : E → ℝ) :=
  ∑ e, marg B x e*a e*(C (size B e)+Z B x e)
lemma charge_nn (B : E → Finset V) (hk : ∀ e, 2 ≤ (B e).card)
    {a r : E → ℝ} (ha : ∀ e, 0 ≤ a e) (hr : ∀ e, 0 ≤ r e)
    (f : E) : 0 ≤ tax B r a f :=
  sum_nonneg fun e _ => mul_nonneg (hr e) (gain_nn hk ha _ _)
lemma double_swap (B : E → Finset V) (M : Finset E) (w : E → E → ℝ) :
    ∑ e, ∑ f ∈ J B M e, w e f = ∑ f ∈ M, ∑ e ∈ nb B f, w e f := by
  simp only [J,nb,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl;intro f _
  apply sum_congr rfl;intro e _
  simp only [show meets B e f ↔ meets B f e from ⟨mirror,mirror⟩]

lemma zbound (B : E → Finset V) (x : E → ℝ)
    (hk : ∀ e, 2 ≤ (B e).card) (hx : ∀ e, 0 ≤ x e)
    (cap : ∀ v, load (inc B) x v ≤ 1) (e : E) : Z B x e ≤ m (size B e) := by
  rcases le_or_gt (Z B x e) 0 with h|h
  · exact h.trans (mpos (sizes hk e)).le
  simpa using Zle B x hk hx cap ∅ e (by simp) h
lemma bill (B : E → Finset V) (x : E → ℝ)
    (hk : ∀ e, 2 ≤ (B e).card) (hx : ∀ e, 0 ≤ x e)
    (cap : ∀ v, load (inc B) x v ≤ 1)
    {a : E → ℝ} {M : Finset E} (best : Best B a M) (ha : ∀ e, 0 ≤ a e) :
    total B x a ≤ ∑ f ∈ M, (a f + tax B (marg B x) a f) := by
  let r := marg B x
  have hr (e : E) : 0 ≤ r e := div_nonneg (hx e) (csize hk e).le
  calc
    total B x a ≤ ∑ e, ∑ f ∈ J B M e,
        (r e * Z B x e * payment B M a e f + r e * gain B a e f) := by
      apply sum_le_sum;intro e _
      rw [sum_add_distrib, ←mul_sum,←mul_sum]
      have ht := mul_le_mul_of_nonneg_left
        (local_gain hk best ha e (show 0 ≤ Z B x e from le_max_left _ _) (zbound B x hk hx cap e)) (hr e)
      change r e * _ * _ ≤ _
      linarith only [ht]
    _ ≤ _ := by
      rw [double_swap]
      apply sum_le_sum;intro f hf
      rw [sum_add_distrib]
      apply add_le_add_right
      rcases (ha f).eq_or_lt with h|h
      · simp [payment,← h]
      have ht := mul_le_mul_of_nonneg_left (threshold B x hk hx cap best ha f hf h) h.le
      rw [mul_one,mul_sum] at ht
      apply le_trans _ ht
      apply sum_le_sum;intro e _
      unfold r marg payment
      exact le_of_eq (by ring)

lemma key_pair (cert : Checks) (B : E → Finset V) (hk : ∀ e, 2 ≤ (B e).card)
    {a : E → ℝ} (ha : ∀ e, 0 ≤ a e) (e f : E) :
    gain B a e f + gain B a f e ≤
    a e * C (size B e) / c (size B e) * c (size B f) +
    a f * C (size B f) / c (size B f) * c (size B e) := by
  have hsize (g : E) : Sizes (size B g) := by
    by_cases h : (B g).card = 2
    · left;simp [size,h]
    · right;exact size3 (hk g) h
  have hcf := csize hk f
  have hce := csize hk e
  have h1 := Cpos (size B e)
  have h2 := Cpos (size B f)
  have h3 := ha e;have h4 := ha f
  by_cases h : a e = 0 ∨ a f = 0
  · rw [gain,gain,if_pos h,if_pos (Or.symm h)]
    rw [zero_add]; positivity
  push_neg at h
  have he := lt_of_le_of_ne h3 h.1.symm
  have hf := lt_of_le_of_ne h4 h.2.symm
  have ht := mul_le_mul_of_nonneg_left
    (two_from_checks cert (hsize e) (hsize f) (div_pos hf he)) h3
  rw [one_div_div, mul_add, ←mul_assoc,mul_div_cancel₀ _ h.1] at ht
  rw [gain,gain,if_neg (not_or.mpr h),if_neg (not_or.mpr h.symm)]
  apply le_trans ht
  unfold target
  apply le_of_eq;field_simp <;> ring

lemma aggregate (cert : Checks) (B : E → Finset V) (x : E → ℝ)
    (hk : ∀ e, 2 ≤ (B e).card) (hx : ∀ e, 0 ≤ x e)
    {a : E → ℝ} (ha : ∀ e, 0 ≤ a e) :
    ∑ f, marg B x f * (a f + tax B (marg B x) a f) ≤ total B x a := by
  let r := marg B x
  have hr (e : E) : 0 ≤ r e := div_nonneg (hx e) (csize hk e).le
  have eq (i : E) : x i = r i * c (size B i) := (div_mul_cancel₀ _ (csize hk i).ne').symm
  have hg : ∑ f, r f * tax B r a f ≤
      ∑ f, r f * a f * C (size B f)/c (size B f) * W B x f := by
    simp only [W, tax,nb,sum_filter,mul_sum]
    apply pair_symm
    intro e f
    by_cases h : meets B e f
    · rw [if_pos h,if_pos (mirror h),if_pos h,if_pos (mirror h),eq e,eq f]
      have ht := mul_le_mul_of_nonneg_left (key_pair cert B hk ha e f) (mul_nonneg (hr e) (hr f))
      simp only [div_eq_mul_inv] at ht ⊢
      linarith only [ht]
    · simp [h,show ¬meets B f e from fun g => h (mirror g)]
  change ∑ f, r f * (a f+tax B r a f) ≤ _
  simp only [mul_add,sum_add_distrib]
  apply le_trans (add_le_add_left hg _)
  rw [←sum_add_distrib]
  apply sum_le_sum;intro e _
  have ht := mul_le_mul_of_nonneg_left (show 1+C (size B e)*(W B x e/c (size B e)-1) ≤ Z B x e from
    le_max_right _ _) (mul_nonneg (hr e) (ha e))
  change _ ≤ r e * a e * _
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [ht]
#print axioms bill
#print axioms aggregate
end FKS

