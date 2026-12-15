import Exchange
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
def gain (B : E → Finset V) (a : E → ℝ) (e f : E) :=
  if a e = 0 ∨ a f = 0 then 0 else a e * G (size B e) (size B f) (a f/a e)
def payment (B : E → Finset V) (M : Finset E) (a : E → ℝ) (e f : E) :=
  a f * alpha (size B f) (ratio B M a e f)
lemma gain_nn {B : E → Finset V} (hk : ∀ e, 2 ≤ (B e).card)
    {a : E → ℝ} (ha : ∀ e, 0 ≤ a e) (e f : E) : 0 ≤ gain B a e f := by
  unfold gain;split
  · exact le_rfl
  next h =>
    push_neg at h
    exact mul_nonneg (ha e) (Gpos (sizes hk e) (sizes hk f)
      (div_pos (lt_of_le_of_ne (ha f) (Ne.symm h.2)) (lt_of_le_of_ne (ha e) (Ne.symm h.1))))

lemma pay_bounds {B : E → Finset V} (hk : ∀ e, 2 ≤ (B e).card)
    {a : E → ℝ} {M : Finset E} (best : Best B a M) (ha : ∀ e, 0 ≤ a e)
    {e f : E} (hf : f ∈ J B M e) :
    0 ≤ payment B M a e f ∧ payment B M a e f ≤ a f := by
  unfold payment
  rcases (ha f).eq_or_lt with t|t
  · simp [←t]
  obtain ⟨h1,h2,_⟩ := ratio_bound hk best ha hf t
  have hp := alp_le (sizes hk f) h1 h2
  exact ⟨mul_nonneg t.le hp.1,mul_le_of_le_one_right t.le (hp.2.trans h2)⟩

lemma total_payment {B : E → Finset V} (hk : ∀ e, 2 ≤ (B e).card)
    {a : E → ℝ} {M : Finset E} (best : Best B a M) (ha : ∀ e, 0 ≤ a e) (e : E) :
    ∑ f ∈ J B M e, payment B M a e f ≤ a e := by
  by_cases h : ∃ f ∈ J B M e, 0 < payment B M a e f
  · obtain ⟨f,hf,hp⟩ := h
    have ht := (pay_bounds hk best ha hf).2
    have hfp := hp.trans_le ht
    obtain ⟨hb,hb',_⟩ := ratio_bound hk best ha hf hfp
    have hpb : payment B M a e f ≤ a f * ratio B M a e f :=
      mul_le_mul_of_nonneg_left (alp_le (sizes hk f) hb hb').2 hfp.le
    have p : 0 < ratio B M a e f := pos_of_mul_pos_right (hp.trans_le hpb) hfp.le
    unfold ratio at p hpb
    rw [max_eq_right (le_of_lt ((lt_max_iff.mp p).resolve_left (lt_irrefl _))),
      mul_div_cancel₀ _ hfp.ne'] at hpb
    have hs : ∑ i ∈ (J B M e).erase f, payment B M a e i ≤ ∑ i ∈ (J B M e).erase f,a i :=
      sum_le_sum fun i hi => (pay_bounds hk best ha (mem_of_mem_erase hi)).2
    linarith [add_sum_erase _ (payment B M a e) hf]
  · push_neg at h
    exact (sum_nonpos h).trans (ha e)

lemma one_gain {B : E → Finset V} (hk : ∀ e, 2 ≤ (B e).card)
    {a : E → ℝ} {M : Finset E} (best : Best B a M) (ha : ∀ e, 0 ≤ a e)
    {e f : E} (he : 0 < a e) (hf : f ∈ J B M e) :
    (C (size B e) + m (size B e)) * a e / (∑ i ∈ J B M e, a i) * a f -
       m (size B e) * payment B M a e f ≤ gain B a e f := by
  rcases (ha f).eq_or_lt with hf0|hf0
  · simp [gain,payment,←hf0]
  have hh := he.trans_le (local_support hk best e)
  obtain ⟨b0,b1,h2⟩ := ratio_bound hk best ha hf hf0
  let u := a f/a e
  let b := ratio B M a e f
  have hu : 0 < u := div_pos hf0 he
  have hb : allowed u b := ⟨b0,b1,by
    unfold u b;rw [div_mul_eq_mul_div,div_le_iff₀ he,one_mul];exact h2⟩
  have hd : 0 < 1+u-u*b := by linarith [hb.2.2]
  have hD : 1+u-u*b ≤ (∑ i ∈ J B M e, a i)/a e := by
    have h' : a e - (∑ i ∈ (J B M e).erase f, a i) ≤ b*a f :=
      (div_le_iff₀ hf0).mp (le_max_right _ _)
    unfold u
    rw [div_mul_eq_mul_div,add_sub_assoc,←sub_div]
    rw [← div_self he.ne', ← add_div, div_le_div_iff_of_pos_right he]
    linarith [add_sum_erase _ a hf]
    
  have hP := add_pos (Cpos (size B e)) (mpos (sizes hk e))
  have hge := mul_le_mul_of_nonneg_left (G_ge (sizes hk e) (sizes hk f) hu hb) he.le
  rw [gain,if_neg (not_or.mpr ⟨he.ne',hf0.ne'⟩)]
  apply le_trans _ hge
  unfold curve
  have hq := div_le_div_of_nonneg_left hP.le hd hD
  rw [←mul_assoc,show a e * u = a f from mul_div_cancel₀ _ he.ne',mul_sub]
  have heq : (C (size B e)+m (size B e))/((∑ i ∈ J B M e, a i)/a e) =
      (C (size B e)+m (size B e))*a e/(∑ i ∈ J B M e, a i) := by rw [div_div_eq_mul_div]
  rw [heq] at hq
  change _ - m (size B e)*(a f*alpha (size B f) b) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hq hf0.le]

lemma local_gain {B : E → Finset V} (hk : ∀ e, 2 ≤ (B e).card)
    {a : E → ℝ} {M : Finset E} (best : Best B a M) (ha : ∀ e, 0 ≤ a e)
    (e : E) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ m (size B e)) :
    a e * (C (size B e) + z) ≤ (∑ f ∈ J B M e, gain B a e f) +
      z * ∑ f ∈ J B M e, payment B M a e f := by
  rcases (ha e).eq_or_lt with he|he
  · rw [←he,zero_mul]
    exact add_nonneg (sum_nonneg fun _ _ => gain_nn hk ha _ _)
      (mul_nonneg hz (sum_nonneg fun _ hf => (pay_bounds hk best ha hf).1))
  have hh := he.trans_le (local_support hk best e)
  have h := sum_le_sum (s := J B M e) (fun f hf => one_gain hk best ha he hf)
  rw [sum_sub_distrib,← mul_sum,← mul_sum,div_mul_cancel₀ _ hh.ne'] at h
  linarith only [h,mul_nonneg (sub_nonneg.mpr hz') (sub_nonneg.mpr (total_payment hk best ha e))]
end FKS

