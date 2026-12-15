import Eight
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
namespace FKS
variable {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]

def wt (B : E → Finset V) (r : E → ℝ) (e : E) := Real.sqrt (C (size B e)) * r e

lemma symm_bound (B : E → Finset V) (r : E → ℝ) (hk : ∀ e, 2 ≤ (B e).card)
    (hr : ∀ e, 0 ≤ r e) (h : ∀ e f, meets B e f) :
    (∑ e, ∑ f, (cover (inc B) e f - 1)*wt B r e*wt B r f) ≤
    ∑ e, ∑ f, (cover (inc B) e f - 1)*r e*r f*C (size B e)*c (size B f)/c (size B e) := by
  apply pair_symm
  intro e f
  have hc (i : E) := cpos (show 0 < size B i by linarith [sizes hk i])
  have hd : cover (inc B) f e = cover (inc B) e f := by
    unfold cover;apply sum_congr rfl;intros;ring
  rw [hd]
  have ha := hc e
  have hb := hc f
  have sq1 := Real.sq_sqrt (Cpos (size B e)).le
  have sq2 := Real.sq_sqrt (Cpos (size B f)).le
  have pp := mul_nonneg (mul_nonneg (sub_nonneg.mpr (icov (h e f))) (hr e)) (hr f)
  have hq := sq_nonneg (Real.sqrt (C (size B e))*c (size B f)-Real.sqrt (C (size B f))*c (size B e))
  rw [sub_sq,mul_pow,mul_pow,sq1,sq2] at hq
  unfold wt
  field_simp
  try apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [mul_nonneg pp hq]

theorem clique_core (B : E → Finset V) (r z : E → ℝ)
    (hk : ∀ e, 2 ≤ (B e).card) (hr : ∀ e, 0 < r e)
    (h : ∀ e f, meets B e f)
    (cap : ∀ v, ∑ e, c (size B e)*r e * inc B e v ≤ 1)
    (hz : ∀ e, z e ≤ m (size B e) - C (size B e)/c (size B e) *
      ∑ f, (cover (inc B) e f-1)*(c (size B f)*r f)) :
    ∑ e, r e * z e ≤ 1 := by
  classical
  rcases isEmpty_or_nonempty E with h0|h0
  · simp
  let S := ∑ e, wt B r e
  let μ := fun e => wt B r e * S⁻¹
  have hc (e : E) : 0 < Real.sqrt (C (size B e)) := Real.sqrt_pos.mpr (Cpos _)
  have hs : 0 < S := sum_pos (fun e _ => mul_pos (hc e) (hr e)) univ_nonempty
  have hh (e : E) : wt B r e = S*μ e := by unfold μ; field_simp
  have hn : ∑ e, μ e = 1 := by
    unfold μ
    rw [←sum_mul]; exact mul_inv_cancel₀ hs.ne'
  have hw (e : E) : 0 ≤ μ e := (mul_pos (mul_pos (hc e) (hr e)) (inv_pos.mpr hs)).le
  have hfit : fits B μ S⁻¹ := by
    intro v
    apply le_trans _ (show _ ≤ S⁻¹ from (mul_le_mul_of_nonneg_right (cap v) (inv_pos.mpr hs).le).trans (one_mul _).le)
    rw [sum_mul]
    apply sum_le_sum;intro e _
    unfold disc μ wt
    have hh' := hc e
    exact le_of_eq (by field_simp <;> ring)
  have h8 := eight B h hk hw hn hfit
  have hL : ∑ e, r e*m (size B e) = S * avgL B μ := by
    unfold avgL
    rw [mul_sum];apply sum_congr rfl;intro e _
    rw [← mul_assoc,←hh]
    unfold wt lval
    have hh' := hc e
    field_simp <;> ring
  have hb : (∑ e, ∑ f, (cover (inc B) e f - 1)*wt B r e*wt B r f) =
      S^2 * excess (inc B) μ := by
    have hb' : excess (inc B) μ = ∑ e, μ e * (dot (inc B) μ e - 1) := by
      simp only [mul_sub,mul_one,sum_sub_distrib,sum_dot,hn,excess,sq]
    rw [hb',mul_sum]
    apply sum_congr rfl; intro e _
    rw [dot_eq,← hn,←sum_sub_distrib,mul_sum,mul_sum]
    apply sum_congr rfl; intro f _
    rw [hh e,hh f,hn];ring
  have hf := symm_bound B r hk (fun e => (hr e).le) h
  rw [hb] at hf
  calc
    _ ≤ (∑ e, r e*m (size B e)) -
        ∑ e, ∑ f, (cover (inc B) e f - 1)*r e*r f*C (size B e)*c (size B f)/c (size B e) := by
      rw [←sum_sub_distrib];apply sum_le_sum;intro e _
      apply le_trans (mul_le_mul_of_nonneg_left (hz e) (hr e).le)
      rw [mul_sub,mul_sum,mul_sum]
      apply le_of_eq;congr 1
      apply sum_congr rfl;intros;ring
    _ ≤ S * avgL B μ - S^2 * excess (inc B) μ := by rw [hL];exact sub_le_sub_left hf _
    _ ≤ 1 := by
      have h8' := mul_le_mul_of_nonneg_left h8 (sq_nonneg S)
      rw [mul_sub,show S^2 * (S⁻¹ * avgL B μ) = S*avgL B μ by field_simp <;> ring,
        show S^2*(S⁻¹)^2 = 1 by field_simp] at h8'
      linarith
#print axioms clique_core
end FKS

