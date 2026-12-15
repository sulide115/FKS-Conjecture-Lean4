import Family
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
namespace FKS
variable {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]

lemma pair_star (B : E → Finset V) (h : ∀ e f, meets B e f)
    {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) (hn : ∑ e, w e = 1)
    {a b : V} (hh : ∀ e, a ∈ B e ∨ b ∈ B e)
    {p : ℝ} (hp : p < 2/3) (hm : ∀ v, load (inc B) w v ≤ p) :
    ∃ v, ∀ e, (B e).card = 2 → v ∈ B e := by
  by_contra! hs
  obtain ⟨i,hi,ha⟩ := hs a
  obtain ⟨j,hj,hb⟩ := hs b
  obtain ⟨c,hc,hc'⟩ := h i j
  have hbc : b ≠ c := by intro hh'; exact hb (hh'.symm ▸ hc')
  have hac : a ≠ c := by intro hh'; exact ha (hh'.symm ▸ hc)
  have hi' : B i = {b,c} := by
    symm; apply eq_of_subset_of_card_le
    · exact insert_subset ((hh i).resolve_left ha) (singleton_subset_iff.mpr hc)
    · simp [hi,hbc]
  have hj' : B j = {a,c} := by
    symm; apply eq_of_subset_of_card_le
    · exact insert_subset ((hh j).resolve_right hb) (singleton_subset_iff.mpr hc')
    · simp [hj,hac]
  have cover3 (e : E) : 2 ≤ inc B e a + inc B e b + inc B e c := by
    have h1 := meets_pair h hi' e
    have h2 := meets_pair h hj' e
    have h3 := hh e
    unfold inc
    split_ifs <;> norm_num <;> tauto
  have hsum : 2*(∑ e, w e) ≤ load (inc B) w a + load (inc B) w b + load (inc B) w c := by
    unfold load
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum;intro e _
    linarith [mul_le_mul_of_nonneg_left (cover3 e) (hw e)]
  linarith [hm a,hm b,hm c]

def avgL (B : E → Finset V) (w : E → ℝ) := ∑ e, w e * lval (size B e)
lemma pair_L (B : E → Finset V) (hk : ∀ e, 2 ≤ (B e).card)
    {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) (hn : ∑ e, w e = 1)
    {p : ℝ} (hm : ∀ v, load (inc B) w v ≤ p) (v : V)
    (hs : ∀ e, (B e).card = 2 → v ∈ B e) :
    avgL B w ≤ p*d+(1-p)*(23/21) := by
  have hh : 23/21 ≤ d := by nlinarith [dpos,dsq]
  calc
    _ ≤ ∑ e, w e * (23/21+inc B e v*(d-23/21)) := by
      apply sum_le_sum;intro e _
      apply mul_le_mul_of_nonneg_left _ (hw e)
      by_cases h : (B e).card = 2
      · have he : size B e = 2 := by simp [size,h]
        rw [he,lc2.1,inc, if_pos (hs e h)]
        linarith
      · have he := size3 (hk e) h
        rw [(lc3 he).1]
        linarith [Ale he,mul_nonneg (inc0 B e v) (sub_nonneg.mpr hh)]
    _ = 23/21+load (inc B) w v*(d-23/21) := by
      simp only [mul_add,← mul_assoc,sum_add_distrib,← sum_mul,hn,load,one_mul]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (hm v) (sub_nonneg.mpr hh)]

end FKS
