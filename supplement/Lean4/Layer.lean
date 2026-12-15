import Curve
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace FKS

open scoped Classical
variable {E V : Type}
def lo (b : ℝ) := min 1 (2*b)
def hi (b : ℝ) := max 0 (2*b-1)
def speed (s : E → Prop) (b : E → ℝ) (e : E) : ℝ :=
  if s e then lo (b e) else 1-hi (b e)
def active (s : E → Prop) (b : E → ℝ) (t : ℝ) (e : E) : Prop :=
  (s e ∧ t < lo (b e)) ∨ (¬s e ∧ 1-hi (b e) < t)
def area (s : E → Prop) (b : E → ℝ) (e : E) (t : ℝ) :=
  if s e then min (speed s b e) t else t-min (speed s b e) t

lemma step_area (s : E → Prop) (b : E → ℝ) (e : E) {l u : ℝ}
    (h : l < u) (jump : speed s b e ≤ l ∨ u ≤ speed s b e) :
    area s b e u - area s b e l =
    if active s b ((l+u)/2) e then u-l else 0 := by
  by_cases hv : s e
  · simp only [area,speed,active,hv, not_true_eq_false, false_and,or_false,true_and,if_true] at *
    rcases jump with g|g
    · rw [if_neg (by linarith),min_eq_left (by linarith),min_eq_left g]; ring
    · rw [if_pos (by linarith),min_eq_right g,min_eq_right (by linarith)]
  · simp only [area,speed,active,hv,not_false_eq_true, false_and,false_or,true_and,if_false] at *
    rcases jump with g|g
    · rw [if_pos (by linarith),min_eq_left (by linarith),min_eq_left g];ring
    · rw [if_neg (by linarith),min_eq_right g,min_eq_right (by linarith)];ring

theorem layer (K : Finset E) (w b : E → ℝ) (s : E → Prop)
    (hb : ∀ e ∈ K, 0 ≤ b e ∧ b e ≤ 1)
    (h : ∀ t : ℝ, 0 < t → t < 1 → ∑ e ∈ K.filter (active s b t), w e ≤ 1) :
    ∑ e ∈ K, w e * (if s e then lo (b e) else hi (b e)) ≤ 1 := by
  classical
  let D := insert 0 (insert 1 (K.image (speed s b)))
  let F := fun t => ∑ e ∈ K, w e * area s b e t
  have hb' (e : E) (he : e ∈ K) : 0 ≤ speed s b e ∧ speed s b e ≤ 1 := by
    obtain ⟨h0,h1⟩ := hb e he
    unfold speed lo hi
    split
    · exact ⟨le_min (by norm_num) (by linarith), min_le_left _ _⟩
    · exact ⟨sub_nonneg.mpr (max_le (by norm_num) (by linarith)),
        sub_le_self _ (le_max_left _ _)⟩
  have h0 : F 0 = 0 := by
    apply sum_eq_zero;intro e he
    simp [area,min_eq_right (hb' e he).1]
  have h1 : F 1 = ∑ e ∈ K, w e * (if s e then lo (b e) else hi (b e)) := by
    apply sum_congr rfl;intro e he
    unfold area
    rw [min_eq_left (hb' e he).2]
    by_cases g : s e <;> simp [speed,g]
  rw [←h1]
  by_contra! bad
  let D' := D.filter fun t => 0 ≤ t ∧ t ≤ 1 ∧ t < F t
  have hnon : D'.Nonempty := ⟨1,mem_filter.mpr ⟨by simp [D],by norm_num,le_rfl,bad⟩⟩
  obtain ⟨u,hu,hmin⟩ := exists_min_image D' id hnon
  obtain ⟨hu0,hu1,hbad⟩ := (mem_filter.mp hu).2
  have hu' : 0 < u := by
    rcases hu0.eq_or_lt with g|g
    · subst u;linarith
    exact g
  let D'' := D.filter (fun t => 0 ≤ t ∧ t < u)
  obtain ⟨l,hl,hmax⟩ := exists_max_image D'' id
    ⟨0,mem_filter.mpr ⟨by simp [D],le_rfl,hu'⟩⟩
  obtain ⟨hld,hl0,hlu⟩ := mem_filter.mp hl
  have hF : F l ≤ l := by
    by_contra! bad'
    exact not_le.mpr hlu (hmin l (mem_filter.mpr ⟨hld,hl0,hlu.le.trans hu1,bad'⟩))
  have hstep (e : E) (he : e ∈ K) : speed s b e ≤ l ∨ u ≤ speed s b e := by
    by_cases g : speed s b e < u
    · exact Or.inl (hmax _ (mem_filter.mpr
        ⟨mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ he)),(hb' e he).1,g⟩))
    exact Or.inr (le_of_not_gt g)
  have hdiff : F u - F l = (∑ e ∈ K.filter (active s b ((l+u)/2)), w e)*(u-l) := by
    unfold F
    rw [←sum_sub_distrib,sum_filter,sum_mul]
    apply sum_congr rfl;intro e he
    rw [←mul_sub,step_area s b e hlu (hstep e he)]
    split <;>ring
  have HH := h ((l+u)/2) (by linarith) (by linarith)
  linarith [mul_le_mul_of_nonneg_right HH (sub_nonneg.mpr hlu.le)]

lemma active_sum {s : E → Prop} {b : E → ℝ} {e f : E} {t : ℝ}
    (ht : 0 < t) (ht' : t < 1) (he : active s b t e) (hf : active s b t f)
    (hs : ¬(s e ∧ s f)) : 1 < b e + b f := by
  unfold active lo hi at he hf
  rcases he with ⟨h1,h2⟩|⟨_,h2⟩ <;> rcases hf with ⟨h3,h4⟩|⟨_,h4⟩
  · exact (hs ⟨h1,h3⟩).elim
  · have hh := (lt_min_iff.mp h2).2; rcases le_total 0 (2*b f-1) with h|h
    · rw [max_eq_right h] at h4;linarith
    · rw [max_eq_left h] at h4;linarith
  · have hh := (lt_min_iff.mp h4).2; rcases le_total 0 (2*b e-1) with h|h
    · rw [max_eq_right h] at h2;linarith
    · rw [max_eq_left h] at h2;linarith
  · have hh : 0 ≤ 2*b e-1 := by by_contra! h;rw [max_eq_left h.le] at h2;linarith
    have hg : 0 ≤ 2*b f-1 := by by_contra! h;rw [max_eq_left h.le] at h4;linarith
    rw [max_eq_right hh] at h2;rw [max_eq_right hg] at h4;linarith
lemma alpha_eq {j b : ℝ} (hj : 2 ≤ j) :
    j * alpha j b = lo b + (j-1)*hi b := by
  have hj' : 0 < j := by linarith
  by_cases h : b ≤ 1/2
  · rw [alpha, if_pos h,lo,hi,min_eq_right (by linarith),max_eq_left (by linarith)]
    field_simp <;>ring
  · rw [alphaHi hj (by linarith),lo,hi,min_eq_left (by linarith),max_eq_right (by linarith)]
    field_simp <;>ring
end FKS

