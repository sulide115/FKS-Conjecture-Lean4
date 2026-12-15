import Clique
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
namespace FKS
variable {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]

open scoped Classical
def nb (B : E → Finset V) (e : E) := univ.filter (meets B e)
def W (B : E → Finset V) (x : E → ℝ) (e : E) := ∑ f ∈ nb B e, x f
def Z (B : E → Finset V) (x : E → ℝ) (e : E) :=
  max 0 (1 + C (size B e) * (W B x e/c (size B e)-1))

lemma cover_count (B : E → Finset V) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (cap : ∀ v, load (inc B) x v ≤ 1)
    (K : Finset E) (e : E) (h : ∀ f ∈ K, meets B e f) :
    W B x e + (∑ f ∈ K, (cover (inc B) e f - 1)*x f) ≤ size B e := by
  classical
  have sub : K ⊆ nb B e := by intro f hf;exact mem_filter.mpr ⟨mem_univ _,h f hf⟩
  calc
    _ ≤ W B x e + ∑ f ∈ nb B e, (cover (inc B) e f - 1)*x f := by
      apply add_le_add_left
      exact sum_le_sum_of_subset_of_nonneg sub fun f hf _ =>
        mul_nonneg (sub_nonneg.mpr (icov (mem_filter.mp hf).2)) (hx f)
    _ = ∑ f ∈ nb B e, x f*cover (inc B) e f := by
      unfold W;rw [←sum_add_distrib];apply sum_congr rfl;intros;ring
    _ ≤ ∑ f, x f*cover (inc B) e f := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      exact fun f _ _ => mul_nonneg (hx f) (sum_nonneg fun _ _ => mul_nonneg (inc0 _ _ _) (inc0 _ _ _))
    _ ≤ _ := by
      rw [←dot_eq, ←isum B e]
      exact sum_le_sum fun v _ => mul_le_of_le_one_right (inc0 B e v) (cap v)

lemma csize {B : E → Finset V} (hk : ∀ e, 2 ≤ (B e).card) (e : E) :
    0 < c (size B e) := cpos (by linarith [sizes hk e])
lemma Zle (B : E → Finset V) (x : E → ℝ) (hk : ∀ e, 2 ≤ (B e).card)
    (hx : ∀ e, 0 ≤ x e) (cap : ∀ v, load (inc B) x v ≤ 1)
    (K : Finset E) (e : E) (h : ∀ f ∈ K, meets B e f)
    (he : 0 < Z B x e) :
    Z B x e ≤ m (size B e) - C (size B e)/c (size B e)*
        ∑ f ∈ K, (cover (inc B) e f - 1)*x f := by
  have hc := csize hk e
  have h0 := cover_count B x hx cap K e h
  have hm : m (size B e) = 1+C (size B e)*(size B e/c (size B e)-1) := by
    rw [divc (by linarith [sizes hk e]),m];ring
  unfold Z at he ⊢
  rw [max_eq_right (le_of_lt ((lt_max_iff.mp he).resolve_left (lt_irrefl _))),hm]
  have h1 := mul_le_mul_of_nonneg_left h0 (div_pos (Cpos (size B e)) hc).le
  simp only [div_eq_mul_inv] at h1 ⊢
  linarith

theorem lemma_one (B : E → Finset V) (x : E → ℝ)
    (hk : ∀ e, 2 ≤ (B e).card) (hx : ∀ e, 0 ≤ x e)
    (cap : ∀ v, load (inc B) x v ≤ 1)
    (K : Finset E) (h : ∀ e ∈ K, ∀ f ∈ K, meets B e f) :
    ∑ e ∈ K, x e / c (size B e) * Z B x e ≤ 1 := by
  classical
  let S := K.filter fun e => 0 < x e ∧ 0 < Z B x e
  have hs (e : S) := (mem_filter.mp e.property)
  let B' : S → Finset V := fun e => B e
  let r : S → ℝ := fun e => x e/c (size B e)
  have hr (e : S) : c (size B' e)*r e = x e := mul_div_cancel₀ _ (csize hk e).ne'
  have hc : ∑ e ∈ K, x e/c (size B e) * Z B x e = ∑ e : S, r e * Z B x e := by
    change _ = ∑ e : S, (fun i => x i/c (size B i)*Z B x i) e.val
    rw [sum_coe_sort S (fun i => x i/c (size B i)*Z B x i)]
    symm
    apply sum_subset (filter_subset _ _)
    intro e he hn
    have hh : ¬ (0 < x e ∧ 0 < Z B x e) := fun g => hn (mem_filter.mpr ⟨he,g⟩)
    rcases (hx e).eq_or_lt with t|t
    · simp [←t]
    have hz := le_antisymm (le_of_not_gt fun u => hh ⟨t,u⟩) (le_max_left 0 _)
    simp [hz]
  rw [hc]
  apply clique_core B' r (fun e => Z B x e)
    (fun e => hk e) (fun e => div_pos (hs e).2.1 (csize hk e))
    (fun e f => h e (hs e).1 f (hs f).1)
  · intro v
    simp only [hr]
    change ∑ e : S, (fun i => x i*inc B i v) e.val ≤ 1
    rw [sum_coe_sort S (fun i => x i*inc B i v)]
    exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun i _ _ => mul_nonneg (hx i) (inc0 B i v))) (cap v)
  · intro e
    simp only [hr]
    have h' := Zle B x hk hx cap S e (fun f hf => h e (hs e).1 f (mem_filter.mp hf).1) (hs e).2.2
    rw [←sum_coe_sort] at h'
    exact h'
#print axioms lemma_one
end FKS

