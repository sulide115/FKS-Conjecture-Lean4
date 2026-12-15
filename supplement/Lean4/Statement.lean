import General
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

lemma c_card {B : E → Finset V} (hk : ∀ e, (B e).Nonempty) (e : E) :
    c (size B e) = ((B e).card : ℝ) - 1 + 1 / (B e).card := by
  have hp := (pos_size hk e).ne'
  change c (size B e) = size B e - 1 + 1 / size B e
  unfold c Q
  field_simp
  ring

lemma cap_read {B : E → Finset V} {x : E → ℝ}
    (cap : ∀ v, (∑ e, if v ∈ B e then x e else 0) ≤ 1) :
    ∀ v, load (inc B) x v ≤ 1 := by
  intro v
  simpa only [load,inc,mul_ite,mul_one,mul_zero] using cap v

lemma matching_iff {B : E → Finset V} {M : Finset E} :
    Good B M ↔ ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (B e) (B f) := by
  constructor
  · intro h e he f hf hn
    exact disjoint_left.mpr (fun v hv hv' => hn (h e he f hf ⟨v,hv,hv'⟩))
  · rintro h e he f hf ⟨v,hv,hv'⟩
    by_contra hn
    exact disjoint_left.mp (h e he f hf hn) hv hv'

theorem statement_of_checks (cert : Checks) (B : E → Finset V) (x : E → ℝ)
    (hk : ∀ e, (B e).Nonempty) (hx : ∀ e, 0 ≤ x e)
    (cap : ∀ v, (∑ e, if v ∈ B e then x e else 0) ≤ 1) :
    ∃ p : Finset E → ℝ, (∀ M, 0 ≤ p M) ∧ (∑ M, p M) = 1 ∧
      (∀ M, 0 < p M → ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (B e) (B f)) ∧
      ∀ e, (∑ M, if e ∈ M then p M else 0) =
        x e / (((B e).card : ℝ) - 1 + 1 / (B e).card) := by
  obtain ⟨w,hw,hm⟩ := realizes_of_checks cert B x hk hx (cap_read cap)
  let p := fun M : Finset E => ∑ i, if sel B i = M then w i else 0
  refine ⟨p,?_,?_,?_,?_⟩
  · intro M
    exact sum_nonneg fun i _ => by split; exact hw.1 i; exact le_rfl
  · unfold p;rw [sum_comm];simpa using hw.2
  · intro M hp
    apply matching_iff.mp
    by_contra hn
    have ht (i : AllM B) : sel B i ≠ M := fun h => hn (h ▸ (show Good B (sel B i) from i.property))
    simp [p,ht] at hp
  · intro e
    rw [←c_card hk e]
    change _ = marg B x e
    rw [←hm e,←sum_filter]
    unfold p;rw [sum_comm]
    simp [load,matrix,inc,mul_ite]

theorem weight_statement_of_checks (cert : Checks) (B : E → Finset V) (x w : E → ℝ)
    (hk : ∀ e, (B e).Nonempty) (hx : ∀ e, 0 ≤ x e)
    (cap : ∀ v, (∑ e, if v ∈ B e then x e else 0) ≤ 1) :
    ∃ M : Finset E, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (B e) (B f)) ∧
      (∑ e, w e * x e) ≤ ∑ e ∈ M, (((B e).card : ℝ) - 1 + 1 / (B e).card) * w e := by
  obtain ⟨M,hM,hm⟩ := weighted_of_checks cert B x w hk hx (cap_read cap)
  exact ⟨M,matching_iff.mp hM,by simpa only [c_card hk] using hm⟩
#print axioms statement_of_checks
#print axioms weight_statement_of_checks
end FKS
