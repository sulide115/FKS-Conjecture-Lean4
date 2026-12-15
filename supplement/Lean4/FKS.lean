import Paper
import Additive
import LemmaTwo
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

/-- The exact distribution in Section 1, with no local definitions in the statement.
    Parallel edges may have different labels in E. -/
theorem fks (B : E → Finset V) (x : E → ℝ)
    (hk : ∀ e, (B e).Nonempty) (hx : ∀ e, 0 ≤ x e)
    (cap : ∀ v, (∑ e, if v ∈ B e then x e else 0) ≤ 1) :
    ∃ p : Finset E → ℝ, (∀ M, 0 ≤ p M) ∧ (∑ M, p M) = 1 ∧
      (∀ M, 0 < p M → ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (B e) (B f)) ∧
      ∀ e, (∑ M, if e ∈ M then p M else 0) =
        x e / (((B e).card : ℝ) - 1 + 1 / (B e).card) :=
  statement_of_checks checks B x hk hx cap

/-- The same statement via radial support, (4), (6), and singleton reinsertion. -/
theorem radial_fks (B : E → Finset V) (x : E → ℝ)
    (hk : ∀ e, (B e).Nonempty) (hx : ∀ e, 0 ≤ x e)
    (cap : ∀ v, (∑ e, if v ∈ B e then x e else 0) ≤ 1) :
    ∃ p : Finset E → ℝ, (∀ M, 0 ≤ p M) ∧ (∑ M, p M) = 1 ∧
      (∀ M, 0 < p M → ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (B e) (B f)) ∧
      ∀ e, (∑ M, if e ∈ M then p M else 0) =
        x e / (((B e).card : ℝ) - 1 + 1 / (B e).card) := by
  obtain ⟨w,hw,hm⟩ := radial_of_checks checks B x hk hx (cap_read cap)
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

/-- Pointwise weighted conclusion. Applies, in particular, to nonnegative weights. -/
theorem weighted_fks (B : E → Finset V) (x w : E → ℝ)
    (hk : ∀ e, (B e).Nonempty) (hx : ∀ e, 0 ≤ x e)
    (cap : ∀ v, (∑ e, if v ∈ B e then x e else 0) ≤ 1) :
    ∃ M : Finset E, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (B e) (B f)) ∧
      (∑ e, w e * x e) ≤ ∑ e ∈ M, (((B e).card : ℝ) - 1 + 1 / (B e).card) * w e :=
  weight_statement_of_checks checks B x w hk hx cap

/-- Both maxima exist, and the weighted FKS inequality holds between them. -/
theorem maximum_fks (B : E → Finset V) (w : E → ℝ)
    (hk : ∀ e,(B e).Nonempty) :
    ∃ (x : E → ℝ) (M : Finset E), Frac B x ∧
      (∀ y, Frac B y → ∑ e,w e*y e ≤ ∑ e,w e*x e) ∧
      Best B (scaled B w) M ∧ ∑ e,w e*x e ≤ ∑ e ∈ M, scaled B w e :=
  max_of_checks checks B w hk

/-- Section 10. Both optima use the same weights. -/
theorem additive_gap (B : E → Finset V) (w : E → ℝ)
    (hk : ∀ e,(B e).Nonempty) (hw : ∀ e,w e ≤ 1) :
    ∃ (x : E → ℝ) (M : Finset E), Frac B x ∧
      (∀ y, Frac B y → ∑ e,w e*y e ≤ ∑ e,w e*x e) ∧ Best B w M ∧
      (∑ e,w e*x e) - (∑ e ∈ M,w e) ≤ 4/21 * (Fintype.card V : ℝ) :=
  additive_of_checks checks B w hk hw

end FKS
