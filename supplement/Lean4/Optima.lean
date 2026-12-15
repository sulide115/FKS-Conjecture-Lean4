import Statement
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

/-- Vertex capacities and nonnegativity, with no auxiliary edge bound. -/
def Frac (B : E → Finset V) (x : E → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ (∀ v, (∑ e, if v ∈ B e then x e else 0) ≤ 1)

lemma frac_exists_max (B : E → Finset V) (w : E → ℝ) (hk : ∀ e, (B e).Nonempty) :
    ∃ x, Frac B x ∧ ∀ y, Frac B y → ∑ e,w e*y e ≤ ∑ e,w e*x e := by
  let D := {x : E → ℝ | (∀ e, 0 ≤ x e) ∧ ∀ v,load (inc B) x v ≤ 1}
  have closed : IsClosed D := by
    have c1 : IsClosed {x : E → ℝ | ∀ e, 0 ≤ x e} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e)
    have c2 : IsClosed {x : E → ℝ | ∀ v, load (inc B) x v ≤ 1} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun v => isClosed_le (by unfold load;fun_prop) continuous_const
    exact c1.inter c2
  have sub : D ⊆ Set.Icc (0 : E → ℝ) 1 := by
    intro x hx
    refine ⟨hx.1,?_⟩
    intro e
    obtain ⟨v,hv⟩ := hk e
    have h := single_le_sum (s := univ) (f := fun f => x f * inc B f v)
      (fun f _ => mul_nonneg (hx.1 f) (inc0 B f v)) (mem_univ e)
    change x e ≤ (1:ℝ)
    simpa only [inc,if_pos hv,mul_one] using h.trans (hx.2 v)
  have hc : IsCompact D := isCompact_Icc.of_isClosed_subset closed sub
  have hn : D.Nonempty := ⟨0,by simp [D,load]⟩
  have hcon : Continuous (fun x : E → ℝ => ∑ e, w e*x e) := by fun_prop
  obtain ⟨x,hx,hmax⟩ := hc.exists_isMaxOn hn hcon.continuousOn
  refine ⟨x,⟨hx.1,fun v => ?_⟩,fun y hy => hmax ⟨hy.1,cap_read hy.2⟩⟩
  simpa only [load,inc,mul_ite,mul_one,mul_zero] using hx.2 v

lemma integral_exists_max (B : E → Finset V) (w : E → ℝ) : ∃ M, Best B w M := by
  let s0 : AllM B := ⟨∅,by intro e he;simp at he⟩
  obtain ⟨i,_,hmax⟩ := exists_max_image (univ : Finset (AllM B))
    (fun i => ∑ e ∈ sel B i, w e) ⟨s0,mem_univ _⟩
  exact ⟨sel B i,i.property,fun N hN => hmax ⟨N,hN⟩ (mem_univ _)⟩

def scaled (B : E → Finset V) (w : E → ℝ) (e : E) :=
  (((B e).card : ℝ) - 1 + 1 / (B e).card) * w e
theorem max_of_checks (cert : Checks) (B : E → Finset V) (w : E → ℝ)
    (hk : ∀ e,(B e).Nonempty) :
    ∃ (x : E → ℝ) (M : Finset E), Frac B x ∧
      (∀ y, Frac B y → ∑ e,w e*y e ≤ ∑ e,w e*x e) ∧
      Best B (scaled B w) M ∧ ∑ e,w e*x e ≤ ∑ e ∈ M, scaled B w e := by
  obtain ⟨x,hx,hmax⟩ := frac_exists_max B w hk
  obtain ⟨M,hM⟩ := integral_exists_max B (scaled B w)
  obtain ⟨N,hN,hle⟩ := weight_statement_of_checks cert B x w hk hx.1 hx.2
  exact ⟨x,M,hx,hmax,hM,hle.trans (hM.2 N (matching_iff.mpr hN))⟩

#print axioms max_of_checks
end FKS
