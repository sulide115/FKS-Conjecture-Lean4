import Optima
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

lemma divide_sum (s : Finset E) (a : E → ℝ) (L : ℝ) :
    (∑ i ∈ s, a i) / L = ∑ i ∈ s, a i / L := by
  simp only [div_eq_mul_inv,sum_mul]

/-- The dual body, normalized so every matching has value at most one. -/
def Dual (B : E → Finset V) (a : E → ℝ) : Prop :=
  (∀ e, 0 ≤ a e) ∧ (∀ M, Good B M → ∑ e ∈ M,a e ≤ 1)

lemma one_good (B : E → Finset V) (e : E) : Good B {e} := by
  intro i hi j hj _
  exact (mem_singleton.mp hi).trans (mem_singleton.mp hj).symm

lemma dual_max (B : E → Finset V) (r : E → ℝ) :
    ∃ a, Dual B a ∧ ∀ b, Dual B b → ∑ i,r i*b i ≤ ∑ i,r i*a i := by
  let D := {a | Dual B a}
  have hc : IsClosed D := by
    have c1 : IsClosed {a : E → ℝ | ∀ e, 0 ≤ a e} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e)
    have c2 : IsClosed {a : E → ℝ | ∀ M, Good B M → ∑ e ∈ M,a e ≤ 1} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun M => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) continuous_const
    exact c1.inter c2
  have sub : D ⊆ Set.Icc (0 : E → ℝ) 1 := by
    intro a ha
    exact ⟨ha.1,fun e => by simpa using ha.2 {e} (one_good B e)⟩
  have cp : IsCompact D := isCompact_Icc.of_isClosed_subset hc sub
  have h0 : D.Nonempty := ⟨0,fun _ => le_rfl,fun M _ => by simp⟩
  have hcon : Continuous (fun a : E → ℝ => ∑ e,r e*a e) := by fun_prop
  obtain ⟨a,ha,hmax⟩ := cp.exists_isMaxOn h0 hcon.continuousOn
  exact ⟨a,ha,fun _ hb => hmax hb⟩

/-- Membership test for nonnegative vectors, including all boundary cases. -/
theorem realize_iff_dual (B : E → Finset V) (r : E → ℝ) (hr : ∀ e, 0 ≤ r e) :
    Realizes B r ↔ ∀ a, Dual B a → ∑ e,r e*a e ≤ 1 := by
  refine ⟨fun h a ha => dist_upper B h a 1 ha.2,?_⟩
  intro H
  obtain ⟨w,hw,a,ha,eq,hbest⟩ := project B r hr
  let q := load (matrix B) w
  let L := ∑ e,q e*a e
  have hle (e) : q e ≤ r e := sub_nonneg.mp ((eq e) ▸ ha e : 0 ≤ r e - q e)
  refine ⟨w,hw,fun e => le_antisymm (hle e) ?_⟩
  apply le_of_not_gt;intro hlt
  have hp : 0 < a e := (eq e).symm ▸ sub_pos.mpr hlt
  have hL : 0 < L := by
    apply hp.trans_le
    simpa using best_average B hw hbest {e} (one_good B e)
  have hd : Dual B (fun i => a i/L) := by
    refine ⟨fun i => div_nonneg (ha i) hL.le,?_⟩
    intro M hM
    rw [←divide_sum,div_le_iff₀ hL,one_mul]
    exact best_average B hw hbest M hM
  have hc := H _ hd
  simp only [←mul_div_assoc,←divide_sum,div_le_iff₀ hL,one_mul] at hc
  exact (not_lt.mpr hc) (sum_lt_sum
    (fun i _ => mul_le_mul_of_nonneg_right (hle i) (ha i))
    ⟨e,mem_univ e,mul_lt_mul_of_pos_right hlt hp⟩)

lemma downward (B : E → Finset V) {r y : E → ℝ}
    (h : Realizes B r) (hy : ∀ e,0 ≤ y e) (le : ∀ e,y e ≤ r e) : Realizes B y := by
  apply (realize_iff_dual B y hy).mpr
  intro a ha
  exact (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (le i) (ha.1 i))).trans
    (dist_upper B h a 1 ha.2)

lemma dual_top (B : E → Finset V) (r : E → ℝ) {t : ℝ} (ht : 0 < t)
    (hr : ∀ e, 0 ≤ r e) (h : ∀ b, Dual B b → ∑ i,r i*b i ≤ t) :
    Realizes B (fun e => r e/t) := by
  apply (realize_iff_dual _ _ (fun i => div_nonneg (hr i) ht.le)).mpr
  intro b hb
  simp only [div_mul_eq_mul_div,←divide_sum,div_le_iff₀ ht,one_mul]
  exact h _ hb
#print axioms realize_iff_dual
end FKS
