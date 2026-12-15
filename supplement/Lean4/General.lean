import Simple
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

lemma pos_size {B : E → Finset V} (hk : ∀ e, (B e).Nonempty) (e : E) : 0 < size B e := by
  unfold size
  exact_mod_cast card_pos.mpr (hk e)

theorem realizes_of_checks (cert : Checks) (B : E → Finset V) (x : E → ℝ)
    (hk : ∀ e, (B e).Nonempty) (hx : ∀ e, 0 ≤ x e)
    (cap : ∀ v, load (inc B) x v ≤ 1) : Realizes B (marg B x) := by
  classical
  let r := marg B x
  have hr (e : E) : 0 ≤ r e := div_nonneg (hx e) (cpos (pos_size hk e)).le
  obtain ⟨w,hw,a,ha,eq,hbest⟩ := project B r hr
  let q := load (matrix B) w
  let S := univ.filter fun e => 2 ≤ (B e).card
  let B' : S → Finset V := fun e => B e
  let x' : S → ℝ := fun e => x e
  let a' : S → ℝ := fun e => a e
  have cap' (v) : load (inc B') x' v ≤ 1 := by
    change ∑ e : S, (fun i => x i*inc B i v) e.val ≤ 1
    rw [sum_coe_sort S (fun i => x i*inc B i v)]
    exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun i _ _ => mul_nonneg (hx i) (inc0 B i v))) (cap v)
  have hReal := large_edges cert B' x' (fun e => (mem_filter.mp e.property).2) (fun e => hx e) cap'
  have hu (N : Finset S) (hN : Good B' N) : ∑ e ∈ N,a' e ≤ ∑ e,q e*a e := by
    have hg : Good B (N.image Subtype.val) := by
      intro i hi j hj hij
      obtain ⟨e,he,rfl⟩ := mem_image.mp hi
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hj
      exact congrArg Subtype.val (hN e he f hf hij)
    have hb := best_average B hw hbest (N.image Subtype.val) hg
    rw [sum_image (fun e _ f _ h => Subtype.ext h)] at hb
    exact hb
  have ht := dist_upper B' hReal a' (∑ e,q e*a e) hu
  change ∑ i : S, (fun j => r j*a j) i.val ≤ _ at ht
  rw [sum_coe_sort S (fun j => r j*a j)] at ht
  have htot : ∑ e,r e*a e ≤ ∑ e,q e*a e := by
    refine le_trans (le_of_eq (Eq.symm ?_)) ht
    apply sum_subset (subset_univ S)
    intro e _ hn
    have hb : ¬2 ≤ (B e).card := fun h => hn (mem_filter.mpr ⟨mem_univ _,h⟩)
    have hp := card_pos.mpr (hk e)
    rw [small_forced B x hk hx cap hw ha eq hbest e (by omega),mul_zero]
  have hle (e) : q e ≤ r e := sub_nonneg.mp ((eq e) ▸ ha e : 0 ≤ r e - q e)
  refine ⟨w,hw,fun e => le_antisymm (hle e) ?_⟩
  apply le_of_not_gt;intro hlt
  have hpos : 0 < a e := (eq e).symm ▸ sub_pos.mpr hlt
  exact (not_lt.mpr htot) (sum_lt_sum
    (fun i _ => mul_le_mul_of_nonneg_right (hle i) (ha i))
    ⟨e,mem_univ e,mul_lt_mul_of_pos_right hlt hpos⟩)

lemma choose_matching (B : E → Finset V) {r : E → ℝ} (h : Realizes B r) (a : E → ℝ) :
    ∃ M, Good B M ∧ ∑ e,r e*a e ≤ ∑ e ∈ M,a e := by
  let s0 : AllM B := ⟨∅,by intro e he;simp at he⟩
  obtain ⟨i,_,hmax⟩ := exists_max_image (univ : Finset (AllM B))
    (fun i => ∑ e ∈ sel B i, a e) ⟨s0,mem_univ _⟩
  exact ⟨sel B i,i.property,dist_upper B h a _ (fun M hM => hmax ⟨M,hM⟩ (mem_univ _))⟩

theorem weighted_of_checks (cert : Checks) (B : E → Finset V) (x w : E → ℝ)
    (hk : ∀ e, (B e).Nonempty) (hx : ∀ e, 0 ≤ x e)
    (cap : ∀ v, load (inc B) x v ≤ 1) :
    ∃ M, Good B M ∧ ∑ e,w e*x e ≤ ∑ e ∈ M,c (size B e)*w e := by
  obtain ⟨M,hM,hm⟩ := choose_matching B (realizes_of_checks cert B x hk hx cap)
    (fun e => c (size B e)*w e)
  refine ⟨M,hM,le_trans (le_of_eq ?_) hm⟩
  apply sum_congr rfl
  intro e _
  unfold marg
  rw [←mul_assoc,div_mul_cancel₀ _ (cpos (pos_size hk e)).ne',mul_comm]
#print axioms realizes_of_checks
#print axioms weighted_of_checks
end FKS
