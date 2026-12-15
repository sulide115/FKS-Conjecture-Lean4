import Insert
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

/-- Lift a realization on nonsingletons by reinserting the singletons one at a time. -/
theorem insert_all (B : E → Finset V) (r : E → ℝ)
    (hk : ∀ e, (B e).Nonempty) (hr : ∀ e,0 ≤ r e)
    (cap : ∀ v,load (inc B) r v ≤ 1)
    (S : Finset E) (hs : ∀ e,e ∉ S → (B e).card = 1)
    (hS : Realizes B (fun i => if i ∈ S then r i else 0)) : Realizes B r := by
  let y := fun (T : Finset E) (i : E) => if i ∈ T ∪ S then r i else 0
  have hT (T : Finset E) : Realizes B (y T) := by
    induction T using Finset.induction_on with
    | empty => simpa only [y,empty_union] using hS
    | @insert e T hn ih =>
      by_cases h : e ∈ S
      · have eq : insert e T ∪ S = T ∪ S := by
          rw [insert_union,insert_eq_of_mem (mem_union_right _ h)]
        simpa only [y,eq] using ih
      obtain ⟨v,hv⟩ := card_eq_one.mp (hs e h)
      apply reinsert hv ih
      · simp [y,h,hn]
      · intro i hi
        simp [y,hi]
      · intro i
        unfold y;split;exact hr i;exact le_rfl
      · apply le_trans _ (cap v)
        apply sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_right _ (inc0 B i v)
        unfold y;split;exact le_rfl;exact hr i
  simpa [y] using hT univ

theorem radial_of_checks (cert : Checks) (B : E → Finset V) (x : E → ℝ)
    (hk : ∀ e, (B e).Nonempty) (hx : ∀ e, 0 ≤ x e)
    (cap : ∀ v, load (inc B) x v ≤ 1) : Realizes B (marg B x) := by
  let S := univ.filter fun e => 2 ≤ (B e).card
  let B' : S → Finset V := fun e => B e
  let x' : S → ℝ := fun e => x e
  have cap' (v) : load (inc B') x' v ≤ 1 := by
    change ∑ e : S, (fun i => x i*inc B i v) e.val ≤ 1
    rw [sum_coe_sort S (fun i => x i*inc B i v)]
    exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun i _ _ => mul_nonneg (hx i) (inc0 B i v))) (cap v)
  have hg := via_support cert B' x' (fun e => (mem_filter.mp e.property).2) (fun e => hx e) cap'
  have hr (i) : 0 ≤ marg B x i := div_nonneg (hx i) (cpos (pos_size hk i)).le
  refine insert_all B _ hk hr ?_ S ?_ (lift_restriction hr S hg)
  · intro v
    apply le_trans _ (cap v)
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_right _ (inc0 B i v)
    apply div_le_self (hx i)
    rw [c,le_div_iff₀ (pos_size hk i)]
    unfold Q;nlinarith [sq_nonneg (size B i-1)]
  · intro e hn
    have hb : ¬2 ≤ (B e).card := fun h => hn (mem_filter.mpr ⟨mem_univ _,h⟩)
    have hp := card_pos.mpr (hk e)
    omega
#print axioms radial_of_checks
end FKS
