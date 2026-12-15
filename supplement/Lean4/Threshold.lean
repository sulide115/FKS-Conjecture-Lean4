import Exchange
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

lemma threshold (B : E → Finset V) (x : E → ℝ)
    (hk : ∀ e, 2 ≤ (B e).card) (hx : ∀ e, 0 ≤ x e)
    (cap : ∀ v, load (inc B) x v ≤ 1)
    {a : E → ℝ} {M : Finset E} (best : Best B a M) (ha : ∀ e, 0 ≤ a e)
    (f : E) (hf : f ∈ M) (hp : 0 < a f) :
    ∑ e ∈ nb B f, x e / c (size B e) * Z B x e *
        alpha (size B f) (ratio B M a e f) ≤ 1 := by
  let b := fun e => ratio B M a e f
  let w := fun e => x e / c (size B e) * Z B x e
  have Jf (e : E) (he : e ∈ nb B f) : f ∈ J B M e :=
    mem_filter.mpr ⟨hf,mirror (mem_filter.mp he).2⟩
  have hb (e : E) (he : e ∈ nb B f) : 0 ≤ b e ∧ b e ≤ 1 :=
    ⟨(ratio_bound hk best ha (Jf e he) hp).1,(ratio_bound hk best ha (Jf e he) hp).2.1⟩
  have hsum (v : V) : ∑ e ∈ nb B f, w e * (if v ∈ B e then lo (b e) else hi (b e)) ≤ 1 := by
    refine le_trans ?_ (layer (nb B f) w b (fun e => v ∈ B e) hb ?_)
    · apply sum_le_sum;intro e _
      by_cases g : v ∈ B e <;> simp [g]
    intro t ht ht'
    apply lemma_one B x hk hx cap
    intro e he g hg
    obtain ⟨he',he''⟩ := mem_filter.mp he
    obtain ⟨hg',hg''⟩ := mem_filter.mp hg
    by_contra hd
    exact not_lt.mpr (nonclash hk best ha (Jf e he') (Jf g hg') hp hd)
      (active_sum ht ht' he'' hg'' (fun z => hd ⟨v,z⟩))
  have hlow (e : E) (he : e ∈ nb B f) :
      size B f * alpha (size B f) (b e) ≤
      ∑ v ∈ B f, if v ∈ B e then lo (b e) else hi (b e) := by
    obtain ⟨v,hv,hv'⟩ := (mem_filter.mp he).2
    obtain ⟨h0,h1⟩ := hb e he
    have hl : hi (b e) ≤ lo (b e) := max_le (le_min (by norm_num) (by linarith))
      (le_min (by linarith) (by linarith))
    rw [alpha_eq (sizes hk f)]
    refine le_trans (b := ∑ u ∈ B f, ((if u=v then lo (b e)-hi (b e) else 0) + hi (b e))) ?_ ?_
    · rw [sum_add_distrib,sum_ite_eq',if_pos hv,sum_const,nsmul_eq_mul]
      unfold size; exact le_of_eq (by ring)
    · apply sum_le_sum; intro u _
      by_cases h : u=v
      · subst u; simp [hv']
      · rw [if_neg h,zero_add];split <;>simp [hl]
  apply le_of_mul_le_mul_left _ (show 0 < size B f by linarith [sizes hk f])
  change size B f * (∑ e ∈ nb B f,w e * alpha (size B f) (b e)) ≤ _
  rw [mul_sum, mul_one]
  calc
    _ ≤ ∑ e ∈ nb B f, ∑ v ∈ B f, w e * (if v ∈ B e then lo (b e) else hi (b e)) := by
      apply sum_le_sum;intro e he
      rw [←mul_sum,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hlow e he)
        (mul_nonneg (div_nonneg (hx e) (csize hk e).le) (le_max_left _ _))
    _ ≤ _ := by
      rw [sum_comm]
      apply le_trans (sum_le_sum (s := B f) (fun v _ => hsum v))
      simp [size]
#print axioms threshold
end FKS

