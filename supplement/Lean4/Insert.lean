import Radial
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

/-- In a matching M, a singleton can be inserted whenever v is free. -/
lemma add_slot {B : E → Finset V} {e : E} {v : V} (hv : B e = {v})
    {a : E → ℝ} (ha : Dual B a) (M : Finset E) (hM : Good B M) :
    ∑ f ∈ M, (a f - inc B f v * a e) ≤ 1 - a e := by
  rw [sum_sub_distrib,←sum_mul]
  by_cases occ : ∃ f ∈ M, v ∈ B f
  · obtain ⟨f,hf,hf'⟩ := occ
    have ho := (show 1 = inc B f v by simp [inc,hf']).le.trans
        (single_le_sum (f:=fun g => inc B g v) (fun g _ => inc0 B g v) hf)
    exact sub_le_sub (ha.2 M hM) (le_mul_of_one_le_left (ha.1 e) ho)
  push_neg at occ
  have hne : e ∉ M := fun he => occ e he (by simp [hv])
  have hsep (f : E) (h : f ∈ M) : ¬meets B e f := by
    rintro ⟨u,hu,hf⟩;rw [hv,mem_singleton] at hu;exact occ f h (hu ▸ hf)
  have hg : Good B (insert e M) := by
    intro f hf g hg hfg
    rcases mem_insert.mp hf with rfl|h <;> rcases mem_insert.mp hg with rfl|h'
    · rfl
    · exact (hsep _ h' hfg).elim
    · exact (hsep _ h (mirror hfg)).elim
    · exact hM _ h _ h' hfg
  have ok := ha.2 _ hg
  rw [sum_insert hne] at ok
  exact (sub_le_self _ (mul_nonneg (sum_nonneg (fun f _ => inc0 B f v)) (ha.1 e))).trans
    (by linarith)

theorem reinsert {B : E → Finset V} {e : E} {v : V} (hv : B e = {v})
    {r y : E → ℝ} (h : Realizes B r) (hz : r e = 0) (he : ∀ i,i ≠ e → y i = r i)
    (hy : ∀ i,0 ≤ y i) (cap : load (inc B) y v ≤ 1) : Realizes B y := by
  have join (b : E → ℝ) : ∑ i,y i*b i = (∑ i,r i*b i) + y e*b e := by
    rw [←sum_erase_add _ _ (mem_univ e),←sum_erase_add univ (fun i => r i*b i) (mem_univ e),
      hz,zero_mul,add_zero]
    exact congrArg (· + y e*b e) (sum_congr rfl fun i hi => by rw [he i (mem_erase.mp hi).1])
  apply (realize_iff_dual B y hy).mpr
  intro a ha
  have hh := dist_upper B h (fun f => a f - inc B f v * a e) (1-a e) (add_slot hv ha)
  simp only [mul_sub,←mul_assoc,sum_sub_distrib,←sum_mul] at hh
  unfold load at cap
  rw [join (fun i => inc B i v),show inc B e v = 1 by simp [inc,hv],mul_one] at cap
  rw [join]
  linarith only [hh,mul_le_mul_of_nonneg_right cap (ha.1 e)]

theorem lift_restriction {B : E → Finset V} {r : E → ℝ} (hr : ∀ e,0 ≤ r e) (S : Finset E)
    (h : Realizes (fun i : S => B i) (fun i : S => r i)) :
    Realizes B (fun i => if i ∈ S then r i else 0) := by
  apply (realize_iff_dual _ _ (fun i => by split;exact hr i;exact le_rfl)).mpr
  intro a ha
  have hb (N : Finset S) (hN : Good (fun i : S => B i) N) : ∑ i ∈ N,a i ≤ 1 := by
    have hg : Good B (N.image Subtype.val) := by
      intro i hi j hj hij
      obtain ⟨e,he,rfl⟩ := mem_image.mp hi
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hj
      exact congrArg Subtype.val (hN e he f hf hij)
    have hi := ha.2 _ hg
    rw [sum_image (fun e _ f _ g => Subtype.ext g)] at hi
    exact hi
  have ht := dist_upper _ h (fun i => a i) 1 hb
  rw [sum_coe_sort S (fun i => r i*a i)] at ht
  simpa [ite_mul,←sum_filter] using ht
#print axioms reinsert
#print axioms lift_restriction
end FKS
