import Dual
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

/-- A supporting normal, exact marginals r/t and the least feasible radial scale.
    The assumption is precisely the counterexample premise of section 3. -/
theorem supporting (B : E → Finset V) (r : E → ℝ) (hr : ∀ e, 0 ≤ r e)
    (hn : ¬ Realizes B r) :
    ∃ (t : ℝ) (a : E → ℝ) (w : AllM B → ℝ), 1 < t ∧ Dual B a ∧
      (∑ e,r e*a e) = t ∧ w ∈ stdSimplex ℝ (AllM B) ∧
      (∀ e,load (matrix B) w e = r e/t) ∧
      (∀ i, 0 < w i → Best B a (sel B i)) ∧
      (∀ u : ℝ, 0 < u → Realizes B (fun e => r e/u) → t ≤ u) := by
  obtain ⟨a,ha,hm⟩ := dual_max B r
  let t := ∑ e,r e*a e
  have ht : 1 < t := by
    by_contra! h
    exact hn ((realize_iff_dual B r hr).mpr (fun b hb => (hm b hb).trans h))
  have hp : 0 < t := zero_lt_one.trans ht
  obtain ⟨w,hw,he⟩ := dual_top B r hp hr hm
  refine ⟨t,a,w,ht,ha,rfl,hw,he,?_,?_⟩
  · let val := fun i => ∑ e ∈ sel B i,a e
    have h1 : ∑ i,w i*val i = 1 := by
      unfold val;rw [average]
      change ∑ e,load (matrix B) w e * a e = 1
      simp only [he,div_mul_eq_mul_div,←divide_sum]
      exact div_self hp.ne'
    intro i hi
    have h2 : 1 ≤ val i := by
      by_contra! h
      have hh := sum_lt_sum (s:=univ)
        (fun j _ => mul_le_mul_of_nonneg_left (ha.2 (sel B j) j.property) (hw.1 j))
        ⟨i,mem_univ i,mul_lt_mul_of_pos_left h hi⟩
      change ∑ j,w j*val j < ∑ j,w j*1 at hh
      simp only [mul_one,h1,hw.2,lt_self_iff_false] at hh
    exact ⟨i.property,fun N hN => (ha.2 _ hN).trans h2⟩
  · intro u hu hg
    have h := dist_upper B hg a 1 ha.2
    simp only [div_mul_eq_mul_div,←divide_sum,div_le_iff₀ hu,one_mul] at h
    exact h

/-- Equation (6), allowing vanishing normal coordinates by the gain convention. -/
theorem equation_six (B : E → Finset V) (x : E → ℝ)
    (hk : ∀ e, 2 ≤ (B e).card) (hx : ∀ e, 0 ≤ x e)
    (cap : ∀ v, load (inc B) x v ≤ 1)
    {t : ℝ} (ht : 0 < t) {a : E → ℝ} (ha : ∀ e,0 ≤ a e)
    {w : AllM B → ℝ} (hw : w ∈ stdSimplex ℝ (AllM B))
    (he : ∀ e,load (matrix B) w e = marg B x e/t)
    (hb : ∀ i,0 < w i → Best B a (sel B i)) :
    t * total B x a ≤ ∑ e,marg B x e*(a e + tax B (marg B x) a e) := by
  let v := fun e => a e + tax B (marg B x) a e
  have hbound : total B x a ≤ ∑ e, load (matrix B) w e * v e := by
    unfold matrix;rw [←average]
    calc
      _ = ∑ i, w i * total B x a := by rw [←sum_mul,hw.2,one_mul]
      _ ≤ _ := by
        apply sum_le_sum;intro i _
        rcases (hw.1 i).eq_or_lt with hi|hi
        · simp [←hi]
        exact mul_le_mul_of_nonneg_left (bill B x hk hx cap (hb i hi) ha) hi.le
  simp only [he,div_mul_eq_mul_div,←divide_sum,le_div_iff₀' ht] at hbound
  exact hbound

theorem via_support (cert : Checks) (B : E → Finset V) (x : E → ℝ)
    (hk : ∀ e, 2 ≤ (B e).card) (hx : ∀ e, 0 ≤ x e)
    (cap : ∀ v, load (inc B) x v ≤ 1) : Realizes B (marg B x) := by
  by_contra hn
  have hr (e) : 0 ≤ marg B x e := div_nonneg (hx e) (csize hk e).le
  obtain ⟨t,a,w,ht,ha,hval,hw,he,hb,_⟩ := supporting B (marg B x) hr hn
  have hp : 0 < t := zero_lt_one.trans ht
  have h := (equation_six B x hk hx cap hp ha.1 hw he hb).trans (aggregate cert B x hk hx ha.1)
  have ht' : 0 < total B x a := by
    have hex : ∃ e,0 < marg B x e*a e := by
      by_contra! hneg
      exact (not_le.mpr hp) (hval ▸ (sum_nonpos (fun e _ => hneg e) : ∑ e,marg B x e*a e ≤ 0))
    obtain ⟨e,he'⟩ := hex
    have po (i) : 0 < C (size B i)+Z B x i := add_pos_of_pos_of_nonneg (Cpos _) (le_max_left _ _)
    exact sum_pos' (fun i _ => mul_nonneg (mul_nonneg (hr i) (ha.1 i)) (po i).le)
      ⟨e,mem_univ e,mul_pos he' (po e)⟩
  exact (not_lt.mpr h) (lt_mul_of_one_lt_left ht' ht)
#print axioms supporting
#print axioms equation_six
#print axioms via_support
end FKS
