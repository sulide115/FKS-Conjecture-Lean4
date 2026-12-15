import Reinsert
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

lemma can_use_endpoint {u a : ℝ} (hu : 0 < u) (ha : endpoint u a) : allowed u a := by
  rcases ha with rfl|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · simp [allowed]
  · unfold allowed;constructor <;> [norm_num;constructor <;> linarith]
  · simpa [allowed] using h
  · exact ⟨by positivity,(div_le_iff₀ hu).mpr (by linarith),by rw [mul_one_div_cancel hu.ne']⟩

/-- The supremum defining G is attained and it equals the maximum in (2). -/
theorem G_attains {i j u : ℝ} (hi : 2 ≤ i) (hj : 2 ≤ j) (hu : 0 < u) :
    ∃ b, allowed u b ∧ endpoint u b ∧ G i j u = curve i j u b ∧
      ∀ x, allowed u x → curve i j u x ≤ curve i j u b := by
  let P : Finset ℝ := {0,1/2,1,1/u}
  let T := P.filter (endpoint u)
  have zin : (0:ℝ) ∈ T := mem_filter.mpr ⟨by simp [P],Or.inl rfl⟩
  obtain ⟨b,hb,hbmax⟩ := exists_max_image T (curve i j u) ⟨_,zin⟩
  have hend := (mem_filter.mp hb).2
  have hg := can_use_endpoint hu hend
  have mx (x : ℝ) (hx : allowed u x) : curve i j u x ≤ curve i j u b := by
    obtain ⟨z,hz,hz'⟩ := to_end hi hj hu hx
    refine hz'.trans (hbmax z (mem_filter.mpr ⟨?_,hz⟩))
    rcases hz with rfl|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [P]
  refine ⟨b,hg,hend,le_antisymm ?_ (G_ge hi hj hu hg),mx⟩
  apply csSup_le (show (Values i j u).Nonempty from ⟨_,vals0 i j u⟩)
  rintro _ ⟨a,ha,rfl⟩
  exact mx a ha

lemma C_eq_min {k : ℝ} (hk : Sizes k) : C k = min (c k) (9/4) := by
  rcases hk with rfl|h
  · norm_num [C,c,Q]
  rw [C,if_neg (by linarith : k ≠ 2),min_eq_right]
  rw [c,le_div_iff₀ (by linarith : 0 < k)]
  unfold Q;nlinarith [sq_nonneg (k-3)]

/-- A minimal counterexample forces all supporting weights to be positive. -/
theorem normal_pos (B : E → Finset V) (r a : E → ℝ)
    (ha : Dual B a) (h : 1 < ∑ i,r i*a i)
    (del : ∀ e : E, Realizes B (fun i => if i=e then 0 else r i)) :
    ∀ e,0 < a e := by
  intro e
  rcases (ha.1 e).eq_or_lt with he|he
  · have hle := dist_upper B (del e) a 1 ha.2
    have heq (i : E) : (if i=e then (0:ℝ) else r i)*a i = r i*a i := by
      by_cases g : i=e
      · subst i;simp [←he]
      · simp [g]
    simp only [heq] at hle
    exact (not_lt.mpr hle h).elim
  exact he
#print axioms G_attains
#print axioms C_eq_min
#print axioms normal_pos
end FKS
