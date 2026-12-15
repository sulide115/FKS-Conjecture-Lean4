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

lemma factor_bound (n : ℕ) (hn : 0 < n) :
    1 - 1 / c (n:ℝ) ≤ 4/21 * (n:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hq := Qpos (n:ℝ)
  have eq : 1 - 1 / c (n:ℝ) = ((n:ℝ)-1)^2 / Q n := by
    unfold c
    field_simp
    unfold Q
    ring
  rw [eq,div_le_iff₀ hq]
  unfold Q
  by_cases h1 : n = 1
  · subst n;norm_num
  by_cases h2 : n = 2
  · subst n;norm_num
  have h3 : 3 ≤ (n:ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
  have hg : 0 ≤ 4*(n:ℝ)^2-13*n+7 := by nlinarith [sq_nonneg ((n:ℝ)-3)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h3) hg]

lemma size_sum (B : E → Finset V) (x : E → ℝ)
    (cap : ∀ v,load (inc B) x v ≤ 1) : ∑ e,size B e*x e ≤ (Fintype.card V : ℝ) := by
  calc
    _ = ∑ v,load (inc B) x v := by
      unfold load;rw [sum_comm];apply sum_congr rfl
      intro e _
      rw [←mul_sum,isum,mul_comm]
    _ ≤ ∑ _v : V, (1:ℝ) := sum_le_sum (fun v _ => cap v)
    _ = _ := by simp

lemma gap_of_checks (cert : Checks) (B : E → Finset V) (w x : E → ℝ)
    (hk : ∀ e,(B e).Nonempty) (hw : ∀ e,w e ≤ 1) (hf : Frac B x)
    (M : Finset E) (hM : Best B w M) :
    (∑ e,w e*x e) - (∑ e ∈ M,w e) ≤ 4/21 * (Fintype.card V : ℝ) := by
  have hx := hf.1
  have cap := cap_read hf.2
  obtain ⟨N,hN,hle⟩ := choose_matching B (realizes_of_checks cert B x hk hx cap) w
  have step (e : E) : w e*x e - marg B x e*w e ≤ 4/21 * (size B e*x e) := by
    have hc : 1 ≤ c (size B e) := by
      rw [c, le_div_iff₀ (pos_size hk e)]
      unfold Q;nlinarith [sq_nonneg (size B e - 1)]
    have hn : 0 ≤ 1 - 1 / c (size B e) := by
      rw [sub_nonneg,div_le_iff₀ (cpos (pos_size hk e)),one_mul];exact hc
    calc
      _ = (1 - 1 / c (size B e))*w e*x e := by unfold marg;ring
      _ ≤ (1 - 1 / c (size B e))*x e :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hn (hw e)) (hx e)
      _ ≤ 4/21 * size B e*x e :=
        mul_le_mul_of_nonneg_right (factor_bound _ (card_pos.mpr (hk e))) (hx e)
      _ = _ := mul_assoc _ _ _
  calc
    _ ≤ (∑ e,w e*x e) - (∑ e,marg B x e*w e) := sub_le_sub_left (hle.trans (hM.2 N hN)) _
    _ = ∑ e, (w e*x e-marg B x e*w e) := sum_sub_distrib.symm
    _ ≤ ∑ e, 4/21 * (size B e*x e) := sum_le_sum fun e _ => step e
    _ ≤ _ := by rw [←mul_sum];exact mul_le_mul_of_nonneg_left (size_sum B x cap) (by norm_num)

theorem additive_of_checks (cert : Checks) (B : E → Finset V) (w : E → ℝ)
    (hk : ∀ e,(B e).Nonempty) (hw : ∀ e,w e ≤ 1) :
    ∃ (x : E → ℝ) (M : Finset E), Frac B x ∧
      (∀ y, Frac B y → ∑ e,w e*y e ≤ ∑ e,w e*x e) ∧ Best B w M ∧
      (∑ e,w e*x e) - (∑ e ∈ M,w e) ≤ 4/21 * (Fintype.card V : ℝ) := by
  obtain ⟨x,hx,hmax⟩ := frac_exists_max B w hk
  obtain ⟨M,hM⟩ := integral_exists_max B w
  exact ⟨x,M,hx,hmax,hM,gap_of_checks cert B w x hk hw hx M hM⟩
#print axioms additive_of_checks
end FKS
