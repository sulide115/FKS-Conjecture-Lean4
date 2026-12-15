import Star
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
namespace FKS
variable {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]

lemma sizes {B : E → Finset V} (hk : ∀ e, 2 ≤ (B e).card) (e : E) : 2 ≤ size B e := by
  unfold size;exact_mod_cast hk e
lemma pair_symm (F G : E → E → ℝ) (hs : ∀ e f, F e f + F f e ≤ G e f + G f e) :
    ∑ e, ∑ f, F e f ≤ ∑ e, ∑ f, G e f := by
  have h := sum_le_sum (s := univ) fun e _ => sum_le_sum (s := univ) fun f _ => hs e f
  simp only [sum_add_distrib] at h
  rw [sum_comm (f := fun e f => F f e),sum_comm (f := fun e f => G f e)] at h
  linarith

lemma cauchy_div (w r : E → ℝ) (hw : ∀ e, 0 ≤ w e) (hr : ∀ e, 0 < r e) :
    (∑ e, w e)^2 ≤ (∑ e, w e*r e)*(∑ e, w e/r e) := by
  rw [sq,sum_mul,sum_mul]
  simp only [mul_sum]
  apply pair_symm
  intro i j
  have hi := hr i
  have hj := hr j
  have hp := mul_nonneg (mul_nonneg (hw i) (hw j)) (sq_nonneg (r i-r j))
  field_simp
  apply (le_div_iff₀ (mul_pos hj hi)).mpr
  nlinarith only [hp]

def fits (B : E → Finset V) (w : E → ℝ) (T : ℝ) : Prop :=
  ∀ v, ∑ e, disc (size B e) * w e * inc B e v ≤ T

lemma large_bound (B : E → Finset V) (hk : ∀ e, 3 ≤ size B e)
    {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) (hn : ∑ e, w e = 1)
    {T : ℝ} (ht : fits B w T) :
    1+excess (inc B) w ≤ T*(3/2)*(1+avgA (size B) w) := by
  let r := fun e => c (size B e)
  have hr (e : E) : 0 < r e := cpos (by linarith [hk e])
  let W := fun v e => w e * inc B e v
  have hw' (v : V) (e : E) : 0 ≤ W v e := mul_nonneg (hw e) (inc0 B e v)
  have hh (v : V) : ∑ e, W v e*r e ≤ T*(3/2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (ht v) (show (0:ℝ) ≤ 3/2 by norm_num))
    rw [sum_mul]
    apply sum_le_sum; intro e _
    unfold W r disc
    rw [sqrtC (hk e)]
    exact le_of_eq (by ring)
  have eq : (∑ v, ∑ e, W v e/r e) = 1+avgA (size B) w := by
    rw [sum_comm, ←hn]
    unfold avgA
    rw [←sum_add_distrib]
    apply sum_congr rfl; intro e _
    calc
      _ = w e * ((∑ v, inc B e v)/r e) := by simp only [W,div_eq_mul_inv, sum_mul, mul_sum, mul_assoc]
      _ = _ := by unfold r; rw [isum,divc (by linarith [hk e])]; ring
  rw [←eq,excess,show 1 + ((∑ v, (load (inc B) w v)^2) - 1) = ∑ v, (load (inc B) w v)^2 by ring,mul_sum]
  apply sum_le_sum;intro v _
  exact (cauchy_div (W v) r (hw' v) hr).trans (mul_le_mul_of_nonneg_right (hh v)
    (sum_nonneg fun e _ => div_nonneg (hw' v e) (hr e).le))

theorem eight (B : E → Finset V) (h : ∀ e f, meets B e f) (hk : ∀ e, 2 ≤ (B e).card)
    {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) (hn : ∑ e, w e = 1)
    {T : ℝ} (ht : fits B w T) : T*avgL B w - T^2 ≤ excess (inc B) w := by
  classical
  have ha e : size B e = 2 ∨ 3 ≤ size B e := by
    by_cases g : (B e).card = 2
    · left; simp [size,g]
    · right; exact size3 (hk e) g
  have hI := fun e f => icov (h e f)
  have hL : avgL B w ≤ d := by
    calc
      _ ≤ ∑ e, w e*d := sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (dle (ha e)).2 (hw e)
      _ = _ := by rw [←sum_mul,hn,one_mul]
  have hV : (univ : Finset V).Nonempty := by
    by_contra h0
    have hi : ∀ e, w e = 0 := by
      intro e
      obtain ⟨v,_⟩ := h e e
      exact (h0 ⟨v,mem_univ _⟩).elim
    simp [hi] at hn
  obtain ⟨v,_,hmax⟩ := exists_max_image _ (load (inc B) w) hV
  let p := load (inc B) w v
  have hm (u : V) : load (inc B) w u ≤ p := hmax u (mem_univ u)
  have hT : d*p ≤ T := by
    unfold p load
    rw [mul_sum]
    apply le_trans _ (ht v)
    apply sum_le_sum;intro e _
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (dle (ha e)).1 (hw e)) (inc0 B e v)
  by_cases hp : 2/3 ≤ p
  · have h1 : p ≤ 1 := by
      rw [←hn]
      exact sum_le_sum fun e _ => mul_le_of_le_one_right (hw e) (inc1 B e v)
    exact high hp h1 hL hT (point_bound (excess_nn (inc B) hI hw hn)
      (cauchy_vertex (inc B) (inc01 B) hI hw hn v))
  have hp' := lt_of_not_ge hp
  by_cases has : ∃ e, (B e).card = 2
  · obtain ⟨e,he⟩ := has
    obtain ⟨a,b,hab,hab'⟩ := card_eq_two.mp he
    have hh := meets_pair h hab'
    obtain ⟨v',hv'⟩ := pair_star B h hw hn hh hp' hm
    have h2 : 1/2 ≤ p := by
      have sub : ∑ e, w e ≤ load (inc B) w a + load (inc B) w b := by
        unfold load
        rw [←sum_add_distrib]
        apply sum_le_sum; intro f _
        rw [←mul_add];apply le_mul_of_one_le_right (hw f)
        rcases hh f with t|t
        · rw [show inc B f a = 1 from if_pos t];linarith [inc0 B f b]
        · rw [show inc B f b = 1 from if_pos t];linarith [inc0 B f a]
      linarith [hm a,hm b]
    exact pair_case h2 hp'.le (pair_L B hk hw hn hm v' hv') hT (pair_bound B h hw hn hab hh hp'.le hm)
  · have h3 := fun e => size3 (hk e) (show (B e).card ≠ 2 from fun eq => has ⟨e,eq⟩)
    have he := eleven (inc B) (size B) (inc01 B) hI h3 (isum B) w
      ⟨⟨hw,hn⟩,fun u => (hm u).trans hp'.le⟩
    have h0 : 0 ≤ avgA (size B) w := by
      apply sum_nonneg;intro e _
      exact mul_nonneg (hw e) (div_nonneg (by linarith [h3 e]) (Qpos _).le)
    have h1 : avgA (size B) w ≤ 2/7 := by
      calc
        _ ≤ ∑ e, w e * (2/7) := sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (Ale (h3 e)) (hw e)
        _ = _ := by rw [←sum_mul,hn,one_mul]
    have h2 : avgL B w = 2/3 + 3/2*avgA (size B) w := by
      calc
        _ = ∑ e, w e*(2/3) + 3/2*∑ e, w e*A (size B e) := by
          rw [mul_sum,←sum_add_distrib]
          apply sum_congr rfl; intro i _
          rw [(lc3 (h3 i)).1]
          ring
        _ = _ := by rw [←sum_mul,hn,one_mul];rfl
    exact big he h0 h2 (by linarith) (large_bound B h3 hw hn ht)
#print axioms eight
end FKS

