import Moment
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace FKS

variable {E V : Type} [Fintype E] [Fintype V]
def avgA (k : E → ℝ) (w : E → ℝ) := ∑ e, w e * A (k e)
def func (I : E → V → ℝ) (k : E → ℝ) (w : E → ℝ) := excess I w - avgA k w
def domain (I : E → V → ℝ) :=
  {w : E → ℝ | w ∈ stdSimplex ℝ E ∧ ∀ v, load I w v ≤ 2/3}

omit [Fintype V] in
lemma cp_domain (I : E → V → ℝ) : IsCompact (domain I) := by
  have h : IsClosed {w : E → ℝ | ∀ v, load I w v ≤ 2/3} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun v => isClosed_le (by unfold load; fun_prop) continuous_const
  exact (isCompact_stdSimplex E).inter_right h

/-- Scalar, one-sided optimality on an interval. -/
lemma min_slope {a b δ : ℝ} (hd : 0 < δ)
    (h : ∀ t : ℝ, 0 < t → t ≤ δ → 0 ≤ t * (a + t*b)) : 0 ≤ a := by
  by_contra! ha
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hd (div_pos (neg_pos.mpr ha) (show 0 < |b|+1 by positivity)))
  have hb := (lt_div_iff₀ (by positivity : 0 < |b|+1)).mp (lt_min_iff.mp ht').2
  nlinarith [nonneg_of_mul_nonneg_right (h t ht (lt_min_iff.mp ht').1.le) ht,
    mul_le_mul_of_nonneg_left (le_abs_self b) ht.le]

lemma diff_func (I : E → V → ℝ) (k w u : E → ℝ) (t : ℝ) :
    func I k (fun e => w e + t * u e) - func I k w =
    t * ((2 * ∑ e, u e * dot I w e) - avgA k u + t * ∑ v, (load I u v)^2) := by
  have hl (v : V) : load I (fun e => w e + t * u e) v = load I w v + t * load I u v := by
    simp only [load,add_mul,sum_add_distrib,mul_assoc,mul_sum]
  have ha : avgA k (fun e => w e + t*u e) = avgA k w + t*avgA k u := by
    simp only [avgA,add_mul,sum_add_distrib,mul_assoc,mul_sum]
  have hb : ∑ v, (load I w v + t * load I u v)^2 =
      (∑ v, (load I w v)^2) + 2*t*(∑ v, load I u v*load I w v) + t^2 * (∑ v,(load I u v)^2) := by
    simp only [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intros
    ring
  simp only [func,excess,ha,hl,hb,sum_dot]
  ring

lemma min_property (I : E → V → ℝ) (k w : E → ℝ)
    (hi : ∀ e v, I e v = 0 ∨ I e v = 1)
    (hw : w ∈ domain I) (hopt : IsMinOn (func I k) (domain I) w)
    (p : ℝ) (hp : p < 2/3) (hload : ∀ v, load I w v ≤ p)
    (e : E) (he : 0 < w e) :
    dot I w e - 1 ≤ excess I w + (A (k e)-avgA k w)/2 := by
  classical
  let u : E → ℝ := fun f => w f - if f=e then 1 else 0
  have hn : ∑ f, w f = 1 := hw.1.2
  have hw0 : ∀ f, 0 ≤ w f := hw.1.1
  have hh : ∀ g : E → ℝ, ∑ f, u f * g f = (∑ f, w f * g f) - g e := by
    intro g
    simp [u,sub_mul,ite_mul,sum_sub_distrib]
  have hu : (∑ f, u f) = 0 := by simpa [hn] using hh (fun _ => 1)
  have hs : 0 ≤ (2 * ∑ f, u f * dot I w f) - avgA k u := by
    apply min_slope (b := ∑ v, (load I u v)^2) (lt_min he (sub_pos.mpr hp))
    intro t ht ht'
    obtain ⟨h1,h2⟩ := le_min_iff.mp ht'
    rw [← diff_func,sub_nonneg]
    apply hopt
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro f
      by_cases h : f=e
      · subst f; simp only [u,if_true]; nlinarith
      · simp only [u,if_neg h,sub_zero]; exact add_nonneg (hw0 f) (mul_nonneg ht.le (hw0 f))
    · simp only [sum_add_distrib, ← mul_sum,hn,hu,mul_zero,add_zero]
    · intro v
      have hl : load I (fun f => w f+t*u f) v = load I w v + t * (load I w v - I e v) := by
        have hu' : load I u v = load I w v - I e v := hh (fun f => I f v)
        rw [← hu']
        simp only [load,add_mul,sum_add_distrib,mul_assoc,mul_sum]
      rw [hl]
      have hi' : 0 ≤ I e v := by rcases hi e v with h|h <;> simp [h]
      nlinarith [hload v]
  unfold avgA at hs
  rw [hh, hh, sum_dot] at hs
  unfold excess avgA
  simp only [sq]
  linarith

lemma eleven (I : E → V → ℝ) (k : E → ℝ)
    (hi : ∀ e v, I e v = 0 ∨ I e v = 1)
    (hI : ∀ e f, 1 ≤ cover I e f)
    (hk : ∀ e, 3 ≤ k e) (hs : ∀ e, ∑ v, I e v = k e)
    (μ : E → ℝ) (hμ : μ ∈ domain I) :
    avgA k μ ≤ excess I μ := by
  classical
  by_contra! bad
  have cont : Continuous (func I k) := by unfold func excess avgA load; fun_prop
  obtain ⟨w, hw, hop⟩ := (cp_domain I).exists_isMinOn ⟨μ,hμ⟩ cont.continuousOn
  have hw0 : ∀ e, 0 ≤ w e := hw.1.1
  have hn : ∑ e, w e = 1 := hw.1.2
  have hba : excess I w < avgA k w :=
    sub_neg.mp (lt_of_le_of_lt (hop hμ) (sub_neg.mpr bad))
  have hex : (univ.filter (fun e => 0 < w e)).Nonempty := by
    by_contra h
    have he : ∀ e, w e = 0 := by
      intro e; exact le_antisymm (le_of_not_gt fun h' => h ⟨e,mem_filter.mpr ⟨mem_univ _,h'⟩⟩) (hw0 e)
    simp [he] at hn
  obtain ⟨i,hi',hmi⟩ := exists_min_image _ k hex
  have wi := (mem_filter.mp hi').2
  have hA (e : E) (he : 0 < w e) : A (k e) ≤ A (k i) :=
    Amon (by linarith [hk i]) (hmi e (mem_filter.mpr ⟨mem_univ _,he⟩))
  have ha : avgA k w ≤ A (k i) := by
    calc
      _ ≤ ∑ e, w e * A (k i) := by
        apply sum_le_sum; intro e _
        rcases (hw0 e).eq_or_lt with h|h
        · simp [←h]
        · exact mul_le_mul_of_nonneg_left (hA e h) h.le
      _ = _ := by rw [← sum_mul, hn,one_mul]
  have hV : (univ : Finset V).Nonempty := by
    by_contra h
    have h0 := hs i
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at h0
    linarith [hk i]
  obtain ⟨v,_,hmax⟩ := exists_max_image _ (load I w) hV
  let p := load I w v
  have hmax' : ∀ a, load I w a ≤ p := fun a => hmax a (mem_univ _)
  have hpi : dot I w i ≤ k i*p := by
    rw [← hs i,sum_mul]
    exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hmax' a) (by rcases hi i a with h|h <;> simp [h])
  have hpos : 0 < p := by
    have h : 0 < k i*p := by linarith [dot_one I hI hw0 hn i]
    exact pos_of_mul_pos_right h (by linarith [hk i])
  have hu : 0 ≤ moment I w v := by
    apply sum_nonneg; intro e _
    exact mul_nonneg (mul_nonneg (hw0 e) (by rcases hi e v with h|h <;> simp [h]))
      (sub_nonneg.mpr (dot_one I hI hw0 hn e))
  have hc := cauchy_vertex I hi hI hw0 hn v
  have hp' : p < 2/3 := by
    rcases (hw.2 v).eq_or_lt with h|h
    · have ht := point_bound (excess_nn I hI hw0 hn) hc
      rw [h] at ht; linarith [Ale (hk i)]
    · exact h
  let s := excess I w + (A (k i) - avgA k w)/2
  have hmin := min_property I k w hi hw hop p hp' hmax'
  have ub (e : E) (he : 0 < w e) : dot I w e - 1 ≤ s := by
    unfold s; linarith [hmin e he, hA e he]
  have hm : moment I w v ≤ p*s := by
    unfold moment p load
    rw [sum_mul]
    apply sum_le_sum; intro e _
    rcases (hw0 e).eq_or_lt with h|h
    · simp [←h]
    · exact mul_le_mul_of_nonneg_left (ub e h)
        (mul_nonneg h.le (by rcases hi e v with hh|hh <;> simp [hh]))
  have equality : dot I w i - 1 = s := by
    have hle (e : E) : w e * (dot I w e - 1) ≤ w e * (excess I w + (A (k e)-avgA k w)/2) := by
      rcases (hw0 e).eq_or_lt with h|h
      · simp [←h]
      exact mul_le_mul_of_nonneg_left (hmin e h) h.le
    apply le_antisymm (ub i wi)
    by_contra! hlt
    have total := sum_lt_sum (s := univ) (fun e _ => hle e)
      ⟨i,mem_univ _,mul_lt_mul_of_pos_left hlt wi⟩
    simp only [mul_sub,mul_one,mul_add,← mul_div_assoc,sum_add_distrib,sum_sub_distrib,
      div_eq_mul_inv,← sum_mul,hn,sum_dot,one_mul] at total
    unfold excess avgA at total
    simp only [← mul_assoc,mul_sub,← sum_mul,sum_sub_distrib,hn,one_mul,sq] at total
    linarith
  exact point_contradiction (hk i) hpos hp' hc hu (by unfold s;linarith : excess I w ≤ s)
    (by unfold s;linarith) hm (by linarith)
#print axioms eleven
end FKS

