import Minimum
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace FKS

variable {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
def inc (B : E → Finset V) (e : E) (v : V) : ℝ := if v ∈ B e then 1 else 0
def size (B : E → Finset V) (e : E) : ℝ := (B e).card
def meets (B : E → Finset V) (e f : E) : Prop := ∃ v, v ∈ B e ∧ v ∈ B f

lemma inc01 (B : E → Finset V) (e : E) (v : V) : inc B e v = 0 ∨ inc B e v = 1 := by
  unfold inc; split <;> simp
lemma inc0 (B : E → Finset V) (e : E) (v : V) : 0 ≤ inc B e v := by
  rcases inc01 B e v with h|h <;> simp [h]
lemma inc1 (B : E → Finset V) (e : E) (v : V) : inc B e v ≤ 1 := by
  rcases inc01 B e v with h|h <;> simp [h]
lemma isum (B : E → Finset V) (e : E) : ∑ v, inc B e v = size B e := by
  simp [inc,← sum_filter,size]
lemma icov {B : E → Finset V} {e f : E} (h : meets B e f) : 1 ≤ cover (inc B) e f := by
  obtain ⟨v,hv,hw⟩ := h
  have a := single_le_sum (f := fun t => inc B e t * inc B f t)
    (fun t _ => mul_nonneg (inc0 B e t) (inc0 B f t)) (mem_univ v)
  simpa only [cover, inc, if_pos hv, if_pos hw, mul_one] using a
lemma size3 {B : E → Finset V} {e : E} (h : 2 ≤ (B e).card) (h' : (B e).card ≠ 2) :
    3 ≤ size B e := by unfold size; exact_mod_cast (by omega : 3 ≤ (B e).card)
lemma dle {k : ℝ} (hk : k=2 ∨ 3 ≤ k) : d ≤ disc k ∧ lval k ≤ d := by
  rcases hk with rfl|h
  · exact ⟨lc2.2.ge,lc2.1.le⟩
  · obtain ⟨hh,hg⟩ := lc3 h
    constructor <;> nlinarith [dsq, dpos, Ale h]

lemma cross (I : E → V → ℝ) (hI : ∀ e f, 1 ≤ cover I e f)
    (a b : E → ℝ) (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e) :
    (∑ e, a e)*(∑ f, b f) ≤ ∑ v, load I a v * load I b v := by
  rw [← sum_dot, sum_mul]
  apply sum_le_sum
  intro e _
  rw [dot_eq]
  apply mul_le_mul_of_nonneg_left _ (ha e)
  exact sum_le_sum fun f _ => le_mul_of_one_le_right (hb f) (hI e f)

lemma meets_pair {B : E → Finset V} (h : ∀ e f, meets B e f)
    {i : E} {a b : V} (hi : B i = {a,b}) (e : E) : a ∈ B e ∨ b ∈ B e := by
  obtain ⟨v,hv,he⟩ := h i e
  rw [hi,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl <;> simp [he]

lemma pair_bound (B : E → Finset V) (h : ∀ e f, meets B e f)
    {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) (hn : ∑ e, w e = 1)
    {a b : V} (hne : a ≠ b) (hh : ∀ e, a ∈ B e ∨ b ∈ B e)
    {p : ℝ} (hp : p ≤ 2/3) (hm : ∀ v, load (inc B) w v ≤ p) :
    6*p^2-8*p+3 ≤ excess (inc B) w := by
  let t := fun v e => w e * (1-inc B e v)
  have ht v e : 0 ≤ t v e := mul_nonneg (hw e) (sub_nonneg.mpr (inc1 B e v))
  have ts v : ∑ e, t v e = 1-load (inc B) w v := by simp only [t,mul_sub,mul_one,sum_sub_distrib,hn,load]
  have tz v : load (inc B) (t v) v = 0 := by
    apply sum_eq_zero; intro e _
    rcases inc01 B e v with h'|h' <;> simp [t,h']
  let P := load (inc B) w
  have hcross := cross (inc B) (fun e f => icov (h e f)) _ _ (ht a) (ht b)
  rw [ts,ts] at hcross
  have sub v : 4 * (load (inc B) (t a) v * load (inc B) (t b) v) +
      (if v=a then P a ^2 else 0) + (if v=b then P b ^2 else 0) ≤ P v ^2 := by
    by_cases va : v=a
    · subst v; simp [hne,tz]
    by_cases vb : v=b
    · subst v; simp [hne.symm,tz]
    rw [if_neg va,if_neg vb]
    have hs : load (inc B) (t a) v + load (inc B) (t b) v ≤ P v := by
      unfold P load
      rw [← sum_add_distrib]
      apply sum_le_sum; intro e _
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (inc0 B e v)
      unfold t
      rcases hh e with ha|hb
      · have h0 : inc B e a = 1 := if_pos ha
        rw [h0]
        nlinarith [hw e,inc0 B e b]
      · have h0 : inc B e b = 1 := if_pos hb
        rw [h0]
        nlinarith [hw e,inc0 B e a]
    have hh0 (u : V) : 0 ≤ load (inc B) (t u) v :=
      sum_nonneg fun e _ => mul_nonneg (ht u e) (inc0 B e v)
    nlinarith [hh0 a,hh0 b,sq_nonneg (load (inc B) (t a) v-load (inc B) (t b) v)]
  have hs := sum_le_sum (s := univ) (fun v _ => sub v)
  simp only [sum_add_distrib,← mul_sum,sum_ite_eq',mem_univ,if_true] at hs
  change 6*p^2-8*p+3 ≤ (∑ v, P v ^2)-1
  change (1-P a)*(1-P b) ≤ _ at hcross
  have hpa : P a ≤ p := hm a
  have hpb : P b ≤ p := hm b
  nlinarith [sq_nonneg (p-P a),sq_nonneg (p-P b),
    mul_nonneg (sub_nonneg.mpr hpa) (sub_nonneg.mpr hpb),
    mul_nonneg (sub_nonneg.mpr hpa) (show 0 ≤ 4-6*p by linarith),
    mul_nonneg (sub_nonneg.mpr hpb) (show 0 ≤ 4-6*p by linarith)]

end FKS
