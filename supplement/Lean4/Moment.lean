import Scalar
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace FKS

variable {E V : Type} [Fintype E] [Fintype V]

def load (I : E → V → ℝ) (w : E → ℝ) (v : V) : ℝ :=
  ∑ e, w e * I e v
def dot (I : E → V → ℝ) (w : E → ℝ) (e : E) : ℝ :=
  ∑ v, I e v * load I w v
def excess (I : E → V → ℝ) (w : E → ℝ) := (∑ v, (load I w v)^2) - 1
def moment (I : E → V → ℝ) (w : E → ℝ) (v : V) :=
  ∑ e, w e * I e v * (dot I w e - 1)
def cover (I : E → V → ℝ) (e f : E) := ∑ v, I e v * I f v

lemma sum_dot (I : E → V → ℝ) (w u : E → ℝ) :
    ∑ e, u e * dot I w e = ∑ v, load I u v * load I w v := by
  simp only [dot, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  change _ = (∑ i, u i * I i v) * load I w v
  rw [sum_mul]
  simp only [mul_assoc]

lemma dot_eq (I : E → V → ℝ) (w : E → ℝ) (e : E) :
    dot I w e = ∑ f, w f * cover I e f := by
  simp only [dot, load,cover,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  apply sum_congr rfl
  intros
  ring

lemma dot_mono (I : E → V → ℝ) (hI : ∀ e f, 1 ≤ cover I e f)
    {w u : E → ℝ} (hle : ∀ e, u e ≤ w e) (e : E) :
    dot I u e - (∑ a, u a) ≤ dot I w e - (∑ a, w a) := by
  rw [dot_eq,dot_eq,← sum_sub_distrib,← sum_sub_distrib]
  exact sum_le_sum (fun f _ => by nlinarith [hI e f,hle f])

lemma dot_one (I : E → V → ℝ) (hI : ∀ e f, 1 ≤ cover I e f)
    {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) (hn : ∑ e, w e = 1) (e : E) :
    1 ≤ dot I w e := by
  rw [dot_eq, ← hn]
  exact sum_le_sum (fun f _ => le_mul_of_one_le_right (hw f) (hI e f))

lemma excess_nn (I : E → V → ℝ) (hI : ∀ e f, 1 ≤ cover I e f)
    {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) (hn : ∑ e, w e = 1) :
    0 ≤ excess I w := by
  unfold excess
  simp only [sq, ← sum_dot,sub_nonneg]
  rw [← hn]
  exact sum_le_sum fun e _ => le_mul_of_one_le_right (hw e) (dot_one I hI hw hn e)

/-- Formula (9) for every point, including loops and repeated labelled sets. -/
theorem cauchy_vertex (I : E → V → ℝ) (hi : ∀ e v, I e v = 0 ∨ I e v = 1)
    (hI : ∀ e f, 1 ≤ cover I e f) {w : E → ℝ}
    (hw : ∀ e, 0 ≤ w e) (hn : ∑ e, w e = 1) (v : V) :
    (load I w v * (1-load I w v) + moment I w v)^2 ≤
      moment I w v * (1 + excess I w - (load I w v)^2) := by
  classical
  let q := fun e => w e * I e v
  have hq (e : E) : 0 ≤ q e ∧ q e ≤ w e := by
    rcases hi e v with h|h <;> simp [q,h,hw e]
  have he : load I q v = load I w v := by
    apply sum_congr rfl
    intro e _
    rcases hi e v with h|h <;> simp [q,h]
  have hm : moment I w v = ∑ e, q e * (dot I w e - 1) := rfl
  have hv : ∑ e, q e = load I w v := rfl
  have hcross : ∑ u ∈ univ.erase v, load I q u * load I w u =
      load I w v * (1-load I w v) + moment I w v := by
    rw [sum_erase_eq_sub (mem_univ v)]
    rw [← sum_dot,he,hm]
    simp only [mul_sub,mul_one,sum_sub_distrib,hv]
    ring
  have hs : ∑ u ∈ univ.erase v, (load I q u)^2 ≤ moment I w v := by
    rw [sum_erase_eq_sub (mem_univ v)]
    simp only [sq, ← sum_dot, he, hm]
    have hh : ∑ e, q e * (dot I q e - ∑ f, q f) ≤ ∑ e, q e * (dot I w e - 1) := by
      apply sum_le_sum
      intro e _
      apply mul_le_mul_of_nonneg_left _ (hq e).1
      simpa only [hn] using dot_mono I hI (fun f => (hq f).2) e
    simpa only [mul_sub,sum_sub_distrib,← sum_mul,hv] using hh
  have hb : ∑ u ∈ univ.erase v, (load I w u)^2 = 1+excess I w - (load I w v)^2 := by
    rw [sum_erase_eq_sub (mem_univ v),excess]
    ring
  rw [← hcross, ← hb]
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul_of_nonneg_right hs (sum_nonneg fun _ _ => sq_nonneg _))

end FKS

