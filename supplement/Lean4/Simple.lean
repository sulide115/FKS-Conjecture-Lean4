import Project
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
def Realizes (B : E → Finset V) (r : E → ℝ) :=
  ∃ w ∈ stdSimplex ℝ (AllM B), ∀ e, load (matrix B) w e = r e

lemma large_edges (cert : Checks) (B : E → Finset V) (x : E → ℝ)
    (hk : ∀ e, 2 ≤ (B e).card) (hx : ∀ e, 0 ≤ x e)
    (cap : ∀ v, load (inc B) x v ≤ 1) : Realizes B (marg B x) := by
  classical
  let r := marg B x
  have hr (e : E) : 0 ≤ r e := div_nonneg (hx e) (csize hk e).le
  obtain ⟨w,hw,a,ha,eq,hbest⟩ := project B r hr
  let q := load (matrix B) w
  let v := fun f => a f + tax B r a f
  have hv (f : E) : a f ≤ v f := le_add_of_nonneg_right (charge_nn B hk ha hr f)
  have hbound : total B x a ≤ ∑ e, q e*v e := by
    change _ ≤ ∑ e, load (inc (sel B)) w e * v e
    rw [←average]
    calc
      _ = ∑ i, w i * total B x a := by rw [←sum_mul,hw.2,one_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        rcases (hw.1 i).eq_or_lt with hi|hi
        · simp [←hi]
        exact mul_le_mul_of_nonneg_left (bill B x hk hx cap (hbest i hi) ha) hi.le
  have htot : ∑ e,q e*v e ≥ ∑ e,r e*v e := (aggregate cert B x hk hx ha).trans hbound
  have hle (e) : q e ≤ r e := sub_nonneg.mp ((eq e) ▸ ha e : 0 ≤ r e - q e)
  refine ⟨w,hw,fun e => le_antisymm (hle e) ?_⟩
  apply le_of_not_gt;intro hlt
  have hpos : 0 < a e := (eq e).symm ▸ sub_pos.mpr hlt
  exact (not_lt.mpr htot) (sum_lt_sum
    (fun i _ => mul_le_mul_of_nonneg_right (hle i) ((ha i).trans (hv i)))
    ⟨e,mem_univ e,mul_lt_mul_of_pos_right hlt (hpos.trans_le (hv e))⟩)

lemma best_average (B : E → Finset V) {a : E → ℝ} {w : AllM B → ℝ}
    (hw : w ∈ stdSimplex ℝ (AllM B)) (hb : ∀ i, 0 < w i → Best B a (sel B i))
    (M : Finset E) (hM : Good B M) :
    ∑ e ∈ M, a e ≤ ∑ e, load (matrix B) w e * a e := by
  unfold matrix;rw [←average]
  calc
    _ = ∑ i, w i * ∑ e ∈ M, a e := by rw [←sum_mul,hw.2,one_mul]
    _ ≤ _ := by
      apply sum_le_sum;intro i _
      rcases (hw.1 i).eq_or_lt with h|h
      · simp [←h]
      exact mul_le_mul_of_nonneg_left ((hb i h).2 M hM) h.le

lemma dist_upper (B : E → Finset V) {r : E → ℝ} (h : Realizes B r)
    (a : E → ℝ) (T : ℝ) (hs : ∀ M, Good B M → ∑ e ∈ M, a e ≤ T) :
    ∑ e, r e*a e ≤ T := by
  obtain ⟨w,hw,hr⟩ := h
  have he : r = load (inc (sel B)) w := funext (fun e => (hr e).symm)
  rw [he,←average]
  calc
    _ ≤ ∑ i,w i*T := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs (sel B i) i.property) (hw.1 i)
    _ = T := by rw [←sum_mul,hw.2,one_mul]

lemma small_forced (B : E → Finset V) (x : E → ℝ)
    (hk : ∀ e, (B e).Nonempty) (hx : ∀ e, 0 ≤ x e)
    (cap : ∀ v, load (inc B) x v ≤ 1) {a : E → ℝ} {w : AllM B → ℝ}
    (hw : w ∈ stdSimplex ℝ (AllM B)) (ha : ∀ e, 0 ≤ a e)
    (heq : ∀ e, a e = marg B x e - load (matrix B) w e)
    (hb : ∀ i, 0 < w i → Best B a (sel B i))
    (e : E) (hc : (B e).card = 1) : a e = 0 := by
  apply le_antisymm _ (ha e)
  apply le_of_not_gt;intro hp
  obtain ⟨v,hv⟩ := card_eq_one.mp hc
  have hforce (i : AllM B) (hi : 0 < w i) : 1 ≤ ∑ f ∈ sel B i, inc B f v := by
    by_cases occ : ∃ f ∈ sel B i, v ∈ B f
    · obtain ⟨f,hf,hf'⟩ := occ
      exact (show 1 = inc B f v by simp [inc,hf']).le.trans
        (single_le_sum (f:=fun g => inc B g v) (fun g _ => inc0 B g v) hf)
    push_neg at occ
    have hne : e ∉ sel B i := fun he => occ e he (by simp [hv])
    have hsep (f : E) (h : f ∈ sel B i) : ¬meets B e f := by
      rintro ⟨u,hu,hf⟩;rw [hv,mem_singleton] at hu;exact occ f h (hu ▸ hf)
    have hg : Good B (insert e (sel B i)) := by
      intro f hf g hg hfg
      rcases mem_insert.mp hf with rfl|h <;> rcases mem_insert.mp hg with rfl|h'
      · rfl
      · exact (hsep _ h' hfg).elim
      · exact (hsep _ h (mirror hfg)).elim
      · exact (hb i hi).1 _ h _ h' hfg
    have bad := (hb i hi).2 _ hg
    rw [sum_insert hne] at bad
    linarith
  have h1 : 1 ≤ ∑ f, load (matrix B) w f * inc B f v := by
    unfold matrix;rw [←average]
    calc
      _ = ∑ i, w i := hw.2.symm
      _ ≤ _ := by
        apply sum_le_sum;intro i _
        rcases (hw.1 i).eq_or_lt with h|h
        · simp [←h]
        exact le_mul_of_one_le_right h.le (hforce i h)
  have hle (f) : load (matrix B) w f ≤ marg B x f :=
    sub_nonneg.mp ((heq f) ▸ ha f : 0 ≤ marg B x f - load (matrix B) w f)
  have hmx (f) : marg B x f ≤ x f := by
    have hk1 : 1 ≤ size B f := by unfold size;exact_mod_cast card_pos.mpr (hk f)
    apply div_le_self (hx f)
    rw [c,le_div_iff₀ (by linarith : 0 < size B f)]
    unfold Q;nlinarith [sq_nonneg (size B f-1)]
  have ee : load (matrix B) w e < x e := (sub_pos.mp ((heq e) ▸ hp :
      0 < marg B x e - load (matrix B) w e)).trans_le (hmx e)
  have bad : ∑ f, load (matrix B) w f * inc B f v < load (inc B) x v := by
    apply sum_lt_sum (fun f _ => mul_le_mul_of_nonneg_right ((hle f).trans (hmx f)) (inc0 B f v))
    exact ⟨e,mem_univ _,by simpa [inc,hv] using ee⟩
  exact (not_lt.mpr (cap v)) (h1.trans_lt bad)
#print axioms large_edges
#print axioms small_forced
end FKS

