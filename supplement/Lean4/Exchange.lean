import LemmaOne
import Layer
import Reduction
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

def Good (B : E → Finset V) (M : Finset E) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, meets B e f → e=f
def Best (B : E → Finset V) (a : E → ℝ) (M : Finset E) :=
  Good B M ∧ ∀ N, Good B N → ∑ e ∈ N, a e ≤ ∑ e ∈ M, a e
def J (B : E → Finset V) (M : Finset E) (e : E) := M.filter (meets B e)
def ratio (B : E → Finset V) (M : Finset E) (a : E → ℝ) (e f : E) :=
  max 0 ((a e - ∑ i ∈ (J B M e).erase f, a i)/a f)
lemma mirror {B : E → Finset V} {e f : E} : meets B e f → meets B f e := by
  rintro ⟨v,g,h⟩; exact ⟨v,h,g⟩
lemma self_meet {B : E → Finset V} {e : E} (hk : 2 ≤ (B e).card) : meets B e e := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (B e).card by omega)
  exact ⟨v,hv,hv⟩
lemma Good.sub {B : E → Finset V} {M N : Finset E} (h : Good B M) (sub : N ⊆ M) : Good B N :=
  fun e he f hf => h e (sub he) f (sub hf)

/-- Any candidate matching can replace its conflicting selected edges. -/
lemma exchange {B : E → Finset V} {a : E → ℝ} {M N T : Finset E}
    (hk : ∀ e, 2 ≤ (B e).card) (best : Best B a M) (good : Good B N)
    (sub : T ⊆ M) (covers : ∀ e ∈ N, ∀ f ∈ M, meets B e f → f ∈ T) :
    ∑ e ∈ N, a e ≤ ∑ e ∈ T, a e := by
  have sep (e) (he : e ∈ N) (f) (hf : f ∈ M \ T) : ¬ meets B e f := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hf
    exact fun g => h2 (covers e he f h1 g)
  have dg : Disjoint N (M \ T) := disjoint_left.mpr fun e he hf =>
    sep e he e hf (self_meet (hk e))
  have hg : Good B (N ∪ (M \ T)) := by
    intro e he f hf h
    rcases mem_union.mp he with g|g <;> rcases mem_union.mp hf with r|r
    · exact good e g f r h
    · exact (sep e g f r h).elim
    · exact (sep f r e g (mirror h)).elim
    · exact best.1 e (mem_sdiff.mp g).1 f (mem_sdiff.mp r).1 h
  have h0 := best.2 _ hg
  rw [sum_union dg] at h0
  linarith [sum_sdiff sub (f:=a)]

lemma local_support {B : E → Finset V} {a : E → ℝ} {M : Finset E}
    (hk : ∀ e, 2 ≤ (B e).card) (best : Best B a M) (e : E) :
    a e ≤ ∑ i ∈ J B M e, a i := by
  have g : Good B {e} := by intro x hx y hy h; simp at hx hy;exact hx.trans hy.symm
  have cov : ∀ x ∈ ({e} : Finset E), ∀ f ∈ M, meets B x f → f ∈ J B M e := by
    intro x hx f hf h
    simp at hx;subst x;exact mem_filter.mpr ⟨hf,h⟩
  simpa using exchange hk best g (filter_subset _ M) cov

lemma ratio_bound {B : E → Finset V} {a : E → ℝ} {M : Finset E}
    (hk : ∀ e, 2 ≤ (B e).card) (best : Best B a M) (ha : ∀ i, 0 ≤ a i)
    {e f : E} (hf : f ∈ J B M e) (hp : 0 < a f) :
    0 ≤ ratio B M a e f ∧ ratio B M a e f ≤ 1 ∧ a f * ratio B M a e f ≤ a e := by
  have eq := add_sum_erase (J B M e) a hf
  have h := local_support hk best e
  unfold ratio
  refine ⟨le_max_left _ _,max_le zero_le_one ((div_le_iff₀ hp).mpr (by linarith)),?_⟩
  rw [mul_max_of_nonneg _ _ hp.le, mul_zero, mul_div_cancel₀ _ hp.ne']
  exact max_le (ha e) (sub_le_self _ (sum_nonneg fun i _ => ha i))

lemma nonclash {B : E → Finset V} {a : E → ℝ} {M : Finset E}
    (hk : ∀ e, 2 ≤ (B e).card) (best : Best B a M) (ha : ∀ i, 0 ≤ a i)
    {e g f : E} (he : f ∈ J B M e) (hg : f ∈ J B M g) (hp : 0 < a f)
    (hd : ¬meets B e g) :
    ratio B M a e f + ratio B M a g f ≤ 1 := by
  have hne : e ≠ g := by intro h;subst g; exact hd (self_meet (hk _))
  have hgood : Good B {e,g} := by
    intro i hi j hj h
    simp at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · rfl
    · exact (hd h).elim
    · exact (hd (mirror h)).elim
    · rfl
  have cov : ∀ i ∈ ({e,g} : Finset E), ∀ j ∈ M, meets B i j → j ∈ J B M e ∪ J B M g := by
    intro i hi j hj h
    simp at hi
    rcases hi with rfl|rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨hj,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hj,h⟩)
  have h0 := exchange hk best hgood (union_subset (filter_subset _ _) (filter_subset _ _)) cov
  rw [sum_insert (by simp [hne]),sum_singleton] at h0
  change a e + a g ≤ ∑ i ∈ J B M e ∪ J B M g, a i at h0
  have hsum : (∑ i ∈ J B M e ∪ J B M g, a i) + (∑ i ∈ J B M e ∩ J B M g, a i) =
      (∑ i ∈ J B M e, a i) + ∑ i ∈ J B M g, a i := sum_union_inter
  have h1 := single_le_sum (f:=a) (fun i _ => ha i) (mem_inter.mpr ⟨he,hg⟩)
  have be := (ratio_bound hk best ha he hp).2.1
  have bg := (ratio_bound hk best ha hg hp).2.1
  by_cases he0 : ratio B M a e f ≤ 0
  · linarith
  by_cases hg0 : ratio B M a g f ≤ 0
  · linarith
  have pos (i : E) (h : ¬ ratio B M a i f ≤ 0) :
      ratio B M a i f = (a i - ∑ j ∈ (J B M i).erase f, a j)/a f := by
    unfold ratio at *
    exact max_eq_right (le_of_lt ((lt_max_iff.mp (lt_of_not_ge h)).resolve_left (lt_irrefl _)))
  rw [pos e he0,pos g hg0,←add_div,div_le_iff₀ hp]
  linarith [add_sum_erase _ a he,add_sum_erase _ a hg]

end FKS
