import FKS

/-
Supplementary verification of Section 10 of the proposed FKS proof.
Reference for definitions and the three-copy example:
  Jelic Milutinovic et al., Combinatorics of unavoidable complexes,
  https://doi.org/10.1016/j.ejc.2019.103004, (1.3)-(1.5), Theorem 4.1.
The Fano construction is known. The order criterion is an elementary
consequence of the known construction and the integrality of the gap.

This module is included in the preprint supplement. OpenAI Codex
assisted in preparing the formalization. Build it after FKS.lean.
The full project audit in Audit.lean includes eleven declarations below.

Main declarations:
  fano_copies and sharp_real give both optima and the real additive example.
  level_exact uses a least-squares argument and FKS.first_order.
  partition_exact translates colour classes to matchings and back.
  complex_bound proves the integer and normalized bounds for every
  nonempty finite ground set with a downward-closed family containing the
  empty set. T denotes the reciprocal of the threshold characteristic,
  set to zero for the full simplex. Empty edges cannot occur.
  sharp_complex realizes equality on 21 vertices.
  orders states existence at a given order, not uniqueness of extremizers.
The general bound depends on FKS.additive_gap. This file gives an additional
derivation, not an independent second proof of the entire FKS conjecture.
-/
noncomputable section
open Finset FKS
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
namespace SectionTen
variable {E V : Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]

def Opt (B : E → Finset V) (P : ℝ) (m : ℕ) : Prop :=
  (∃ x, Frac B x ∧ ∑ e, x e = P) ∧
  (∀ x, Frac B x → ∑ e, x e ≤ P) ∧
  (∃ M, Good B M ∧ M.card = m) ∧
  (∀ M, Good B M → M.card ≤ m)

def Avoid (B : E → Finset V) (s : Finset V) : Prop :=
  ∀ e, ¬ B e ⊆ s

def MinimalNF (K : Finset V → Prop) (s : Finset V) : Prop :=
  ¬ K s ∧ ∀ t, t ⊂ s → K t

theorem minimal_triples (B : E → Finset V) (h : ∀ e, (B e).card = 3) (s : Finset V) :
    MinimalNF (Avoid B) s ↔ ∃ e, B e = s := by
  classical
  constructor
  · rintro ⟨hs, hm⟩
    unfold Avoid at hs
    push_neg at hs
    obtain ⟨e, he⟩ := hs
    refine ⟨e, ?_⟩
    by_contra hn
    exact hm (B e) (ssubset_of_subset_of_ne he hn) e (Subset.refl _)
  · rintro ⟨e, rfl⟩
    refine ⟨fun a => a e (Subset.refl _), ?_⟩
    intro t ht f hf
    have hc := card_lt_card ht
    have hb := card_le_card hf
    rw [h e] at hc
    rw [h f] at hb
    omega

def line (i : Fin 7) : Finset (Fin 7) := {i, i+1, i+3}

lemma lines_three : ∀ i, (line i).card = 3 := by decide
lemma lines_intersect : ∀ i j, ∃ v : Fin 7, v ∈ line i ∧ v ∈ line j := by decide
lemma lines_degree : ∀ v : Fin 7, (univ.filter fun i : Fin 7 => v ∈ line i).card = 3 := by
  decide

def copies (n : ℕ) (e : Fin n × Fin 7) : Finset (Fin n × Fin 7) :=
  (line e.2).image (fun a => (e.1, a))

lemma copies_three (n : ℕ) (e : Fin n × Fin 7) : (copies n e).card = 3 := by
  unfold copies
  rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
  exact lines_three _

lemma inc_iff (n : ℕ) (i k : Fin n) (a b : Fin 7) :
    (k,b) ∈ copies n (i,a) ↔ i = k ∧ b ∈ line a := by
  simp [copies, and_left_comm, and_comm]

theorem fano_copies (n : ℕ) : Opt (copies n) (7*(n:ℝ)/3) n := by
  have sz (e) : FKS.size (copies n) e = 3 := by
    simp [FKS.size, copies_three]
  refine ⟨⟨fun _ => (1:ℝ)/3, ⟨fun _ => by norm_num, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨k,b⟩
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [inc_iff, ite_and, sum_ite_eq', mem_univ, if_true]
    rw [← Finset.sum_filter, sum_const, lines_degree]
    norm_num
  · simp [Fintype.card_prod]
    ring
  · intro x hx
    have h := FKS.size_sum (copies n) x (FKS.cap_read hx.2)
    simp only [sz, ← mul_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at h
    linarith
  · let f : Fin n → Fin n × Fin 7 := fun k => (k,0)
    refine ⟨univ.image f, ?_, ?_⟩
    · intro a ha b hb hab
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      obtain ⟨⟨k,c⟩,hi,hj⟩ := hab
      have h : i = j := ((inc_iff n i k 0 c).mp hi).1.trans ((inc_iff n j k 0 c).mp hj).1.symm
      exact congrArg f h
    · rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), card_univ, Fintype.card_fin]
  · intro M hM
    have inj : Set.InjOn Prod.fst (↑M : Set (Fin n × Fin 7)) := by
      rintro ⟨i,a⟩ ha ⟨j,b⟩ hb (hij : i = j)
      subst j
      obtain ⟨v,ha',hb'⟩ := lines_intersect a b
      exact hM _ ha _ hb ⟨(i,v),(inc_iff _ _ _ _ _).mpr ⟨rfl,ha'⟩,
        (inc_iff _ _ _ _ _).mpr ⟨rfl,hb'⟩⟩
    rw [← card_image_of_injOn inj]
    simpa using (card_le_univ (M.image Prod.fst))

theorem sharp_real : ∃ P : ℝ, ∃ m : ℕ, Opt (copies 1) P m ∧
    P - m = (4:ℝ)/21 * Fintype.card (Fin 1 × Fin 7) := by
  exact ⟨_,_,fano_copies 1,by norm_num [Fintype.card_prod]⟩

theorem three_copies : Opt (copies 3) 7 3 ∧ ⌊(7:ℝ)⌋ - (3:ℤ) = 4 := by
  constructor
  · convert fano_copies 3 using 1
    norm_num
  · norm_num

theorem floor_gap (B : E → Finset V) (hne : ∀ e, (B e).Nonempty)
    {P : ℝ} {m : ℕ} (opt : Opt B P m) :
    ⌊P⌋ - (m:ℤ) ≤ ⌊(4:ℝ)/21 * Fintype.card V⌋ := by
  obtain ⟨x,M,_,hx,hM,h⟩ := FKS.additive_gap B (fun _ => 1) hne (fun _ => le_rfl)
  obtain ⟨y,hy,rfl⟩ := opt.1
  have a := hx y hy
  have b := opt.2.2.2 M hM.1
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at a h
  rw [← Int.floor_sub_natCast]
  apply Int.floor_mono
  have bc : (M.card:ℝ) ≤ m := by exact_mod_cast b
  linarith

/- The normalized covering problem. A least-squares argument constructs
   a probability measure without presupposing LP strong duality. -/
def Level (K : Finset V → Prop) (r : ℝ) : Prop :=
  ∃ w ∈ stdSimplex ℝ V, ∀ s, ¬ K s → r ≤ ∑ v ∈ s, w v

def incidenceT (B : E → Finset V) (v : V) (e : E) : ℝ :=
  if v ∈ B e then 1 else 0

lemma mass_eq (B : E → Finset V) (w : V → ℝ) (e : E) :
    load (incidenceT B) w e = ∑ v ∈ B e, w v := by
  simp [load, incidenceT, mul_ite, ← sum_filter]

lemma prob_certificate [Nonempty V] (B : E → Finset V) (hn : ∀ e, (B e).Nonempty)
    {P : ℝ} (hP : 0 < P) (bound : ∀ x, Frac B x → ∑ e, x e ≤ P) :
    ∃ w ∈ stdSimplex ℝ V, ∀ e, 1/P ≤ load (incidenceT B) w e := by
  classical
  let I := incidenceT B
  let t := 1 / P
  let f := fun w : V → ℝ => ∑ e, (max 0 (t - load I w e))^2
  have hc : Continuous f := by unfold f load; fun_prop
  let v0 := Classical.arbitrary V
  have he : (stdSimplex ℝ V).Nonempty :=
    ⟨fun v => if v = v0 then 1 else 0,fun v => by dsimp only; split <;> norm_num,by simp⟩
  obtain ⟨w,hw,hmin⟩ := (isCompact_stdSimplex V).exists_isMinOn he hc.continuousOn
  let q := load I w
  let r : E → ℝ := fun e => max t (q e)
  let a := fun e => r e - q e
  have an (e) : 0 ≤ a e := sub_nonneg.mpr (le_max_right _ _)
  have hwf : distSq I r w = f w := by
    apply sum_congr rfl
    intro e _
    change (q e - max t (q e))^2 = (max 0 (t - q e))^2
    rcases le_total t (q e) with h|h
    · rw [max_eq_right h, max_eq_left (sub_nonpos.mpr h), sub_self]
    · rw [max_eq_left h, max_eq_right (sub_nonneg.mpr h)]
      ring
  have hopt : IsMinOn (distSq I r) (stdSimplex ℝ V) w := by
    intro u hu
    change distSq I r w ≤ distSq I r u
    rw [hwf]
    refine (show f w ≤ f u from hmin hu).trans ?_
    apply sum_le_sum
    intro e _
    change (max 0 (t - load I u e))^2 ≤ (load I u e-r e)^2
    have hrt : t ≤ r e := le_max_left _ _
    rcases le_total t (load I u e) with h|h
    · rw [max_eq_left (sub_nonpos.mpr h),zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    · rw [max_eq_right (sub_nonneg.mpr h), ← neg_sq (load I u e-r e), neg_sub]
      exact pow_le_pow_left₀ (sub_nonneg.mpr h) (by linarith) _
  let L := ∑ e, q e * a e
  have hl (v : V) : ∑ e, (if v ∈ B e then a e else 0) ≤ L := by
    have ho := first_order I r w hw hopt v
    change ∑ e, (if v ∈ B e then (1:ℝ) else 0) * a e ≤ L at ho
    simpa only [ite_mul, one_mul, zero_mul] using ho
  refine ⟨w,hw,?_⟩
  intro j
  change t ≤ q j
  by_contra! hj
  have hjp : 0 < a j := sub_pos.mpr (hj.trans_le (le_max_left _ _))
  obtain ⟨v,hv⟩ := hn j
  have hL : 0 < L := by
    refine lt_of_lt_of_le ?_ (hl v)
    exact sum_pos' (fun i _ => by split; exact an _; exact le_rfl)
      ⟨j,mem_univ _,by simpa [hv] using hjp⟩
  have hf : Frac B (fun e => a e/L) := by
    refine ⟨fun e => div_nonneg (an e) hL.le, fun v => ?_⟩
    have hp := (div_le_iff₀ hL).mpr (show (∑ e, if v ∈ B e then a e else 0) ≤ 1 * L by
      simpa using hl v)
    simpa only [divide_sum, ite_div, zero_div] using hp
  have small : L < t * ∑ e, a e := by
    rw [mul_sum]
    apply sum_lt_sum
    · intro e _
      rcases le_total (q e) t with h|h
      · exact mul_le_mul_of_nonneg_right h (an e)
      · have az : a e = 0 := by simp [a,r,max_eq_right h]
        simp only [az, mul_zero, le_refl]
    · exact ⟨j,mem_univ _,mul_lt_mul_of_pos_right hj hjp⟩
  have huge := bound _ hf
  simp only [← divide_sum, div_le_iff₀ hL] at huge
  unfold t at small
  rw [one_div, inv_mul_eq_div, lt_div_iff₀ hP] at small
  linarith

lemma level_exact [Nonempty V] (B : E → Finset V) (hn : ∀ e, (B e).Nonempty)
    {P : ℝ} {m : ℕ} (hP : 0 < P) (opt : Opt B P m) :
    IsGreatest {r | Level (Avoid B) r} (1/P) := by
  classical
  constructor
  · obtain ⟨w,hw,h⟩ := prob_certificate B hn hP opt.2.1
    refine ⟨w,hw,?_⟩
    intro s hs
    unfold Avoid at hs
    push_neg at hs
    obtain ⟨e,he⟩ := hs
    specialize h e
    rw [mass_eq] at h
    exact h.trans (sum_le_sum_of_subset_of_nonneg he (fun v _ _ => hw.1 v))
  · rintro t ⟨w,hw,ht⟩
    obtain ⟨x,hx,hxp⟩ := opt.1
    apply (le_div_iff₀ hP).mpr
    rw [← hxp, mul_sum]
    have hB (e) : t ≤ load (incidenceT B) w e := by
      rw [mass_eq]
      exact ht _ (fun bad => bad e (Subset.refl _))
    calc
      _ ≤ ∑ e, load (incidenceT B) w e * x e :=
        sum_le_sum (fun e _ => mul_le_mul_of_nonneg_right (hB e) (hx.1 e))
      _ = ∑ v, w v * (∑ e, if v ∈ B e then x e else 0) := by
        simp only [load, sum_mul]
        rw [sum_comm]
        simp only [incidenceT, mul_sum, mul_assoc, ite_mul, one_mul, zero_mul]
      _ ≤ ∑ v, w v := sum_le_sum (fun v _ => mul_le_of_le_one_right (hw.1 v) (hx.2 v))
      _ = _ := hw.2

/- Every colouring gives a labelled partition. Empty colour classes
   present no problem because they belong to the complex. -/
def Blocks (K : Finset V → Prop) (r : ℕ) : Prop :=
  0 < r ∧ ∀ c : V → Fin r, ∃ i, K (univ.filter fun v => c v = i)

lemma partition_exact (B : E → Finset V) (hn : ∀ e, (B e).Nonempty)
    {P : ℝ} {m : ℕ} (opt : Opt B P m) :
    IsLeast {r | Blocks (Avoid B) r} (m + 1) := by
  classical
  constructor
  · refine ⟨by omega, ?_⟩
    intro c
    by_contra! h
    have pick (i : Fin (m+1)) : ∃ e, ∀ v ∈ B e, c v = i := by
      have h' := h i
      unfold Avoid at h'
      push_neg at h'
      obtain ⟨e,he⟩ := h'
      exact ⟨e, fun _ hv => (mem_filter.mp (he hv)).2⟩
    choose g hg using pick
    have inj : Function.Injective g := by
      intro i j hij
      obtain ⟨v,hv⟩ := hn (g i)
      have hv' : v ∈ B (g j) := hij ▸ hv
      exact (hg i v hv).symm.trans (hg j v hv')
    have ok : Good B (univ.image g) := by
      intro a ha b hb hab
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      obtain ⟨v,hv,hw⟩ := hab
      exact congrArg g ((hg i v hv).symm.trans (hg j v hw))
    have bad := opt.2.2.2 _ ok
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at bad
    omega
  · rintro k ⟨hk,all⟩
    by_contra! h
    obtain ⟨M,hm,sz⟩ := opt.2.2.1
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin k) ≤ Fintype.card (↥M) by simp [sz]; omega)
    let c : V → Fin k := fun v =>
      if hv : ∃ i, v ∈ B (f i).val then Classical.choose hv else ⟨0,hk⟩
    obtain ⟨i,hi⟩ := all c
    apply hi (f i).val
    intro v hv
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have ex : ∃ j, v ∈ B (f j).val := ⟨i,hv⟩
    change c v = i
    unfold c
    rw [dif_pos ex]
    apply f.injective
    apply Subtype.ext
    exact hm _ (f _).property _ (f i).property ⟨v,Classical.choose_spec ex,hv⟩

/- T denotes the reciprocal of the threshold. For the full simplex,
   every finite level is achievable and the reciprocal is zero. -/
def Reciprocal (K : Finset V → Prop) (T : ℝ) : Prop :=
  (0 < T ∧ IsGreatest {r | Level K r} (1/T)) ∨ (T = 0 ∧ ∀ r, Level K r)

def Invariants (K : Finset V → Prop) (T : ℝ) (k : ℕ) : Prop :=
  Reciprocal K T ∧ IsLeast {r | Blocks K r} k

lemma from_opt [Nonempty V] (B : E → Finset V) (hn : ∀ e, (B e).Nonempty)
    {P : ℝ} {m : ℕ} (opt : Opt B P m) :
    Invariants (Avoid B) P (m+1) := by
  classical
  refine ⟨?_, partition_exact B hn opt⟩
  by_cases non : Nonempty E
  · obtain ⟨j⟩ := non
    have hj : Frac B (fun i => if i = j then 1 else 0) := by
      refine ⟨fun i => by dsimp; split <;> norm_num,fun v => ?_⟩
      have equ (i : E) : (if v ∈ B i then (if i = j then (1:ℝ) else 0) else 0) =
          (if i = j then (if v ∈ B j then (1:ℝ) else 0) else 0) := by
        by_cases h : i = j <;> simp [h]
      simp only [equ,sum_ite_eq',mem_univ,if_true]
      split <;> norm_num
    have hp : 0 < P := lt_of_lt_of_le (by simp) (opt.2.1 _ hj)
    exact Or.inl ⟨hp,level_exact B hn hp opt⟩
  · letI : IsEmpty E := not_nonempty_iff.mp non
    obtain ⟨x,hx,hxp⟩ := opt.1
    refine Or.inr ⟨by simpa using hxp.symm, ?_⟩
    intro r
    let v0 := Classical.arbitrary V
    refine ⟨fun v => if v = v0 then 1 else 0,
      ⟨fun v => by dsimp; split <;> norm_num, by simp⟩,?_⟩
    intro s bad
    exact (bad (fun e => isEmptyElim e)).elim

lemma unique_inv (K : Finset V → Prop) {s t : ℝ} {a b : ℕ}
    (hs : Invariants K s a) (ht : Invariants K t b) : s = t ∧ a = b := by
  refine ⟨?_,hs.2.unique ht.2⟩
  rcases hs.1 with ⟨_,hs'⟩ | ⟨hs0,hs'⟩ <;> rcases ht.1 with ⟨_,ht'⟩ | ⟨ht0,ht'⟩
  · have eq : 1/s = 1/t := hs'.unique ht'
    simpa only [one_div,inv_inj] using eq
  · have bad := hs'.2 (show (1/s + 1) ∈ {r | Level K r} from ht' _)
    linarith
  · have bad := ht'.2 (show (1/t + 1) ∈ {r | Level K r} from hs' _)
    linarith
  · exact hs0.trans ht0.symm

/- Statement (1.5), with both the integer bound and the normalized one.
   The edges here are exactly the minimal nonfaces of K. -/
theorem complex_bound [Nonempty V] (K : Finset V → Prop) (empty : K ∅)
    (down : ∀ s t, s ⊆ t → K t → K s) :
    (∃ T k, Invariants K T k) ∧
    ∀ T k, Invariants K T k →
      (⌊T⌋ + 1 - (k:ℤ) ≤ ⌊(4:ℝ)/21 * Fintype.card V⌋ ∧
       ((⌊T⌋:ℝ) + 1 - k) / (Fintype.card V:ℝ) ≤ 4/21) := by
  classical
  let D := {s : Finset V // MinimalNF K s}
  let B : D → Finset V := fun s => s.val
  have h : K = Avoid B := by
    funext s
    apply propext
    constructor
    · intro hs i hi
      exact i.property.1 (down _ _ hi hs)
    · intro hs
      by_contra hn
      let U := s.powerset.filter fun u => ¬ K u
      have une : U.Nonempty := ⟨s,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hn⟩⟩
      obtain ⟨u,hu,hminimal⟩ := U.exists_minimal une
      obtain ⟨hu',hbad⟩ := mem_filter.mp hu
      have sub := mem_powerset.mp hu'
      have hm : MinimalNF K u := by
        refine ⟨hbad,?_⟩
        intro t ht
        by_contra ht'
        exact hminimal t (mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans ht.1 sub),ht'⟩) ht
      exact hs ⟨u,hm⟩ sub
  have hn (e : D) : (B e).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro he
    apply e.property.1
    change K (B e)
    rw [he]
    exact empty
  obtain ⟨x,M,hx,ha,hM,_⟩ := FKS.additive_gap B (fun _ => 1) hn (fun _ => le_rfl)
  have opt : Opt B (∑ e, x e) M.card := by
    refine ⟨⟨x,hx,rfl⟩,fun y hy => ?_,⟨M,hM.1,rfl⟩,fun N hN => ?_⟩
    · simpa only [one_mul] using ha y hy
    · simpa using hM.2 N hN
  have inv : Invariants K (∑ e, x e) (M.card+1) :=
    (congrArg (fun A => Invariants A (∑ e, x e) (M.card+1)) h).mpr (from_opt B hn opt)
  refine ⟨⟨_,_,inv⟩,?_⟩
  intro T k htk
  obtain ⟨rfl,rfl⟩ := unique_inv K htk inv
  have hb := floor_gap B hn opt
  have hi : ⌊∑ e, x e⌋ + 1 - ((M.card+1:ℕ):ℤ) ≤ ⌊(4:ℝ)/21 * Fintype.card V⌋ := by
    push_cast
    linarith
  refine ⟨hi,?_⟩
  have hnV : 0 < (Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hnV).mpr
  refine le_trans ?_ (Int.floor_le _)
  exact_mod_cast hi

theorem sharp_complex :
    Invariants (Avoid (copies 3)) 7 4 ∧
    (∀ s, MinimalNF (Avoid (copies 3)) s ↔ ∃ e, copies 3 e = s) ∧
    (((⌊(7:ℝ)⌋:ℝ) + 1 - 4) / (Fintype.card (Fin 3 × Fin 7):ℝ)) = 4/21 := by
  have ne (e) : (copies 3 e).Nonempty := card_pos.mp (by rw [copies_three]; decide)
  exact ⟨from_opt (copies 3) ne three_copies.1, minimal_triples _ (copies_three 3),
    by norm_num [Fintype.card_prod]⟩

/- Which vertex counts permit equality? This describes existence at a
   given order. It does not classify the isomorphism types of maximizers. -/
def Attained (n : ℕ) : Prop :=
  ∃ (W : Type) (fin : Fintype W) (K : Finset W → Prop) (T : ℝ) (p : ℕ),
    @Fintype.card W fin = n ∧ K ∅ ∧ (∀ v, K {v}) ∧
    (∀ s t, s ⊆ t → K t → K s) ∧ Invariants K T p ∧
    (((⌊T⌋ + 1 - (p:ℤ) : ℤ):ℝ) / (n:ℝ)) = 4/21

theorem orders (n : ℕ) (hn : 0 < n) : Attained n ↔ 21 ∣ n := by
  classical
  constructor
  · rintro ⟨W,fin,K,T,p,_,_,_,_,_,eq⟩
    let d : ℤ := ⌊T⌋ + 1 - (p:ℤ)
    have h : (d:ℝ) / n = 4/21 := eq
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    have h' := (div_eq_iff hp.ne').mp h
    have dz : (21:ℤ) * d = 4 * n := by
      exact_mod_cast (show (21:ℝ) * d = 4 * (n:ℝ) by linarith)
    omega
  · rintro ⟨r,rfl⟩
    have pos : 0 < 3*r := by omega
    letI : Nonempty (Fin (3*r)) := ⟨⟨0,pos⟩⟩
    let B := copies (3*r)
    have three : ∀ e, (B e).card = 3 := copies_three _
    have ne (e) : (B e).Nonempty := card_pos.mp (by rw [three]; decide)
    have opt : Opt B ((7*r:ℕ):ℝ) (3*r) := by
      convert fano_copies (3*r) using 1
      push_cast
      ring
    refine ⟨Fin (3*r) × Fin 7, inferInstance, Avoid B, ((7*r:ℕ):ℝ), 3*r+1,
      ?_, ?_, ?_, ?_, from_opt B ne opt, ?_⟩
    · simp only [Fintype.card_prod,Fintype.card_fin]
      ring
    · intro e he
      have u := card_le_card he
      rw [three,card_empty] at u
      omega
    · intro v e he
      have u := card_le_card he
      rw [three,card_singleton] at u
      omega
    · exact fun _ _ sub ok e h => ok e (Subset.trans h sub)
    · have hp : (0:ℝ) < ((21*r:ℕ):ℝ) := by exact_mod_cast hn
      apply (div_eq_iff hp.ne').mpr
      rw [Int.floor_natCast]
      push_cast
      ring

end SectionTen
