import Aggregate
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
namespace FKS
variable {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]

open scoped Classical
variable {Ω : Type} [Fintype Ω] [DecidableEq E]

def distSq (I : Ω → E → ℝ) (r : E → ℝ) (w : Ω → ℝ) :=
  ∑ e, (load I w e - r e)^2

lemma first_order (I : Ω → E → ℝ) (r : E → ℝ) (w : Ω → ℝ)
    (hw : w ∈ stdSimplex ℝ Ω) (hopt : IsMinOn (distSq I r) (stdSimplex ℝ Ω) w) (j : Ω) :
    ∑ e, I j e * (r e-load I w e) ≤ ∑ e, load I w e * (r e-load I w e) := by
  classical
  let D := fun e => I j e - load I w e
  let w' := fun (t : ℝ) (i : Ω) => (1-t)*w i+t*(if i=j then (1:ℝ) else 0)
  have hw' (t : ℝ) (ht : 0 < t) (hu : t ≤ 1) : w' t ∈ stdSimplex ℝ Ω := by
    constructor
    · intro i
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu) (hw.1 i))
        (mul_nonneg ht.le (by split <;> norm_num))
    · simp [w',sum_add_distrib,←mul_sum,hw.2]
  have hl (t : ℝ) (e : E) : load I (w' t) e = load I w e + t * D e := by
    simp only [load,w',add_mul,mul_assoc,ite_mul,one_mul,zero_mul,sum_add_distrib,←mul_sum,
      sum_ite_eq',mem_univ,if_true,D];ring
  let L := ∑ e, D e * (load I w e-r e)
  have form (t : ℝ) : distSq I r (w' t) - distSq I r w =
      t*(2*L+t*(∑ e, (D e)^2)) := by
    unfold distSq L
    simp only [hl,←sum_sub_distrib,mul_sum,←sum_add_distrib]
    apply sum_congr rfl;intros;ring
  have h : 0 ≤ 2*L := by
    apply min_slope (b:=∑ e,(D e)^2) (δ:=1) zero_lt_one
    intro t ts tu
    rw [←form,sub_nonneg]
    exact hopt (hw' t ts tu)
  have hL : L = (∑ e, load I w e * (r e-load I w e)) - ∑ e, I j e * (r e-load I w e) := by
    unfold L D;rw [←sum_sub_distrib]
    apply sum_congr rfl; intros;ring
  linarith

def AllM (B : E → Finset V) := {s : Finset E // Good B s}
noncomputable instance fM (B : E → Finset V) : Fintype (AllM B) :=
  inferInstanceAs (Fintype {s : Finset E // Good B s})
def sel (B : E → Finset V) (s : AllM B) : Finset E := s.val
def matrix (B : E → Finset V) := inc (sel B)

lemma project (B : E → Finset V) (r : E → ℝ) (hr : ∀ e, 0 ≤ r e) :
    ∃ w ∈ stdSimplex ℝ (AllM B), ∃ a : E → ℝ, (∀ e, 0 ≤ a e) ∧
      (∀ e, a e = r e - load (matrix B) w e) ∧
      ∀ i, 0 < w i → Best B a (sel B i) := by
  classical
  let s0 : AllM B := ⟨∅, by intro e he; simp at he⟩
  have hn : (stdSimplex ℝ (AllM B)).Nonempty :=
    ⟨fun i => if i=s0 then 1 else 0, fun j => by dsimp only; split <;> norm_num, by simp⟩
  have hc : Continuous (distSq (matrix B) r) := by unfold distSq load;fun_prop
  obtain ⟨w,hw,hopt⟩ := (isCompact_stdSimplex (AllM B)).exists_isMinOn hn hc.continuousOn
  let I := matrix B
  let a := fun e => r e - load I w e
  let lim := ∑ e, load I w e*a e
  let val := fun i => ∑ e ∈ sel B i,a e
  have hv (i : AllM B) : val i = ∑ e, I i e * a e := by
    simp [I,matrix,inc,ite_mul,←sum_filter,val]
  have hl (i : AllM B) : val i ≤ lim := by
    rw [hv];exact first_order I r w hw hopt i
  have he : ∑ i, w i * val i = lim := by
    simp only [hv,mul_sum];rw [sum_comm]
    unfold lim load
    simp only [sum_mul,mul_assoc]
  have best (i : AllM B) (hi : 0 < w i) : Best B a (sel B i) := by
    have mx : lim ≤ val i := by
      apply le_of_not_gt;intro h
      have bad := sum_lt_sum (s:=univ)
        (fun j _ => mul_le_mul_of_nonneg_left (hl j) (hw.1 j))
        ⟨i,mem_univ _,mul_lt_mul_of_pos_left h hi⟩
      rw [he,←sum_mul,hw.2,one_mul] at bad
      exact lt_irrefl _ bad
    exact ⟨i.property,fun N hN => (hl ⟨N,hN⟩).trans mx⟩
  refine ⟨w,hw,a,?_,fun _ => rfl,best⟩
  intro e
  apply le_of_not_gt;intro h
  have hp : 0 < load I w e := by unfold a at h;linarith [hr e]
  have he' : ∃ i, 0 < w i * I i e := by
    by_contra! neg
    exact (not_le.mpr hp) (sum_nonpos (fun i _ => neg i))
  obtain ⟨i,hpos⟩ := he'
  have hmem : e ∈ sel B i := by
    by_contra hg
    simp [I,matrix,inc,hg] at hpos
  have hw' : 0 < w i := by simpa [I,matrix,inc,hmem] using hpos
  have hdel := (best i hw').2 ((sel B i).erase e) ((best i hw').1.sub (erase_subset _ _))
  linarith [add_sum_erase (sel B i) a hmem]

lemma average (S : Ω → Finset E) (w : Ω → ℝ) (v : E → ℝ) :
    ∑ i, w i * ∑ e ∈ S i, v e = ∑ e, load (inc S) w e * v e := by
  have h (i : Ω) : ∑ e ∈ S i,v e = ∑ e, inc S i e * v e := by
    simp [inc,ite_mul,←sum_filter]
  simp only [h,mul_sum];rw [sum_comm]
  simp only [load,sum_mul,mul_assoc]
#print axioms project
end FKS

