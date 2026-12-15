import Bridge
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace FKS

def Values (i j u : ℝ) : Set ℝ := {z | ∃ b, allowed u b ∧ z = curve i j u b}
def G (i j u : ℝ) := sSup (Values i j u)
lemma vals0 (i j u : ℝ) : curve i j u 0 ∈ Values i j u := ⟨0,⟨le_rfl,zero_le_one,by simp⟩,rfl⟩
lemma G_ge {i j u b : ℝ} (hi : 2 ≤ i) (hj : 2 ≤ j) (hu : 0 < u)
    (hb : allowed u b) : curve i j u b ≤ G i j u := by
  apply le_csSup _ (show curve i j u b ∈ Values i j u from ⟨b,hb,rfl⟩)
  refine ⟨u*(C i + m i),?_⟩
  rintro _ ⟨a,ha,rfl⟩
  apply mul_le_mul_of_nonneg_left _ hu.le
  apply le_trans (sub_le_self _ (mul_nonneg (mpos hi).le (alp_le hj ha.1 ha.2.1).1))
  exact div_le_self (add_pos (Cpos _) (mpos hi)).le (by nlinarith [ha.2.1])
lemma Gpos {i j u : ℝ} (hi : 2 ≤ i) (hj : 2 ≤ j) (hu : 0 < u) : 0 ≤ G i j u := by
  apply le_trans _ (G_ge (b:=0) hi hj hu ⟨le_rfl,zero_le_one,by simp⟩)
  have := Cpos i
  have hm := mpos hi
  norm_num [curve,alpha]
  positivity

def Checks : Prop := ∀ i j : ℝ, Sizes i → Sizes j → ∀ Z : ℝ, 0 ≤ Z →
    ∀ r s : Nat, r ≤ 2 → s ≤ 2 →
      (s ≠ 1 → 0 ≤ gap i j (4*C i) (4*C j) (2+2*Z) Z Z r s) ∧
      0 ≤ gap i j (4*C i) (4*C j) (2+2*Z) (1+2*Z) 1 r s

lemma end_lt (h : Checks) {i j u : ℝ} (hi : Sizes i) (hj : Sizes j) (hu : 0 < u) (hu' : u < 1)
    {r s : Nat} (hr : r ≤ 2) (hs : s ≤ 2) (h1 : s = 1 → 1/2 ≤ u) :
    front i j u r + back i j u s ≤ target i j u := by
  have hi' := hi.two
  have hj' := hj.two
  have aux (H L T : ℝ) (hh : 0 < H) (hl : 0 ≤ L)
      (huu : L/H = u) (ht : min u (1-u) = T/H)
      (hg : 0 ≤ gap i j (4*C i) (4*C j) H L T r s) :
      front i j u r + back i j u s ≤ target i j u := by
    rw [scaleGap (by linarith : 0 < i) (by linarith : 0 < j) hh hl (by rw [huu];exact ht),huu] at hg
    linarith [nonneg_of_mul_nonneg_right hg (scalePos (by linarith : 0 < i) (by linarith : 0 < j) hh hl)]
  by_cases low : u < 1/2
  · let z := 2*u/(1-2*u)
    have h2 : 0 < 1-2*u := by linarith
    have hz : 0 ≤ z := by unfold z; positivity
    have hu2 : z/(2+2*z) = u := by
      apply (div_eq_iff (by linarith : 2+2*z ≠ 0)).mpr
      unfold z;field_simp <;>ring
    exact aux _ _ z (by linarith : 0 < 2+2*z) hz hu2
      (by rw [min_eq_left (by linarith : u ≤ 1-u),hu2])
      ((h i j hi hj z hz r s hr hs).1 (fun he => (not_le.mpr low) (h1 he)))
  · have hl : 0 < 1-u := by linarith
    let z := (2*u-1)/(2*(1-u))
    have hz : 0 ≤ z := div_nonneg (by linarith) (by positivity)
    have hu2 : (1+2*z)/(2+2*z) = u := by
      apply (div_eq_iff (by linarith : 2+2*z ≠ 0)).mpr
      unfold z;field_simp <;>ring
    have ht : min u (1-u) = 1/(2+2*z) := by
      rw [min_eq_right (by linarith : 1-u ≤ u),←hu2]
      have hh : 2+2*z ≠ 0 := by linarith
      field_simp <;>ring
    exact aux _ _ 1 (by linarith : 0 < 2+2*z) (by linarith : 0 ≤ 1+2*z) hu2 ht
      (h i j hi hj z hz r s hr hs).2

open Filter Topology
theorem end_le (h : Checks) {i j u : ℝ} (hi : Sizes i) (hj : Sizes j) (hu : 0 < u) (hu' : u ≤ 1)
    {r s : Nat} (hr : r ≤ 2) (hs : s ≤ 2) (h1 : s = 1 → 1/2 ≤ u) :
    front i j u r + back i j u s ≤ target i j u := by
  rcases hu'.lt_or_eq with hlt|rfl
  · exact end_lt h hi hj hu hlt hr hs h1
  have hf : ContinuousAt (fun v => front i j v r) 1 := by
    unfold front
    split_ifs <;> fun_prop (disch := norm_num)
  have hb : ContinuousAt (fun v => back i j v s) 1 := by
    unfold back
    split_ifs <;> fun_prop (disch := norm_num)
  have ht : ContinuousAt (fun v => target i j v) 1 := by unfold target;fun_prop
  apply le_of_tendsto_of_tendsto ((hf.add hb).continuousWithinAt (s := Set.Iio 1)) (ht.continuousWithinAt)
  filter_upwards [Ioo_mem_nhdsLT (show (1:ℝ)/2 < 1 by norm_num)] with a ha
  exact end_lt h hi hj (by linarith [ha.1]) ha.2 hr hs (fun _ => ha.1.le)

lemma two_small (h : Checks) {i j u : ℝ} (hi : Sizes i) (hj : Sizes j) (hu : 0 < u) (hu' : u ≤ 1) :
    G i j u + u * G j i (1/u) ≤ target i j u := by
  have hf : (Values i j u).Nonempty := ⟨_,vals0 i j u⟩
  have hb : (Values j i (1/u)).Nonempty := ⟨_,vals0 j i (1/u)⟩
  rw [← le_sub_iff_add_le]
  apply csSup_le hf
  rintro _ ⟨b,hb',rfl⟩
  rw [le_sub_iff_add_le, add_comm, ←le_sub_iff_add_le,← le_div_iff₀' hu]
  apply csSup_le hb
  rintro _ ⟨c,hc,rfl⟩
  obtain ⟨a,ha,ha'⟩ := to_end hi.two hj.two hu hb'
  obtain ⟨z,hz,hz'⟩ := to_end hj.two hi.two (one_div_pos.mpr hu) hc
  obtain ⟨r,hr,he⟩ := frontChoice hi.two hj.two hu hu' ha
  obtain ⟨s,hs,h1,he'⟩ := backChoice hi.two hu hu' hz
  rw [le_div_iff₀' hu,le_sub_iff_add_le,add_comm]
  apply le_trans (add_le_add ha' (mul_le_mul_of_nonneg_left hz' hu.le))
  rw [he,he']
  exact end_le h hi hj hu hu' hr hs h1

theorem two_from_checks (h : Checks) {i j u : ℝ} (hi : Sizes i) (hj : Sizes j) (hu : 0 < u) :
    G i j u + u * G j i (1/u) ≤ target i j u := by
  rcases le_total u 1 with lt|gt
  · exact two_small h hi hj hu lt
  have ht := mul_le_mul_of_nonneg_left (two_small h hj hi (one_div_pos.mpr hu)
    (by rw [div_le_iff₀ hu];linarith)) hu.le
  rw [one_div_one_div,mul_add,←mul_assoc,mul_one_div_cancel hu.ne',one_mul,add_comm] at ht
  apply le_trans ht
  unfold target
  apply le_of_eq
  rw [mul_add,←mul_div_assoc,←mul_assoc,←mul_div_assoc,←mul_assoc,←mul_assoc,mul_one_div_cancel hu.ne']
  ring
#print axioms two_from_checks
end FKS

