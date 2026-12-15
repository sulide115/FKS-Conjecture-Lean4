import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace FKS

def Q (k : ℝ) := k^2-k+1
def c (k : ℝ) := Q k / k
def A (k : ℝ) := (k-1)/Q k
def C (k : ℝ) : ℝ := if k = 2 then 3/2 else 9/4
def m (k : ℝ) := 1+C k*A k
def disc (k : ℝ) := c k / Real.sqrt (C k)
def lval (k : ℝ) := m k / Real.sqrt (C k)
def d := Real.sqrt (3/2)

lemma Qpos (k : ℝ) : 0 < Q k := by
  unfold Q
  nlinarith [sq_nonneg (k - 1/2)]
lemma cpos {k : ℝ} (h : 0 < k) : 0 < c k := div_pos (Qpos k) h
lemma Cpos (k : ℝ) : 0 < C k := by unfold C; split <;> norm_num
lemma dpos : 0 < d := by unfold d; positivity
lemma dsq : d^2 = 3/2 := Real.sq_sqrt (by norm_num)
lemma Amon {k j : ℝ} (hk : 2 ≤ k) (hj : k ≤ j) : A j ≤ A k := by
  apply (div_le_div_iff₀ (Qpos j) (Qpos k)).mpr
  unfold Q
  have h : 0 ≤ j*k-j-k := by nlinarith [mul_nonneg (sub_nonneg.mpr (show 2 ≤ j by linarith)) (sub_nonneg.mpr hk)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hj) h]
lemma Ale {k : ℝ} (hk : 3 ≤ k) : A k ≤ 2/7 := by
  convert Amon (k := 3) (by norm_num) hk using 1
  norm_num [A,Q]
lemma divc {k : ℝ} (_hk : 0 < k) : k / c k = 1 + A k := by
  unfold c A
  have hq := Qpos k
  field_simp
  unfold Q
  ring
lemma lc2 : lval 2 = d ∧ disc 2 = d := by
  have hh : 3/2/d = d := by
    apply (div_eq_iff dpos.ne').mpr
    nlinarith [dsq]
  have hc : C 2 = 3/2 := by simp [C]
  have hm : m 2 = 3/2 := by norm_num [m,hc,A,Q]
  have hk : c 2 = 3/2 := by norm_num [c,Q]
  unfold lval disc
  rw [hc,hm,hk]
  exact ⟨hh,hh⟩
lemma sqrtC {k : ℝ} (hk : 3 ≤ k) : Real.sqrt (C k) = 3/2 := by
  have : k ≠ 2 := by linarith
  rw [C, if_neg this]
  exact (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0:ℝ) < 3/2)).mpr (by norm_num)
lemma lc3 {k : ℝ} (hk : 3 ≤ k) :
    lval k = 2/3 + 3/2*A k ∧ 14/9 ≤ disc k := by
  have : k ≠ 2 := by linarith
  unfold lval disc
  rw [sqrtC hk, m,C,if_neg this]
  constructor
  · ring
  · unfold c Q
    have hkp : 0 < k := by linarith
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<3/2)).mpr
    apply (le_div_iff₀ hkp).mpr
    nlinarith [mul_nonneg (show 0 ≤ k-3 by linarith) (show 0 ≤ 3*k-1 by linarith)]

/-- Page 6, Cauchy bound (9) implies (10). -/
lemma point_bound {p U b : ℝ} (hb : 0 ≤ b)
    (hc : (p*(1-p)+U)^2 ≤ U*(1+b-p^2)) :
    (1-p)*(3*p-1) ≤ b := by
  have h : (2*p*(1-p))^2 ≤ ((1-p)^2+b)^2 := by
    nlinarith [sq_nonneg ((1-p)^2+b-2*U)]
  have hh : 2*p*(1-p) ≤ (1-p)^2+b := by
    by_contra! ht
    nlinarith [mul_pos (sub_pos.mpr ht) (show 0 < 2*p*(1-p)+((1-p)^2+b) by nlinarith [sq_nonneg (1-p)])]
  linarith

/-- The contradiction at the constrained minimum in (11). -/
lemma point_contradiction {p U b s k : ℝ}
    (hk : 3 ≤ k) (hp : 0 < p) (hp' : p < 2/3)
    (hc : (p*(1-p)+U)^2 ≤ U*(1+b-p^2)) (hu : 0 ≤ U)
    (hb : b ≤ s) (hs : s < A k) (hU : U ≤ p*s)
    (he : 1+s ≤ k*p) : False := by
  have h1 : 0 < 1-p := by linarith
  have h2 : 0 < U := by
    by_contra! h
    rw [le_antisymm h hu] at hc
    nlinarith [sq_pos_of_pos (mul_pos hp h1)]
  have sp : 0 < s := pos_of_mul_pos_right (lt_of_lt_of_le h2 hU) hp.le
  have sl : s < 1-p := by linarith [Ale hk]
  have hc' : p*(1+s-p)^2 ≤ s*(1+s-p^2) := by
    have hm : 0 ≤ (p*s-U)*(p*(1-p)^2-U*s) := by
      apply mul_nonneg (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right hU sp.le,
        mul_le_mul_of_nonneg_left (show s^2 ≤ (1-p)^2 by nlinarith) hp.le]
    apply le_of_mul_le_mul_left _ h2
    nlinarith only [hm, mul_le_mul_of_nonneg_left hc sp.le,
      mul_nonneg (sub_nonneg.mpr hb) (mul_pos sp h2).le]
  have hq : p^2-(1+s)*p+(1+s)*s ≥ 0 := by
    apply nonneg_of_mul_nonneg_right _ h1
    nlinarith only [hc']
  have ht := (lt_div_iff₀ (Qpos k)).mp hs
  have hneg : (1+s)*Q k - k^2 < 0 := by unfold Q at *; linarith
  have hx : 0 ≤ (k*p-(1+s))*((1+s)*(k-1)-k*p) := by
    apply mul_nonneg (by linarith)
    nlinarith [mul_nonneg (show 0 ≤ k-3 by linarith) (show 0 ≤ 2/3-p by linarith)]
  have ht' := mul_neg_of_pos_of_neg (show 0 < 1+s by linarith) hneg
  unfold Q at ht'
  nlinarith only [hx,ht',mul_nonneg (sq_nonneg k) hq]

/-- Final three scalar comparisons of Section 7. -/
lemma high {p T L b : ℝ} (hp : 2/3 ≤ p) (hp' : p ≤ 1)
    (hl : L ≤ d) (ht : d*p ≤ T) (hb : (1-p)*(3*p-1) ≤ b) : T*L-T^2 ≤ b := by
  have hd := dpos
  have t0 : 0 ≤ T := by nlinarith
  have h : T*L-T^2 ≤ d^2*p*(1-p) := by
    nlinarith [mul_nonneg (show 0 ≤ T-d*p by linarith) (show 0 ≤ T+d*p-d by nlinarith)]
  rw [dsq] at h
  nlinarith [mul_nonneg (show 0 ≤ p-2/3 by linarith) (show 0 ≤ 1-p by linarith)]
lemma big {T L b a : ℝ} (ha : a ≤ b) (ha' : 0 ≤ a)
    (hL : L = 2/3+3/2*a) (hl : L ≤ 23/21)
    (hs : 1+b ≤ T*(3/2)*(1+a)) : T*L-T^2 ≤ b := by
  have ht : 2/3 ≤ T := by nlinarith
  nlinarith [mul_nonneg (show 0 ≤ T-2/3 by linarith) (show 0 ≤ T+2/3-L by linarith)]
lemma pair_case {T L b p : ℝ} (hp : 1/2 ≤ p) (hp' : p ≤ 2/3)
    (hl : L ≤ p*d+(1-p)*(23/21)) (ht : d*p ≤ T)
    (hb : 6*p^2-8*p+3 ≤ b) : T*L-T^2 ≤ b := by
  have hd := dpos
  have hd' : d < 5/4 := by nlinarith [dsq]
  have hl' : L ≤ d := by nlinarith [dsq,mul_nonneg (show 0 ≤ 1-p by linarith) (show 0 ≤ d-23/21 by nlinarith [dsq])]
  have hp0 : 0 ≤ p*(1-p) := by nlinarith
  have h : T*L-T^2 ≤ d*(23/21)*(p*(1-p)) := by
    nlinarith only [mul_nonneg (show 0 ≤ T-d*p by linarith) (show 0 ≤ T+d*p-L by nlinarith),
      mul_le_mul_of_nonneg_left hl (mul_nonneg hd.le (show 0 ≤ p by linarith))]
  nlinarith [mul_le_mul_of_nonneg_right (show d*(23/21) ≤ 7/5 by linarith) hp0,
    sq_nonneg (p-47/74)]
end FKS
