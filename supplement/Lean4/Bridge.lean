import Curve
import GapDef
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace FKS

def front (i j u : ℝ) (r : Nat) :=
  if r=0 then u*(C i + m i)/(1+u)
  else if r=1 then 2*u*(C i+m i)/(2+u)-u*m i/j
  else u*C i
def back (i j u : ℝ) (s : Nat) :=
  if s=0 then u*(C j + m j)/(1+u)
  else if s=1 then 2*u*(C j+m j)/(1+2*u)-m j/i
  else u*C j + m j*(1-2/i)*min u (1-u)
def target (i j u : ℝ) := C i*c j/c i + u*C j*c i/c j
def Sizes (i : ℝ) : Prop := i = 2 ∨ 3 ≤ i
lemma Sizes.two {i : ℝ} (h : Sizes i) : 2 ≤ i := by rcases h with h|h <;> linarith
lemma frontChoice {i j u a : ℝ} (hi : 2 ≤ i) (hj : 2 ≤ j) (hu : 0 < u) (hu' : u ≤ 1)
    (ha : endpoint u a) : ∃ r : Nat, r ≤ 2 ∧ curve i j u a = front i j u r := by
  rcases ha with rfl|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,he⟩
  · refine ⟨0,by decide,?_⟩
    norm_num [curve,alpha,front]; ring
  · refine ⟨1,by decide,?_⟩
    rw [curve,alphaHalf hj]
    have hj' : 0 < j := by linarith
    have hz : 1+u-u*(1/2)=(2+u)/2 := by ring
    rw [hz]; norm_num [front];field_simp <;> ring
  · refine ⟨2,by decide,?_⟩
    rw [curve,alphaHi hj (by norm_num)]
    norm_num [front] <;> ring
  · have h := le_antisymm hu' he
    subst u
    exact ⟨2,by decide,by norm_num [curve,alpha,front] <;> ring⟩

lemma backChoice {i j u a : ℝ} (hi : 2 ≤ i) (hu : 0 < u) (hu' : u ≤ 1)
    (ha : endpoint (1/u) a) :
    ∃ s : Nat, s ≤ 2 ∧ (s = 1 → 1/2 ≤ u) ∧ u*curve j i (1/u) a = back i j u s := by
  have H (b : ℝ) : u*curve j i (1/u) b =
      (C j+m j)/(1+1/u-1/u*b)-m j*alpha i b := by
    rw [curve,← mul_assoc,mul_one_div_cancel hu.ne',one_mul]
  rcases ha with rfl|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,_⟩
  · refine ⟨0,by decide,by simp,?_⟩
    rw [H];norm_num [alpha,back]
    rw [show 1+u⁻¹=(1+u)/u by field_simp <;> ring]; field_simp <;>ring
  · refine ⟨1,by decide,fun _ => by linarith [(div_le_iff₀ hu).mp h],?_⟩
    have hi' : 0 < i := by linarith
    rw [H,alphaHalf hi,show 1+1/u-1/u*(1/2)=(1+2*u)/(2*u) by field_simp <;>ring]
    norm_num [back]; field_simp <;>ring_nf <;> simp
  · have he : u = 1 := by linarith [(div_le_iff₀ hu).mp h]
    subst u
    exact ⟨2,by decide,by simp,by norm_num [curve,alpha,back] <;> ring⟩
  · refine ⟨2,by decide,by simp,?_⟩
    rw [H,one_div_one_div,show 1+1/u-1/u*u=1/u by field_simp <;>ring]
    have hi' : 0 < i := by linarith
    by_cases hb : u ≤ 1/2
    · rw [alpha,if_pos hb,back,if_neg (by decide),if_neg (by decide),
        min_eq_left (by linarith : u ≤ 1-u)]
      field_simp <;> ring
    · rw [alphaHi hi (by linarith),back,if_neg (by decide),if_neg (by decide),
        min_eq_right (by linarith : 1-u ≤ u)]
      field_simp <;>ring

def scale (i j H L : ℝ) := 4*i*j*Q i*Q j*H*(H+L)*(2*H+L)*(H+2*L)
lemma scalePos {i j H L : ℝ} (hi : 0 < i) (hj : 0 < j) (hh : 0 < H) (hl : 0 ≤ L) :
    0 < scale i j H L := by
  have h1 := Qpos i;have h2 := Qpos j
  unfold scale;positivity

lemma scaleGap {i j H L T : ℝ} (hi : 0 < i) (hj : 0 < j)
    (hh : 0 < H) (hl : 0 ≤ L) (ht : min (L/H) (1-L/H) = T/H) (r s : Nat) :
    gap i j (4*C i) (4*C j) H L T r s =
      scale i j H L * (target i j (L/H) - front i j (L/H) r - back i j (L/H) s) := by
  have hp := Qpos i
  have hq := Qpos j
  have hK : 1+L/H=(H+L)/H := by field_simp
  have hD : 2+L/H=(2*H+L)/H := by field_simp
  have hF : 1+2*(L/H)=(H+2*L)/H := by field_simp
  let a := 4*C i
  let b := 4*C j
  let p := Q i
  let q := Q j
  let D := H+L
  let E := 2*H+L
  let F := H+2*L
  let M := 4*p+a*(i-1)
  let N := 4*q+b*(j-1)
  let U := a*p+M
  let V := b*q+N
  have hr : scale i j H L * target i j (L/H) = (a*i*i*q*q*H+b*j*j*p*p*L)*D*E*F := by
    unfold scale target c a b p q D E F
    field_simp <;> ring
  have hx : scale i j H L * front i j (L/H) r =
      if r=0 then L*H*E*F*U*i*j*q else if r=1 then
      2*L*H*D*F*U*i*j*q-L*D*E*F*M*i*q else L*D*E*F*a*i*j*p*q := by
    unfold scale front U M m A p q D E F a
    rw [hK,hD]
    split_ifs <;> field_simp <;> ring
  have hy : scale i j H L * back i j (L/H) s =
      if s=0 then L*H*E*F*V*i*j*p else if s=1 then
      2*L*H*D*E*V*i*j*p-H*D*E*F*N*j*p else (L*b*i*j*p*q+T*N*(i-2)*j*p)*D*E*F := by
    unfold scale back V N m A p q D E F b
    rw [hK,hF,ht]
    split_ifs <;> field_simp <;> ring
  rw [mul_sub,mul_sub,hr,hx,hy]
  simp only [gap,U,V,M,N,D,E,F,a,b,p,q,Q,sq]
end FKS

