import Scalar
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace FKS

def gap (i j a b H L T : ℝ) (r s : Nat) : ℝ :=
  let p := i*i-i+1
  let q := j*j-j+1
  let M := 4*p+a*(i-1)
  let N := 4*q+b*(j-1)
  let U := a*p+M
  let V := b*q+N
  let D := H+L
  let E := 2*H+L
  let F := H+2*L
  let R := (a*i*i*q*q*H+b*j*j*p*p*L)*D*E*F
  let X := if r=0 then L*H*E*F*U*i*j*q else if r=1 then
    2*L*H*D*F*U*i*j*q-L*D*E*F*M*i*q else L*D*E*F*a*i*j*p*q
  let Y := if s=0 then L*H*E*F*V*i*j*p else if s=1 then
    2*L*H*D*E*V*i*j*p-H*D*E*F*N*j*p else (L*b*i*j*p*q+T*N*(i-2)*j*p)*D*E*F
  R-X-Y

end FKS

