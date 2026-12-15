import GapDef
open FKS
set_option maxHeartbeats 24000000
set_option maxRecDepth 14000
set_option linter.unusedVariables false
namespace FKS

theorem check0000 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (2) (2) 6 6 (2+2*Z) (Z) Z 0 0 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check0000

theorem check0002 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (2) (2) 6 6 (2+2*Z) (Z) Z 0 2 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check0002

theorem check0010 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (2) (2) 6 6 (2+2*Z) (Z) Z 1 0 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check0010

theorem check0012 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (2) (2) 6 6 (2+2*Z) (Z) Z 1 2 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check0012

theorem check0020 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (2) (2) 6 6 (2+2*Z) (Z) Z 2 0 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check0020

theorem check0022 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (2) (2) 6 6 (2+2*Z) (Z) Z 2 2 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check0022

theorem check0100 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (2) (2) 6 6 (2+2*Z) (1+2*Z) 1 0 0 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check0100

theorem check0101 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (2) (2) 6 6 (2+2*Z) (1+2*Z) 1 0 1 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check0101

theorem check0102 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (2) (2) 6 6 (2+2*Z) (1+2*Z) 1 0 2 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check0102

theorem check0110 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (2) (2) 6 6 (2+2*Z) (1+2*Z) 1 1 0 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check0110

theorem check0111 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (2) (2) 6 6 (2+2*Z) (1+2*Z) 1 1 1 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check0111

theorem check0112 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (2) (2) 6 6 (2+2*Z) (1+2*Z) 1 1 2 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check0112

theorem check0120 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (2) (2) 6 6 (2+2*Z) (1+2*Z) 1 2 0 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check0120

theorem check0121 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (2) (2) 6 6 (2+2*Z) (1+2*Z) 1 2 1 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check0121

theorem check0122 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (2) (2) 6 6 (2+2*Z) (1+2*Z) 1 2 2 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check0122
end FKS

