import GapDef
open FKS
set_option maxHeartbeats 24000000
set_option maxRecDepth 14000
set_option linter.unusedVariables false
namespace FKS

theorem check1000 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (2) (3+X) 6 9 (2+2*Z) (Z) Z 0 0 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check1000

theorem check1002 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (2) (3+X) 6 9 (2+2*Z) (Z) Z 0 2 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check1002

theorem check1010 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (2) (3+X) 6 9 (2+2*Z) (Z) Z 1 0 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check1010

theorem check1012 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (2) (3+X) 6 9 (2+2*Z) (Z) Z 1 2 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check1012

theorem check1020 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (2) (3+X) 6 9 (2+2*Z) (Z) Z 2 0 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check1020

theorem check1022 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (2) (3+X) 6 9 (2+2*Z) (Z) Z 2 2 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check1022

theorem check1100 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (2) (3+X) 6 9 (2+2*Z) (1+2*Z) 1 0 0 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check1100

theorem check1101 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (2) (3+X) 6 9 (2+2*Z) (1+2*Z) 1 0 1 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check1101

theorem check1102 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (2) (3+X) 6 9 (2+2*Z) (1+2*Z) 1 0 2 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check1102

theorem check1110 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (2) (3+X) 6 9 (2+2*Z) (1+2*Z) 1 1 0 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check1110

theorem check1111 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (2) (3+X) 6 9 (2+2*Z) (1+2*Z) 1 1 1 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check1111

theorem check1112 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (2) (3+X) 6 9 (2+2*Z) (1+2*Z) 1 1 2 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check1112

theorem check1120 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (2) (3+X) 6 9 (2+2*Z) (1+2*Z) 1 2 0 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check1120

theorem check1121 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (2) (3+X) 6 9 (2+2*Z) (1+2*Z) 1 2 1 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check1121

theorem check1122 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (2) (3+X) 6 9 (2+2*Z) (1+2*Z) 1 2 2 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check1122
end FKS

