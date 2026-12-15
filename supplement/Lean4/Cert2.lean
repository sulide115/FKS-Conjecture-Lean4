import GapDef
open FKS
set_option maxHeartbeats 24000000
set_option maxRecDepth 14000
set_option linter.unusedVariables false
namespace FKS

theorem check2000 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X) (2) 9 6 (2+2*Z) (Z) Z 0 0 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check2000

theorem check2002 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X) (2) 9 6 (2+2*Z) (Z) Z 0 2 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check2002

theorem check2010 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X) (2) 9 6 (2+2*Z) (Z) Z 1 0 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check2010

theorem check2012 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X) (2) 9 6 (2+2*Z) (Z) Z 1 2 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check2012

theorem check2020 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X) (2) 9 6 (2+2*Z) (Z) Z 2 0 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check2020

theorem check2022 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X) (2) 9 6 (2+2*Z) (Z) Z 2 2 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check2022

theorem check2100 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X) (2) 9 6 (2+2*Z) (1+2*Z) 1 0 0 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check2100

theorem check2101 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X) (2) 9 6 (2+2*Z) (1+2*Z) 1 0 1 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check2101

theorem check2102 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X) (2) 9 6 (2+2*Z) (1+2*Z) 1 0 2 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check2102

theorem check2110 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X) (2) 9 6 (2+2*Z) (1+2*Z) 1 1 0 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check2110

theorem check2111 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X) (2) 9 6 (2+2*Z) (1+2*Z) 1 1 1 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check2111

theorem check2112 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X) (2) 9 6 (2+2*Z) (1+2*Z) 1 1 2 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check2112

theorem check2120 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X) (2) 9 6 (2+2*Z) (1+2*Z) 1 2 0 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check2120

theorem check2121 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X) (2) 9 6 (2+2*Z) (1+2*Z) 1 2 1 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check2121

theorem check2122 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X) (2) 9 6 (2+2*Z) (1+2*Z) 1 2 2 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check2122
end FKS

