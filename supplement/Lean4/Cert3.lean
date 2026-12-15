import GapDef
open FKS
set_option maxHeartbeats 24000000
set_option maxRecDepth 14000
set_option linter.unusedVariables false
namespace FKS

theorem check3000 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X) (3+X+Y) 9 9 (2+2*Z) (Z) Z 0 0 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check3000

theorem check3002 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X) (3+X+Y) 9 9 (2+2*Z) (Z) Z 0 2 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check3002

theorem check3010 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X) (3+X+Y) 9 9 (2+2*Z) (Z) Z 1 0 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check3010

theorem check3012 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X) (3+X+Y) 9 9 (2+2*Z) (Z) Z 1 2 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check3012

theorem check3020 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X) (3+X+Y) 9 9 (2+2*Z) (Z) Z 2 0 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check3020

theorem check3022 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X) (3+X+Y) 9 9 (2+2*Z) (Z) Z 2 2 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check3022

theorem check3100 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X) (3+X+Y) 9 9 (2+2*Z) (1+2*Z) 1 0 0 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check3100

theorem check3101 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X) (3+X+Y) 9 9 (2+2*Z) (1+2*Z) 1 0 1 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check3101

theorem check3102 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X) (3+X+Y) 9 9 (2+2*Z) (1+2*Z) 1 0 2 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check3102

theorem check3110 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X) (3+X+Y) 9 9 (2+2*Z) (1+2*Z) 1 1 0 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check3110

theorem check3111 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X) (3+X+Y) 9 9 (2+2*Z) (1+2*Z) 1 1 1 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check3111

theorem check3112 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X) (3+X+Y) 9 9 (2+2*Z) (1+2*Z) 1 1 2 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check3112

theorem check3120 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X) (3+X+Y) 9 9 (2+2*Z) (1+2*Z) 1 2 0 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check3120

theorem check3121 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X) (3+X+Y) 9 9 (2+2*Z) (1+2*Z) 1 2 1 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check3121

theorem check3122 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X) (3+X+Y) 9 9 (2+2*Z) (1+2*Z) 1 2 2 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check3122
end FKS

