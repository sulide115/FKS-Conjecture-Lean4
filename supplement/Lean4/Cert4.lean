import GapDef
open FKS
set_option maxHeartbeats 24000000
set_option maxRecDepth 14000
set_option linter.unusedVariables false
namespace FKS

theorem check4000 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X+Y) (3+X) 9 9 (2+2*Z) (Z) Z 0 0 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check4000

theorem check4002 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X+Y) (3+X) 9 9 (2+2*Z) (Z) Z 0 2 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check4002

theorem check4010 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X+Y) (3+X) 9 9 (2+2*Z) (Z) Z 1 0 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check4010

theorem check4012 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X+Y) (3+X) 9 9 (2+2*Z) (Z) Z 1 2 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check4012

theorem check4020 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X+Y) (3+X) 9 9 (2+2*Z) (Z) Z 2 0 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check4020

theorem check4022 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X+Y) (3+X) 9 9 (2+2*Z) (Z) Z 2 2 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check4022

theorem check4100 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X+Y) (3+X) 9 9 (2+2*Z) (1+2*Z) 1 0 0 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check4100

theorem check4101 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X+Y) (3+X) 9 9 (2+2*Z) (1+2*Z) 1 0 1 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check4101

theorem check4102 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X+Y) (3+X) 9 9 (2+2*Z) (1+2*Z) 1 0 2 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check4102

theorem check4110 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X+Y) (3+X) 9 9 (2+2*Z) (1+2*Z) 1 1 0 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check4110

theorem check4111 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X+Y) (3+X) 9 9 (2+2*Z) (1+2*Z) 1 1 1 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check4111

theorem check4112 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X+Y) (3+X) 9 9 (2+2*Z) (1+2*Z) 1 1 2 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check4112

theorem check4120 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X+Y) (3+X) 9 9 (2+2*Z) (1+2*Z) 1 2 0 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check4120

theorem check4121 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X+Y) (3+X) 9 9 (2+2*Z) (1+2*Z) 1 2 1 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check4121

theorem check4122 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
  0 ≤ gap (3+X+Y) (3+X) 9 9 (2+2*Z) (1+2*Z) 1 2 2 * (1+X+2*Y)^2 := by
  norm_num [gap] <;> ring_nf <;> positivity
#print axioms check4122
end FKS

