import Cert3
import Reduction
namespace FKS
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
theorem piece3 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z)
    (r s : Nat) (hr : r ≤ 2) (hs : s ≤ 2) :
    (s ≠ 1 → 0 ≤ gap (3+X) (3+X+Y) 9 9 (2+2*Z) Z Z r s) ∧
    0 ≤ gap (3+X) (3+X+Y) 9 9 (2+2*Z) (1+2*Z) 1 r s := by
  have p : 0 < (1+X+2*Y)^2 := by positivity
  interval_cases r <;> interval_cases s
  · exact ⟨fun _ => nonneg_of_mul_nonneg_left (check3000 hx hy hz) p, nonneg_of_mul_nonneg_left (check3100 hx hy hz) p⟩
  · exact ⟨fun h => (h rfl).elim, nonneg_of_mul_nonneg_left (check3101 hx hy hz) p⟩
  · exact ⟨fun _ => nonneg_of_mul_nonneg_left (check3002 hx hy hz) p, nonneg_of_mul_nonneg_left (check3102 hx hy hz) p⟩
  · exact ⟨fun _ => nonneg_of_mul_nonneg_left (check3010 hx hy hz) p, nonneg_of_mul_nonneg_left (check3110 hx hy hz) p⟩
  · exact ⟨fun h => (h rfl).elim, nonneg_of_mul_nonneg_left (check3111 hx hy hz) p⟩
  · exact ⟨fun _ => nonneg_of_mul_nonneg_left (check3012 hx hy hz) p, nonneg_of_mul_nonneg_left (check3112 hx hy hz) p⟩
  · exact ⟨fun _ => nonneg_of_mul_nonneg_left (check3020 hx hy hz) p, nonneg_of_mul_nonneg_left (check3120 hx hy hz) p⟩
  · exact ⟨fun h => (h rfl).elim, nonneg_of_mul_nonneg_left (check3121 hx hy hz) p⟩
  · exact ⟨fun _ => nonneg_of_mul_nonneg_left (check3022 hx hy hz) p, nonneg_of_mul_nonneg_left (check3122 hx hy hz) p⟩
#print axioms piece3
end FKS

