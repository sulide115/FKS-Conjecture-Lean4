import Cert1
import Reduction
namespace FKS
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
theorem piece1 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z)
    (r s : Nat) (hr : r ≤ 2) (hs : s ≤ 2) :
    (s ≠ 1 → 0 ≤ gap (2) (3+X) 6 9 (2+2*Z) Z Z r s) ∧
    0 ≤ gap (2) (3+X) 6 9 (2+2*Z) (1+2*Z) 1 r s := by
  have p : 0 < (1+X+2*Y)^2 := by positivity
  interval_cases r <;> interval_cases s
  · exact ⟨fun _ => nonneg_of_mul_nonneg_left (check1000 hx hy hz) p, nonneg_of_mul_nonneg_left (check1100 hx hy hz) p⟩
  · exact ⟨fun h => (h rfl).elim, nonneg_of_mul_nonneg_left (check1101 hx hy hz) p⟩
  · exact ⟨fun _ => nonneg_of_mul_nonneg_left (check1002 hx hy hz) p, nonneg_of_mul_nonneg_left (check1102 hx hy hz) p⟩
  · exact ⟨fun _ => nonneg_of_mul_nonneg_left (check1010 hx hy hz) p, nonneg_of_mul_nonneg_left (check1110 hx hy hz) p⟩
  · exact ⟨fun h => (h rfl).elim, nonneg_of_mul_nonneg_left (check1111 hx hy hz) p⟩
  · exact ⟨fun _ => nonneg_of_mul_nonneg_left (check1012 hx hy hz) p, nonneg_of_mul_nonneg_left (check1112 hx hy hz) p⟩
  · exact ⟨fun _ => nonneg_of_mul_nonneg_left (check1020 hx hy hz) p, nonneg_of_mul_nonneg_left (check1120 hx hy hz) p⟩
  · exact ⟨fun h => (h rfl).elim, nonneg_of_mul_nonneg_left (check1121 hx hy hz) p⟩
  · exact ⟨fun _ => nonneg_of_mul_nonneg_left (check1022 hx hy hz) p, nonneg_of_mul_nonneg_left (check1122 hx hy hz) p⟩
#print axioms piece1
end FKS

