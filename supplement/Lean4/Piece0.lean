import Cert0
import Reduction
namespace FKS
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
theorem piece0 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z)
    (r s : Nat) (hr : r ≤ 2) (hs : s ≤ 2) :
    (s ≠ 1 → 0 ≤ gap (2) (2) 6 6 (2+2*Z) Z Z r s) ∧
    0 ≤ gap (2) (2) 6 6 (2+2*Z) (1+2*Z) 1 r s := by
  have p : 0 < (1+X+2*Y)^2 := by positivity
  interval_cases r <;> interval_cases s
  · exact ⟨fun _ => nonneg_of_mul_nonneg_left (check0000 hx hy hz) p, nonneg_of_mul_nonneg_left (check0100 hx hy hz) p⟩
  · exact ⟨fun h => (h rfl).elim, nonneg_of_mul_nonneg_left (check0101 hx hy hz) p⟩
  · exact ⟨fun _ => nonneg_of_mul_nonneg_left (check0002 hx hy hz) p, nonneg_of_mul_nonneg_left (check0102 hx hy hz) p⟩
  · exact ⟨fun _ => nonneg_of_mul_nonneg_left (check0010 hx hy hz) p, nonneg_of_mul_nonneg_left (check0110 hx hy hz) p⟩
  · exact ⟨fun h => (h rfl).elim, nonneg_of_mul_nonneg_left (check0111 hx hy hz) p⟩
  · exact ⟨fun _ => nonneg_of_mul_nonneg_left (check0012 hx hy hz) p, nonneg_of_mul_nonneg_left (check0112 hx hy hz) p⟩
  · exact ⟨fun _ => nonneg_of_mul_nonneg_left (check0020 hx hy hz) p, nonneg_of_mul_nonneg_left (check0120 hx hy hz) p⟩
  · exact ⟨fun h => (h rfl).elim, nonneg_of_mul_nonneg_left (check0121 hx hy hz) p⟩
  · exact ⟨fun _ => nonneg_of_mul_nonneg_left (check0022 hx hy hz) p, nonneg_of_mul_nonneg_left (check0122 hx hy hz) p⟩
#print axioms piece0
end FKS

