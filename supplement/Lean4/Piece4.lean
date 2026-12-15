import Cert4
import Reduction
namespace FKS
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
theorem piece4 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z)
    (r s : Nat) (hr : r ≤ 2) (hs : s ≤ 2) :
    (s ≠ 1 → 0 ≤ gap (3+X+Y) (3+X) 9 9 (2+2*Z) Z Z r s) ∧
    0 ≤ gap (3+X+Y) (3+X) 9 9 (2+2*Z) (1+2*Z) 1 r s := by
  have p : 0 < (1+X+2*Y)^2 := by positivity
  interval_cases r <;> interval_cases s
  · exact ⟨fun _ => nonneg_of_mul_nonneg_left (check4000 hx hy hz) p, nonneg_of_mul_nonneg_left (check4100 hx hy hz) p⟩
  · exact ⟨fun h => (h rfl).elim, nonneg_of_mul_nonneg_left (check4101 hx hy hz) p⟩
  · exact ⟨fun _ => nonneg_of_mul_nonneg_left (check4002 hx hy hz) p, nonneg_of_mul_nonneg_left (check4102 hx hy hz) p⟩
  · exact ⟨fun _ => nonneg_of_mul_nonneg_left (check4010 hx hy hz) p, nonneg_of_mul_nonneg_left (check4110 hx hy hz) p⟩
  · exact ⟨fun h => (h rfl).elim, nonneg_of_mul_nonneg_left (check4111 hx hy hz) p⟩
  · exact ⟨fun _ => nonneg_of_mul_nonneg_left (check4012 hx hy hz) p, nonneg_of_mul_nonneg_left (check4112 hx hy hz) p⟩
  · exact ⟨fun _ => nonneg_of_mul_nonneg_left (check4020 hx hy hz) p, nonneg_of_mul_nonneg_left (check4120 hx hy hz) p⟩
  · exact ⟨fun h => (h rfl).elim, nonneg_of_mul_nonneg_left (check4121 hx hy hz) p⟩
  · exact ⟨fun _ => nonneg_of_mul_nonneg_left (check4022 hx hy hz) p, nonneg_of_mul_nonneg_left (check4122 hx hy hz) p⟩
#print axioms piece4
end FKS

