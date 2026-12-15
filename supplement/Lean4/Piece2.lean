import Cert2
import Reduction
namespace FKS
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
theorem piece2 {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z)
    (r s : Nat) (hr : r ≤ 2) (hs : s ≤ 2) :
    (s ≠ 1 → 0 ≤ gap (3+X) (2) 9 6 (2+2*Z) Z Z r s) ∧
    0 ≤ gap (3+X) (2) 9 6 (2+2*Z) (1+2*Z) 1 r s := by
  have p : 0 < (1+X+2*Y)^2 := by positivity
  interval_cases r <;> interval_cases s
  · exact ⟨fun _ => nonneg_of_mul_nonneg_left (check2000 hx hy hz) p, nonneg_of_mul_nonneg_left (check2100 hx hy hz) p⟩
  · exact ⟨fun h => (h rfl).elim, nonneg_of_mul_nonneg_left (check2101 hx hy hz) p⟩
  · exact ⟨fun _ => nonneg_of_mul_nonneg_left (check2002 hx hy hz) p, nonneg_of_mul_nonneg_left (check2102 hx hy hz) p⟩
  · exact ⟨fun _ => nonneg_of_mul_nonneg_left (check2010 hx hy hz) p, nonneg_of_mul_nonneg_left (check2110 hx hy hz) p⟩
  · exact ⟨fun h => (h rfl).elim, nonneg_of_mul_nonneg_left (check2111 hx hy hz) p⟩
  · exact ⟨fun _ => nonneg_of_mul_nonneg_left (check2012 hx hy hz) p, nonneg_of_mul_nonneg_left (check2112 hx hy hz) p⟩
  · exact ⟨fun _ => nonneg_of_mul_nonneg_left (check2020 hx hy hz) p, nonneg_of_mul_nonneg_left (check2120 hx hy hz) p⟩
  · exact ⟨fun h => (h rfl).elim, nonneg_of_mul_nonneg_left (check2121 hx hy hz) p⟩
  · exact ⟨fun _ => nonneg_of_mul_nonneg_left (check2022 hx hy hz) p, nonneg_of_mul_nonneg_left (check2122 hx hy hz) p⟩
#print axioms piece2
end FKS

