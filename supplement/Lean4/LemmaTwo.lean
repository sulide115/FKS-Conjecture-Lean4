import Piece0
import Piece1
import Piece2
import Piece3
import Piece4
namespace FKS
lemma Ctwo : 4*C 2 = 6 := by norm_num [C]
lemma Cbig {i : ℝ} (hi : 3 ≤ i) : 4*C i = 9 := by
  rw [C,if_neg (show i ≠ 2 by linarith)];norm_num

theorem checks : Checks := by
  intro i j hi hj Z hz r s hr hs
  rcases hi with rfl|hi <;> rcases hj with rfl|hj
  · rw [Ctwo]
    exact piece0 (X:=0) (Y:=0) le_rfl le_rfl hz r s hr hs
  · rw [Ctwo,Cbig hj]
    have g := piece1 (Y:=0) (show 0 ≤ j-3 by linarith) le_rfl hz r s hr hs
    rw [show 3+(j-3) = j by ring] at g
    exact g
  · rw [Cbig hi,Ctwo]
    have g := piece2 (Y:=0) (show 0 ≤ i-3 by linarith) le_rfl hz r s hr hs
    rw [show 3+(i-3) = i by ring] at g
    exact g
  · rw [Cbig hi,Cbig hj]
    rcases le_total i j with h|h
    · have g := piece3 (show 0 ≤ i-3 by linarith) (sub_nonneg.mpr h) hz r s hr hs
      rw [show 3+(i-3) = i by ring,show i+(j-i) = j by ring] at g
      exact g
    · have g := piece4 (show 0 ≤ j-3 by linarith) (sub_nonneg.mpr h) hz r s hr hs
      rw [show 3+(j-3) = j by ring,show j+(i-j) = i by ring] at g
      exact g
theorem lemma_two {i j u : ℝ} (hi : Sizes i) (hj : Sizes j) (hu : 0 < u) :
    G i j u + u * G j i (1/u) ≤ target i j u := two_from_checks checks hi hj hu
#print axioms lemma_two
end FKS

