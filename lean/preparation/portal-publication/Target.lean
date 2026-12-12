import Mathlib

def wishpool_target_prop : Prop :=
  let entryBound : ℝ := 1 / Real.sqrt 5
  (∃ M : Matrix (Fin 6) (Fin 6) ℝ,
    M * M.transpose = 1 ∧ ∀ i j : Fin 6, |M i j| ≤ entryBound) ∧
  (∀ M : Matrix (Fin 6) (Fin 6) ℝ,
    M * M.transpose = 1 → ∃ i j : Fin 6, entryBound ≤ |M i j|)
