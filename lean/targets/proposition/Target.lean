import Mathlib

def euclideanRamseyAvoidance (redLength blueLength : ℕ) (blueSpacing : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n →
    ∃ color : EuclideanSpace ℝ (Fin n) → Bool,
      (∀ a d, ‖d‖ = 1 → ∃ j : Fin redLength, color (a + j.val • d) = false) ∧
      (∀ a d, ‖d‖ = blueSpacing → ∃ j : Fin blueLength, color (a + j.val • d) = true)

def ramseyExceptionalThreeQuarters : Prop := euclideanRamseyAvoidance 3 21 (Real.sqrt 3 / 2)

def wishpool_target_prop : Prop :=
  ramseyExceptionalThreeQuarters
