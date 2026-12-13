import Target

abbrev CircleLift := ℕ × ℤ

def liftAt {K : Type*} [Ring K] (point : CircleLift) (beta : K) : K :=
  -21 * (point.1 : K)^2 - beta * (point.1 : K) + 130 * (point.2 : K)

def chainValid (beta : ℚ) (first : CircleLift) : List CircleLift → Prop
  | [] => first = (0, 1)
  | next :: rest => next.1 < 21 ∧
    liftAt next beta - liftAt first beta ≤ 28 ∧ chainValid beta next rest

private theorem step_between (lo hi : ℚ) (prev next : CircleLift) (beta : ℝ)
    (blo : (lo : ℝ) ≤ beta) (bhi : beta ≤ (hi : ℝ))
    (left : liftAt next lo - liftAt prev lo ≤ 28)
    (right : liftAt next hi - liftAt prev hi ≤ 28) :
    liftAt next beta - liftAt prev beta ≤ 28 := by
  have l : liftAt next (lo : ℝ) - liftAt prev (lo : ℝ) ≤ 28 := by
    unfold liftAt at left ⊢
    exact_mod_cast left
  have h : liftAt next (hi : ℝ) - liftAt prev (hi : ℝ) ≤ 28 := by
    unfold liftAt at right ⊢
    exact_mod_cast right
  unfold liftAt at *
  by_cases slope : (next.1 : ℝ) ≤ (prev.1 : ℝ)
  · nlinarith [mul_nonneg (sub_nonneg.mpr bhi) (sub_nonneg.mpr slope)]
  · have slope' : (prev.1 : ℝ) ≤ (next.1 : ℝ) := le_of_not_ge slope
    nlinarith [mul_nonneg (sub_nonneg.mpr blo) (sub_nonneg.mpr slope')]

private theorem chain_crossing (lo hi : ℚ) (beta gamma : ℝ)
    (blo : (lo : ℝ) ≤ beta) (bhi : beta ≤ (hi : ℝ)) (gamma_hi : gamma < 130)
    (chain : List CircleLift) (first : CircleLift)
    (first_small : first.1 < 21) (first_le : liftAt first beta ≤ gamma)
    (valid_lo : chainValid lo first chain) (valid_hi : chainValid hi first chain) :
    ∃ point : CircleLift, point.1 < 21 ∧
      0 ≤ gamma - liftAt point beta ∧ gamma - liftAt point beta < 28 := by
  induction chain generalizing first with
  | nil =>
    change first = (0, 1) at valid_lo
    subst first
    have impossible : (130 : ℝ) ≤ gamma := by simpa [liftAt] using first_le
    exact (not_le_of_gt gamma_hi impossible).elim
  | cons next rest ih =>
    obtain ⟨small, left, valid_lo⟩ := valid_lo
    obtain ⟨_, right, valid_hi⟩ := valid_hi
    by_cases reach : liftAt next beta ≤ gamma
    · exact ih next small reach valid_lo valid_hi
    · have step := step_between lo hi first next beta blo bhi left right
      exact ⟨first, first_small, sub_nonneg.mpr first_le, by linarith⟩

def CircleCovered (lo hi : ℚ) : Prop :=
  ∀ beta gamma : ℝ, (lo : ℝ) ≤ beta → beta ≤ (hi : ℝ) → 0 ≤ gamma → gamma < 130 →
    ∃ point : CircleLift, point.1 < 21 ∧
      0 ≤ gamma - liftAt point beta ∧ gamma - liftAt point beta < 28

theorem circleCovered_of_chain (lo hi : ℚ) (chain : List CircleLift)
    (valid_lo : chainValid lo (0, 0) chain) (valid_hi : chainValid hi (0, 0) chain) :
    CircleCovered lo hi := by
  intro beta gamma blo bhi g0 g130
  exact chain_crossing lo hi beta gamma blo bhi g130 chain (0, 0) (by decide)
    (by simpa [liftAt] using g0) valid_lo valid_hi

theorem circleCovered_join {a b c : ℚ} (ab : CircleCovered a b) (bc : CircleCovered b c) :
    CircleCovered a c := by
  intro beta gamma ha hc g0 g130
  by_cases above : beta ≤ (b : ℝ)
  · exact ab beta gamma ha above g0 g130
  · exact bc beta gamma (le_of_lt (lt_of_not_ge above)) hc g0 g130
