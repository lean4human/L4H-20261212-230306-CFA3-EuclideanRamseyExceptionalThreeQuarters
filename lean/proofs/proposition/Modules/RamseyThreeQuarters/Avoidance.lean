import RamseyThreeQuarters.Certificate

open scoped RealInnerProductSpace

private noncomputable def isRed (q : ℝ) : Bool := decide (⌊q⌋ % (130 : ℤ) < 28)

private theorem red_iff (q : ℝ) : isRed q = true ↔ ⌊q⌋ % (130 : ℤ) < 28 := by
  simp [isRed]

private theorem blue_of_lift (q : ℝ) (j : ℤ)
    (low : 0 ≤ q - 130 * (j : ℝ)) (high : q - 130 * (j : ℝ) < 28) :
    isRed q = true := by
  have decomp : q = (q - 130 * (j : ℝ)) + ((130 * j : ℤ) : ℝ) := by push_cast; ring
  have hlo : 0 ≤ ⌊q - 130 * (j : ℝ)⌋ := Int.floor_nonneg.mpr low
  have hhi : ⌊q - 130 * (j : ℝ)⌋ < 28 := by
    exact (Int.floor_lt).mpr (by exact_mod_cast high)
  rw [red_iff]
  conv_lhs => rw [decomp, Int.floor_add_intCast]
  have hmod : (⌊q - 130 * (j : ℝ)⌋ + 130 * j) % 130 = ⌊q - 130 * (j : ℝ)⌋ := by omega
  rwa [hmod]

private theorem fractional_part_bounds (q : ℝ) :
    0 ≤ q - (⌊q⌋ : ℝ) ∧ q - (⌊q⌋ : ℝ) < 1 := by
  constructor
  · exact sub_nonneg.mpr (Int.floor_le q)
  · linarith [Int.lt_floor_add_one q]

private theorem red_triple_excluded (A B C : ℝ) (step : A - 2 * B + C = 56)
    (redA : isRed A = true) (redB : isRed B = true) (redC : isRed C = true) : False := by
  rw [red_iff] at redA redB redC
  have fa := fractional_part_bounds A
  have fb := fractional_part_bounds B
  have fc := fractional_part_bounds C
  have low : (54 : ℝ) < (⌊A⌋ : ℝ) - 2 * (⌊B⌋ : ℝ) + (⌊C⌋ : ℝ) := by linarith
  have high : (⌊A⌋ : ℝ) - 2 * (⌊B⌋ : ℝ) + (⌊C⌋ : ℝ) < 58 := by linarith
  have lowZ : (54 : ℤ) < ⌊A⌋ - 2 * ⌊B⌋ + ⌊C⌋ := by exact_mod_cast low
  have highZ : ⌊A⌋ - 2 * ⌊B⌋ + ⌊C⌋ < (58 : ℤ) := by exact_mod_cast high
  omega

private theorem range_reduce (q : ℝ) :
    0 ≤ q - 130 * (⌊q / 130⌋ : ℝ) ∧ q - 130 * (⌊q / 130⌋ : ℝ) < 130 := by
  have h := fractional_part_bounds (q / 130)
  constructor <;> linarith [h.1, h.2]

private theorem blue_progression_hits_red (b c : ℝ) :
    ∃ j : Fin 21, isRed (c + b * (j.val : ℝ) + 21 * (j.val : ℝ)^2) = true := by
  let beta := b - 130 * (⌊b / 130⌋ : ℝ)
  let gamma := c - 130 * (⌊c / 130⌋ : ℝ)
  have hb := range_reduce b
  have hc := range_reduce c
  obtain ⟨point, bound, low, high⟩ := cover_130 beta gamma
    (by norm_cast; exact hb.1) (by norm_cast; exact hb.2.le) hc.1 hc.2
  refine ⟨⟨point.1, bound⟩, ?_⟩
  let shift : ℤ := ⌊c / 130⌋ + ⌊b / 130⌋ * (point.1 : ℤ) + point.2
  have eq : c + b * (point.1 : ℝ) + 21 * (point.1 : ℝ)^2 - 130 * (shift : ℝ) =
      gamma - liftAt point beta := by
    unfold gamma beta liftAt shift
    push_cast
    ring
  apply blue_of_lift _ shift
  · rw [eq]
    exact low
  · rw [eq]
    exact high

private theorem squared_norm_progression {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a d : E) (j : ℕ) :
    28 * ‖a + j • d‖^2 =
      28 * ‖a‖^2 + (56 * ⟪a, d⟫) * (j : ℝ) + (28 * ‖d‖^2) * (j : ℝ)^2 := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_add_sq_real, norm_smul, real_inner_smul_right,
    Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg j)]
  ring

theorem ramsey_three_quarters_avoidance : euclideanRamseyAvoidance 3 21 (Real.sqrt 3 / 2) := by
  intro n hn
  refine ⟨fun x => isRed (28 * ‖x‖^2), ?_, ?_⟩
  · intro a d unit
    by_contra! allRed
    have red (j : Fin 3) : isRed (28 * ‖a + j.val • d‖^2) = true :=
      Bool.eq_true_of_ne_false (allRed j)
    apply red_triple_excluded _ _ _ ?_ (red 0) (red 1) (red 2)
    change (28 * ‖a + (0 : ℕ) • d‖^2) - 2 * (28 * ‖a + (1 : ℕ) • d‖^2) +
      (28 * ‖a + (2 : ℕ) • d‖^2) = 56
    rw [squared_norm_progression a d 0, squared_norm_progression a d 1,
      squared_norm_progression a d 2, unit]
    norm_num
    ring
  · intro a d spacing
    have sq : 28 * ‖d‖^2 = 21 := by
      rw [spacing, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    obtain ⟨j, hits⟩ := blue_progression_hits_red (56 * ⟪a, d⟫) (28 * ‖a‖^2)
    refine ⟨j, ?_⟩
    change isRed (28 * ‖a + j.val • d‖^2) = true
    rw [squared_norm_progression, sq]
    exact hits
