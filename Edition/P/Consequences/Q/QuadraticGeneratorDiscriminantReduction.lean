/- Reading edition
Uses the fact that every irrational element generates a quadratic number field to derive
the discriminant estimate from the assumed height and denominator bounds.
-/

module
public import P.Consequences.C.CrossRatioSmallHeightCover
public import P.Consequences.N.NormalizedNumberFieldHeights
public import P.Consequences.F.FieldDiscriminantFromGeneratorHouse

@[expose] public section

noncomputable section

namespace ArithmeticResults.HyperellipticHeights

open NumberField Module Height StatementData

private theorem adjoin_irrational_eq_top_of_degree_two {K : Type} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) {y : K} (hy : ∀ q : ℚ, y ≠ q) :
    IntermediateField.adjoin ℚ ({y} : Set K) = ⊤ := by
  have : IsSimpleOrder (IntermediateField ℚ K) :=
    IntermediateField.isSimpleOrder_of_finrank_prime ℚ K (hK ▸ Nat.prime_two)
  refine (eq_bot_or_eq_top (IntermediateField.adjoin ℚ ({y} : Set K))).resolve_left fun h => ?_
  have hmem : y ∈ (⊥ : IntermediateField ℚ K) := h ▸ IntermediateField.mem_adjoin_simple_self ℚ y
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hmem
  exact hy q (by simpa using hq.symm)

theorem quadratic_discriminant_of_house_bound : DiscriminantBoundFromHouse := by
  intro hS K _ _ x hK hx
  obtain ⟨hHouseBound, D, hD, hint, hDProp⟩ := hS K x
  set H := mulHeight₁ x with hHDef
  have hH : 1 ≤ H := one_le_mulHeight₁ x
  have hy : ∀ q : ℚ, (D : K) * x ≠ q := by
    intro q hq
    refine hx (q / D) ?_
    rw [Rat.cast_div, Rat.cast_natCast, eq_div_iff (by exact_mod_cast hD.ne'), mul_comm, hq]
  have hbound : ∀ φ : K →+* ℂ, ‖φ ((D : K) * x)‖ ≤ H ^ 2 := by
    intro φ
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, sq]
    exact mul_le_mul hDProp ((norm_embedding_le_house x φ).trans hHouseBound) (norm_nonneg _)
      (by linarith)
  have hdisc := log_discr_le_of_generator_house K _ (H ^ 2) (one_le_pow₀ hH) hint
    (adjoin_irrational_eq_top_of_degree_two hK hy) hbound
  have hLogHLe : Real.log H = 2 * ht x := by
    rw [hHDef, mul_height_eq_exp_finrank_mul_ht, hK, Real.log_exp]
    norm_num
  have hLogTwoH2 : Real.log (2 * H ^ 2) = Real.log 2 + 2 * Real.log H := by
    rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]
    norm_num
  rw [hK, hLogTwoH2, hLogHLe, show ((2 : ℕ) : ℝ) * ((2 : ℕ) - 1) = 2 by norm_num] at hdisc
  linarith [Real.log_two_lt_d9]

end ArithmeticResults.HyperellipticHeights
