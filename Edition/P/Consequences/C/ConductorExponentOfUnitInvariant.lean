/- Reading edition
Shows that an integral Weierstrass model with nonzero discriminant has conductor exponent
at most one if either Δ or c4 is a local unit.
-/

module

public import P.Consequences.E.EllipticImageReductionStatements

@[expose] public section

namespace ArithmeticResults.EllipticArithmetic

open StatementData IsDedekindDomain NumberField WeierstrassCurve

variable {F : Type} [Field F] [NumberField F]

private lemma min_disc_ord_zero_of_unit_delta {v : HeightOneSpectrum (𝓞 F)} {W : WeierstrassCurve F}
    (hint : IntegralAt2 v W) (h : v.valuation F W.Δ = 1) : minDiscOrd2 v W = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, hint⟩, by
    simp only [DivAt2, h, not_le, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega⟩)

private lemma not_div_at_iff_lt_log_valuation {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) (n : ℕ) :
    ¬ DivAt2 v x n ↔ -(n : ℤ) < WithZero.log (v.valuation F x) := by
  rw [DivAt2, not_le, WithZero.lt_log_iff_exp_lt ((Valuation.ne_zero_iff _).2 hx)]

private lemma min_disc_ord_candidates_nonempty {v : HeightOneSpectrum (𝓞 F)} {W : WeierstrassCurve F}
    (hΔ : W.Δ ≠ 0) (hint : IntegralAt2 v W) :
    {n : ℕ | ∃ W', IsModelAt2 v W W' ∧ ¬ DivAt2 v W'.Δ (n + 1)}.Nonempty := by
  refine ⟨(-WithZero.log (v.valuation F W.Δ)).toNat, W, ⟨⟨1, (one_smul _ _).symm⟩, hint⟩, ?_⟩
  rw [not_div_at_iff_lt_log_valuation hΔ]
  omega

theorem conductor_le_one_of_unit_invariant : ConductorBoundOfUnitInvariant := by
  intro F _ _ v W hΔ hint h
  rcases h with h | h
  · simp [condExp2, min_disc_ord_zero_of_unit_delta hint h]
  by_cases hm : minDiscOrd2 v W = 0
  · simp [condExp2, hm]
  obtain ⟨W', ⟨⟨C, rfl⟩, hint'⟩, hDeltaAux⟩ : minDiscOrd2 v W ∈
      {n : ℕ | ∃ W', IsModelAt2 v W W' ∧ ¬ DivAt2 v W'.Δ (n + 1)} :=
    Nat.sInf_mem (min_disc_ord_candidates_nonempty hΔ hint)
  have hc₄ : ¬ DivAt2 v (C • W).c₄ 1 := by
    intro hDivEq2
    have hu : v.valuation F ((C.u⁻¹ : Fˣ) : F) ≠ 0 := (Valuation.ne_zero_iff _).2 (Units.ne_zero _)
    have hValDiscNe : v.valuation F W.Δ ≠ 0 := (Valuation.ne_zero_iff _).2 hΔ
    rw [DivAt2, variableChange_c₄, map_mul, map_pow, h, mul_one,
      ← WithZero.log_le_iff_le_exp (pow_ne_zero _ hu), WithZero.log_pow] at hDivEq2
    rw [variableChange_Δ, not_div_at_iff_lt_log_valuation (mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ),
      map_mul, map_pow, WithZero.log_mul (pow_ne_zero _ hu) hValDiscNe, WithZero.log_pow] at hDeltaAux
    have hle : minDiscOrd2 v W ≤ minDiscOrd2 v W - 1 := Nat.sInf_le
      ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, hint⟩, by
        rw [not_div_at_iff_lt_log_valuation hΔ]
        simp only [nsmul_eq_mul] at hDivEq2 hDeltaAux
        omega⟩
    omega
  have hex : ∃ W', IsModelAt2 v W W' ∧ ¬ DivAt2 v W'.Δ (minDiscOrd2 v W + 1) ∧ ¬ DivAt2 v W'.c₄ 1 :=
    ⟨C • W, ⟨⟨C, rfl⟩, hint'⟩, hDeltaAux, hc₄⟩
  simp [condExp2, hm, hex]

end ArithmeticResults.EllipticArithmetic
