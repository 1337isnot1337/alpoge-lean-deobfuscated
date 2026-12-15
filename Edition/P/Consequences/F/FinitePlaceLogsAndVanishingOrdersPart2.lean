/- Reading edition
Expresses logarithms and positive logarithms of finite absolute values through vanishing
orders and ideal norms, and reindexes sums over finite places by prime ideals.
-/

module
public import P.Consequences.T.TruncatedJPrimeBoundsFromThousand

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module

variable {L : Type} [Field L] [NumberField L]

private lemma unzero_toAdd_eq_log {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) :
    (WithZero.unzero hx).toAdd = WithZero.log x := by
  lift x to Multiplicative ℤ using hx
  rfl

theorem log_abs_norm_pos2 (v : HeightOneSpectrum (𝓞 L)) :
    0 < log (Ideal.absNorm v.asIdeal : ℝ) := by
  exact Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

theorem log_finite_place_eq_neg_order_mul_log {x : L} (hx : x ≠ 0) (v : HeightOneSpectrum (𝓞 L)) :
    log (FinitePlace.mk v x) = -(projectiveVanishingOrder v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  have hValNeZero : v.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ hValNeZero, NNReal.coe_zpow, Real.log_zpow,
    unzero_toAdd_eq_log, projectiveVanishingOrder, Int.cast_neg, neg_neg, NNReal.coe_natCast]

theorem log_pos_finite_place_eq_max_mul_log (x : L) (v : HeightOneSpectrum (𝓞 L)) :
    log⁺ (FinitePlace.mk v x) =
      max 0 (-(projectiveVanishingOrder v x : ℝ)) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [projectiveVanishingOrder]
  · change max 0 (log (FinitePlace.mk v x)) = _
    rw [log_finite_place_eq_neg_order_mul_log hx v,
      max_mul_of_nonneg _ _ (log_abs_norm_pos2 v).le, zero_mul]

theorem finsum_finite_place_eq_finsum_height_one (f : FinitePlace L → ℝ) :
    ∑ᶠ w : FinitePlace L, f w = ∑ᶠ v : HeightOneSpectrum (𝓞 L), f (FinitePlace.mk v) :=
  (finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm).symm

end ArithmeticResults
