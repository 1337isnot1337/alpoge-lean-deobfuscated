/- Reading edition
Relates vanishing orders at finite primes to finite place norms, and combines finite and
infinite place sums to prove a product formula and height decomposition for number field
elements.
-/

module

public import P.Consequences.T.TorsionDescentAndDenominatorInputs

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real

variable {F : Type} [Field F] [NumberField F]

private theorem vanishingOrder_zero2 (v : HeightOneSpectrum (𝓞 F)) : projectiveVanishingOrder v (0 : F) = 0 := by
  simp [projectiveVanishingOrder]

private theorem log_abs_norm_pos (v : HeightOneSpectrum (𝓞 F)) :
    0 < log (Ideal.absNorm v.asIdeal : ℝ) :=
  log_pos (mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

private theorem norm_embedding_eq_rpow (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    ‖FinitePlace.embedding v x‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-projectiveVanishingOrder v x) := by
  obtain ⟨a, ha⟩ : ∃ a, v.valuation F x = WithZero.exp a :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hx)).symm⟩
  rw [FinitePlace.norm_embedding', ha, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  simp only [projectiveVanishingOrder, ha, WithZero.log_exp, neg_neg]
  rfl

private theorem log_norm_finite_place_embedding2 (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    log ‖FinitePlace.embedding v x‖ = -((projectiveVanishingOrder v x : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
  rw [norm_embedding_eq_rpow v hx, log_zpow]
  push_cast
  ring

private theorem log_pos_norm_embedding (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    log⁺ ‖FinitePlace.embedding v x‖ =
      max (-(projectiveVanishingOrder v x : ℝ)) 0 * log (Ideal.absNorm v.asIdeal) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [vanishingOrder_zero2]
  rw [posLog, log_norm_finite_place_embedding2 v hx, max_mul_of_nonneg _ _ (log_abs_norm_pos v).le, zero_mul,
    max_comm, neg_mul]

private theorem finsum_finitePlace_eq (f : ℝ → ℝ) (x : F) :
    ∑ᶠ w : FinitePlace F, f (w x) =
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), f ‖FinitePlace.embedding v x‖ :=
  (finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm).symm

private theorem sum_infinitePlace_mult_eq (g : InfinitePlace F → ℝ) :
    ∑ w : InfinitePlace F, w.mult * g w = ∑ σ : F →+* ℂ, g (InfinitePlace.mk σ) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2], Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]

private theorem finsum_log_finitePlace {x : F} (hx : x ≠ 0) :
    ∑ᶠ w : FinitePlace F, log (w x) = -log |(Algebra.norm ℚ x : ℝ)| := by
  rw [← log_finprod fun w => FinitePlace.pos_iff.mpr hx, FinitePlace.prod_eq_inv_abs_norm hx]
  push_cast
  exact log_inv _

private theorem sum_log_embeddings_eq_log_norm {x : F} (hx : x ≠ 0) :
    ∑ σ : F →+* ℂ, log ‖σ x‖ = log |(Algebra.norm ℚ x : ℝ)| := by
  rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm,
    log_prod fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx).ne']
  simp only [log_pow, sum_infinitePlace_mult_eq fun w => log (w x), InfinitePlace.apply]

theorem vanishingOrder_product_formula : NumberFieldOrderAndHeightFormulas := by
  intro F _ _ x
  refine ⟨?_, fun hx => ?_, ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · simp [vanishingOrder_zero2]
    refine ((FinitePlace.hasFiniteMulSupport hx).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn).subset fun v hWitness => ?_
    change ‖FinitePlace.embedding v x‖ ≠ 1
    rw [norm_embedding_eq_rpow v hx, Ne, zpow_eq_one_iff_right₀ (by positivity)
      (mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).ne'), neg_eq_zero]
    exact hWitness
  · have h := finsum_log_finitePlace hx
    rw [finsum_finitePlace_eq log x, finsum_congr fun v => log_norm_finite_place_embedding2 v hx,
      finsum_neg_distrib, neg_inj] at h
    rw [h, sum_log_embeddings_eq_log_norm hx]
  · rw [NumberField.logHeight₁_eq, finsum_finitePlace_eq posLog x,
      sum_infinitePlace_mult_eq fun w => log⁺ (w x), add_comm,
      finsum_congr (log_pos_norm_embedding · x)]
    simp only [InfinitePlace.apply, posLog_eq_log_max_one (norm_nonneg _)]

end ArithmeticResults
