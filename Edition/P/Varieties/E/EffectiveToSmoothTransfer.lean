/- Reading edition
Shows that valuation rings at finite primes of number fields are discrete valuation rings
and uses a computable upgrade function to transfer effective bounds to smooth bounds.
-/

import P.Varieties.I.IntegralOrbitIngredientList

set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta ProjectiveVarieties2.E
namespace ProjectiveVarieties2.W
theorem NumberFieldFacts.isDiscreteValuationRing_valuationSubring {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) : IsDiscreteValuationRing (v.valuation K).valuationSubring :=
  inferInstance
theorem NumberFieldFacts.exists_computable_supported_bound (up : degreeUpgradeWithGoodReduction) : ∃ U : ℕ → ℕ, Computable U ∧ ∀ (a b : ℕ) (c κ : ℕ → ℕ → ℕ → ℕ), EffectiveCase2.FiniteModelClassification a b c →
    (∀ N d r, 1 ≤ r → ∃ σ, N + d ≤ σ ∧ U σ ≤ κ N d r ∧ c N (U σ) r ≤ κ N d r) → SmoothCase2.FiniteModelClassification a b κ := by
  obtain ⟨U, hU, h⟩ := up
  refine ⟨U, hU, fun a b c κ w k N n d K _ _ S => ?_⟩
  obtain ⟨σ, hAdjoint, hkAddTwo, hLower⟩ := k N d (finrank ℚ K) finrank_pos
  have c0 : 0 ≤ SmoothHypersurfaces2.EffectiveCase2.discriminantBound5 S := add_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _))
    ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm)
  have l := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hLower) c0
  obtain ⟨T, t1, t2, hTSpec⟩ := w N n (U σ) K S
  exact ⟨T, t1.trans (Real.exp_le_exp.2 l), fun J m => (t2 J m).imp fun G g => ⟨g.1, fun f x => ⟨(g.2 f x).1.totalDegree_le.trans hkAddTwo, fun α => ((g.2 f x).2 α).trans l⟩⟩,
    fun I m ln g => hTSpec I (h σ N n d a b K I hAdjoint m).1 ln fun v x => (h σ N n d a b K I hAdjoint m).2 _ (NumberFieldFacts.isDiscreteValuationRing_valuationSubring v) (g v x)⟩
theorem effective_cases_of_size_bounds : DirectionsIncluded → ArithmeticComputability2 → ComputableMonotoneMajorant → degreeUpgradeWithGoodReduction → TransferToSmoothCase := by
  intro _ k cm up
  obtain ⟨U, hU, h⟩ := NumberFieldFacts.exists_computable_supported_bound up
  have c : ∀ g, Computable g → Computable fun σ => g (σ + U σ) + U σ := fun g x => ((k _ _).2 (x.comp ((k _ _).2 Computable.id hU).1) hU).1
  constructor <;> rintro ⟨G, hG, w⟩ <;> obtain ⟨g, x, m, l⟩ := cm G hG
  · exact ⟨_, c g x, fun a a0 => h a 0 _ _ (w a a0) fun N d r r1 => ⟨N + d + a, le_self_add, le_add_self.trans (Nat.lt_pow_self (by omega)).le,
      Nat.pow_le_pow_right (by omega) (((l _).trans (m (by omega))).trans le_self_add)⟩⟩
  · exact ⟨_, c g x, fun a b a0 hbPos => h a b _ _ (w a b a0 hbPos) fun N d r _ => ⟨N + d + a + b + r, by omega, le_add_self, ((l _).trans (m (by omega))).trans le_self_add⟩⟩
end ProjectiveVarieties2.W
