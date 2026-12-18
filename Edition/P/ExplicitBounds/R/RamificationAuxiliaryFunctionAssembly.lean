/- Reading edition
Proves uniqueness of the ramification index in
`DifferentialFunctionFieldChart.over_ramification_index_unique`, then proves
`auxiliary_function_of_local_bounds : adaptedGeneratorReduction`: choose power-vector
coefficients avoiding the exceptional subspaces at the finitely many ramified places,
form `w` by `weightedDerivativeOfQuotient`, choose a bounded shift `c` outside
`badLocus`, and assemble the shifted bivariate polynomial with its
`HasBivariateSizeBound`, integrality and primitivity of `w + (c : Ω) * y`, and exact
derivative valuation `exp (e - 1 : ℤ)` at each ramified place.
Warning: `hBadCard` is the defining equation for `badLocus`, not a cardinality
bound; the bound is `hBadCard2`.
-/

import P.ExplicitBounds.P.PowerVectorsAvoidProperSubspaces
import P.ExplicitBounds.P.PrimitiveElementShiftExceptions
import P.ExplicitBounds.R.RamifiedPlacesAndDerivativeValuations
import P.ExplicitBounds.I.IntegralityOfTransformedQuotients
import P.ExplicitBounds.G.GenericDerivativeAtRamifiedPlaces
import P.ExplicitBounds.P.PowerCoefficientAuxiliaryPolynomials

noncomputable section
namespace ArithBounds.FunctionFieldReduction
open ArithmeticCore ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero ArithmeticCore.D
private theorem DifferentialFunctionFieldChart.over_ramification_index_unique {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω] (chart : DifferentialFunctionFieldChart Ω)
    {v : FunctionFieldPlace Ω}
    {b b' : AlgNumbers} {e e' : ℕ} (h : chart.Over v b e) (h' : chart.Over v b' e') : e = e' := by
  have hlt : ∀ k : ℕ, 0 < k → WithZero.exp (-k : ℤ) < 1 := fun k hk => by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have hbEq : b = b' := by
    by_contra hNonzero
    have h1 : v.1 (algebraMap AlgNumbers Ω (b' - b)) = 1 := v.2.2 _ (sub_ne_zero.mpr (Ne.symm hNonzero))
    have h2 : algebraMap AlgNumbers Ω (b' - b) = (chart.t - algebraMap AlgNumbers Ω b) - (chart.t - algebraMap AlgNumbers Ω
        b') := by
      rw [map_sub]; ring
    have h3 := v.1.map_sub (chart.t - algebraMap AlgNumbers Ω b) (chart.t - algebraMap AlgNumbers Ω b')
    rw [← h2, h1, h.2, h'.2] at h3
    exact absurd h3 (not_le.mpr (max_lt (hlt e h.1) (hlt e' h'.1)))
  subst hbEq
  have h4 := WithZero.exp_injective (h.2.symm.trans h'.2)
  omega

theorem auxiliary_function_of_local_bounds : adaptedGeneratorReduction := by
  classical
  unfold adaptedGeneratorReduction BoundedAdaptedGeneratorExists
  intro hPAux hLocalAux hPK hU hN K _ _ δ Λ M i Ω _ _ chart y hg
  obtain ⟨hdPos, hDeltaBound⟩ := M.model_extension_degree_bounds i chart y hg
  have hδ : 1 ≤ δ := hdPos.trans hDeltaBound
  obtain ⟨hfin, hcard⟩ := M.ramified_places_finite_and_card_le i chart y hPAux hU hg
  have hExceptionalSubspaces : ∀ v : FunctionFieldPlace Ω, ∃ e : ℕ, ∃ W : Submodule AlgNumbers (Fin (2 * δ ^ 3 + 1) × Fin δ → AlgNumbers),
      v ∈ chart.finiteRamifiedPlaces → (∃ b, chart.Over v b e) ∧ W ≠ ⊤ ∧
        ∀ c ∉ W, v.1 (chart.d (M.weightedDerivativeOfQuotient i chart y c)) = exp (e - 1 : ℤ) := by
    intro v
    by_cases hWitness : v ∈ chart.finiteRamifiedPlaces
    · obtain ⟨b, e, hOverBranchValue, he⟩ := hWitness
      obtain ⟨W, hW, hWSpec⟩ := M.exists_derivative_exception_submodule i chart y hPAux hLocalAux hPK hU hg hOverBranchValue he
      exact ⟨e, W, fun _ => ⟨⟨b, hOverBranchValue⟩, hW, hWSpec⟩⟩
    · exact ⟨0, ⊤, fun h => absurd h hWitness⟩
  choose ramificationIndexAt WF hF using hExceptionalSubspaces
  have hε : Function.Injective fun p : Fin (2 * δ ^ 3 + 1) × Fin δ => (p.2 : ℕ) + δ * p.1 := by
    intro p q hpq
    simp only at hpq
    have hp2 := p.2.isLt
    have hLt := q.2.isLt
    have h2 : (p.2 : ℕ) = q.2 := by
      have := congrArg (· % δ) hpq
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp2, Nat.mod_eq_of_lt hLt] using this
    have h1 : (p.1 : ℕ) = q.1 := by
      have := congrArg (· / δ) hpq
      simpa [Nat.add_mul_div_left _ _ (by omega : 0 < δ), Nat.div_eq_of_lt hp2,
          Nat.div_eq_of_lt hLt] using this
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hsup : (Finset.univ.sup fun p : Fin (2 * δ ^ 3 + 1) × Fin δ => (p.2 : ℕ) + δ * p.1) ≤
      δ * (2 * δ ^ 3 + 1) := by
    refine Finset.sup_le fun p _ => ?_
    have h1 : (p.1 : ℕ) ≤ 2 * δ ^ 3 := Nat.lt_succ_iff.mp p.1.isLt
    have h2 := p.2.isLt
    have h3 := Nat.mul_le_mul_left δ h1
    nlinarith
  obtain ⟨j, hj, hAvoidsExceptionalSubspaces⟩ := exists_power_vector_avoiding_subspaces (F := AlgNumbers) _ hε hfin.toFinset WF
    (fun v hWitness => (hF v (hfin.mem_toFinset.mp hWitness)).2.1)
  have hj' : j ≤ 2 * δ ^ 4 * (δ * (2 * δ ^ 3 + 1)) := by
    refine hj.trans (Nat.mul_le_mul ?_ hsup)
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact hcard
  set w := M.weightedDerivativeOfQuotient i chart y (fun p => (j : AlgNumbers) ^ ((p.2 : ℕ) + δ * p.1)) with hw
  have hwEq : w = chart.iteratedWeightedDerivative (evalBivariate ((algebraMap AlgNumbers Ω).comp i) chart.t y (C M.R)) δ (2 * δ ^ 4)
      (evalBivariate ((algebraMap AlgNumbers Ω).comp i) chart.t y (powerCoeffPolynomial K δ j) /
        evalBivariate ((algebraMap AlgNumbers Ω).comp i) chart.t y (C M.Δ)) := by
    simp only [hw, BoundedMonicModel.weightedDerivativeOfQuotient, value_power_coeff_polynomial, Algebra.smul_def, map_pow, map_natCast]
  obtain ⟨A', hApproxFamily, hUpdateNorm⟩ := hN K δ Λ _ M i Ω chart y (powerCoeffPolynomial K δ j) hg (power_coeff_polynomial_sized δ j)
  dsimp only at hUpdateNorm
  have hNormEq := hwEq.trans hUpdateNorm
  have hIntegral : IsIntegral (Algebra.adjoin AlgNumbers {chart.t}) w := by
    rw [hwEq]
    exact M.iterated_quotient_is_integral i chart y hPAux hPK hN hg (power_coeff_polynomial_sized δ j)
  have hyIntegral := M.generator_is_integral i chart y hg
  have := chart.finite
  obtain ⟨hFiniteSupport, hSupportSpec⟩ := finite_bad_primitive_shifts (k := AlgNumbers) chart.t y w hg.2.1
  have hFinrankSqLe : finrank AlgNumbers⟮chart.t⟯ Ω ^ 2 ≤ δ ^ 2 := Nat.pow_le_pow_left hDeltaBound 2
  have hBadSubsingleton : ∀ v ∈ chart.finiteRamifiedPlaces,
      {c : AlgNumbers | v.1 (chart.d w + c • chart.d y) < exp (ramificationIndexAt v - 1 : ℤ)}.Subsingleton := fun v hWitness =>
    valuation_drop_scalars_subsingleton v _ _ _
      ((hF v hWitness).2.2 _ (hAvoidsExceptionalSubspaces v (hfin.mem_toFinset.mpr hWitness)))
  let badSet : FunctionFieldPlace Ω → Finset AlgNumbers := fun v =>
    if h : {c : AlgNumbers | v.1 (chart.d w + c • chart.d y) < exp (ramificationIndexAt v - 1 : ℤ)}.Finite then h.toFinset else ∅
  have hbF : ∀ v ∈ hfin.toFinset, (badSet v).card ≤ 1 := by
    intro v hWitness
    have hs := hBadSubsingleton v (hfin.mem_toFinset.mp hWitness)
    simp only [badSet, hs.finite, ↓reduceDIte]
    rw [Finset.card_le_one]
    intro a ha b hb
    exact hs ((Set.Finite.mem_toFinset _).mp ha) ((Set.Finite.mem_toFinset _).mp hb)
  set badLocus := hFiniteSupport.toFinset ∪ hfin.toFinset.biUnion badSet with hBadCard
  have hBadCard2 : badLocus.card ≤ δ ^ 2 + 2 * δ ^ 4 := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · rw [← Set.ncard_eq_toFinset_card _ hFiniteSupport]
      exact hSupportSpec.trans hFinrankSqLe
    · refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ 1 hbF).trans ?_)
      rw [smul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card _ hfin]
      exact hcard
  have hlt : badLocus.card < ((Finset.range (δ ^ 2 + 2 * δ ^ 4 + 1)).image fun n : ℕ =>
      (n : AlgNumbers)).card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    omega
  obtain ⟨c0, hc0Mem, hc0⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨c, hcRange, rfl⟩ := Finset.mem_image.mp hc0Mem
  have hc : c ≤ δ ^ 2 + 2 * δ ^ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hcRange)
  have hPrimitive : AlgNumbers⟮chart.t, w + (c : Ω) * y⟯ = ⊤ := by
    by_contra h
    refine hc0 (Finset.mem_union_left _ (hFiniteSupport.mem_toFinset.mpr ?_))
    simpa [map_natCast] using h
  have hNotBad : ∀ v ∈ chart.finiteRamifiedPlaces, ¬ v.1 (chart.d w + (c : AlgNumbers) • chart.d y) < exp (ramificationIndexAt v - 1 : ℤ) := by
    intro v hWitness h
    refine hc0 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hfin.mem_toFinset.mpr hWitness, ?_⟩))
    simp only [badSet, (hBadSubsingleton v hWitness).finite, ↓reduceDIte]
    exact (Set.Finite.mem_toFinset _).mpr h
  have hΛ : 0 ≤ Λ := by
    obtain ⟨-, hSized⟩ := M.sized.1
    exact (Real.log_nonneg (le_max_left _ _)).trans ((hSized 0).2 0)
  have hShiftedSizeBound := sized_add_scaled_X_delta_pow c hδ hApproxFamily M.sized.2.2.1
  have hD : evalBivariate ((algebraMap AlgNumbers Ω).comp i) chart.t y (C M.Δ) ≠ 0 := by
    have hinj : Function.Injective (i.comp (algebraMap (𝓞 K) K)) :=
      i.injective.comp (IsFractionRing.injective (𝓞 K) K)
    have h1 : evalBivariate ((algebraMap AlgNumbers Ω).comp i) chart.t y (C M.Δ) =
        aeval chart.t (M.Δ.map (i.comp (algebraMap (𝓞 K) K))) := by
      rw [aeval_def, eval₂_map]
      simp only [evalBivariate, eval₂_C, coe_eval₂RingHom]
      rfl
    rw [h1]
    intro h0
    exact M.ne_zero ((Polynomial.map_eq_zero_iff hinj).mp
        (transcendental_iff.mp chart.transcendental _ h0))
  have hValueEq : evalBivariate ((algebraMap AlgNumbers Ω).comp i) chart.t y
      (A' + C (C (c : 𝓞 K)) * X * C M.Δ ^ (2 * δ ^ 5 + 1)) =
      evalBivariate ((algebraMap AlgNumbers Ω).comp i) chart.t y A' +
        (c : Ω) * y * evalBivariate ((algebraMap AlgNumbers Ω).comp i) chart.t y (C M.Δ) ^ (2 * δ ^ 5 + 1) := by
    simp only [evalBivariate, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow, coe_eval₂RingHom,
        map_natCast,
      eval₂_natCast]
  refine ⟨A' + C (C (c : 𝓞 K)) * X * C M.Δ ^ (2 * δ ^ 5 + 1), ?_, ?_⟩
  · unfold HasBivariateSizeBound at hShiftedSizeBound ⊢
    exact ⟨hShiftedSizeBound.1, fun k => ⟨(hShiftedSizeBound.2 k).1, fun l =>
      ((hShiftedSizeBound.2 k).2 l).trans (auxiliary_cost_le_twelfth_power hδ hΛ hj' hc)⟩⟩
  dsimp only
  rw [hValueEq, add_div, mul_div_assoc, div_self (pow_ne_zero _ hD), mul_one, ← hNormEq]
  have hsint : IsIntegral (Algebra.adjoin AlgNumbers {chart.t}) (w + (c : Ω) * y) :=
    hIntegral.add ((isIntegral_natCast c).mul hyIntegral)
  refine ⟨hsint, hPrimitive, ?_⟩
  intro v b e hWitness he
  have hvMem : v ∈ chart.finiteRamifiedPlaces := ⟨b, e, hWitness, he⟩
  obtain ⟨⟨b', hv'⟩, -, hvSpec⟩ := hF v hvMem
  have heq : ramificationIndexAt v = e := DifferentialFunctionFieldChart.over_ramification_index_unique chart hv' hWitness
  have hds : chart.d (w + (c : Ω) * y) = chart.d w + (c : AlgNumbers) • chart.d y := by
    rw [Derivation.map_add, ← map_natCast (algebraMap AlgNumbers Ω) c, ← Algebra.smul_def,
        Derivation.map_smul]
  have hLowerBound := hNotBad v hvMem
  rw [heq, not_lt, ← hds] at hLowerBound
  refine le_antisymm ?_ hLowerBound
  refine chart.derivative_valuation_le_of_integral hLocalAux hWitness (chart.place_le_one_of_integral_over_adjoin ?_ hsint)
  have ht : chart.t = (chart.t - algebraMap AlgNumbers Ω b) + algebraMap AlgNumbers Ω b := by ring
  rw [ht]
  refine (v.1.map_add _ _).trans (max_le ?_ ?_)
  · rw [hWitness.2, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  · by_cases hb : b = 0
    · simp [hb]
    · rw [v.2.2 b hb]

end ArithBounds.FunctionFieldReduction
