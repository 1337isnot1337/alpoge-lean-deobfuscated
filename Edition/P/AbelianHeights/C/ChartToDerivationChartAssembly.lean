/- Reading edition
Combines a Taylor expansion statement, multiplicativity of Gauss norms and existence of
polynomial multiples to prove that the chart hypothesis implies the derivation chart
property.
-/

module
public import P.AbelianHeights.E.ExtendedValuationReductionStep

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2.chartImpliesDerivationChart
open NumberField IsDedekindDomain
open scoped WithZero nonZeroDivisors

theorem of_transport_gauss_and_derivation (hT : taylorExpansionExists) (hG : gaussNormMultiplicative) (hD : existsPolynomialMultiple) : chartImpliesDerivationChart := by
  intro hU L K _ _ _ _ g l E w R u D ev hl hLogAux hu hRatioBound hfin hR hEval hEst hstab
  obtain ⟨τ, hTauLe, hTauSpec, hTauEq⟩ := hT L K g l E w R u D ev hl hLogAux hR hEval hEst hstab
  have hR' : ∀ c : L, w.valuation L c ≤ 1 → algebraMap L K c ∈ R := fun c hc => (hR c hc).1
  have hlv : w.valuation L (l : L) < 1 := by
    simpa using (w.valuation_lt_one_iff_mem (l : 𝓞 L)).2 hLogAux
  have hlNe : (l : L) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have hlPowNe : (l : L) ^ (E + 2) ≠ 0 := pow_ne_zero _ hlNe
  let e : Fin g → (w.valuation L).integer := fun i => ⟨ev (u i), hEval _⟩
  let U : Fin g → R := fun i => u i - valuationIntegerMap R _ hR' (e i)
  let T : Fin g → K := fun i => ((u i : K) - algebraMap L K (ev (u i))) / (l : K) ^ (E + 2)
  have hlPowEq : (l : K) ^ (E + 2) = algebraMap L K ((l : L) ^ (E + 2)) := by simp
  have hTEq : T = fun i => ((u i : K) - algebraMap L K (ev (u i))) / algebraMap L K ((l : L) ^ (E + 2)) := by
    funext i
    exact congrArg (fun d => ((u i : K) - algebraMap L K (ev (u i))) / d) hlPowEq
  have hUK : ∀ i, (U i : K) = algebraMap L K ((l : L) ^ (E + 2)) * T i := by
    intro i
    have : algebraMap L K ((l : L) ^ (E + 2)) ≠ 0 := (map_ne_zero _).2 hlPowNe
    simp only [U, T, hlPowEq]
    field_simp
    rfl
  have hTauU : ∀ i, τ (U i) = MvPowerSeries.C ((l : L) ^ (E + 2)) * MvPowerSeries.X i := by
    intro i
    have : valuationIntegerMap R _ hR' (e i) = ⟨algebraMap L K (ev (u i)), hR' _ (hEval _)⟩ := rfl
    simp only [U, map_sub, hTauSpec, this, hTauLe _ _ (hEval _)]
    ring
  have hε : ∀ Q, τ (MvPolynomial.eval₂Hom (valuationIntegerMap R _ hR') U Q) =
      (rescale2 ((l : L) ^ (E + 2)) (Q.map (w.valuation L).integer.subtype) : MvPowerSeries (Fin g) L) :=
    map_eval2Hom_eq_rescale R _ hR' U τ hTauLe _ hTauU
  have hEvalHom : ∀ Q, (MvPolynomial.eval₂Hom (valuationIntegerMap R _ hR') U Q : K) =
      MvPolynomial.aeval T (rescale2 ((l : L) ^ (E + 2)) (Q.map (w.valuation L).integer.subtype)) :=
    coe_eval₂Hom R _ hR' U _ T hUK
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin L (Set.range fun i => (u i : K))) K :=
    Algebra.IsAlgebraic.of_finite _ _
  have hinj : ∀ r : R, r ≠ 0 → τ r ≠ 0 := fun r hr =>
    tau_ne_zero_of_rescaled_shift w R hR' hD u e halg τ hlPowNe hε hr
  let ν := inducedGaussValuation τ hlv hTauEq hG
  have hS : nonZeroDivisors R ≤ ν.supp.primeCompl := by
    intro s hs
    show s ∉ ν.supp
    rw [Valuation.mem_supp_iff]
    intro h0
    exact hinj s (nonZeroDivisors.ne_zero hs) ((hasGaussNorm_gaussNorm hlv (hTauEq s)).eq_zero_iff_series_eq_zero.1 h0)
  let extVal := ν.extendToLocalization hS K
  have hExtVal : ∀ r : R, extVal (r : K) = gaussValue3 (w.valuation L) (τ r) := fun r =>
    ν.extendToLocalization_apply_map_apply hS K r
  have hTauBound := ext_val_algebra_map w R τ extVal hExtVal hR' hTauLe
  have hExistsK : ∀ P : MvPolynomial (Fin g) L, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ z : R, (z : K) =
      algebraMap L K ((l : L) ^ k) * MvPolynomial.aeval T P ∧
        τ z = MvPowerSeries.C ((l : L) ^ k) * (P : MvPowerSeries (Fin g) L) := by
    intro P
    obtain ⟨k₀, hk⟩ := exists_integral_rescale_pow_mul (w.valuation L) hlv hlPowNe P
    refine ⟨k₀, fun k hk' => ?_⟩
    obtain ⟨Q, hQ⟩ := hk k hk'
    refine ⟨MvPolynomial.eval₂Hom (valuationIntegerMap R _ hR') U Q, ?_, ?_⟩
    · rw [hEvalHom, hQ, map_mul, MvPolynomial.aeval_C]
    · rw [hε, hQ, MvPolynomial.coe_mul, MvPolynomial.coe_C]
  have hAux := hasGaussNorm_aeval_extVal w R τ extVal hExtVal T hlNe hTauBound hExistsK
  have hequiv := Valuation.isEquiv_valuation_valuationSubring extVal
  have hAlgIndep : AlgebraicIndependent L T := by
    rw [hTEq]
    exact algebraic_independent_sub_div hu _ hlPowNe
  have hTfin : FiniteDimensional (IntermediateField.adjoin L (Set.range T)) K := by
    rw [hTEq, adjoin_shifted_scaled_eq _ _ hlPowNe]
    exact hfin
  have hValBound : integralAtPlace w T extVal.valuationSubring := by
    intro P
    rw [Valuation.mem_valuationSubring_iff]
    constructor
    · intro h d
      rw [← MvPolynomial.coeff_coe]
      exact ((hAux P).1 d).trans h
    · intro h
      obtain ⟨α, hα⟩ := (hAux P).2
      rw [← hα, MvPolynomial.coeff_coe]
      exact h α
  have hValuation : ∀ x : K, ∃ c : L, extVal.valuationSubring.valuation x =
      extVal.valuationSubring.valuation (algebraMap L K c) := by
    intro x
    obtain ⟨c, hc⟩ := exists_val_eq w R τ extVal hExtVal hlv hTauEq hinj hTauBound x
    exact ⟨c, hequiv.val_eq.1 hc⟩
  have hres : ∀ x ∈ extVal.valuationSubring, ∃ q : Polynomial K, (∀ i, q.coeff i ∈ extVal.valuationSubring ∧
      q.coeff i ∈ IntermediateField.adjoin L (Set.range T)) ∧
      extVal.valuationSubring.valuation (q.eval x) < 1 ∧
        extVal.valuationSubring.valuation (q.derivative.eval x) = 1 := by
    intro x hx
    rw [Valuation.mem_valuationSubring_iff] at hx
    obtain ⟨B, A, b, hb, hB, hA, hlt⟩ :=
      exists_polynomial_fraction_approximation w R τ extVal hExtVal hlv hTauEq hinj hTauBound T hAux hlNe hExistsK hx
    have hvb : w.valuation L b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
    have hbNe : algebraMap L K b ≠ 0 := (map_ne_zero _).2 hb
    let β := MvPolynomial.aeval T B / algebraMap L K b
    let α' := MvPolynomial.aeval T A / algebraMap L K b
    have hβ : extVal β = 1 := by
      simp only [β, map_div₀, hB, hTauBound]
      exact div_self hvb
    have hα' : extVal α' ≤ 1 := by
      simp only [α', map_div₀, hTauBound]
      exact (div_le_one₀ (zero_lt_iff.2 hvb)).2 hA
    have hmem : ∀ P, MvPolynomial.aeval T P / algebraMap L K b ∈ IntermediateField.adjoin L (Set.range T) :=
      fun P => div_mem (aeval_mem_adjoin_range5 T P) (IntermediateField.algebraMap_mem _ _)
    refine ⟨Polynomial.C β * Polynomial.X - Polynomial.C α', fun i => ?_, ?_, ?_⟩
    · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      split_ifs with h1 h0
      · omega
      · rw [sub_zero]
        exact ⟨(Valuation.mem_valuationSubring_iff _ _).2 hβ.le, hmem B⟩
      · rw [zero_sub]
        exact ⟨neg_mem ((Valuation.mem_valuationSubring_iff _ _).2 hα'), neg_mem (hmem A)⟩
      · rw [sub_zero]
        exact ⟨zero_mem _, zero_mem _⟩
    · simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      apply (Valuation.isEquiv_iff_val_lt_one.1 hequiv).1
      have : β * x - α' = (MvPolynomial.aeval T B * x - MvPolynomial.aeval T A) / algebraMap L K b := by
        simp only [β, α']
        ring
      rw [this, map_div₀, hTauBound]
      exact (div_lt_one₀ (zero_lt_iff.2 hvb)).2 hlt
    · simp only [Polynomial.derivative_sub, Polynomial.derivative_C_mul_X, Polynomial.derivative_C, sub_zero,
        Polynomial.eval_C]
      exact (Valuation.isEquiv_iff_val_eq_one.1 hequiv).1 hβ
  obtain ⟨O', -, hRes⟩ := hU L K g w extVal.valuationSubring T hAlgIndep hTfin hValBound hValuation hres
  exact ⟨O', hRes⟩

end ArithmeticCore.AbelianHeights2.Neron2.chartImpliesDerivationChart
