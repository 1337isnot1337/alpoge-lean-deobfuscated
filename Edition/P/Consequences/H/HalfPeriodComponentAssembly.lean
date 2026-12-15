/- Reading edition
Combines many previously established components with the half-period estimate to prove a
downstream elliptic statement, then discharges all but two hypotheses using existing
results.
-/

module
public import P.Consequences.S.SecondDerivativeLatticeSum
public import P.Consequences.S.SublatticeCosetSumDecomposition
public import P.Consequences.S.SecondDerivativeSublatticeSum
public import P.Consequences.I.IsogenousLatticeConstruction
public import P.Consequences.R.ReducedQuadraticFormBound
public import P.Consequences.P.PrimitiveIntegerRepresentatives
public import P.Consequences.H.HalfTorsionSumReindexing
public import P.Consequences.G.GaloisInvariantTorsionSum
public import P.Consequences.L.LinearFormHeightAndGammaBound
public import P.Consequences.N.NormalizedHeightNonnegative
public import P.Consequences.S.ScaleParameterBasicBounds
public import P.Consequences.H.HeightBoundContradiction

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory

open StatementData Real Module Matrix Complex IsogenyEstimate IsogenyEstimate.SecondDerivSumFormula
  IsogenyEstimate.IsogenousLatticeExists IsogenyEstimate.ReducedQuadFormBound IsogenyEstimate.PrimitiveRepresentativeExists
  IsogenyEstimate.HalfTorsionSumReindex IsogenyEstimate.GaloisInvariantSumAlgebraic
  IsogenyEstimate.GammaLowerBound IsogenyEstimate.ScaleParameterBasics

private theorem combine_components (hSecondDerivSum : SecondDerivSumFormula) (hNegLogBound : SublatticeSumDecomp)
    (hCosetEstimate : SublatticeSumFromComponents) (hScaleBasics : IsogenousLatticeExists) (hReducedForm : ReducedQuadFormBound)
    (hPrimitiveRep : PrimitiveRepresentativeExists) (periodic_lattice_relation : HalfTorsionSumReindex) (hAlg : GaloisInvariantSumAlgebraic)
    (hGammaLower6 : GammaLowerBound) (hHeightNonneg27 : NumberFieldHeightNonneg) (hSublatticeSum : ScaleParameterBasics)
    (hHeightContradiction : HeightBoundContradiction) (hParameters2 : HalfPeriodSecondDerivativeBounds) (hReductionEstimates : PeriodAndPolynomialValueBounds) :
    InvariantLineHeightLowerBound := by
  intro p _ L _ j Λ ν hReductionBound hν hGalois hp
  by_contra hM
  push Not at hM
  have hpp : p.Prime := Fact.out
  set l := torsionHeightBound (finrank ℚ L) (ht j) p with hl
  have hh := hHeightNonneg27 L j
  obtain ⟨hp3, hpBound⟩ := hSublatticeSum p (finrank ℚ L) (ht j) hpp hh hp
  obtain ⟨originData, ν₁, α, β, hDetLe, hmax, hPairingNe, hBasisSpec7⟩ := hPrimitiveRep p ν hν
  rw [← hBasisSpec7] at hGalois
  obtain ⟨Λ', h1, h2, hmem, hdist, hIm⟩ := hScaleBasics Λ p originData ν₁ α β hpp hDetLe
  obtain ⟨hτ, hω, -⟩ := hReductionEstimates p L j Λ _ l hp3 hReductionBound hGalois rfl
  have hNotBothZero : originData ≠ 0 ∨ ν₁ ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [hc.1, hc.2] at hDetLe
    simp at hDetLe
  obtain ⟨hN1, hN2⟩ := hReducedForm Λ l (max originData.natAbs ν₁.natAbs) originData ν₁ hReductionBound hpBound hτ (le_max_left _ _)
    (le_max_right _ _) hNotBothZero
  have hnot : Λ'.ω₂ / 2 ∉ Λ'.lattice := Λ'.ω₂_div_two_notMem_lattice
  have hcos := hCosetEstimate hSecondDerivSum hNegLogBound Λ Λ' p Λ'.ω₁ (Λ'.ω₂ / 2) hmem hdist hnot
  have hper : ∀ z, ∀ ω ∈ Λ.lattice, (6 * Λ.weierstrassP (z + ω) ^ 2 - Λ.g₂ / 2) =
      6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2 := by
    intro z ω hω
    rw [Λ.weierstrassP_add_coe z ⟨ω, hω⟩]
  have hPeriodRel := periodic_lattice_relation Λ p originData ν₁ α β (fun z => 6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2) hper
  obtain ⟨γ, hγ⟩ := hAlg p L j Λ ![(originData : ZMod p), ν₁] ![(α : ZMod 2), β] hPairingNe hGalois
  have hsum : 6 * Λ'.weierstrassP (Λ'.ω₂ / 2) ^ 2 - Λ'.g₂ / 2 = ((γ : AlgebraicNumbers2) : ℂ) := by
    rw [hcos, hγ, ← hPeriodRel, h1, h2]
  obtain ⟨hLower, hUpper⟩ := hParameters2 Λ'
  have hGammaNe : γ ≠ 0 := by
    rintro rfl
    apply hLower
    rw [hsum]
    simp
  have hMain := hGammaLower6 hReductionEstimates p L j Λ _ _ γ hp3 hReductionBound hGalois hγ hGammaNe
  have hOmegaNe : Λ.ω₁ ≠ 0 := by
    intro h0
    have := Λ.indep.ne_zero 0
    simp [h0] at this
  have hMp : max originData.natAbs ν₁.natAbs ^ 4 ≤ p :=
    le_trans (Nat.pow_le_pow_left hmax 4) hM
  refine hHeightContradiction p (finrank ℚ L) (max originData.natAbs ν₁.natAbs) (ht j) ‖((γ : AlgebraicNumbers2) : ℂ)‖ ‖Λ.ω₁‖
    ‖Λ'.ω₁‖ |(Λ.ω₂ / Λ.ω₁).im| (‖(originData : ℂ) + ν₁ * (Λ.ω₂ / Λ.ω₁)‖ ^ 2) |(Λ'.ω₂ / Λ'.ω₁).im| hh hp hMp
    ?_ (norm_pos_iff.mpr hOmegaNe) (abs_nonneg _) ?_ hIm hN2 (by simpa using hMain) hω ?_ ?_
  · rw [norm_pos_iff]
    intro h0
    apply hGammaNe
    exact_mod_cast h0
  · nlinarith
  · have hpos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    rw [h1, norm_div, Complex.norm_natCast, mul_div_cancel₀ _ hpos.ne']
    have : (originData : ℂ) * Λ.ω₁ + ν₁ * Λ.ω₂ = Λ.ω₁ * ((originData : ℂ) + ν₁ * (Λ.ω₂ / Λ.ω₁)) := by
      field_simp
    rw [this, norm_mul]
    nlinarith [norm_nonneg Λ.ω₁]
  · intro hY
    rw [← hsum]
    exact hUpper hY

theorem half_period_consequence : LineHeightFromValueBounds := fun hParameters2 hReductionEstimates =>
  combine_components second_deriv_sum_formula_holds sublattice_sum_decomp_holds second_deriv_sublattice_sum_holds
    isogenous_lattice_exists_holds reduced_quad_form_bound_holds primitive_representative_exists_holds half_torsion_sum_reindex_holds galois_invariant_sum_algebraic_holds
    gamma_lower_bound_holds height_nonneg_holds scale_parameter_basics_holds height_bound_contradiction_holds hParameters2 hReductionEstimates

end ArithmeticResults.EllipticTorsionTheory
