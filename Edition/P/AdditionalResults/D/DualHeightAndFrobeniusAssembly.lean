/- Reading edition
Combines the even-parameter height estimate with dual abelian height results, existence of
fourth roots and Frobenius data to derive a canonical height consequence.
-/

import P.Heights.R.RegularTopFormBoundsAndBaseChange
set_option autoImplicit false

open ArithmeticCore.AbelianHeights2 ArithmeticCore.AbelianHeights2.Dual ArithmeticCore.AbelianHeights2.Neron2 CanonicalHeights2.P.TopFormTransfer
open scoped ENNReal NNReal Classical

theorem CanonicalHeights2.P.height_consequence_of_dual_frobenius (dual_height_bound_of_even_parameter : CanonicalHeights2.DualBoundOfThetaHeight) (am : ArithmeticCore.AbelianHeights2.Dual.TermModelAlgebraic) (unitExists : ArithmeticCore.AbelianHeights2.Dual.BalancedUniformizationExists) (sh : ArithmeticCore.AbelianHeights2.Dual.ShearedProductLattice) (normScaling : ArithmeticCore.AbelianHeights2.Dual.NormScalingInvariance) (al : ArithmeticCore.AbelianHeights2.Dual.ModelNormCompat)
    (selectedCoordinates : ArithmeticCore.AbelianHeights2.Dual.CompositumDescent) (sl : ArithmeticCore.AbelianHeights2.Dual.AlgebraicValuationBasics) (cl : ArithmeticCore.AbelianHeights2.Dual.EverywhereRegularClosure) (cp : ArithmeticCore.AbelianHeights2.Dual.HeightComparison3) (torsionEval : ArithmeticCore.AbelianHeights2.Dual.RegularBaseChange) (orthoData : ArithmeticCore.AbelianHeights2.Dual.NumberFieldModelExists)
    (dataExists2 : ArithmeticCore.AbelianHeights2.Dual.UniformizationEighthPowerNormBounds) (level2 : CanonicalHeights2.P.TopFormTransfer.HasEffectiveThetaLevels) : CanonicalHeights2.RegularFormBoundOfThetaHeight := by
  obtain ⟨R, M₂, C₂, hC2Spec, hR⟩ := level2
  intro K _ A m c s hRegular H hInvariant ω reg
  obtain ⟨hRNonneg, isWeightedLift, levelFn, hRadiusBound⟩ := hR A.dim
  have exists_model_with_given_periods : ((C₂ (8 * A.dim) (R A.dim) + 1 : ℕ) : ℝ) ≤ (ack 31 A.dim : ℕ) := Nat.cast_le.2 (hundred_le_lam hRegular hRadiusBound)
  clear hRadiusBound hR
  generalize ack 31 A.dim = B at exists_model_with_given_periods ⊢
  have nb := dual_height_bound_of_even_parameter _ s.e s.W s.κ s.ε s.θ s.hFinMod _ H hRNonneg isWeightedLift hInvariant
  letI : Algebra AlgebraicNumbers3 ℂ := s.e.toAlgebra
  have g1 : 0 < A.dim := Nat.pos_of_ne_zero hRegular
  have hXAlgebraic : IsAlgebraicPeriod s.X.Ω := am _ _ _ s.ε _ s.X.hFinMod
  have hWAlgebraic : IsAlgebraicPeriod s.W := am _ _ _ s.ε _ s.hFinMod
  obtain ⟨n, u, n0, hu, hk⟩ := unitExists K s.M A s.ε _ s.X s.π s.un.exists_model_with_given_periods
  obtain ⟨T, hT⟩ := sh _ s.l s.X.Ω s.W s.π.ker s.φ u.ker s.X.hFinMod.sg s.un.sg s.un.iso s.un.jet_block_map_eq_top s.shearMatrix hu.low hk
  obtain ⟨F, Ψ, _, _, _, _, ψ, φ₀, x₀, x', φ₁, x₁, d, hAdjointPairs, hKAddTwo, hLower, hWeightedMulLe, hDiffMemSpan, d0, hLeMulL, hBaseDominates⟩ := dataExists2 _ n _ hRNonneg K A _ _ u s.W T g1 n0 isWeightedLift hXAlgebraic hWAlgebraic hu hT
  obtain ⟨L, _, _, b, y, F', _, _, ρ, ψ', t1, t2, hAdSumZero, hZilberPink, hAllStatements, hOrthogonal, -⟩ := orthoData _ _ hRNonneg s.W isWeightedLift hWAlgebraic Ψ x' hLower (Nat.mul_pos (by omega) g1) (insert φ₁ (Finset.univ.image x₁))
  obtain ⟨φ', rfl⟩ := hOrthogonal (Finset.mem_insert_self _ _)
  choose z hz using fun j => hOrthogonal (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x₁ (Finset.mem_univ j)))
  obtain rfl : ψ' ∘ z = x₁ := funext hz
  obtain ⟨⟨m', rfl, e⟩, -⟩ := (al L _ _).2 φ' z ((selectedCoordinates L _ Ψ b ψ' hAllStatements _ φ' z).1.2 hWeightedMulLe.1) fun h => hWeightedMulLe.2.1 (by rw [h, map_zero])
  obtain rfl : (fun j => (m'.coord j).1) = z := funext e
  have a' := (mapped_coords_and_arch_sq_norm al selectedCoordinates hAllStatements m').2
  have r' : m'.Regular2 := fun σ => by
    obtain ⟨τ, rfl⟩ := (sl L b).2.2.1 σ
    rw [← a']
    exact hWeightedMulLe.2.2 τ
  have hChartApplied := (hC2Spec _).2 _ hRNonneg levelFn s.W hWAlgebraic.1 L _ y t1 t2 hAdSumZero F' ρ hZilberPink m' r' (torsionEval L _ Ψ b ψ' hAllStatements _ m' hDiffMemSpan)
  have hb := nb L _ y t1
  have h0 : 0 ≤ 2 * Height.logHeight y / Module.finrank ℚ L := div_nonneg (mul_nonneg zero_le_two (Height.logHeight_nonneg y)) (Nat.cast_nonneg _)
  obtain ⟨baseVector, hBaseEq⟩ := mapped_coords_and_arch_sq_norm al selectedCoordinates hAdjointPairs ω
  have n1 : ψ ω.coeff ≠ 0 := (map_ne_zero ψ).2 (coe_coeff_ne_zero ω)
  obtain ⟨f, hFSpec⟩ := (hKAddTwo.2.2 _ _).1 ⟨baseVector, n1, fun σ => by rw [hBaseEq]; exact reg _⟩
  have hEvalEq := fun σ => (hBaseEq σ).symm.trans ((hKAddTwo.2.2 _ _).2 f baseVector n1 hFSpec σ)
  have hFNeZero : f ≠ 0 := fun h => (reg _).1.ne' ((hEvalEq s.e).trans (by rw [h]; simp))
  refine mono ?_ (cp K _ F _ ψ hAdjointPairs L _ Ψ b ψ' hAllStatements _ _ 8 ω m' (f ^ 8 * d) _ (by omega) (mul_ne_zero (pow_ne_zero _ hFNeZero) d0) reg r'
    (torsionEval K _ F _ ψ hAdjointPairs _ ω (cl.1 F F (AlgHom.id _ _) _ φ₀ x₀ _ _ f hKAddTwo.2.1 hFSpec)) (fun p => ?_) (fun σ => ?_) hChartApplied)
  · push_cast at exists_model_with_given_periods ⊢
    linarith [Nat.cast_nonneg (α := ℝ) (C₂ (8 * A.dim) (R A.dim))]
  · have e1 : localFormNorm p (ψ ω.coeff) (fun j => ψ (ω.coord j)) = p.v f * localFormNorm p φ₀ x₀ :=
      Eq.trans (by simp only [localFormNorm, hFSpec]) ((normScaling F F p _ φ₀ x₀).1 f hFNeZero)
    rw [e1, map_mul, map_pow, ENNReal.coe_mul, ENNReal.coe_pow, mul_pow, mul_assoc]
    exact mul_le_mul' le_rfl (hLeMulL p)
  · rw [hEvalEq, ← a', map_mul, map_pow, nnnorm_mul, nnnorm_pow, ENNReal.coe_mul, ENNReal.coe_pow, mul_pow, mul_pow, mul_assoc, pow_right_comm]
    exact mul_le_mul' le_rfl (hBaseDominates σ)
