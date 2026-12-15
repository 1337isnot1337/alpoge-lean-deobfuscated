/- Reading edition
Turns uniform path approximation of a family into a filtered Witt shift property, and
applies it to show sheared and opposite cell families are filtered for all radii ρ ≥ G⁵.
-/

module
public import P.Zeta.O.OppositeCellStability
public import P.ZeroEstimates.W.WeightedRationalApproximantAssembly
public import P.ZeroEstimates.M.ModularCouplingsAndConeDistanceFormula
public import P.PrimeCoordinates.B.BoundedFiltrationsDiscretizationAndIntegrals

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.EnergyBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

private theorem filtered_of_path_approx {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] (y : StructuralData w Γ) {R B o ρ : ℝ}
    (h : ∀ X : SampleDomain → Γ, Uniform2 X → w.PathApproximation (y.Y X) R B o) (hρ : R ≤ ρ) : TransferCertificate.HasUniformBoundedApproximation y ρ o := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, AuxiliaryTheory.PrimeCoordinates.IsBoundedBy.of_radius_le hu.range hρ, hd⟩

private theorem log_error_le_pow_div {G e N S : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1) (hN1 : 1 ≤ N)
    (hN : N ≤ 2 * G) (hS : S = N * (G + 2)) :
    8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) / 1 ^ 3 ≤ (G / e) ^ 20 := by
  set K := e⁻¹ with hK
  have hK1 : 1 ≤ K := one_le_inv_iff₀.2 ⟨he, he1⟩
  have hGNonneg : 0 ≤ G := by linarith
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have hSLeFourGSq : S ≤ 4 * G ^ 2 := by
    rw [hS]; nlinarith
  have hOneLeRatio : 1 ≤ 2 * S / e := by
    rw [le_div_iff₀ he, hS]; nlinarith
  have hLogRatioNonneg : 0 ≤ Real.log (2 * S / e) := Real.log_nonneg hOneLeRatio
  have hLogRatioLe : Real.log (2 * S / e) ≤ 8 * G ^ 2 * K := by
    refine (Real.log_le_sub_one_of_pos (by linarith)).trans ?_
    rw [div_eq_mul_inv, ← hK]
    nlinarith
  have hNNonneg : 0 ≤ N := by linarith
  have hGSqLeGFifth : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hGPowTenLower : (10 : ℝ) ^ 20 ≤ G ^ 10 := by
    calc (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
      _ ≤ G ^ 10 := pow_le_pow_left₀ (by norm_num) hG 10
  have hKLeKPowTwenty : K ≤ K ^ 20 := le_self_pow₀ hK1 (by norm_num)
  calc 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) / 1 ^ 3
      = 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) := by ring
    _ ≤ 8 * (4 * G ^ 2) * (2 * G) ^ 3 * ((2 * G) * G + 2000 * (2 * G) * (4 * G ^ 2) * (8 * G ^ 2 * K)) := by
        gcongr
    _ = 256 * G ^ 5 * (2 * G ^ 2 + 128000 * G ^ 5 * K) := by ring
    _ ≤ 256 * G ^ 5 * (130000 * G ^ 5 * K) := by
        gcongr
        nlinarith [mul_le_mul hGSqLeGFifth hK1 zero_le_one (by positivity : (0 : ℝ) ≤ G ^ 5)]
    _ = 33280000 * G ^ 10 * K := by ring
    _ ≤ G ^ 10 * G ^ 10 * K ^ 20 := by
        have hK0 : 0 ≤ K := by linarith
        have h1 : 33280000 * G ^ 10 * K ≤ G ^ 10 * G ^ 10 * K := by
          have : (33280000 : ℝ) ≤ G ^ 10 := by linarith
          have hGPowTenNonneg : 0 ≤ G ^ 10 := by positivity
          nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg hGPowTenNonneg hK0)]
        exact h1.trans (mul_le_mul_of_nonneg_left hKLeKPowTwenty (by positivity))
    _ = (G / e) ^ 20 := by rw [div_eq_mul_inv, mul_pow, ← hK]; ring

theorem sheared_and_opposite_filtered (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H → ∀ ρ : ℝ, sc.G ^ 5 ≤ ρ →
      TransferCertificate.HasUniformBoundedApproximation (shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u) ρ (sc.T ^ c₁)⁻¹ ∧
      TransferCertificate.HasUniformBoundedApproximation (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N) ρ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨baseThreshold, hThresholdSpec⟩ := oppositeCell_stable_under_modulus_change hS c₁
  refine ⟨max baseThreshold (c₁ + 2), fun c hc w sc g hR hβ Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hLevelSet J u hu ρ hρ => ?_⟩
  have hThresholdBound := hThresholdSpec c (le_of_max_le_left hc) w sc g hR hβ e st m l L q₀ N Q H hLevelSet J u hu
  refine ⟨?_, filtered_of_path_approx _ hThresholdBound.2.2.2.1 hρ⟩
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have hTLeG : sc.T ≤ sc.G := sc.threshold_le_half
  have hOneLeT : 1 ≤ sc.T := by linarith
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hLevelSet.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _
  set sizeCeiling := Fintype.card σ + 1 with hSizeCeilingEq
  have hSizeCeilingLe : (sizeCeiling : ℝ) ≤ sc.T + 1 := by rw [hSizeCeilingEq]; push_cast; linarith
  have hOneLeSizeCeiling : (1 : ℝ) ≤ sizeCeiling := by rw [hSizeCeilingEq]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _)]
  have he : 0 < sc.e := sc.tPowInvPos
  have he1 : sc.e ≤ 1 := sc.power_bound.trans (by rw [div_le_one (by linarith)]; linarith)
  intro X hX
  have hXs : Uniform2 fun o => e.shearMatrix u (X o) := TransferCertificate.nondegenerate_comp_balanced (e.shear_matrix_balanced u) X hX
  have hShearNondegenerate : ∀ α, Uniform2 fun o => e.shearMatrix u (X o) α := fun α =>
    nondegenerate_component3 (X := fun α o => e.shearMatrix u (X o) α) hXs α
  obtain ⟨witness, -⟩ := w.weighted_box_sum_path_approx Finset.univ (N := sizeCeiling) (by rw [hSizeCeilingEq, Finset.card_univ]; omega)
    (by rw [hSizeCeilingEq]; omega) (fun α => (J α).Y fun o => e.shearMatrix u (X o) α) (fun _ => 1) sc.ω
    (fun α _ => (J α).mean _ (hShearNondegenerate α)) (fun α _ => (J α).approx _ (hShearNondegenerate α)) (fun _ _ => le_rfl)
    (by linarith) (by linarith) he he1 one_pos rfl
    ((log_error_le_pow_div (by linarith) he he1 hOneLeSizeCeiling (by linarith) rfl).trans sc.lambdaLe)
  simp only [one_smul] at witness
  obtain ⟨y, hy, hd⟩ := witness
  refine ⟨y, AuxiliaryTheory.PrimeCoordinates.IsBoundedBy.of_radius_le hy.range ?_, hd.trans ?_⟩
  · have hGNonneg : 0 ≤ sc.G := by linarith
    have h3 : (12 : ℝ) ≤ sc.G ^    3 := by
      calc (12 : ℝ) ≤ 100 ^ 3 :=   by norm_num
        _ ≤ sc.G ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have h5 : sc.G ^ 5 = sc.G ^    2 * sc.G ^ 3 := by ring
    have hSizeCeilingLeTwoG : (sizeCeiling : ℝ) ≤ 2 * sc.G := by linarith
    have : 2 * ((sizeCeiling : ℝ) * (sc.G + 2)) ≤ 12 * sc.G ^ 2 := by nlinarith
    refine le_trans ?_ hρ
    rw [h5]
    nlinarith [sq_nonneg sc.G]
  · have hTPos : 0 < sc.T := by linarith
    have hELeInvTPow : sc.e ≤ (sc.T ^ (c₁ + 2))⁻¹ := by
      refine hR.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT ?_))
      exact le_trans (le_max_right _ _) hc
    have hScaledSizeLeTSq : 20 * (sizeCeiling : ℝ) ≤ sc.T ^ 2 := by nlinarith
    have hsplit : (sc.T ^ (c₁ +    2))⁻¹ * sc.T ^ 2 = (sc.T ^ c₁)⁻¹ := by
      rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    calc 20 * (sizeCeiling : ℝ) * sc.e ≤ sc.T ^ 2 * (sc.T ^ (c₁ + 2))⁻¹ :=
          mul_le_mul hScaledSizeLeTSq hELeInvTPow he.le (by positivity)
      _ = (sc.T ^ c₁)⁻¹ := by rw   [mul_comm, hsplit]

end ZetaTheory.IsAdmissibleZeta.EnergyBounds
