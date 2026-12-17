/- Reading edition
Proves real-power and low-digit estimates, band and approximant existence from a good
modulus, and a digit-shift induction combining two moduli. `FilterBound` and
`RankStepBound` are defined hypothesis bundles, assumed in `filterLift_assembly` and not
proved here; the assembly conclusion has error `rankConstant` times a square-root term plus
a low-digit term. It ends with a constant absorption inequality. Warnings:
`g.schemeTensor` is a shell set, not a tensor, `weightedSimplex` states no simplex
condition, and `hKBound6` is an imported offset quantity.
-/

module
public import P.Zeta.S.ShearedProductTransfer
public import P.Zeta.S.SupplyRefinementStep
public import P.Zeta.T.TruncatedSpanAsymptotics
public import P.Zeta.A.ActionComparisonCalculus
public import P.ZeroEstimates.H.HarmonicBalanceCongruenceLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.Supply

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem pow_le_rpow_inv {Θ T : ℝ} {K j r : ℕ} (hΘ : 1 ≤ Θ) (hT : Θ ^ K ≤ T) (hr : r ≠ 0) (hj : j * r ≤ K) :
    Θ ^ j ≤ T ^ (1 / r : ℝ) := by
  have h0 : (0 : ℝ) ≤ Θ := by linarith
  calc Θ ^ j = ((Θ ^ j) ^ r) ^ ((r : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast (by positivity) hr).symm
    _ ≤ (Θ ^ K) ^ ((r : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) (by rw [← pow_mul]; exact pow_le_pow_right₀ hΘ hj) (by positivity)
    _ ≤ T ^ ((r : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hT (by positivity)
    _ = T ^ (1 / r : ℝ) := by rw [one_div]

theorem rpow_add_log_le_rpow {Θ T : ℝ} {K : ℕ} (hΘ : 100 ≤ Θ) (hT : Θ ^ K ≤ T) (hK : 20000 ≤ K) :
    T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ) := by
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaPowTenLe : Θ ^ 10 ≤ T ^ (1 / 2000 : ℝ) := by
    have h := pow_le_rpow_inv (j := 10) (r := 2000) hOneLeTheta hT (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have hTPos : 0 < T := lt_of_lt_of_le (by positivity) hT
  set x := T ^ (1 / 2000 : ℝ) with hx
  have hxpos : 0 < x := by positivity
  have hsq : T ^ (1 / 1000 : ℝ) = x ^ 2 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]; norm_num
  have hLogXEq : Real.log x = 1 / 2000 * Real.log T := Real.log_rpow hTPos _
  have hLogXLeX : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hxpos).trans (by linarith)
  have hXLower : (42001 : ℝ) ≤ x :=
    le_trans (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hΘ 10)) hThetaPowTenLe
  rw [hsq]
  nlinarith

theorem offset_le_two {τ h : ℝ} (hTauNonneg : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hh : τ * h ≤ 1) : hKBound6 τ h ≤ 2 := by
  unfold hKBound6
  have hTauRpowLeOne : τ ^ ((3 : ℝ) / 4) ≤ 1 := Real.rpow_le_one hTauNonneg hτ₁ (by norm_num)
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← h4]
  exact Real.sqrt_le_sqrt (by linarith)

theorem lowDigitSum_mul_rpow_le_one {sc : InfiniteDepthScaling} {k : ℕ} (hk : k ≤ 6) : PrimePowerApproximation.lowDigitSum sc k * sc.T ^ (1 / 2000 : ℝ) ≤ 1 := by
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  unfold PrimePowerApproximation.lowDigitSum
  rw [← Real.rpow_add hTPos]
  apply Real.rpow_le_one_of_one_le_of_nonpos hOneLeT
  have : (1 / 3 : ℝ) ^ 6 ≤ (1 / 3 : ℝ) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  norm_num at this ⊢
  linarith

theorem lowDigitSum_pos_le_one (sc : InfiniteDepthScaling) (k : ℕ) : 0 < PrimePowerApproximation.lowDigitSum sc k ∧ PrimePowerApproximation.lowDigitSum sc k ≤ 1 := by
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  refine ⟨Real.rpow_pos_of_pos hTPos _, Real.rpow_le_one_of_one_le_of_nonpos hOneLeT ?_⟩
  have : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ k := by positivity
  linarith

end ZetaTheory.BlockIndex3.Supply

namespace ZetaTheory.BlockIndex3.Supply

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem exists_band_of_ne_zero {g : ExtendedGridPoint} {i₀ kl logTwoSteps k row j : ℕ} {μ : ℝ} (h : rowWindow g i₀ kl logTwoSteps k row j μ ≠ 0) :
    ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + logTwoSteps), μ ∈ g.schemeTensor i := by
  by_contra hNonzero
  push_neg at hNonzero
  apply h
  unfold rowWindow
  refine Finset.sum_eq_zero fun i hi => ?_
  split_ifs
  · simp [Set.indicator, hNonzero i hi]
  · rfl

theorem exists_row_approximant {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {i₀ kl logTwoSteps m q : ℕ} [NeZero q] (hK : i₀ + logTwoSteps ≤ g.K)
    (hs : IsGoodModulus w sc g i₀ kl logTwoSteps m q) (d row : ℕ) :
    ∃ ζ : CellStableFamily w sc q (iteratedTierProfile g i₀ kl logTwoSteps m d row), PrimePowerApproximation.CellApproximationBounds ζ := by
  obtain ⟨hst, hon, hle⟩ := iteratedTier_admissible (kl := kl) hK (n := m) le_rfl d row
  obtain ⟨-, -, hPairZeroOne⟩ := rowWindow_admissible (kl := kl) (row := row) hK (n := m) (k := m) le_rfl
  refine (hs _ hst hon (fun j μ => ?_) (fun j μ hNonzero => ?_)).2
  · exact (hle j μ).trans (by rcases hPairZeroOne j μ with h | h <;> simp [h])
  · exact exists_band_of_ne_zero fun h0 => hNonzero (le_antisymm ((hle j μ).trans h0.le) (by positivity))

theorem exists_tier_approximant {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {i₀ kl logTwoSteps m k q κ : ℕ} [NeZero q] (hK : i₀ + logTwoSteps ≤ g.K)
    (hkm2 : k ≤ m) (hs : IsGoodModulus w sc g i₀ kl logTwoSteps m q) (β : CoordIndex2 κ k) :
    ∃ ζ : CellStableFamily w sc q (windowIndicatorSum g i₀ kl logTwoSteps β), PrimePowerApproximation.CellApproximationBounds ζ := by
  obtain ⟨hst, hon, hPairZeroOne⟩ := rowWindow_admissible (kl := kl) (row := β.2) hK (n := m) (k := k) hkm2
  refine (hs _ hst hon (fun j μ => ?_) (fun j μ hNonzero => exists_band_of_ne_zero hNonzero)).2
  rcases hPairZeroOne j μ with h | h <;> simp [windowIndicatorSum_eq_rowWindow, h]

theorem box_approx_nonempty {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {i₀ kl logTwoSteps m k q κ : ℕ} [NeZero q] (hK : i₀ + logTwoSteps ≤ g.K)
    (hkm2 : k ≤ m) (hs : IsGoodModulus w sc g i₀ kl logTwoSteps m q) (β : CoordIndex2 κ k) (Q₀ : ℕ) [NeZero Q₀]
    (h₁ : sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₀) (h₂ : Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Nonempty (w.VanishingWeights sc Q₀ (windowIndicatorSum g i₀ kl logTwoSteps β)) := by
  obtain ⟨hst, hon, hPairZeroOne⟩ := rowWindow_admissible (kl := kl) (row := β.2) hK (n := m) (k := k) hkm2
  refine (hs _ hst hon (fun j μ => ?_) (fun j μ hNonzero => exists_band_of_ne_zero hNonzero)).1 Q₀ h₁ h₂
  rcases hPairZeroOne j μ with h | h <;> simp [windowIndicatorSum_eq_rowWindow, h]

theorem natCast_pos2 (n : ℕ) [NeZero n] : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)

theorem digitShift_le_combine_moduli {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {κ m N Q q' i₀ kl logTwoSteps : ℕ} [NeZero N] [NeZero Q]
    [NeZero q'] {𝓔 : Finset (CoordIndex2 κ m → ℤ)} {ξ : StructuralData w (weightedSimplex 𝓔 N)} {δ₀ δ₁ S Λ e τ : ℝ}
    (hmn : m ≤ sc.n) (hK : i₀ + logTwoSteps ≤ g.K) (hT : PrimePowerApproximation.isAdmissible2 sc)
    (hRpowLogBound : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hcard : ((κ * (m + 1) : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hGoodModulusQ : IsGoodModulus w sc g i₀ kl logTwoSteps m Q) (hsq : IsGoodModulus w sc g i₀ kl logTwoSteps m q')
    (hq : (q' : ℝ) * sc.T ^ 10 ≤ Q) (hQ : Real.log Q ≤ sc.T ^ (1 / 2000 : ℝ))
    (hM : TransferCertificate.AsympMonotone ξ S Λ e) (hTauNonneg : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hτ : ((κ * (m + 1) * q' : ℕ) : ℝ) ≤ τ * Q)
    (h0 : ∀ ζ : ∀ α : CoordIndex2 κ m, CellStableFamily w sc Q (windowIndicatorSum g i₀ kl logTwoSteps α), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
      Le (residualShiftAct (𝓔 := 𝓔) (N₁ := Q)) ξ (StructuralData.smul (5 * m : ℝ≥0) (StructuralData.stack fun α => (ζ α).toStructuralData)) δ₀)
    (hk : ∀ k, k < m → ∀ ζ : ∀ β : CoordIndex2 κ k, CellStableFamily w sc q' (windowIndicatorSum g i₀ kl logTwoSteps β), (∀ β, PrimePowerApproximation.CellApproximationBounds (ζ β)) →
      Le (translate5 (k := k) 𝓔 N (N₁ := q')) ξ
        (TransferCertificate.add (StructuralData.scaledPartitionFamily ((m - k : ℕ) : ℝ≥0)) (StructuralData.smul ((4 * m + k : ℕ) : ℝ≥0) (StructuralData.stack fun β => (ζ β).toStructuralData)))
        δ₁) :
    ∀ d, d ≤ m → ∀ ζ : ∀ α : CoordIndex2 κ m, CellStableFamily w sc Q (iteratedTierProfile g i₀ kl logTwoSteps m d α.2), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
      Le (residualShiftAct (𝓔 := 𝓔) (N₁ := Q)) ξ (StructuralData.smul (5 * m : ℝ≥0) (StructuralData.stack fun α => (ζ α).toStructuralData))
        (δ₀ + d * (δ₁ + e + Λ * hKBound6 τ S + 2 * (5 * m * (PrimePowerApproximation.lowDigitSum sc 6 * √((κ * (m + 1) : ℕ) : ℝ))))) := by
  intro d
  induction d with
  | zero =>
    intro _ ζ hζ
    exact TransferCertificate.le_mono_error2 (h0 ζ hζ) (by simp)
  | succ d ih =>
    intro hd ζ hζ
    set k := m - (d + 1) with hKEq
    have hKAddSuccEqM : k + (d + 1) = m := by omega
    have hkm2 : k < m := by omega
    choose ζ₁ hζ₁ using fun α : CoordIndex2 κ m => exists_row_approximant (kl := kl) hK hGoodModulusQ d α.2
    choose ζ₂ hζ₂ using fun β : CoordIndex2 κ k => exists_tier_approximant (kl := kl) hK hkm2.le hsq β
    have hProductLeTauQ : ((κ * (k + 1) * q' : ℕ) : ℝ) ≤ τ * Q := by
      refine le_trans ?_ hτ
      exact_mod_cast Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    have h1 := le_sheared_product_of_le (ih (by omega) ζ₁ hζ₁) (hk k hkm2 ζ₂ hζ₂) hM hTauNonneg hτ₁ hProductLeTauQ
    have h2 := TransferCertificate.le_of_close_right h1
      (supply_refinement_step hKAddSuccEqM hmn hK hT hRpowLogBound hcard hGoodModulusQ hsq hq hQ ζ₁ ζ₂ ζ hζ₁ hζ₂ hζ)
    refine TransferCertificate.le_mono_error2 h2 (le_of_eq ?_)
    push_cast
    ring

end ZetaTheory.BlockIndex3.Supply

namespace ZetaTheory.BlockIndex3.Supply

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

def FilterBound (C c : ℕ) : Prop :=
  ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → PrimePowerApproximation.isAdmissible2 sc →
    ∀ (ε Θ : ℝ) (r κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → r ≤ sc.n → (r : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
      ε⁻¹ ≤ Θ → Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ), kl ≤ i₀ → i₀ + logTwoSteps ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → logTwoSteps = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∀ m : ℕ, 1 ≤ m → m ≤ r →
    ∃ 𝓔 : Finset (CoordIndex2 κ m → ℤ), 𝓔.Nonempty ∧ Function.Injective (gridLiftInt 𝓔 N) ∧
      (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ∧
      ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
        TransferCertificate.ControlledApprox (simplexFamily (w := w) 𝓔 N ϖ R) (TransferCertificate.reweight (5 * m : ℝ≥0) id (truncatedSimplexFamily 𝓔 N ϖ R))
            (PrimePowerApproximation.lowDigitSum sc 6) ∧
          ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
          (∀ (α : CoordIndex2 κ m) (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q →
            Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.VanishingWeights sc Q (windowIndicatorSum g i₀ kl logTwoSteps α))) →
          ∀ ζ : ∀ α : CoordIndex2 κ m, CellStableFamily w sc N₁ (windowIndicatorSum g i₀ kl logTwoSteps α), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
            Le (residualShiftAct (𝓔 := 𝓔) (N₁ := N₁)) (truncatedSimplexFamily (w := w) 𝓔 N ϖ R)
              (StructuralData.smul (5 * m : ℝ≥0) (StructuralData.stack fun α => (ζ α).toStructuralData)) (C * r ^ 2 * √(ε * κ))

def RankStepBound (C₁ c₁ : ℕ) : Prop :=
  ∀ C c : ℕ, C₁ ≤ C → c₁ ≤ c →
    ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {ε Θ : ℝ} {κ m k N intermediateModulus q' : ℕ} [NeZero N] [NeZero intermediateModulus] [NeZero q']
      {𝓔 : Finset (CoordIndex2 κ m → ℤ)} {targetEquations : Finset (CoordIndex2 κ k → ℤ)} {ϖ : ℝ≥0} {R i₀ kl logTwoSteps : ℕ} {δ : ℝ},
    ScaleConditions2 c sc g → PrimePowerApproximation.isAdmissible2 sc → 0 < ε → κ = ⌈ε⁻¹ ^ 2⌉₊ → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → 100 ≤ Θ →
    (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T → (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → (ϖ : ℝ) * Θ ^ C ≤ R →
    (R : ℝ) ≤ ϖ * sc.T → Function.Injective (gridLiftInt 𝓔 N) →
    (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) → Real.log N ≤ Θ → sc.T ^ c ≤ N →
    Θ ^ (1000 * C) ≤ sc.T → 1 ≤ k → k < m → Function.Injective (gridLiftInt targetEquations intermediateModulus) → targetEquations.Nonempty →
    (∀ x α, |(gridLiftInt targetEquations intermediateModulus x α : ℝ)| ≤ intermediateModulus * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C) →
    (intermediateModulus : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 ≤ N → (q' : ℝ) * sc.T ^ c ≤ intermediateModulus →
    TransferCertificate.AsympMonotone (truncatedSimplexFamily (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (PrimePowerApproximation.lowDigitSum sc 7) →
    TransferCertificate.ControlledApprox (simplexFamily (w := w) targetEquations intermediateModulus ϖ R) (TransferCertificate.reweight (5 * k : ℝ≥0) id (truncatedSimplexFamily targetEquations intermediateModulus ϖ R)) (PrimePowerApproximation.lowDigitSum sc 6) → 0 ≤ δ →
    ∀ ζ : ∀ β : CoordIndex2 κ k, CellStableFamily w sc q' (windowIndicatorSum g i₀ kl logTwoSteps β), (∀ β, PrimePowerApproximation.CellApproximationBounds (ζ β)) →
    Le (residualShiftAct (𝓔 := targetEquations) (N₁ := q')) (truncatedSimplexFamily (w := w) targetEquations intermediateModulus ϖ R)
      (StructuralData.smul (5 * k : ℝ≥0) (StructuralData.stack fun β => (ζ β).toStructuralData)) δ →
    Le (translate5 (k := k) 𝓔 N (N₁ := q')) (truncatedSimplexFamily (w := w) 𝓔 N ϖ R)
      (TransferCertificate.add (StructuralData.scaledPartitionFamily ((m - k : ℕ) : ℝ≥0)) (StructuralData.smul ((4 * m + k : ℕ) : ℝ≥0) (StructuralData.stack fun β => (ζ β).toStructuralData)))
      (C₁ * (δ + (m + 1) * PrimePowerApproximation.lowDigitSum sc 7))

theorem filterLift_assembly {fieldConstant cF rankConstant rankExponent C K₀ c : ℕ} (hFs : FilterBound fieldConstant cF) (hrank : RankStepBound rankConstant rankExponent)
    (hCF : fieldConstant ≤ C) (hEval6 : rankConstant ≤ C) (hcF : cF ≤ K₀) (hcR : rankExponent ≤ K₀) (hTenLeK0 : 10 ≤ K₀) (hKc : 2 * K₀ + 4 ≤ c)
    (hOneLeC : (1 : ℝ) ≤ C) {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} (hR : ScaleConditions2 K₀ sc g)
    (hBetaTPowLeG : (g.β * sc.T) ^ cF ≤ sc.G) (hGData : sc.G ^ cF ≤ sc.ω.Λ) (hT : PrimePowerApproximation.isAdmissible2 sc)
    {ε Θ : ℝ} {κ m k : ℕ} (hε : 0 < ε) (hEpsLeTenth : ε ≤ 1 / 10) (hη : g.η ≤ 1 / 10) (hκ : κ = ⌈ε⁻¹ ^ 2⌉₊)
    (hOneLeKappa : (1 : ℝ) ≤ κ) (hmn : m ≤ sc.n) (hmLeTheta : (m : ℝ) ≤ Θ) (hKappaLeTheta : (κ : ℝ) ≤ Θ) (hInvEpsLe : ε⁻¹ ≤ Θ)
    (hY : Real.log sc.Y ≤ Θ) (hΘ : 100 ≤ Θ) (hCLeTheta : (C : ℝ) ≤ Θ) (hThetaPowLeT : Θ ^ K₀ ≤ sc.T)
    (hThetaThousand : Θ ^ (1000 * C) ≤ sc.T) {ϖ : ℝ≥0} {i₀ kl logTwoSteps : ℕ} (hKlLeI0 : kl ≤ i₀) (hIndexWindowLeK : i₀ + logTwoSteps ≤ g.K)
    (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) (hKTwoEqCeil : logTwoSteps = ⌈Real.log 2 / g.η⌉₊)
    (hKlEqCeil : kl = ⌈Real.log ε⁻¹ / g.η⌉₊) {N : ℕ} [NeZero N] {𝓔 : Finset (CoordIndex2 κ m → ℤ)}
    (hinj : Function.Injective (gridLiftInt 𝓔 N)) (hCoordAbsLe : ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C)
    (hLogNLe : Real.log N ≤ Θ) (hTPowLeN : sc.T ^ K₀ ≤ N) {R : ℕ} (hR1 : (ϖ : ℝ) * Θ ^ C ≤ R) (hRLeVarpiT : (R : ℝ) ≤ ϖ * sc.T)
    (hM : TransferCertificate.AsympMonotone (truncatedSimplexFamily (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (PrimePowerApproximation.lowDigitSum sc 7))
    {N₁ : ℕ} [NeZero N₁] (hN₁ : (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N)
    (hNOneBound : ((fieldConstant : ℝ) / ε) ^ k * sc.T ^ cF ≤ N₁) (hs : IsGoodModulus w sc g i₀ kl logTwoSteps m N₁)
    (hOneLeK : 1 ≤ k) (hkm2 : k < m)
    (ζ : ∀ β : CoordIndex2 κ k, CellStableFamily w sc N₁ (windowIndicatorSum g i₀ kl logTwoSteps β)) (hζ : ∀ β, PrimePowerApproximation.CellApproximationBounds (ζ β)) :
    Le (translate5 (k := k) 𝓔 N (N₁ := N₁)) (truncatedSimplexFamily (w := w) 𝓔 N ϖ R)
      (TransferCertificate.add (StructuralData.scaledPartitionFamily ((m - k : ℕ) : ℝ≥0)) (StructuralData.smul ((4 * m + k : ℕ) : ℝ≥0) (StructuralData.stack fun β => (ζ β).toStructuralData)))
      (rankConstant * ((fieldConstant : ℝ) * (k : ℝ) ^ 2 * √(ε * κ) + (m + 1) * PrimePowerApproximation.lowDigitSum sc 7)) := by
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = ⌈sc.T⌉₊ := ⟨_, rfl⟩
  have hTLeCeil : sc.T ≤ t := ht ▸ Nat.le_ceil _
  have hCeilNeZero : t ≠ 0 := by rw [ht]; exact (Nat.ceil_pos.mpr hTPos).ne'
  have hCeilLeTSq : (t : ℝ) ≤ sc.T ^ 2 := by
    have h := Nat.ceil_lt_add_one hTPos.le
    rw [← ht] at h
    nlinarith only [h, sc.hundred_le_T]
  have htp : ∀ a : ℕ, sc.T ^ a ≤ (t : ℝ) ^ a ∧ (t : ℝ) ^ a ≤ sc.T ^ (2 * a) := fun a =>
    ⟨pow_le_pow_left₀ hTPos.le hTLeCeil a, by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hCeilLeTSq a⟩
  obtain ⟨intermediateModulus, hIteratedBoundEq⟩ : ∃ intermediateModulus : ℕ, intermediateModulus = N₁ * t ^ K₀ := ⟨_, rfl⟩
  haveI : NeZero intermediateModulus := ⟨by rw [hIteratedBoundEq]; exact Nat.mul_ne_zero (NeZero.ne N₁) (pow_ne_zero _ hCeilNeZero)⟩
  have hNPrimeLower : (N₁ : ℝ) * sc.T ^ K₀ ≤ intermediateModulus := by
    rw [hIteratedBoundEq]; push_cast
    exact mul_le_mul_of_nonneg_left (htp _).1 (by positivity)
  have hNPrimeUpper : (intermediateModulus : ℝ) ≤ N₁ * sc.T ^ (2 * K₀) := by
    rw [hIteratedBoundEq]; push_cast
    exact mul_le_mul_of_nonneg_left (htp _).2 (by positivity)
  have hKLeMReal : (k : ℝ) ≤ m := by exact_mod_cast hkm2.le
  have hOneLeKReal : (1 : ℝ) ≤ k := by exact_mod_cast hOneLeK
  have hOneLeKappaK : (1 : ℝ) ≤ (κ : ℝ) * k := one_le_mul_of_one_le_of_one_le hOneLeKappa hOneLeKReal
  have hScaledIteratedBoundLeN : (intermediateModulus : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 ≤ N := by
    calc (intermediateModulus : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4
        ≤ (N₁ * sc.T ^ (2 * K₀)) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ 4 := by
          gcongr <;> first | exact hOneLeC | exact hkm2.le | omega
      _ = (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ (2 * K₀ + 4) := by ring
      _ ≤ (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c := by
          gcongr <;> first | exact hOneLeT | omega
      _ ≤ N := hN₁
  have hNPrimeLeN : (intermediateModulus : ℝ) ≤ N := by
    refine le_trans ?_ hScaledIteratedBoundLeN
    have h1 : (1 : ℝ) ≤ (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeC) (one_le_pow₀ hOneLeKappaK))
        (one_le_pow₀ hOneLeT)
    calc (intermediateModulus : ℝ) ≤ (intermediateModulus : ℝ) * ((C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4) :=
          le_mul_of_one_le_right (by positivity) h1
      _ = (intermediateModulus : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 := by ring
  have hLogIteratedBoundLeTheta : Real.log intermediateModulus ≤ Θ := (Real.log_le_log (natCast_pos2 intermediateModulus) hNPrimeLeN).trans hLogNLe
  have hNPrimeLarge : ((fieldConstant : ℝ) / ε) ^ k * sc.T ^ cF ≤ intermediateModulus :=
    hNOneBound.trans (le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hOneLeT)) hNPrimeLower)
  have hCFLeTheta : (fieldConstant : ℝ) ≤ Θ := le_trans (by exact_mod_cast hCF) hCLeTheta
  have hThetaPowCFLeT : Θ ^ cF ≤ sc.T := (pow_le_pow_right₀ hOneLeTheta hcF).trans hThetaPowLeT
  obtain ⟨targetEquations, hTargetSpec, hTargetInjective, hTargetCoordBound, hTargetBound⟩ := hFs w sc g (ZeroEstimates.ScaleConditions2.mono hcF hR) hBetaTPowLeG hGData hT ε Θ k κ hε hEpsLeTenth hη hκ
    (hkm2.le.trans hmn) (hKLeMReal.trans hmLeTheta) hKappaLeTheta hInvEpsLe hY hΘ hCFLeTheta hThetaPowCFLeT ϖ i₀ kl logTwoSteps hKlLeI0 hIndexWindowLeK hϖ hKTwoEqCeil hKlEqCeil intermediateModulus hNPrimeLarge hLogIteratedBoundLeTheta k hOneLeK
    le_rfl
  have hScaledThetaPowLeR : (ϖ : ℝ) * Θ ^ fieldConstant ≤ R :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeTheta hCF) ϖ.2) hR1
  obtain ⟨hRepr4, hReprBound⟩ := hTargetBound R hScaledThetaPowLeR hRLeVarpiT
  have hNTLe : (N₁ : ℝ) * sc.T ^ 10 ≤ intermediateModulus :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT hTenLeK0) (by positivity)) hNPrimeLower
  have hResidualLe := hReprBound N₁ hNTLe hNOneBound (fun β Q₀ _ h₁ h₂ => box_approx_nonempty hIndexWindowLeK hkm2.le hs β Q₀ h₁ h₂) ζ hζ
  have hEntryBound3 : ∀ x α, |(gridLiftInt targetEquations intermediateModulus x α : ℝ)| ≤ intermediateModulus * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C := by
    intro x α
    refine (hTargetCoordBound x α).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hCF) k)
      (by positivity)) (pow_le_pow_right₀ hOneLeKappaK hCF) (by positivity) (by positivity)
  exact hrank C K₀ hEval6 hcR (w := w) (𝓔 := 𝓔) (targetEquations := targetEquations) hR hT hε hκ hmLeTheta hKappaLeTheta hΘ hCLeTheta hThetaPowLeT hϖ hR1 hRLeVarpiT hinj hCoordAbsLe hLogNLe
    hTPowLeN hThetaThousand hOneLeK hkm2 hTargetInjective hTargetSpec hEntryBound3 hScaledIteratedBoundLeN hNPrimeLower hM hRepr4 (by positivity) ζ hζ hResidualLe

end ZetaTheory.BlockIndex3.Supply

namespace ZetaTheory.BlockIndex3.Supply

theorem constant_absorption_le {fieldConstant rankConstant auxConstant C m : ℕ} {s stepError firstError e2 sq linearError2 : ℝ}
    (hC : 2 * (fieldConstant : ℝ) + 2 * ((rankConstant : ℝ) + auxConstant) * ((fieldConstant : ℝ) + 2) + 632 ≤ C) (hm : (1 : ℝ) ≤ m) (hs : 1 ≤ s)
    (hStepErrorNonneg : 0 ≤ stepError) (hSevenLeOne : stepError ≤ 1) (h6 : 0 ≤ firstError * sq) (hFirstErrorSqLeOne : firstError * sq ≤ 1) (h2 : 0 ≤ e2 * sq) (h2' : e2 * sq ≤ 1)
    (hkp : 0 ≤ linearError2) (hKpLeTwo : linearError2 ≤ 2) :
    2 * ((fieldConstant : ℝ) * (m : ℝ) ^ 2 * s + (m : ℝ) * (((rankConstant : ℝ) + auxConstant) * ((fieldConstant : ℝ) * (m : ℝ) ^ 2 * s + (m + 1) * stepError) + stepError +
      100 * m * linearError2 + 2 * (5 * m * (firstError * sq)))) + 2 * (5 * m * (e2 * sq)) + stepError + 100 * m * linearError2 ≤
      C * m ^ 3 * s + stepError := by
  have hm0 : (0 : ℝ) ≤ m := by linarith
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have hMLeSq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hMSqLeCube : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by nlinarith
  have hXs : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 * s := le_mul_of_one_le_right (by positivity) hs
  have hX1 : (m : ℝ) ≤ (m : ℝ) ^ 3 * s := by linarith
  have hX2 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 * s := by linarith
  have hMSqSLeCubeS : (m : ℝ) ^ 2 * s ≤ (m : ℝ) ^ 3 * s := mul_le_mul_of_nonneg_right hMSqLeCube hs0
  have hCFNonneg : (0 : ℝ) ≤ fieldConstant := Nat.cast_nonneg _
  have hSumNonneg : (0 : ℝ) ≤ (rankConstant : ℝ) + auxConstant := by positivity
  have a1 : (fieldConstant : ℝ) * ((m : ℝ) ^ 2 * s) ≤ fieldConstant * ((m : ℝ) ^ 3 * s) := mul_le_mul_of_nonneg_left hMSqSLeCubeS hCFNonneg
  have hMCube : (m : ℝ) * ((m + 1) * stepError) ≤ 2 * ((m : ℝ) ^ 3 * s) := by nlinarith
  have a2 : (m : ℝ) * ((fieldConstant : ℝ) * (m : ℝ) ^ 2 * s + (m + 1) * stepError) ≤ ((fieldConstant : ℝ) + 2) * ((m : ℝ) ^ 3 * s) := by
    nlinarith
  have a2' := mul_le_mul_of_nonneg_left a2 hSumNonneg
  have a3 : (m : ℝ) * stepError ≤ (m : ℝ) ^ 3 * s := by nlinarith
  have hMSqMulLeDoubleCubeS : (m : ℝ) ^ 2 * linearError2 ≤ 2 * ((m : ℝ) ^ 3 * s) := by nlinarith
  have hMSqMulSqLeCubeS : (m : ℝ) ^ 2 * (firstError * sq) ≤ (m : ℝ) ^ 3 * s := by nlinarith
  have hMEMulSqLeCubeS : (m : ℝ) * (e2 * sq) ≤ (m : ℝ) ^ 3 * s := by nlinarith
  have a7 : (m : ℝ) * linearError2 ≤ 2 * ((m : ℝ) ^ 3 * s) := by nlinarith
  have hMCubeSNonneg : (0 : ℝ) ≤ (m : ℝ) ^ 3 * s := by positivity
  have hCMulLe := mul_le_mul_of_nonneg_right hC hMCubeSNonneg
  nlinarith

end ZetaTheory.BlockIndex3.Supply
