/- Reading edition
Shows that the bounded step of the auxiliary band profile at level l equals the tiered
weight of an extended grid point at the index (k, l), given matching exponential scaling
hypotheses.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.M.MainApproximationStatement
public import P.Zeta.B.BaseGridBandAndWeightIdentities

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.BandUpperComparison

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.Filter ZetaTheory.BlockIndex3

open Classical

theorem auxiliaryBandProfile_eq_tieredWeight (g : ExtendedGridPoint) (h η ε₁ : ℝ) (r κ : ℕ) (hr : 1 ≤ r) (hη : g.η = η) (hε : 0 < ε₁)
    (hkAux4 : ε₁ ≤ 1 / 10) (hβ : g.β * Real.exp ((⌈Real.log ε₁⁻¹ / η⌉₊ : ℝ) * η) = h) (k : Fin κ) (l : Fin (r + 1)) :
    (auxiliaryBandProfile r η ⌊Real.log ε₁ / η⌋ l).toBoundedStep h η =
      tieredWeight g ⌈Real.log ε₁⁻¹ / η⌉₊ ⌈Real.log ε₁⁻¹ / η⌉₊ ⌈Real.log 2 / η⌉₊ ((k, l) : CoordIndex2 κ r) := by
  have hEtaPos : 0 < η := hη ▸ g.etaPos
  have hEtaLeOneFiftieth : η ≤ 1 / 50 := hη ▸ g.etaLe
  have hh : 0 < h := hβ ▸ mul_pos g.betaPos (Real.exp_pos _)
  have hpos : 0 ≤ Real.log ε₁⁻¹ / η :=
    div_nonneg (Real.log_nonneg ((one_le_inv₀ hε).mpr (by linarith))) hEtaPos.le
  have hfl : ⌊Real.log ε₁ / η⌋ = -((⌈Real.log ε₁⁻¹ / η⌉₊ : ℕ) : ℤ) := by
    have hLogEpsDivEtaEqNegInvLog : Real.log ε₁ / η = -(Real.log ε₁⁻¹ / η) := by rw [Real.log_inv]; ring
    rw [hLogEpsDivEtaEqNegInvLog, Int.floor_neg, Int.natCast_ceil_eq_ceil hpos]
  have hce : ⌈Real.log 2 / η⌉ = ((⌈Real.log 2 / η⌉₊ : ℕ) : ℤ) :=
    (Int.natCast_ceil_eq_ceil (div_nonneg (Real.log_nonneg (by norm_num)) hEtaPos.le)).symm
  generalize hkLeLam : ⌈Real.log ε₁⁻¹ / η⌉₊ = kl at hβ hfl ⊢
  generalize hKTwoLower : ⌈Real.log 2 / η⌉₊ = logTwoSteps at hce ⊢
  have hβ' : g.β = h * Real.exp (-((kl : ℝ) * η)) := by
    rw [← hβ, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hnt : tieredWeight g kl kl logTwoSteps ((k, l) : CoordIndex2 κ r) =
      tieredWeight (Base.baseGrid2 h η hh hEtaPos hEtaLeOneFiftieth kl logTwoSteps) kl kl logTwoSteps ((k, l) : CoordIndex2 κ r) := by
    unfold tieredWeight ExtendedGridPoint.schemeTensor
    rw [hβ', hη]
    rfl
  rw [hnt, Base.tieredWeight_eq_toBoundedStep hh hEtaPos hEtaLeOneFiftieth kl logTwoSteps]
  congr 1
  funext j k'
  simp only [auxiliaryBandProfile, Base.tieredRampWeight, hfl, hce, Nat.sub_sub]

end ZetaTheory.DefectVanishesOn.BandUpperComparison
