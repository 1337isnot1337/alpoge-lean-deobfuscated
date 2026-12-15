/- Reading edition
Establishes window inclusion and injectivity of three sample slopes modulo p ≥ 7, then
constructs bounded measurable weights expressing a three-point weighted support
combination as a sum of two residual terms.
-/

module
public import P.ZeroEstimates.W.WeightedSupportFibreDecomposition
public import P.ZeroEstimates.N.NormalizedTentWeightBounds
public import P.PrimeCoordinates.I.IntegerLabelFibreInterpolation
public import P.PrimeCoordinates.T.TowerInterpolationAndScaleEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem joinShiftedUnit_subset_Ioo {η l p : ℝ} (hEtaPos9 : 0 < η) (hη : η ≤ 1 / 5) (hl : 2 ≤ l) (hp : 2 * l ≤ p) :
    PrimeCoordinates.joinShiftedUnit η l ⊆ Set.Ioo 1 p := by
  intro μ hμ
  simp only [PrimeCoordinates.joinShiftedUnit, PrimeCoordinates.lo, PrimeCoordinates.upperWindow, Set.mem_Ioo] at hμ
  constructor <;> nlinarith [hμ.1, hμ.2]

theorem sampleDegrees_cast_injective (K : Type) [Field K] (p : ℕ) [CharP K p] (hp : 7 ≤ p) :
    Function.Injective fun i : Fin 3 => (((sampleDegrees i : ℕ) : ℤ) : K) := by
  intro i j h
  simp only [Int.cast_natCast] at h
  rw [CharP.natCast_eq_natCast K p] at h
  have hi : sampleDegrees i < p := by fin_cases i <;> simp [sampleDegrees] <;> omega
  have hj : sampleDegrees j < p := by fin_cases j <;> simp [sampleDegrees] <;> omega
  have := Nat.ModEq.eq_of_lt_of_lt h hi hj
  fin_cases i <;> fin_cases j <;> simp_all [sampleDegrees]

theorem Setup2.exists_digit_filtration_split (w : Setup2) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ))
    (hSupport31 : AuxiliaryTheory.CoordinateModels.admissibleWindow (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ)) {η l : ℝ} (hEtaPos9 : 0 < η) (hη : η ≤ 1 / 5)
    (hl : 2 ≤ l) (hTwoLLeP2 : 2 * l ≤ ((P : ℕ) : ℝ)) {U : ℝ → ℝ≥0} (hUMeasurable : Measurable U) (hUnitNondegenerate : ∀ μ, U μ ≤ 1)
    (hUOneOn : ∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) :
    ∃ weight10 γ₂ : ℝ → ℝ≥0, Measurable weight10 ∧ Measurable γ₂ ∧ (∀ μ, (weight10 μ : ℝ) ≤ 3 * l) ∧
      (∀ μ, (γ₂ μ : ℝ) ≤ 3 * l) ∧
      (∀ μ ∈ Set.Ico 1 ((P : ℕ) : ℝ), weight10 μ - PrimeCoordinates.doubleLowerThreshold η l = PrimeCoordinates.energy η l μ) ∧
      ∀ e₁ e₂ : SampleDomain → ZMod (P : ℕ), Uniform2 (pair2 e₁ e₂) →
        hDataZ (P : ℕ) (fun i => ((sampleDegrees i : ℕ) : ℤ))
                 (fun v => l.toNNReal • w.digitPartition P U fun ω => e₁ ω + ((sampleDegrees v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          w.residueDigitFiltration P weight10 (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.residueDigitFiltration P γ₂ (fun ω => e₁ ω + 2 * e₂ ω) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hLemma := joinShiftedUnit_subset_Ioo hEtaPos9 hη hl hTwoLLeP2
  have hLPos : (0 : ℝ) < l := by linarith
  set U' : ℝ → ℝ≥0 := cut2 (P : ℕ) U with hU'
  have hUMeas : Measurable U' := by
    rw [hU']
    unfold cut2
    rw [hSupport31]
    exact hUMeasurable.indicator measurableSet_Ioo
  have hULeOne : ∀ μ, U' μ ≤ 1 := by
    intro μ
    rw [hU']
    unfold cut2
    by_cases h : μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow (P : ℕ)
    · rw [Set.indicator_of_mem h]; exact hUnitNondegenerate μ
    · rw [Set.indicator_of_notMem h]; exact zero_le_one
  have hUAdm : isAdmissibleWeight (P : ℕ) U' := ⟨hUMeas, ⟨1, by rintro _ ⟨μ, -, rfl⟩; exact hULeOne μ⟩⟩
  have hUEqOne : ∀ μ ∈ PrimeCoordinates.joinShiftedUnit η l, U' μ = 1 := by
    intro μ hμ
    rw [hU']
    unfold cut2
    rw [hSupport31, Set.indicator_of_mem (hLemma hμ)]
    exact hUOneOn μ (weight_interval_subset_half_double hEtaPos9 hη hLPos hμ)
  obtain ⟨weight10, γ₂, hGammaSpec, hTwoM, hSmall, h2b, hDepthExpLower, hReduction⟩ :=
    fibre_interp_decomposition (w.digits P) hP hEtaPos9 hη hLPos (fun μ hμ => ⟨(hLemma hμ).1.le, (hLemma hμ).2⟩) hUAdm hULeOne hUEqOne
  refine ⟨weight10, γ₂, hGammaSpec, hTwoM, hSmall, h2b, hDepthExpLower, fun e₁ e₂ he => ?_⟩
  have hSmulEq : ∀ v : Fin 3, l.toNNReal • w.digitPartition P U (fun ω => e₁ ω + ((sampleDegrees v : ℕ) : ZMod (P : ℕ)) * e₂ ω) =
      (w.core P).shiftIncrement ((w.digits P).digitPartition (l.toNNReal • U')
        (fun ω => e₁ ω + ((sampleDegrees v : ℕ) : ZMod (P : ℕ)) * e₂ ω)) := by
    intro v
    have hu : Uniform2 (fun ω => e₁ ω + ((sampleDegrees v : ℕ) : ZMod (P : ℕ)) * e₂ ω) := by
      have h2 : (fun ω => e₁ ω + ((sampleDegrees v : ℕ) : ZMod (P : ℕ)) * e₂ ω) =
          AuxiliaryTheory.PrimeCoordinates.linearCombo e₁ e₂ ((sampleDegrees v : ℕ) : ℤ) := by
        funext ω
        simp [AuxiliaryTheory.PrimeCoordinates.linearCombo]
      rw [h2]
      exact LevelStepLifting.nondegenerate_line_point_pair he _
    unfold Setup2.digitPartition
    rw [(w.digits P).smul hUAdm hu, (w.core P).pushforward_smul]
  simp_rw [hSmulEq]
  unfold Core.shiftIncrement
  rw [eval_int_map, hReduction e₁ e₂ he]
  · unfold Setup2.residueDigitFiltration
    exact (w.core P).pushforward_add _ _
  · exact sampleDegrees_cast_injective _ (P : ℕ) hP

end ZeroEstimates
