/- Reading edition
Evaluates the companion linear combination for the additive shift matrix on option indices
and constructs a jointly nondegenerate top-modulus lift approximating a copy frame.
Warning: `upper_companion` and `ZeroDensityData2` are shared names left unchanged. The
first is the companion evaluation used below, and no zero-density statement is proved here.
-/

module
public import P.Zeta.C.ConfigurationDepthProfileBounds
import P.Zeta.T.TopModulusLiftAndLinearAction
import P.Zeta.L.LowDigitResidueCoupling
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.CopyFrameBounds2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ShiftLift

theorem companion_shift_matrix_none (E : ZeroDensityData2 L) {μ : Type} [Fintype μ] [DecidableEq μ] (r : ℕ) {q : Option μ → ℕ}
    (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (ω : SampleDomain) :
    E.matrixCombine (augmentedMatrix6 μ) r X none ω = E.upper_companion r (X none) ω := by
  simp [ZeroDensityData2.matrixCombine, augmentedMatrix6, Fintype.sum_option]

theorem companion_shift_matrix_some (E : ZeroDensityData2 L) {μ : Type} [Fintype μ] [DecidableEq μ] (r : ℕ) {q : Option μ → ℕ}
    (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (k : μ) (ω : SampleDomain) :
    E.matrixCombine (augmentedMatrix6 μ) r X (some k) ω = E.upper_companion r (X none) ω + E.upper_companion r (X (some k)) ω := by
  simp [ZeroDensityData2.matrixCombine, augmentedMatrix6, Fintype.sum_option]

end ShiftLift

open ShiftLift

theorem top : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame,
    ∃ W : Option (Fin F.M) → SampleDomain → ResidueVector E.w.D E.top, E.jointlyNondegenerate W ∧
      (∀ i, prob (fun ω => E.upper_companion (2 * F.r) (W i) ω ≠ E.matrixCombine (augmentedMatrix6 (Fin F.M)) (2 * F.r) F.digitsOf i ω) ≤
        E.sc.τ / 16) ∧
      ∀ j, prob (fun ω => E.upper_companion (2 * F.r) (E.addLiftedResidues F.X (F.coords3 j)) ω ≠ E.upper_companion (2 * F.r) (W (some j)) ω) ≤
        E.sc.τ / 8 := by
  classical
  obtain ⟨c₁, h₁⟩ := SliceDecomposition.lift_top3 (L := L)
  obtain ⟨c₂, h₂⟩ := exists_const_size_conditions (L := L)
  obtain ⟨c₃, h₃⟩ := nat_add_lift_and_low_digits_error_le (L := L)
  refine ⟨c₁ + c₂ + c₃, fun E hE F => ?_⟩
  have hEFirst : E.withinBounds c₁ := hE.mono (by omega)
  have hESecond : E.withinBounds c₂ := hE.mono (by omega)
  have hEThird : E.withinBounds c₃ := hE.mono (by omega)
  obtain ⟨-, hFamilyCondition, -, -⟩ := h₂ E hESecond F
  have hWellFormed : ∀ i, E.AdmissibleModulus F.m (2 * F.r) (F.modulusOf i) := by
    intro i
    cases i with
    | none => exact hFamilyCondition F.q (by simp)
    | some _ => exact hFamilyCondition F.q₁ (by simp)
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hr : ((2 * F.r : ℕ) : ℝ) ≤ E.Z ^ 3 := by
    have h1 : (F.r : ℝ) ≤ F.m := by exact_mod_cast F.r_le
    have h2 := F.m_le_Z
    have hZ2 : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have h3 : (2 : ℝ) * E.Z ≤ E.Z ^ 3 := by
      have e : E.Z ^ 3 = E.Z ^ 2 * E.Z := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hZ2 (by linarith)
    push_cast
    linarith
  obtain ⟨-, -, -, hFamilyAdmissible⟩ := nondegenerate_digit_families F
  obtain ⟨liftCoords, hXs, hCover4⟩ := h₁ E hEFirst F.m (2 * F.r) F.modulusOf F.digitsOf hr hWellFormed hFamilyAdmissible
  obtain ⟨hW, hWr⟩ := SliceDecomposition.linear_comb_nondegenerate_and_reduce E (augmentedMatrix6 (Fin F.M)) liftCoords (Or.inr rfl) hXs
  have key : ∀ i ω, E.upper_companion (2 * F.r) (fun ω => ∑ j, augmentedMatrix6 (Fin F.M) i j • liftCoords j ω) ω =
      E.matrixCombine (augmentedMatrix6 (Fin F.M)) (2 * F.r) liftCoords i ω := fun i ω => congrFun (hWr (2 * F.r) hr i) ω
  have hτ : 0 ≤ E.sc.τ / 32 := (FiniteProbability.prob_nonneg _).trans (hCover4 none)
  refine ⟨fun i ω => ∑ j, augmentedMatrix6 (Fin F.M) i j • liftCoords j ω, hW, fun i => ?_, fun j => ?_⟩
  · beta_reduce
    simp only [key]
    cases i with
    | none =>
      simp only [companion_shift_matrix_none]
      linarith [hCover4 none]
    | some k =>
      simp only [companion_shift_matrix_some]
      refine (FiniteProbability.event_measure_le_add_of_imp_or (B := fun ω => E.upper_companion (2 * F.r) (liftCoords none) ω ≠ E.upper_companion (2 * F.r) (F.digitsOf none) ω)
        (C := fun ω => E.upper_companion (2 * F.r) (liftCoords (some k)) ω ≠ E.upper_companion (2 * F.r) (F.digitsOf (some k)) ω) ?_).trans ?_
      · intro ω h1 h2 h3
        push_neg at h1 h2
        exact h3 (by rw [h1, h2])
      · linarith [hCover4 none, hCover4 (some k)]
  · beta_reduce
    simp only [key, companion_shift_matrix_some]
    have hq₁ : F.q₁ * E.Υ ≤ F.q := by
      rw [F.q₁_eq]
      exact Nat.div_mul_le_self _ _
    have hU : Uniform2 (fun o => (F.X o, F.coords3 j o)) := by
      let f : (ResidueVector E.w.D F.q × (Fin F.M → ResidueVector E.w.D F.q₁)) →+ (ResidueVector E.w.D F.q × ResidueVector E.w.D F.q₁) :=
        AddMonoidHom.prodMap (AddMonoidHom.id _) (Pi.evalAddMonoidHom (fun _ => ResidueVector E.w.D F.q₁) j)
      have hs : Function.Surjective f := fun x => ⟨(x.1, fun _ => x.2), rfl⟩
      exact Uniform2.comp F.exists_uniform_multiplier_of_lifts (uniform_fibers_surjective_add_hom f hs)
    have hComparisonBound := (h₃ E hEThird (2 * F.r) F.q F.q₁ F.X (F.coords3 j) hU hq₁).2
    have hNoneMismatchBound : prob (fun ω => E.upper_companion (2 * F.r) (liftCoords none) ω ≠ E.upper_companion (2 * F.r) F.X ω) ≤ E.sc.τ / 32 := hCover4 none
    have hSomeMismatchBound : prob (fun ω => E.upper_companion (2 * F.r) (liftCoords (some j)) ω ≠ E.upper_companion (2 * F.r) (F.coords3 j) ω) ≤ E.sc.τ / 32 :=
      hCover4 (some j)
    have hC : prob (fun ω => E.upper_companion (2 * F.r) (liftCoords none) ω ≠ E.upper_companion (2 * F.r) F.X ω ∨
        E.upper_companion (2 * F.r) (liftCoords (some j)) ω ≠ E.upper_companion (2 * F.r) (F.coords3 j) ω) ≤ E.sc.τ / 32 + E.sc.τ / 32 := by
      refine (FiniteProbability.event_measure_le_add_of_imp_or (B := fun ω => E.upper_companion (2 * F.r) (liftCoords none) ω ≠ E.upper_companion (2 * F.r) F.X ω)
        (C := fun ω => E.upper_companion (2 * F.r) (liftCoords (some j)) ω ≠ E.upper_companion (2 * F.r) (F.coords3 j) ω) ?_).trans ?_
      · intro ω h1 h2 h3
        rcases h3 with h3 | h3
        · exact h1 h3
        · exact h2 h3
      · linarith
    refine (FiniteProbability.event_measure_le_add_of_imp_or (B := fun ω => E.upper_companion (2 * F.r) (E.addLiftedResidues F.X (F.coords3 j)) ω ≠
        E.upper_companion (2 * F.r) F.X ω + E.upper_companion (2 * F.r) (F.coords3 j) ω)
        (C := fun ω => E.upper_companion (2 * F.r) (liftCoords none) ω ≠ E.upper_companion (2 * F.r) F.X ω ∨
          E.upper_companion (2 * F.r) (liftCoords (some j)) ω ≠ E.upper_companion (2 * F.r) (F.coords3 j) ω) ?_).trans ?_
    · intro ω h1 h2 h3
      push_neg at h1 h2
      apply h3
      rw [h1, h2.1, h2.2]
    · linarith

end ZetaTheory.ZeroDensityData2.CopyFrameBounds2

end
