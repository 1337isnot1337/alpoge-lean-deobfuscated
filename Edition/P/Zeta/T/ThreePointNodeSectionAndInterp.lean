/- Reading edition
Constructs a node section of reduction modulo primes at least seven preserving three base
points and relates fiber interpolation on their image to that section.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.P.ProjectiveNodeInterpolation
import P.Zeta.S.ShellPointTriangularInvariance
import P.Zeta.D.DecreasingStageWeightProfiles
import P.Zeta.N.NodeShellAndFramedSumBounds
import P.PrimeCoordinates.P.ProjectiveInterpolationClosedCones

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.RampTable

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams

private theorem exists_node_reduction_eq (p : ℕ) [NeZero p] (u : OnePoint (ZMod p)) : ∃ s : IntegralProjectivePoint, s.weightLevelSet p = u := by
  induction u using OnePoint.rec with
  | infty => exact ⟨none, rfl⟩
  | coe x => exact ⟨some ((x.val : ℕ) : ℤ), by simp [IntegralProjectivePoint.weightLevelSet]⟩

private theorem reduction_ne_of_abs_sub_lt_seven {p : ℕ} (hp : 7 ≤ p) {x y : ℤ} (h0 : y - x ≠ 0) (h7 : |y - x| < 7) :
    IntegralProjectivePoint.weightLevelSet p (some x) ≠ IntegralProjectivePoint.weightLevelSet p (some y) := by
  intro h
  have h' : ((x : ZMod p) : OnePoint (ZMod p)) = ((y : ZMod p) : OnePoint (ZMod p)) := h
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y p).1 (OnePoint.coe_injective h')
  have hle := Int.le_of_dvd (abs_pos.2 h0) ((dvd_abs _ _).2 hd)
  have : (7 : ℤ) ≤ p := by exact_mod_cast hp
  linarith

private theorem injective_reduction_three_points {p : ℕ} (hp : 7 ≤ p) :
    Function.Injective fun v : Fin 3 => IntegralProjectivePoint.weightLevelSet p (some (threePoints v)) := by
  intro a b hab
  have hAbsDiffLtSeven : ∀ a b : Fin 3, |threePoints b - threePoints a| < 7 := by decide
  have hinj : ∀ a b : Fin 3, threePoints b - threePoints a = 0 → a = b := by decide
  by_contra hNonzero
  exact reduction_ne_of_abs_sub_lt_seven hp (fun h => hNonzero (hinj a b h)) (hAbsDiffLtSeven a b) hab

open Classical in
theorem exists_three_point_node_section (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) :
    (Finset.univ.image fun i : Fin 3 => IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (threePoints i))).card = 3 ∧
      GradedFlag.projectivePoint2 (P : ℕ) (0, 1) = IntegralProjectivePoint.weightLevelSet (P : ℕ) (some 0) ∧
      ∃ ℓ : OnePoint (ZMod (P : ℕ)) → IntegralProjectivePoint, (∀ v, (ℓ v).weightLevelSet (P : ℕ) = v) ∧
        ∀ i, ℓ (IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (threePoints i))) = some (threePoints i) := by
  have : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  have : Fact (1 < (P : ℕ)) := ⟨by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (injective_reduction_three_points h7)]
    simp
  · simp [GradedFlag.projectivePoint2, IntegralProjectivePoint.weightLevelSet]
  · refine ⟨fun u => if hu : ∃ v : Fin 3, IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (threePoints v)) = u then some (threePoints hu.choose)
      else (exists_node_reduction_eq (P : ℕ) u).choose, fun u => ?_, fun i => ?_⟩
    · dsimp only
      split_ifs with hu
      · exact hu.choose_spec
      · exact (exists_node_reduction_eq (P : ℕ) u).choose_spec
    · have hex : ∃ v : Fin 3, IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (threePoints v)) = IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (threePoints i)) := ⟨i, rfl⟩
      dsimp only
      rw [dif_pos hex, injective_reduction_three_points h7 hex.choose_spec]

open Classical in
theorem fibre_interp_three_points_section {w : ZeroEstimates.Setup2} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {m n : ℕ} (P : Nat.Primes)
    (h7 : 7 ≤ (P : ℕ)) (t c ρ₀ : ℝ≥0) (g : Φ × Fin (m + 1) → ℕ → ℝ → ℝ≥0) (hg : ∀ α, ZeroEstimates.IsDecreasingProfile n (g α))
    {E : SampleDomain → Φ × Fin (m + 1) → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) (ℓ : OnePoint (ZMod (P : ℕ)) → IntegralProjectivePoint)
    (hℓ : ∀ i, ℓ (IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (threePoints i))) = some (threePoints i)) (x : OnePoint (ZMod (P : ℕ))) :
    fibreInterp (P : ℕ) (Finset.univ.image fun i : Fin 3 => IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (threePoints i)))
             (GradedFlag.nodeInterpValues (w := w) P n threePoints (fun i => some (threePoints i)) t (fun _ => c) (fun _ => ρ₀) (fun _ => g) E) x =
      fibreInterp (P : ℕ) (Finset.univ.image fun i : Fin 3 => IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (threePoints i)))
        (fun v => coneSum Finset.univ fun φ =>
          nodeShellPoint (w.sys P h7) n ((t * c) • GradedFlag.weightedRowProfile ρ₀ g φ) (fun o l => E o (φ, l)) (ℓ v)) x := by
  have hGradedFlagSpec : ∀ φ, IsDecreasingTable n (GradedFlag.weightedRowProfile ρ₀ g φ) := fun φ l => GridApproximation.RenamingEquivariance.is_decreasing_profile_smul (hg (φ, l)) _
  refine Admissibility.projective_op_congr _ (fun u hu => ?_) _
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hu
  have hex : ∃ v' : Fin 3, IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (threePoints v')) = IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (threePoints v)) := ⟨v, rfl⟩
  have hChooseEqV : hex.choose = v := injective_reduction_three_points h7 hex.choose_spec
  simp only [GradedFlag.nodeInterpValues]
  rw [dif_pos hex, hℓ v, hChooseEqV]
  unfold GradedFlag.nodeFrameSum
  rw [dif_pos h7, ZeroEstimates.smul_box_sum]
  congr 1
  funext φ
  exact (windowTerm_smul (w.sys P h7) (hGradedFlagSpec φ) (t * c) (NodeShellEquivariance.nondegenerate_slice P n hE φ) _).symm

end ZetaTheory.SieveParams.RampTable
