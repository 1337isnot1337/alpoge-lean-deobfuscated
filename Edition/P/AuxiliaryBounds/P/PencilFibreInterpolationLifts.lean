/- Reading edition
Studies fibre interpolations of pencil lifts. Proves growth matching, graph images,
additivity with independent terms, and a controlled approximation by interpolated weights
when at least three points are used.
-/

module

public import P.AuxiliaryBounds.H.HeightModuleReexport

import P.AuxiliaryBounds.I.InterpolatedLiftsAndTruncatedEnergy

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Invariant2
export _root_.AuxiliaryTheory.PrimeCoordinates.Invariant2 (smul)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Invariant2
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {D : WeightedSupportData W} {η l : ℝ} {G : DigitFamily W j}

namespace GrowthLiftData

variable [W.IsDense] {O : GrowthLiftData D η l G} (h : WindowBounds p η l) (hG : Good D η l j G)

variable {ϱ secondWeight : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : DigitFamily W (j + 1)}

include h hG

theorem Lift.shifted_step_matches_growth_and_map (hq : O.Lift ϱ γ q) (g : LinearGroup p j) (s) :
    IsEventualGramLift G g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ : ℝ))
      (component2 q (fun E => ϱ • G.up (j + 1) E) (evenForm (basisImage g 0)) (evenForm (basisImage g 1)) s) ∧
    O.inducedMap (component2 q (fun E => ϱ • G.up (j + 1) E) (evenForm (basisImage g 0)) (evenForm (basisImage g 1)) s) =
      O.Z.F γ (pencilLine p (reduceCoeffs (basisImage g 0)) (reduceCoeffs (basisImage g 1)) s) ⊞₂
        ϱ • (O.G' (basisImage g 0) ⊞₂ O.G' (basisImage g 1)) :=
  Pigeonhole2.shifted_step_up_growth_and_graph h hG hq g s

theorem Lift.map_fibre_interp (hq : O.Lift ϱ γ q) (g : LinearGroup p j) (C : Finset (OnePoint (ZMod p))) (s) :
    O.inducedMap (fibreInterp p C (component2 q (fun E => ϱ • G.up (j + 1) E) (evenForm (basisImage g 0)) (evenForm (basisImage g 1))) s) =
      ((C.card : ℝ≥0) * ϱ) • (O.G' (basisImage g 0) ⊞₂ O.G' (basisImage g 1)) ⊞₂
        fibreInterp p C (fun v => O.Z.F γ (pencilLine p (reduceCoeffs (basisImage g 0)) (reduceCoeffs (basisImage g 1)) v)) s := by
  rw [box_comm]
  exact (Pigeonhole2.fibre_interp_mem_closure_and_graph h hG hq g C s).2

variable {E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1))} (hE : Uniform2 (pair2 E₁ E₂))
  (C : Finset (OnePoint (ZMod p)))

include hE

private theorem smul_shifted_step_eq_scaled_shift_family (hq : O.Lift ϱ γ q) {σ : RenamingGroup} (h1 : rename2 σ E₁ = evenForm (basisImage (1 : LinearGroup p j) 0))
    (h2 : rename2 σ E₂ = evenForm (basisImage (1 : LinearGroup p j) 1)) (v) :
    σ • component2 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ v =
      Pigeonhole2.generatorShiftedStep q (fun E => ϱ • G.up (j + 1) E) 1 v := by
  rw [Pigeonhole2.smul_shifted_step hq.symmetric2.eqv (lift_smul_up h hG O ϱ).symmetric2.eqv hE σ v, h1, h2]

theorem Lift.fibre_interp_shifted_step_box_of_indep (hq : O.Lift ϱ γ q) {Δ : Type} {Z : SampleDomain → Δ}
    (hDataZ : Indep (pair2 E₁ E₂) Z)
    (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ C, Invariant2 Z (y v)) (s) :
    fibreInterp p C (fun v => component2 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ v ⊞₂ y v) s =
      fibreInterp p C (component2 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s ⊞₂ fibreInterp p C y s := by
  obtain ⟨σ, h1, h2, I, hI, hLiftSpec⟩ := Pigeonhole2.exists_rename_pair_and_separate_independent hE hDataZ
  have hoff : ∀ v ∈ C, SupportedAwayFromDigits p j (σ • y v) := fun v hvC =>
    ⟨I, Invariant2.supported_on_of_depends_on (Invariant2.smul (hy v hvC) σ) hI, hLiftSpec⟩
  apply MulAction.injective σ
  dsimp only
  rw [smul_fibre_interp, smul_box2, smul_fibre_interp, smul_fibre_interp]
  simp only [smul_box2, smul_shifted_step_eq_scaled_shift_family h hG hE hq h1 h2]
  exact Pigeonhole2.split h hG hq C hoff s

theorem Lift.fibre_interp_shifted_step_approx_and_polar2 (hq : O.Lift ϱ γ q) (h3 : 3 ≤ C.card) {s} (hs : s ∉ C) :
    ControlledApprox (familyResidueSum W (j + 1) ![E₁, E₂]) (fibreInterp p C (component2 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s)
      (((C.card : ℝ≥0) * ϱ) • pairWindowDigitSum D η l j E₁ E₂ ⊞₂
        splitWindowFibreInterp D η l j γ C E₁ E₂ s) ∧
    ∀ t : ℝ≥0, InFixedPolar (fibreInterp p C (component2 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s ⊞₂
      t • familyResidueSum W (j + 1) ![E₁, E₂]) := by
  have hy := lift_smul_up h hG O ϱ
  refine (fibre_interp_shifted_step_approx_and_polar h hq.weight3 hq.symmetric2.eqv hy.symmetric2.eqv hq.controlled_approx_of_same_point hy.controlled_approx_of_same_point hE C s).2 (le_of_eq ?_) h3 hs
  obtain ⟨σ, h1, h2⟩ := Pigeonhole2.exists_renaming_of_fiberCount_eq hE
  have hc := (exists_integrand_fibre_interp_norm_sq C).choose_spec.2.2 _ O.Z _ _
    (Pigeonhole2.independent_survives (1 : LinearGroup p j)) γ hq.weight3 s
  rw [extendedGroupLaw O h hG] at hc
  rw [← Pigeonhole2.norm_from_zero_smul_renaming σ, smul_fibre_interp, funext (smul_shifted_step_eq_scaled_shift_family h hG hE hq h1 h2),
    Pigeonhole2.norm_from_zero_lift_formula h hG hq 1 C s]
  congr 1
  exact hc.symm

theorem Lift.window_lift_of_card_mul_lower_bound {G' : DigitFamily W (j + 1)} (hG' : O.Lift 1 (windowWeight η l) G') {α : ℝ≥0}
    (hα : α ≤ 1)
    (hk : 2 * Real.exp (logWindowWidth η) ≤ C.card * α) (s) :
    let interpolateWithUp : ℝ≥0 → DigitFamily W (j + 1) := fun α E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • component2 (interpolateWithUp α) (G.up (j + 1)) E₁ E₂ v
    norm2 (fibreInterp p C x s) ^ 2 =
      C.card ^ 2 * norm2 (x s) ^ 2 - 2 * C.card * α * lo η l * (hi2 η l - lo η l) +
      (hi2 η l ^ 2 - lo η l ^ 2) ∧
    dist (fibreInterp p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = hi2 η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • fibreInterp p C x s)
      (component2 (interpolateWithUp (α - (C.card : ℝ≥0)⁻¹)) (interpolateWithUp (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      η * √(2 * logWindowWidth η) / C.card := by
  intro interpolateWithUp c x
  obtain ⟨σ, h1, h2⟩ := Pigeonhole2.exists_renaming_of_fiberCount_eq (j := j) hE
  have hInvCardLe : (C.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ <| by
    contrapose! hk
    simp [Nat.lt_one_iff.1 (by exact_mod_cast hk), Real.exp_pos]
  have hSymmEqv := (lift_smul_up h hG O c).symmetric2.eqv
  have eA := ((Pigeonhole2.lift_scaled_window_interpolation h hG hG' hα).smul h hG c).symmetric2.eqv
  have hx : ∀ v, σ • x v = Pigeonhole2.generatorShiftedStep (fun E => c • Pigeonhole2.interpolateWithUp G G' α E)
      (fun E => c • G.up (j + 1) E) 1 v := fun v => by
    change σ • x v = component2 _ _ (evenForm (basisImage (1 : LinearGroup p j) 0)) (evenForm (basisImage (1 : LinearGroup p j) 1)) v
    rw [← h1, ← h2, ← Pigeonhole2.smul_shifted_step eA hSymmEqv hE σ v]
    congr 1
    induction v using OnePoint.rec <;> simp [x, component2, smul_box, interpolateWithUp]
  have hH : σ • fibreInterp p C x s = fibreInterp p C (Pigeonhole2.generatorShiftedStep (fun E => c • Pigeonhole2.interpolateWithUp G G' α E)
      (fun E => c • G.up (j + 1) E) 1) s := by rw [smul_fibre_interp, funext hx]
  obtain ⟨hFactorEq, hIdentity, hAevalTower⟩ := Pigeonhole2.scaled_window_lift_fibre_interp h hG hG' hα 1 C hk s
  refine ⟨?_, ?_, ?_⟩
  · rw [← Pigeonhole2.norm_from_zero_smul_renaming σ (fibreInterp p C x s), hH, ← Pigeonhole2.norm_from_zero_smul_renaming σ (x s), hx]; exact hFactorEq
  · rw [← dist_smul σ, smul_comm σ, hH, hx]; exact hIdentity
  · rw [← dist_smul σ, smul_comm σ _ (fibreInterp p C x s), hH,
      Pigeonhole2.smul_shifted_step (Pigeonhole2.lift_scaled_window_interpolation h hG hG' (tsub_le_self.trans hα)).symmetric2.eqv
        (Pigeonhole2.lift_scaled_window_interpolation h hG hG' hInvCardLe).symmetric2.eqv hE σ s, h1, h2]
    exact hAevalTower

set_option linter.unusedVariables false in
theorem Lift.rho_prime_lift_of_three_le_card (hq : O.Lift (upperThreshold η l) (energy η l) q) (h3 : 3 ≤ C.card) (s) :
    let Φ := component2 q (fun E => upperThreshold η l • G.up (j + 1) E) E₁ E₂
    dist (fibreInterp p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(logWindowWidth η) := by
  intro Φ
  obtain ⟨σ, h1, h2⟩ := Pigeonhole2.exists_renaming_of_fiberCount_eq (j := j) hE
  have hΦ := smul_shifted_step_eq_scaled_shift_family h hG hE hq h1 h2
  rw [← dist_smul σ, smul_comm σ, smul_fibre_interp, funext hΦ, hΦ]
  exact Pigeonhole2.energy_lift_fibre_interp h hG hq 1 C s

end GrowthLiftData

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
