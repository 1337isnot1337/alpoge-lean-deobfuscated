/- Reading edition
Proves that left multiplication by a unit matrix acting trivially on base combinations
leaves transported frame combinations unchanged, using approximation exactness and that
unit determinants give frames.
-/

module

public import P.Zeta.T.TransportConsequenceStatements
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.T.TransportedFamilyWeightsAndGramIdentities
public import P.CoordinateModels.C.ControlledApproximationOfFiltrations

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ZetaTheory.WittFrameConstruction
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)

namespace FrameLeftInvarianceOfBaseInvariance

variable {p : ℕ} [Fact p.Prime]

theorem is_frame_of_is_unit_det5 {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (WittRing2 p))
    (hM : IsUnit M.det) : HasIndependentResidueRows M := by
  have unit : IsUnit (WittVector.constantCoeff.mapMatrix M) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
    exact hM.map _
  exact Matrix.linearIndependent_rows_of_isUnit unit

theorem eq_of_forall_pos_controlled_approx (hStatement : ControlledLimitLaws) {M : FiniteRankModel.{0} (PrimeCoordinates.PrimeFieldClosure p)} {x y : M.F}
    (h : ∀ ε > 0, ControlledApprox x y ε) : x = y := by
  have hx : IsControlledLimit p (fun _ => x) x := ⟨0, Eventually.of_forall fun _ => by
    simpa using CoordinateModels.ControlledApprox.refl2 x le_rfl⟩
  have hy : IsControlledLimit p (fun _ => x) y := ⟨1, Eventually.of_forall fun D =>
    h _ (by have : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D; positivity)⟩
  exact (hStatement p M (fun _ => x)).2.1 x y hx hy

end FrameLeftInvarianceOfBaseInvariance

open FrameLeftInvarianceOfBaseInvariance in
theorem frame_left_invariance_of_base_invariance : FrameLeftInvarianceOfBaseInvariance := by
  intro hStatement p _ _ W n ζ ξ κ _ _ _ hCompat hT σ _ _ M a hM hbase A _ _ Z w hwInterp hw
  obtain ⟨E, hE, hESpec⟩ := hT (I := Bool) (τ := fun _ => σ) Z w (fun b => bif b then M else 1) (fun _ => a) hwInterp hw
    (fun b => by cases b
                 · exact is_frame_of_is_unit_det5 1 (by simp)
                 · exact is_frame_of_is_unit_det5 M hM)
  have hXiEq : ξ E M a = ξ E 1 a := (hbase E hE).trans (hCompat.base E a hE).symm
  refine eq_of_forall_pos_controlled_approx hStatement fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hi⟩ := hESpec (ε / 2) (half_pos hε)
  have top := hi true
  have bot := hi false
  simp only [Bool.cond_true, Bool.cond_false, Matrix.one_mul] at top bot
  rw [hXiEq] at top
  simpa using (top.symm.trans bot)

end ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors
