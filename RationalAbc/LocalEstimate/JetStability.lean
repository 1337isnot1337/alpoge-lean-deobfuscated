import RationalAbc.LocalEstimate.JetSteps
import RationalAbc.LocalEstimate.RelativeImages

/-!
# Transporting a finite jet through an endomorphism

A matrix over K acts on the coefficient indices. An endomorphism of the
ambient space acts on each coefficient, so these actions commute. An
intersection of constraints can lose information under this map, but the
forward inclusion is enough. The special case with identical input and
output is the background stability used at P.M96181 line 46.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.JetSteps

variable {K : Type} [Field K] {M : ValuedSpace.{0} K}
  {ι κ : Type} [Fintype ι] [Fintype κ]
  {f : M.toSubmoduleModel.endomorphismAlgebra}

private theorem move_image (t : Matrix κ ι K) {A B : M.Sub ι}
    (h : A.mapEnd f ≤ B) : (A.map t).mapEnd f ≤ B.map t := by
  rw [Sub.mapEnd_map]
  exact Sub.map_mono2 t h

private theorem move_preimage (t : Matrix κ ι K) {A B : M.Sub κ}
    (h : A.mapEnd f ≤ B) : (A.comap2 t).mapEnd f ≤ B.comap2 t := by
  apply Sub.map_le_iff_le_comap2.1
  rw [← Sub.mapEnd_map]
  exact (Sub.mapEnd_mono _ ((Sub.gc_map_comap _).l_u_le A)).trans h

private theorem move_meet {J : Type} {A B : J → M.Sub ι}
    (h : ∀ j, (A j).mapEnd f ≤ B j) : (⨅ j, A j).mapEnd f ≤ ⨅ j, B j :=
  le_iInf fun j => (Sub.mapEnd_mono _ (iInf_le A j)).trans (h j)

-- Project 11 · P.M18764 · lines 58–64, 70–73, 96–107
-- Project 11 · P.M26028 · lines 90–93
/-- The two finite presentations use the same radius and coordinates.
Taking the same family on both sides gives stability of each output step. -/
theorem output_mapEnd_le (N : Finset (OnePoint K)) (σ : OnePoint K → OnePoint K)
    (R : ℕ) {z z' : OnePoint K → ℝ → M.Sub Unit}
    (hz : ∀ v ∈ N, ∀ a, (z v a).mapEnd f ≤ z' v a) (s : OnePoint K) (a : ℝ) :
    (output N σ R ⊥ z s a).mapEnd f ≤ output N σ R ⊥ z' s a := by
  have jets (e : ℕ) : (constraints N σ R ⊥ z e).mapEnd f ≤ constraints N σ R ⊥ z' e := by
    simp only [constraints, Sub.pow_bot, sup_bot_eq]
    refine move_meet fun v => move_image _ ?_
    unfold productSpace
    exact move_meet fun _ => move_preimage _ (hz v v.property _)
  have shifts (e e' : ℕ) : (span N σ R ⊥ z e e').mapEnd f ≤ span N σ R ⊥ z' e e' := by
    simp only [span, Sub.pow_bot, sup_bot_eq, ValuedSpace.mapEnd_iSup (M := M)]
    exact iSup_mono fun _ => move_image _ (jets e)
  simp only [output, coefficients, sup_bot_eq]
  exact move_image _ (move_preimage _ (shifts _ _))

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.JetSteps
