import RationalAbc.LocalEstimate.WeightReflection

/-!
# Two directions from one frame

We use both columns of a determinant-one matrix. Right multiplication
by the Weyl matrix makes the second column the first. On the weights
this reverses the index j to −1 − j, so an upper cut at k becomes
a strict lower cut at −k. Thus both directions are given by a single
change of basis. Here a column (x, y) has slope y/x, with x = 0 giving ∞.

The reversal here uses an infinite field. The archive uses additional
identities of its representation in P.M83922 lines 43–49.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.LocalGeometry.LinearSystems
open LatticeFiltration SubmoduleModel Coordinates.GaussianGrid ValuedSpace Matrix
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.WeightAction

open GapFrame ProjectiveScore
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}
  {P : IntegerResolution M}
  {ρ : SpecialLinearGroup (Fin 2) K →* M.toSubmoduleModel.endomorphismAlgebraˣ}
  (A : WeightAction P ρ)

-- Project 11 · P.M59765 · lines 27–42
theorem frame_for_pair {x y : OnePoint K} (ne : x ≠ y) :
    ∃ g : SpecialLinearGroup (Fin 2) K,
      ratio (g 0 0) (g 1 0) = x ∧ ratio (g 0 1) (g 1 1) = y := by
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => exact absurd rfl ne
    | coe b => exact ⟨⟨!![0, -1; 1, -b], by simp [det_fin_two]⟩, by simp [ratio], by simp [ratio]⟩
  | coe a =>
    induction y using OnePoint.rec with
    | infty => exact ⟨lower a, by simp [ratio, lower], by simp [ratio, lower]⟩
    | coe b =>
      have h : b - a ≠ 0 := sub_ne_zero.2 fun e => ne (by rw [e])
      refine ⟨⟨!![1, (b - a)⁻¹; a, (b - a)⁻¹ * b], ?_⟩, by simp [ratio], ?_⟩
      · rw [det_fin_two_of]
        field_simp
      · simp [ratio, h, mul_right_comm _ b]

variable [Infinite K]
include A

theorem swap_cut (k : ℤ) :
    (P.atLeast k).mapEnd (ρ (targetFrame OnePoint.infty)).1 = P.below (-k) := by
  let w := ρ (targetFrame OnePoint.infty)
  have top : (⊤ : M.Sub Unit).mapEnd w.1 = ⊤ := (unitAction (M := M) w).1.map_top
  have image (j : ℤ) : (operatorImage (P.π j)).mapEnd w.1 = operatorImage (P.π (-1 - j)) := by
    unfold operatorImage
    rw [← Sub.mapEnd_mul, A.swap_projection, Sub.mapEnd_mul, top]
  change (P.atLeast k).mapEnd w.1 = _
  simp only [IntegerResolution.atLeast, IntegerResolution.below, mapEnd_iSup (M := M), image]
  refine le_antisymm (iSup_le fun j => iSup_le fun hj => ?_) (iSup_le fun i => iSup_le fun hi => ?_)
  · exact le_iSup₂ (f := fun i (_ : i < -k) => operatorImage (P.π i)) (-1 - j) (by omega)
  have h := le_iSup₂ (f := fun j (_ : j ≥ k) => operatorImage (P.π (-1 - j))) (-1 - i) (by omega)
  rwa [show -1 - (-1 - i) = i by omega] at h

-- Project 11 · P.M83922 · lines 59–65, at the level of steps
theorem paired_cuts (L : OnePoint K → LatticeFiltration (M.Sub Unit))
    (definition : ∀ v a, (L v).step a = (P.atLeast ⌈a - 1 / 2⌉).mapEnd (ρ (targetFrame v)).1)
    {x y : OnePoint K} (ne : x ≠ y) :
    ∃ g : SpecialLinearGroup (Fin 2) K,
      (∀ a, (L x).step a = (P.atLeast ⌈a - 1 / 2⌉).mapEnd (ρ g).1) ∧
      ∀ a, (L y).step a = (P.below (-⌈a - 1 / 2⌉)).mapEnd (ρ g).1 := by
  obtain ⟨g, rfl, rfl⟩ := frame_for_pair ne
  refine ⟨g, A.direction L definition g, fun a => ?_⟩
  have h := A.direction L definition (g * targetFrame OnePoint.infty) a
  rw [map_mul, Units.val_mul, Sub.mapEnd_mul, A.swap_cut] at h
  have col (i : Fin 2) : (g * targetFrame (K := K) OnePoint.infty : SpecialLinearGroup (Fin 2) K).1 i 0 = g i 1 := by
    rw [mul_entry]
    change g i 0 * 0 + g i 1 * 1 = _
    simp
  rwa [col, col] at h

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.WeightAction
