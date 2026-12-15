import RationalAbc.LocalEstimate.GeometricTransfer

/-!
# Integral jumps after doubling a direction

For a half-integer weight i + 1/2, doubling yields the integer 2i + 1.
The finite weight bound −m ≤ i < m therefore gives a common radius
2m. This supplies the doubled-direction input for the passage from
the affine calculation to the even-weight law on the projective line.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open LatticeFiltration SubmoduleModel Coordinates.GaussianGrid ValuedSpace Matrix
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.WeightAction

open GapFrame ProjectiveScore
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}
  {P : IntegerResolution M} {m : ℕ}

private theorem ceil_half (a : ℝ) : ⌈a / 2 - 1 / 2⌉ = ⌈(⌈a⌉ : ℝ) / 2 - 1 / 2⌉ := by
  refine eq_of_forall_ge_iff fun k => ?_
  rw [Int.ceil_le, Int.ceil_le]
  have h : (⌈a⌉ : ℝ) ≤ 2 * (k : ℝ) + 1 ↔ a ≤ 2 * (k : ℝ) + 1 := by
    exact_mod_cast Int.ceil_le (z := 2 * k + 1)
  constructor
  · intro ha
    have := h.2 (by linarith)
    linarith
  intro ha
  have := h.1 (by linarith)
  linarith

-- New consequence of P.M83111 lines 26–37, 48–52.
theorem doubled_integral (bound : ∀ i : ℤ, i < -m ∨ m ≤ i → P.π i = 0)
    (u : M.toSubmoduleModel.endomorphismAlgebraˣ) (d : LatticeFiltration (M.Sub Unit))
    (definition : ∀ a, d.step a = (P.atLeast ⌈a - 1 / 2⌉).mapEnd u.1) :
    IntegralLevels ((2 : ℝ≥0) • d) (2 * m) := by
  have step (a : ℝ) : ((2 : ℝ≥0) • d).step a = (P.atLeast ⌈a / 2 - 1 / 2⌉).mapEnd u.1 := by
    rw [step_smul_of_ne_zero (by norm_num), definition]
    norm_num
  refine ⟨fun a => by rw [step, step, ceil_half a], ?_, ?_⟩
  · rw [step]
    have low : ⌈-((2 * m : ℕ) : ℝ) / 2 - 1 / 2⌉ ≤ -(m : ℤ) := by
      rw [Int.ceil_le]
      push_cast
      linarith
    have full : P.atLeast ⌈-((2 * m : ℕ) : ℝ) / 2 - 1 / 2⌉ = ⊤ := by
      apply top_unique
      rw [← P.total]
      refine iSup_le fun i => ?_
      rcases lt_or_ge i (-(m : ℤ)) with h | h
      · rw [operatorImage, bound i (.inl h), Sub.mapEnd_zero]
        exact bot_le
      exact le_iSup₂ (f := fun j (_ : j ≥ _) => operatorImage (P.π j)) i (low.trans h)
    rw [full]
    exact top_unique ((Sub.mapEnd_unit_after_inv u ⊤).symm.trans_le (Sub.mapEnd_mono _ le_top))
  rw [step]
  have high : (m : ℤ) ≤ ⌈(((2 * m : ℕ) : ℝ) + 1) / 2 - 1 / 2⌉ := by
    apply (Int.cast_le (R := ℝ)).1
    refine le_trans ?_ (Int.le_ceil _)
    push_cast
    linarith
  have empty : P.atLeast ⌈(((2 * m : ℕ) : ℝ) + 1) / 2 - 1 / 2⌉ = ⊥ := by
    refine bot_unique (iSup_le fun i => iSup_le fun hi => ?_)
    rw [operatorImage, bound i (.inr (high.trans hi)), Sub.mapEnd_zero]
  rw [empty, Sub.mapEnd_bot]

-- Project 11 · P.M14438 · lines 60–82, assembling the affine and chart calculations.
theorem bounded_even_fibre [IsAlgClosed K] [DecidableEq K] [DecidableEq (OnePoint K)]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    {Y : Type} [MetricSpace Y] [MetricCone Y]
    {J : ProjectiveInterpolation K (LatticeFiltration (M.Sub Unit)) Y}
    {ρ : SpecialLinearGroup (Fin 2) K →* M.toSubmoduleModel.endomorphismAlgebraˣ}
    (A : WeightAction P ρ) (L : OnePoint K → LatticeFiltration (M.Sub Unit))
    (integral : J.IntegralJetSteps) (cov : J.ProjectiveCovariance)
    (center : ∀ v, (L v).firstMoment = 0)
    (bound : ∀ i : ℤ, i < -m ∨ m ≤ i → P.π i = 0)
    (direction : ∀ v a, (L v).step a = (P.atLeast ⌈a - 1 / 2⌉).mapEnd (ρ (targetFrame v)).1) :
    J.EvenFibre (primeNodes K p) L A.Admissible :=
  evenFibre_of_affine_gap L A.Admissible integral cov
    (fun v => ⟨_, doubled_integral bound (ρ (targetFrame v)) (L v) (direction v)⟩)
    (A.bounded_affine_gap L integral center bound direction)

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.WeightAction
