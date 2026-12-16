/- Reading edition
For a ≠ b, shifts coordThreePointLimit to basisThreePointLimit by pairGrading.up,
proves pairReflection sends s to 1 - s, and gives PrimeFiltrationFamily. For units σ
+ τ = 1, proves 6 / p ^ D ControlledApprox of sheared -1 and 1 inverse-torus orbits.
-/

module

public import P.CoordinateModels.T.TorusApproximationOfThreePointLimits
public import P.CoordinateModels.T.ThreePointFiberEquivariance
public import P.CoordinateModels.T.TwistedBlockCoordinateActions

@[expose] public section

open scoped NNReal OnePoint
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.TwistedBlockOrbits
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : EquivariantGaussianEmbedding m Ω κ) {a b : ℕ} (h : a ≠ b)

abbrev pairGrading (a b : ℕ) : GradingRep Ω := X.gradingOf (basisPairSum a b)
abbrev twistedBlockValue (a b : ℕ) (s : ZMod (p ^ (m + 1))) : Ω.F := X.ζ (twistedBlock 0 a b s)
abbrev coordThreePointLimit (a b : ℕ) (s : OnePoint (PrimeFieldClosure p)) : Ω.F := gradingThreePointLimit (X.coordGrading a) (twistedBlockValue X a b 1) s
abbrev basisThreePointLimit (a b : ℕ) (s : OnePoint (PrimeFieldClosure p)) : Ω.F := threePointLimit (X.ζ (spanSingleton (basisVector a))) (twistedBlockValue X a b 1) (X.ζ (spanSingleton (basisVector b))) s

omit [Fact p.Prime] in
theorem admissible_line (v : LevelVector p m) : isTame (spanSingleton v) := .inl (Submodule.fg_span_singleton v)
theorem coord_up_law_singleton_zero (a : ℕ) (c : ℝ) : (X.coordGrading a).up.marginalMeasure {c} = 0 := by
  rw [X.coordGrading_up, X.law_eq_basis_zero (a := a) Finsupp.single_eq_same, X.law_basis_singleton_zero]

include h
theorem pairGrading_up : (pairGrading X a b).up = X.ζ (.span _ {basisVector a, basisVector b}) := by rw [(X.gradingOf_indicator _ (pairIndicator_apply h)).1, levelSet_pairIndicator_one h]
theorem pairGrading_cancels_twistedBlockValue (s : ZMod (p ^ (m + 1))) : (pairGrading X a b).CancelsOnSteps (twistedBlockValue X a b s) :=
  X.gradingOf_cancels_zeta (.inl (twistedBlock_fg 0 s)) (homogeneous_of_le_grade ((twistedBlock_le_span_pair 0 s).trans (levelSet_pairIndicator_one h).ge))
theorem pairGrading_cancels_finCoord (s : OnePoint (PrimeFieldClosure p)) : (pairGrading X a b).CancelsOnSteps (coordThreePointLimit X a b s) :=
  threePointLimit_cancelsOnSteps (X.gradingOf_cancels _ _).1 (pairGrading_cancels_twistedBlockValue X h 1) (X.gradingOf_cancels _ _).2 s

theorem coord_down_add_pair_up : (X.coordGrading a).down2 ⊞₂ (pairGrading X a b).up = X.ζ (spanSingleton (basisVector b)) := by
  rw [X.coordGrading_down, pairGrading_up X h, X.isGaussianEmbedding.mod _ _ (.inr (cofinite_hyp 1 a)) (.inl (fg_span_pair _ _)), hyp_sup_span_pair_eq_top, hyp_inf_span_pair h,
    X.isGaussianEmbedding.top, box_comm, box_zero]

theorem basis_limit_eq_finCoord_add_up (s : OnePoint (PrimeFieldClosure p)) : basisThreePointLimit X a b s = coordThreePointLimit X a b s ⊞₂ (pairGrading X a b).up := by
  rw [basisThreePointLimit, ← coord_down_add_pair_up X h, ← X.coordGrading_up]
  exact threePointLimit_add_up_right (X.gradingOf_cancels _ _).1 (pairGrading_cancels_twistedBlockValue X h 1) (X.gradingOf_cancels _ _).2 s

theorem basis_limit_one : basisThreePointLimit X a b (1 : PrimeFieldClosure p) = twistedBlockValue X a b 1 ⊞₂ (pairGrading X a b).up := by
  obtain ⟨g, h₀, h₁⟩ := exists_basis_images_zero_one (p := p) (m := m) h
  have fib := X.isGaussianEmbedding.fibre_property g 1
  rw [skewLattice_eq_twistedBlock h₀ h₁, skewLattice_eq_twistedBlock h₀ h₁, h₀, h₁, ZMod.val_one, Nat.cast_one, box_comm, ← pairGrading_up X h] at fib
  have one : embed2 (K := PrimeFieldClosure p) p ((1 : ZMod p) : OnePoint (ZMod p)) = (1 : PrimeFieldClosure p) :=
    congrArg OnePoint.some (map_one (algebraMap (ZMod p) (PrimeFieldClosure p)))
  rwa [one] at fib

theorem finCoord_one : coordThreePointLimit X a b (1 : PrimeFieldClosure p) = twistedBlockValue X a b 1 :=
  (pairGrading X a b).up_down_opposite.box_right_cancel (pairGrading_cancels_finCoord X h _) (pairGrading_cancels_twistedBlockValue X h 1) ((basis_limit_eq_finCoord_add_up X h _).symm.trans (basis_limit_one X h))

theorem reflection_smul_basis_limit (s : PrimeFieldClosure p) : X.a (pairReflection p m a b) • basisThreePointLimit X a b s = basisThreePointLimit X a b (1 - s : PrimeFieldClosure p) := by
  obtain ⟨g, h₀, h₁⟩ := exists_basis_images_zero_one (p := p) (m := m) h
  have base := congrArg (LocalModels.ProjectiveFiltration.eval2 · ((1 - s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) (X.isGaussianEmbedding.base g)
  simp only [generic_fiber_projective_limit, skewLattice_eq_twistedBlock h₀ h₁, h₀, h₁] at base
  rw [basisThreePointLimit, smul_threePointLimit, X.action_smul_zeta _ (admissible_line _), X.action_smul_zeta _ (admissible_line _), X.action_smul_zeta _ (.inl (twistedBlock_fg 0 1)), modularAction_span_singleton, modularAction_span_singleton,
    pairReflection_twistedBlock_one h, pairReflection_basis_left h, pairReflection_basis_right h, toFamily_neg, ← threePointLimit_swap_one_sub]
  exact base.symm

theorem reflection_smul_finCoord (s : PrimeFieldClosure p) : X.a (pairReflection p m a b) • coordThreePointLimit X a b s = coordThreePointLimit X a b (1 - s : PrimeFieldClosure p) := by
  have fix := X.actGrading_gradingOf (pairReflection_mapsLevels (p := p) (m := m) h)
  have up : X.a (pairReflection p m a b) • (pairGrading X a b).up = (pairGrading X a b).up := congrArg GradingRep.up fix
  have down2 : X.a (pairReflection p m a b) • (pairGrading X a b).down2 = (pairGrading X a b).down2 := congrArg GradingRep.down2 fix
  have eval_pairing_cancels := ValPreservingAut.smul_cancelsOnSteps (X.a (pairReflection p m a b)) (pairGrading_cancels_finCoord X h s)
  rw [up, down2] at eval_pairing_cancels
  refine (pairGrading X a b).up_down_opposite.box_right_cancel eval_pairing_cancels (pairGrading_cancels_finCoord X h _) ?_
  rw [← basis_limit_eq_finCoord_add_up X h, ← reflection_smul_basis_limit X h, basis_limit_eq_finCoord_add_up X h, ValPreservingAut.smul_box, up]

theorem reflection_torus_eq_shear_torus (D : ℕ) (t : (PrimeFieldClosure p)ˣ) : X.a (pairReflection p m a b) • unitAction2 ((X.coordGrading a).tor p D t)⁻¹ • twistedBlockValue X a b 1 =
    X.a (transvectionElem a (basisVector b)) • unitAction2 ((X.coordGrading a).tor p D t)⁻¹ • twistedBlockValue X a b (-1) := by
  have fix : X.actGrading (scaleCoordinate b (-1)) (X.coordGrading a) = X.coordGrading a := X.actGrading_gradingOf (scaleCoordinate_preserves_grading _ b _)
  rw [pairReflection, map_mul, mul_smul, ← map_inv, ← mul_smul (X.a (scaleCoordinate b (-1))), X.action_mul_torus, fix, mul_smul,
    X.action_smul_zeta _ (.inl (twistedBlock_fg 0 1)), scaleCoordinate_twistedBlock h, one_mul, Units.val_neg, Units.val_one]

theorem controlledApprox_of_units_add_one (D : ℕ) {σ τ : (PrimeFieldClosure p)ˣ} (e : (σ : PrimeFieldClosure p) + τ = 1) :
    ControlledApprox (X.a (transvectionElem a (basisVector b)) • unitAction2 ((X.coordGrading a).tor p D σ)⁻¹ • twistedBlockValue X a b (-1))
      (unitAction2 ((X.coordGrading a).tor p D τ)⁻¹ • twistedBlockValue X a b 1) (6 / (p : ℝ) ^ D) := by
  have pow : 1 - (σ : PrimeFieldClosure p) ^ p ^ D = (τ : PrimeFieldClosure p) ^ p ^ D := by
    rw [sub_eq_iff_eq_add', ← add_pow_char_pow, e, one_pow]
  have left := (controlled_limit_inverse_torus (coord_up_law_singleton_zero X a) (finCoord_one X h) D σ).smul (X.a (pairReflection p m a b))
  rw [reflection_smul_finCoord X h, reflection_torus_eq_shear_torus X h, pow] at left
  have both := left.symm.trans (controlled_limit_inverse_torus (coord_up_law_singleton_zero X a) (finCoord_one X h) D τ)
  rwa [← add_div, show (3 : ℝ) + 3 = 6 by norm_num] at both

theorem primeFiltrationFamily_twistedBlockValue (D : ℕ) : (X.coordGrading a).PrimeFiltrationFamily p D 1 (twistedBlockValue X a b 1) :=
  of_binomial_eigen p (endoShift_binomial_scaledFloor (coord_up_law_singleton_zero X a) (finCoord_one X h)) D

end AuxiliaryTheory.CoordinateModels.TwistedBlockOrbits
