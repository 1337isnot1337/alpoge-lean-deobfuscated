/- Reading edition
Combines approximate shift invariance and an exact upper bound for the projected orbit at
six to construct a stabilizer-fixed witness with explicit tower error.
-/

module
public import P.PrimeCoordinates.A.ApproximateLiftBoxBoundsPart2
public import P.Arithmetic.E.ExplicitScaleRegimeBoundsPart2
public import P.PrimeCoordinates.G.GoodPrimeForwardBoundsEventuallyPart2
public import P.PrimeCoordinates.T.TaggedSlotPerturbationAndAssemblyPart2

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
variable [ArithmeticCore.Scales.logT]
open MetricCone TowerApproximation EquivariantPartitions
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {Γ Δ : Type} {n : ℕ}
namespace EquivariantPartitions
variable [W.IsDense]
variable {s : Sc} {T : TowerConstants2 W n s.lam (ArithmeticCore.Scales.etaOfScale s)} {κ ℓ : ℝ} (ok : withinBounds (p ^ n) s.lam (ArithmeticCore.Scales.etaOfScale s) (2 * s.J⁻¹ ^ 4) κ ℓ)
  (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (sz : TranscendenceBasisAlgSize s (p ^ n) q q')
include ok hj
omit hp in
theorem _root_.ArithmeticCore.Scales.dist_scaled_G_of_same_approximation {E E' : SampleDomain → ZMod (p ^ n)} {V : SampleDomain → ℤ} (h : PrimePowerApproximation s E V) (h' : PrimePowerApproximation s E' V) :
    dist (s.lambdaNNReal • T.G j E) (s.lambdaNNReal • T.G j E') ≤ s.lam * κ := by
  simpa only [Sc.lambdaNNReal, ok.coe_lambda_to_nnreal] using ok.conditionalEntropy_le_error_bound.dist_le_of_le (eqv_smul (T.up_symmetric j hj.le).eqv s.lambdaNNReal)
    ((T.generator_mono j hj.le).smul s.lambdaNNReal) h.1 h'.1 (approx_disagreement_prob_le h h')
include hp sz
section AdmissibleFamily
variable {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) (hi : Indep B.X (pair2 E B.Y)) {cutAtSix : W.M.F}
  (hBoundE2 : cutAtSix = cutThreePointAtSix (upperLevel (ArithmeticCore.Scales.etaOfScale s) s.lam) fun v => s.lambdaNNReal • partitionValue W (shiftedX B (sampleDegrees v)) ⊞₂ s.lambdaNNReal • T.G j E)
include hE hi hBoundE2
theorem _root_.ArithmeticCore.Scales.shift_bound_projected_six (hMismatchBound5 : prob (fun ω => E ω ≠ project2 _ (lift2 B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ} (hπ : norm2 (fixedProj cutAtSix) ≤ π) :
    ApproxShiftInvariant (3 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π) + 2 * s.lam * κ) (T.q j) (shiftedX B 6)
      (fun x => (x.val : ZMod (p ^ n))) (stabilizerProj (shiftedX B 6) cutAtSix) := by
  have hFactor18 := shiftedX_determined B (fst_factors_through_pair B.X (pair2 E B.Y)) (determined_by_trans (snd_factors_through_pair _ _) (snd_factors_through_pair _ _))
  have hDetE : determinedBy E (pair2 B.X (pair2 E B.Y)) := by prove_determined_by
  have hDetLift : determinedBy (project2 (p ^ n) (lift2 B.X)) (pair2 B.X (pair2 E B.Y)) := by prove_determined_by
  have small : ∀ v : ℕ, v ≤ 6 →
      prob (fun ω => linearCombo (project2 _ (lift2 B.X)) E v ω ≠ ((shiftedX B v ω).val : ZMod (p ^ n))) ≤ 2 * s.J⁻¹ ^ 4 := fun v hvProp => by
    have := sz.linePoint_shift_error_le B (prob_eq_zero_of_impossible (A := fun ω => project2 (p ^ n) (lift2 B.X) ω ≠ _) fun _ h => h rfl).le hMismatchBound5 hvProp
    simp only [project2, lift2, Int.cast_natCast] at this ⊢
    linarith [sz.share, sz.error_nonneg]
  have hSmallSix := small 6 le_rfl
  rw [Nat.cast_ofNat] at hSmallSix
  refine tower_shift_bound_of_three_moves ok hp hj (.inl rfl) (hi.1.pair2 hi.2.1) hE hDetE hDetLift (c := fun v => s.lambdaNNReal • partitionValue W (shiftedX B (sampleDegrees v)))
    (fun v => fixed_smul ((partitionElement_fixedByStabilizer (hi.1.rename2 _)).mono (hFactor18 _)) _) (fun v L hL iL => ?_) hBoundE2 hπ (hFactor18 6) hSmallSix
  have hf := eqv_smul (T.prepend_digit_symmetric j hj).eqv s.lambdaNNReal
  have le := (T.stage_identity j hj).smul s.lambdaNNReal
  have hApplied := shift_eq_of_le_partition hf le hL (indep_of_determined_right iL (hFactor18 (sampleDegrees v))) fun x => (x.val : ZMod (p ^ n))
  have hShiftOk := ok.conditionalEntropy_le_error_bound.dist_le_of_le hf le (shift hL iL (line_point_factors_through hDetLift hDetE (sampleDegrees v))).1
    (shift (f := fun ω => ((shiftedX B (sampleDegrees v) ω).val : ZMod (p ^ n))) hL iL fun _ _ e => by simp only [hFactor18 _ _ _ e]).1
    ((prob_mono fun ω h e => h (congrArg (L ω + ·) e)).trans (small _ (sampleDegrees_le_six v)))
  rw [show (s.lambdaNNReal : ℝ) = s.lam from ok.coe_lambda_to_nnreal] at hShiftOk
  exact le_trans (hApplied ▸ dist_box_le_left _ _ _) hShiftOk
theorem _root_.ArithmeticCore.Scales.projected_six_orbit_exact_upper : ApproxLe 0 (orbitExtension (shiftedX B 6) (stabilizerProj (shiftedX B 6) cutAtSix)) fun X => upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam • partitionValue W X := by
  have hFactor18 := shiftedX_determined B (fst_factors_through_pair B.X (pair2 E B.Y)) (determined_by_trans (snd_factors_through_pair _ _) (snd_factors_through_pair _ _))
  have hNondegX : ∀ v, Uniform2 (shiftedX B v) := fun v => (nondegenerate_pair_iff.1 (sz.nondegenerate_shifted_pair B v)).1
  have hScaledVectorCondition : ∀ v, Invariant2 (pair2 B.X (pair2 E B.Y)) (s.lambdaNNReal • partitionValue W (shiftedX B v)) := fun v =>
    fixed_smul ((partitionElement_fixedByStabilizer (hNondegX v).1).mono (hFactor18 v)) _
  have hPairFixed : Invariant2 (pair2 B.X (pair2 E B.Y)) (s.lambdaNNReal • T.G j E) :=
    fixed_smul (((T.up_symmetric j hj.le).eqv.perm_apply_eq_of_fixes_torsion hE).mono (by prove_determined_by)) _
  obtain ⟨X₀, h₀, i₀⟩ := exists_nondegenerate_indep (ZMod q) (hi.1.pair2 hi.2.1)
  obtain ⟨g, hgMem, hFactors⟩ := exists_rename_add_independent (f := X₀) (nondegenerate_pair_iff.1 (B.exists_uniform_multiplier_of_lifts sz.two sz.two_le_qPrime)).1 (i₀.box_assoc2 hi).2
    (fst_factors_through_pair _ _)
  have g₀ : rename2 g X₀ = X₀ := rename_eq_of_factors_through hFactors (fst_factors_through_pair _ _)
  have hFixE : rename2 g E = E := rename_eq_of_factors_through hFactors (by prove_determined_by)
  have hFixed := rename_shiftedX_add B hgMem (rename_eq_of_factors_through hFactors (by prove_determined_by))
  have hNondegAll : ∀ v, Uniform2 (pair2 (shiftedX B v) X₀) := fun v => nondegenerate_pair_linear_forms (hNondegX v) h₀ (indep_of_determined_right i₀ (hFactor18 v)).symm
  have keep := projected_triple_shift_invariant hp ok.cut_add_shift_eq_three_lambda h₀ i₀ (hFactor18 6) (fun v => fixed_box (hScaledVectorCondition (sampleDegrees v)) hPairFixed) g₀ (hFixed 6) fun v => by
    rw [(dist_box_and_assoc_of_indep i₀ ((polar_partitionElement h₀.1).smul _) (fixed_smul (partitionElement_fixedByStabilizer h₀.1) _) (hScaledVectorCondition _) hPairFixed).2, smul_box2, Sc.lambdaNNReal, ← smul_box,
      smul_comm g, smul_comm g, smul_box2, smul_partitionElement g h₀.1, smul_partitionElement g (hNondegX _).1, (T.up_symmetric j hj.le).eqv g _ hE, g₀, hFixE, hFixed,
      box_comm (partitionValue W X₀), partition_element_le_self _ _ (hNondegAll _), box_comm (partitionValue W X₀)]
  obtain ⟨eqv, base⟩ := orbit_extension_eqv_and_base (hNondegX 6) (fixed_proj (shiftedX B 6) cutAtSix)
  refine approx_le_of_one_uniform_pair eqv (eqv_smul partitionElement_equivariant _) (hNondegAll 6) ?_
  rw [← hFixed, orbit_extension_apply_smul (fixed_proj _ cutAtSix), base, hBoundE2, keep, dist_self]
theorem _root_.ArithmeticCore.Scales.tower_bound_projected_six (hMismatchBound5 : prob (fun ω => E ω ≠ project2 _ (lift2 B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ} (hπ : norm2 (fixedProj cutAtSix) ≤ π) :
    TaggedSlotIndex T j (5 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π)) (orbitExtension (shiftedX B 6) (stabilizerProj (shiftedX B 6) cutAtSix)) := by
  have hNondegX := (nondegenerate_pair_iff.1 (sz.nondegenerate_shifted_pair B 6)).1
  refine ⟨(orbit_extension_eqv_and_base hNondegX (fixed_proj _ cutAtSix)).1, fun X' hX' L hL iL => ?_,
    fun X X' hX => (ArithmeticCore.Scales.projected_six_orbit_exact_upper ok hp hj B sz hE hi hBoundE2 X X' hX).trans ?_⟩
  · obtain ⟨g, rfl⟩ := exists_renaming_of_fiberCount_eq hNondegX hX'
    rw [orbit_extension_apply_smul (fixed_proj _ cutAtSix)]
    exact (shift_bound_rename (T.q_equivariant j hj).eqv (ArithmeticCore.Scales.shift_bound_projected_six ok hp hj B sz hE hi hBoundE2 hMismatchBound5 hπ) g L hL iL).trans_eq (by ring)
  · have := ok.lam_nonneg
    have := ok.kappa_nonneg
    positivity
end AdmissibleFamily
theorem _root_.ArithmeticCore.Scales.exists_pair_fixed_tower_approximation : ∃ z : W.M.F, Invariant2 (pair2 B.X B.Y) z ∧
    (∀ E, PrimePowerApproximation s E (lift2 B.Y) → dist z (s.lambdaNNReal • partitionValue W B.X ⊞₂ s.lambdaNNReal • T.G j E) ≤ 2 * (s.lam * κ)) ∧
    ∀ π, norm2 (fixedProj (cutBoxAtSix (upperLevel (ArithmeticCore.Scales.etaOfScale s) s.lam) B z)) ≤ π →
      TaggedSlotIndex T j (17 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * (π + 6 * (s.lam * κ))))
        (orbitExtension B.pointAtSix (stabilizerProj B.pointAtSix (cutBoxAtSix (upperLevel (ArithmeticCore.Scales.etaOfScale s) s.lam) B z))) := by
  have uXY := B.exists_uniform_multiplier_of_lifts sz.two sz.two_le_qPrime
  obtain ⟨hNondegX, hNondegY, hIndep⟩ := nondegenerate_pair_iff.1 uXY
  obtain ⟨E₀, h₀, p₀⟩ := sz.approximate_Y B.Y hNondegY
  obtain ⟨E, hE, hi, pE⟩ := exists_indep_coupling_le_error (V := project2 _ (lift2 B.Y)) hIndep.symm (by prove_determined_by) h₀
  have hat : PrimePowerApproximation s E (lift2 B.Y) := ⟨hE, (pE.trans p₀).trans (by linarith [sz.share, sz.error_nonneg])⟩
  set z := stabilizerProj (pair2 B.X B.Y) (s.lambdaNNReal • partitionValue W B.X ⊞₂ s.lambdaNNReal • T.G j E)
  have hzFixed : Invariant2 (pair2 B.X B.Y) z := fixed_proj _ _
  have controlled_approx_of_same_point : ∀ E', PrimePowerApproximation s E' (lift2 B.Y) → dist z (s.lambdaNNReal • partitionValue W B.X ⊞₂ s.lambdaNNReal • T.G j E') ≤ 2 * (s.lam * κ) :=
    fun E' hCloseE => by
      have h₁ := dist_proj_le_of_stabilizer_bound (pair2 B.X B.Y) (s.lambdaNNReal • partitionValue W B.X ⊞₂ s.lambdaNNReal • T.G j E) (δ := s.lam * κ) fun g hg => by
        rw [smul_box2, fixed_smul (partitionElement_fixedByStabilizer hNondegX.1) _ g (rename_eq_of_factors_through hg (fst_factors_through_pair _ _)), smul_comm g,
          (T.up_symmetric j hj.le).eqv g _ hE]
        exact (dist_box_le_right _ _ _).trans (ArithmeticCore.Scales.dist_scaled_G_of_same_approximation ok hj (approx_rename_of_fixed hat uXY.1 (by prove_determined_by) hg) hat)
      have h₂ := (dist_box_le_right (s.lambdaNNReal • partitionValue W B.X) _ _).trans (ArithmeticCore.Scales.dist_scaled_G_of_same_approximation (T := T) ok hj hat hCloseE)
      linarith [dist_triangle_left z (s.lambdaNNReal • partitionValue W B.X ⊞₂ s.lambdaNNReal • T.G j E') (s.lambdaNNReal • partitionValue W B.X ⊞₂ s.lambdaNNReal • T.G j E)]
  refine ⟨z, hzFixed, controlled_approx_of_same_point, fun π hπ => ?_⟩
  set cutAtSix := cutThreePointAtSix (upperLevel (ArithmeticCore.Scales.etaOfScale s) s.lam) fun v => s.lambdaNNReal • partitionValue W (shiftedX B (sampleDegrees v)) ⊞₂ s.lambdaNNReal • T.G j E with hBoundE2
  have hSizeAtSix := (nondegenerate_pair_iff.1 (sz.nondegenerate_shifted_pair B 6)).1
  have close : dist cutAtSix (cutBoxAtSix (upperLevel (ArithmeticCore.Scales.etaOfScale s) s.lam) B z) ≤ 6 * (s.lam * κ) := by
    refine (dist_cut_three_point_le_sum hp (uXY.1.pair2 hE.1) uXY.1 (fun v => fixed_box (fixed_smul ((partitionElement_fixedByStabilizer (hNondegX.1.rename2 _)).mono
      (determined_by_trans (shiftedX_determined B (fst_factors_through_pair _ _) (snd_factors_through_pair _ _) _) (fst_factors_through_pair _ _))) _)
      (fixed_smul (((T.up_symmetric j hj.le).eqv.perm_apply_eq_of_fixes_torsion hE).mono (snd_factors_through_pair _ _)) _)) (fun v => fixedByStabilizer_shift_action B hzFixed _) _).trans
      ((Finset.sum_le_card_nsmul _ _ (2 * (s.lam * κ)) fun v _ => ?_).trans_eq (by simp; ring))
    have := controlled_approx_of_same_point _ (sz.approx_Y_rename_inv B hat (sampleDegrees v))
    rwa [← _root_.dist_smul (B.g (sampleDegrees v)), smul_box2, smul_comm (B.g _), smul_comm (B.g _), smul_partitionElement _ hNondegX.1,
      (T.up_symmetric j hj.le).eqv _ _ (hE.rename2 _), rename_inv_cancel, dist_comm] at this
  have main := ArithmeticCore.Scales.tower_bound_projected_six ok hp hj B sz hE hi.symm hBoundE2 (pE.trans p₀) ((norm_global_proj_le_add_dist _ _).trans (add_le_add hπ close))
  obtain ⟨eqv, base⟩ := orbit_extension_eqv_and_base hSizeAtSix (fixed_proj (shiftedX B 6) (cutBoxAtSix (upperLevel (ArithmeticCore.Scales.etaOfScale s) s.lam) B z))
  refine (main.controlled_approx_of_same_point eqv hSizeAtSix (e := 6 * (s.lam * κ)) ?_).mono (le_of_eq (by ring))
  rw [base, (orbit_extension_eqv_and_base hSizeAtSix (fixed_proj _ cutAtSix)).2]
  exact (dist_proj_le2 _ _ _).trans close
end EquivariantPartitions
end AuxiliaryTheory.PrimeCoordinates
