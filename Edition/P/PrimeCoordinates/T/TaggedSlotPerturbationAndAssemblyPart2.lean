/- Reading edition
Shows the tagged slot property survives equivariant perturbation with a doubled error,
then combines shift approximation, cut-at-six projection and height estimates to build a
point satisfying it.
-/

module

public import P.PrimeCoordinates.A.ApproximateLiftBoxBoundsPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone TowerApproximation EquivariantPartitions

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {Γ Δ : Type} {n : ℕ}

theorem TaggedSlotIndex.controlled_approx_of_same_point {lam η : ℝ} {T : TowerConstants2 W n lam η} {q : ℕ} [NeZero q] {j δ e}
    {yo approxMap2 : (SampleDomain → ZMod q) → W.M.F} (h : TaggedSlotIndex T j δ yo) (h' : Eqv approxMap2) {X : SampleDomain → ZMod q}
    (hX : Uniform2 X) (hd : dist (yo X) (approxMap2 X) ≤ e) : TaggedSlotIndex T j (δ + 2 * e) approxMap2 := by
  have d : ∀ X', Uniform2 X' → dist (yo X') (approxMap2 X') ≤ e := fun X' hX' =>
    (dist_eq_of_eqv h.eqv h' hX hX').trans_le hd
  refine ⟨h', fun X' hX' E hE hi => ?_, fun E E' hE => ?_⟩
  · set a := T.q j fun ω => E ω + ((X' ω).val : ZMod (p ^ n))
    linarith [h.down2 X' hX' E hE hi, dist_triangle4 (a ⊞₂ approxMap2 X') (a ⊞₂ yo X') (T.q j E ⊞₂ yo X')
      (T.q j E ⊞₂ approxMap2 X'), dist_box_le_right a (approxMap2 X') (yo X'),
      dist_box_le_right (T.q j E) (yo X') (approxMap2 X'), d X' hX', dist_comm (yo X') (approxMap2 X')]
  · set F := upperScaleNN η lam • partitionValue W E'
    set y := yo fun ω => E ω + E' ω
    linarith [h.up E E' hE, dist_triangle4 (approxMap2 (fun ω => E ω + E' ω) ⊞₂ F) (y ⊞₂ F) (yo E ⊞₂ F)
      (approxMap2 E ⊞₂ F), dist_box_le_left (approxMap2 fun ω => E ω + E' ω) y F, dist_box_le_left (yo E) (approxMap2 E) F,
      d _ (nondegenerate_pair_add_left hE), d E (nondegenerate_pair_iff.1 hE).1, dist_comm y (approxMap2 fun ω => E ω + E' ω)]

namespace EquivariantPartitions
variable [W.IsDense]
private theorem determinedBy_pair_box {q q' m : ℕ} (B : Box q q') (E : SampleDomain → ZMod m) :
    (∀ v, determinedBy (shiftedX B v) (pair2 B.X (pair2 E B.Y))) ∧ determinedBy E (pair2 B.X (pair2 E B.Y)) :=
  ⟨shiftedX_determined B (fst_factors_through_pair _ _) fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).2,
    fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1⟩

omit [NeZero p] in
theorem projected_triple_shift_invariant [Fintype Γ] [AddCommGroup Γ] (hp : 7 ≤ p) {l θ ϱ : ℝ≥0} (hGammaLe10 : θ + ϱ = 3 * l)
    {X₀ C : SampleDomain → Γ} {Z : SampleDomain → Δ} (h₀ : Uniform2 X₀) (hi : Indep X₀ Z) (hC : determinedBy C Z)
    {y : Fin 3 → W.M.F} (hy : ∀ v, Invariant2 Z (y v)) {g : RenamingGroup} (g₀ : rename2 g X₀ = X₀)
    (hRenameEq2 : rename2 g C = fun ω => C ω + X₀ ω)
    (gy : ∀ v, g • (l • partitionValue W X₀ ⊞₂ y v) = l • partitionValue W X₀ ⊞₂ y v) :
    g • stabilizerProj C (cutThreePointAtSix θ y) ⊞₂ ϱ • partitionValue W X₀ = stabilizerProj C (cutThreePointAtSix θ y) ⊞₂ ϱ • partitionValue W X₀ := by
  have key : g • (ϱ • partitionValue W X₀ ⊞₂ cutThreePointAtSix θ y) = ϱ • partitionValue W X₀ ⊞₂ cutThreePointAtSix θ y := by
    have split : cutThreePointAtSix θ (fun v => l • partitionValue W X₀ ⊞₂ y v) = ϱ • partitionValue W X₀ ⊞₂ cutThreePointAtSix θ y := by
      rw [cutThreePointAtSix, eval_int_add_indep_partition (injective_cast_zero_two_three hp) h₀ hi hy, Nat.cast_ofNat, weight_cut_scaled_partition_box h₀ hi (fixed_by_stabilizer_eval_int (injective_cast_zero_two_three hp) hy 6)
        (by rw [← hGammaLe10]; exact le_self_add), ← hGammaLe10, add_tsub_cancel_left]
    rw [← split, smul_cut_three_point hp (h₀.1.pair2 hi.2.1) fun v =>
      fixed_box (fixed_smul ((partitionElement_fixedByStabilizer h₀.1).mono (fst_factors_through_pair _ _)) _) ((hy v).mono (snd_factors_through_pair _ _))]
    simp only [gy]
  have proj := pair_proj_box_of_indep hi hC ((polar_partitionElement h₀.1).smul ϱ) (fixed_smul (partitionElement_fixedByStabilizer h₀.1) ϱ)
    (fixed_cut_three_point hp hi.2.1 hy θ)
  have e := congrArg (g • ·) proj
  rw [smul_stabilizer_proj, key, show rename2 g (pair2 X₀ C) = pair2 (rename2 g X₀) (rename2 g C) from rfl, g₀, hRenameEq2,
    stabilizer_proj_eq_of_mutual_dep (Z' := pair2 X₀ C) ?_ ?_, proj, smul_box2, smul_comm g ϱ, smul_partitionElement g h₀.1, g₀] at e
  · rw [box_comm, ← e, box_comm]
  · prove_determined_by
  · intro ω ω' h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    simp only [pair2, h₁] at h₂ ⊢
    rw [add_right_cancel h₂]

variable {s : Sc} {T : TowerConstants2 W n s.lam s.etaOfScale} {κ ℓ : ℝ}
  (ok : withinBounds (p ^ n) s.lam s.etaOfScale (2 * s.J⁻¹ ^ 4) κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ}
  [NeZero q] [NeZero q'] (B : Box q q') (sz : TranscendenceBasisAlgSize s (p ^ n) q q')
include ok hj
omit hp in
theorem dist_scaled_G_of_same_approximation {E E' : SampleDomain → ZMod (p ^ n)} {V : SampleDomain → ℤ} (h : PrimePowerApproximation s E V) (h' : PrimePowerApproximation s E' V) :
    dist (s.lambdaNNReal • T.G j E) (s.lambdaNNReal • T.G j E') ≤ s.lam * κ := by
  have := ok.conditionalEntropy_le_error_bound.dist_le_of_le (eqv_smul (T.up_symmetric j hj.le).eqv s.lambdaNNReal) ((T.generator_mono j hj.le).smul s.lambdaNNReal) h.1 h'.1
    (approx_disagreement_prob_le h h')
  rwa [Sc.lambdaNNReal, ok.coe_lambda_to_nnreal] at this

include hp sz
section AdmissibleFamily
variable {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) (hi : Indep B.X (pair2 E B.Y)) {cutAtSix : W.M.F}
  (hBoundE2 : cutAtSix = cutThreePointAtSix (upperLevel s.etaOfScale s.lam) fun v => s.lambdaNNReal • partitionValue W (shiftedX B (sampleDegrees v)) ⊞₂ s.lambdaNNReal • T.G j E)
include hE hi hBoundE2
theorem shift_bound_projected_six (hMismatchBound5 : prob (fun ω => E ω ≠ project2 _ (lift2 B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ}
    (hπ : norm2 (fixedProj cutAtSix) ≤ π) :
    ApproxShiftInvariant (3 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π) + 2 * s.lam * κ) (T.q j) (shiftedX B 6)
      (fun x => (x.val : ZMod (p ^ n))) (stabilizerProj (shiftedX B 6) cutAtSix) := by
  obtain ⟨hBSpec17, hD⟩ := determinedBy_pair_box B E
  have hV : determinedBy (project2 (p ^ n) (lift2 B.X)) (pair2 B.X (pair2 E B.Y)) := fun _ _ e => by
    simp only [project2, lift2, (Prod.mk.inj e).1]
  have tau : ∀ v : ℕ, v ≤ 6 →
      prob (fun ω => linearCombo (project2 (p ^ n) (lift2 B.X)) E v ω ≠ project2 (p ^ n) (lift2 (shiftedX B v)) ω) ≤ 2 * s.J⁻¹ ^ 4 :=
    fun v hVCondition => by
    linarith [sz.linePoint_shift_error_le B (E₁ := project2 (p ^ n) (lift2 B.X)) (a := 0) (by simp [prob]) hMismatchBound5 hVCondition, sz.share,
      sz.error_nonneg]
  refine tower_shift_bound_of_three_moves ok hp hj (.inl rfl) (hi.1.pair2 hi.2.1) hE hD hV
    (c := fun v => s.lambdaNNReal • partitionValue W (shiftedX B (sampleDegrees v))) (δ := s.lam * κ)
    (fun v => fixed_smul ((partitionElement_fixedByStabilizer (nondegenerate_pair_iff.1 (sz.nondegenerate_shifted_pair B _)).1.1).mono (hBSpec17 _)) _)
    (fun v L hL hVAux => ?_) hBoundE2 hπ (hBSpec17 6) ?_
  rotate_left
  · have hTauSix := tau 6 le_rfl
    simp only [Nat.cast_ofNat] at hTauSix
    exact (prob_mono fun ω h e => h (by rw [e]; simp [project2, lift2])).trans hTauSix
  have hx := eqv_smul (T.prepend_digit_symmetric j hj).eqv s.lambdaNNReal
  have hl := (T.stage_identity j hj).smul s.lambdaNNReal
  have hCastEstimate := shift_eq_of_le_partition hx hl hL (indep_of_determined_right hVAux (hBSpec17 (sampleDegrees v))) fun x => (x.val : ZMod (p ^ n))
  have conditionalEntropy_le_error_bound := ok.conditionalEntropy_le_error_bound.dist_le_of_le hx hl (shift hL hVAux (line_point_factors_through hV hD (sampleDegrees v))).1
    (shift (f := fun ω => ((shiftedX B (sampleDegrees v) ω).val : ZMod (p ^ n))) hL hVAux fun ω ω' e => by
      simp only [hBSpec17 (sampleDegrees v) ω ω' e]).1
    ((prob_mono fun ω h e => h (by rw [e]; simp [project2, lift2])).trans (tau _ (sampleDegrees_le_six v)))
  simp only [Sc.lambdaNNReal, ok.coe_lambda_to_nnreal] at hCastEstimate conditionalEntropy_le_error_bound ⊢
  rw [← hCastEstimate]
  exact (dist_box_le_left _ _ _).trans conditionalEntropy_le_error_bound

theorem projected_six_orbit_exact_upper : ApproxLe 0 (orbitExtension (shiftedX B 6) (stabilizerProj (shiftedX B 6) cutAtSix)) fun X => upperScaleNN s.etaOfScale s.lam • partitionValue W X := by
  obtain ⟨hBSpec17, hD⟩ := determinedBy_pair_box B E
  have hG := T.up_symmetric j hj.le
  have hEachNondeg : ∀ v, Uniform2 (shiftedX B v) := fun v => (nondegenerate_pair_iff.1 (sz.nondegenerate_shifted_pair B v)).1
  obtain ⟨hx, h₆⟩ := orbit_extension_eqv_and_base (hEachNondeg 6) (fixed_proj (shiftedX B 6) cutAtSix)
  obtain ⟨X₀, u₀, i₀⟩ := exists_nondegenerate_indep (ZMod q) (hi.1.pair2 hi.2.1)
  obtain ⟨g, hGSpec, hGEq⟩ := exists_rename_add_independent (nondegenerate_pair_iff.1 (B.exists_uniform_multiplier_of_lifts sz.two sz.two_le_qPrime)).1
    (indep_pair_of_pair_indep hi i₀.symm) (snd_factors_through_pair _ _)
  have hProjectedGEq := rename_shiftedX_add B hGSpec (funext fun ω => congrArg (·.1.2) (congrFun hGEq ω))
  have g₀ : rename2 g X₀ = X₀ := funext fun ω => congrArg Prod.snd (congrFun hGEq ω)
  have key := projected_triple_shift_invariant hp (l := s.lambdaNNReal) ok.cut_add_shift_eq_three_lambda u₀ i₀ (hBSpec17 6)
    (fun v => fixed_box (fixed_smul ((partitionElement_fixedByStabilizer (hEachNondeg (sampleDegrees v)).1).mono (hBSpec17 _)) s.lambdaNNReal)
      (fixed_smul ((hG.eqv.perm_apply_eq_of_fixes_torsion hE).mono hD) s.lambdaNNReal)) g₀ (hProjectedGEq 6) fun v => by
    rw [(dist_box_and_assoc_of_indep (indep_of_determined_right i₀ (pair_determinedBy_restrict_union (hBSpec17 _) hD)) ((polar_partitionElement u₀.1).smul _)
      (fixed_smul (partitionElement_fixedByStabilizer u₀.1) _) (fixed_smul ((partitionElement_fixedByStabilizer (hEachNondeg _).1).mono (fst_factors_through_pair _ _)) _)
      (fixed_smul ((hG.eqv.perm_apply_eq_of_fixes_torsion hE).mono (snd_factors_through_pair _ _)) _)).2, smul_box2, smul_box2, smul_comm g _ (partitionValue W X₀),
      smul_partitionElement g u₀.1, g₀, smul_comm g _ (partitionValue W _), smul_partitionElement g (hEachNondeg _).1, hProjectedGEq, smul_comm g _ (T.G j E),
      hG.eqv g E hE, show rename2 g E = E from funext fun ω => congrArg (·.1.1) (congrFun hGEq ω),
      box_comm (_ • partitionValue W X₀), ((partition_element_le_self (W := W) (Γ := ZMod q)).smul s.lambdaNNReal) _ X₀
        (nondegenerate_pair_linear_forms (hEachNondeg _) u₀ (indep_of_determined_right i₀ (hBSpec17 _)).symm)]
    exact congrArg (· ⊞₂ _) (box_comm _ _)
  rw [← hBoundE2] at key
  refine approx_le_of_one_uniform_pair hx (eqv_smul partitionElement_equivariant _) (nondegenerate_pair_linear_forms (hEachNondeg 6) u₀ (indep_of_determined_right i₀ (hBSpec17 6)).symm) ?_
  rw [← hProjectedGEq, ← hx g _ (hEachNondeg 6), h₆, key, dist_self]

theorem tower_bound_projected_six (hMismatchBound5 : prob (fun ω => E ω ≠ project2 _ (lift2 B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ}
    (hπ : norm2 (fixedProj cutAtSix) ≤ π) :
    TaggedSlotIndex T j (5 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π)) (orbitExtension (shiftedX B 6) (stabilizerProj (shiftedX B 6) cutAtSix)) := by
  have u₆ : Uniform2 (shiftedX B 6) := (nondegenerate_pair_iff.1 (sz.nondegenerate_shifted_pair B 6)).1
  obtain ⟨hx, h₆⟩ := orbit_extension_eqv_and_base u₆ (fixed_proj (shiftedX B 6) cutAtSix)
  refine ⟨hx, fun X hX => ?_, fun E₁ E₂ h => (projected_six_orbit_exact_upper ok hp hj B sz hE hi hBoundE2 E₁ E₂ h).trans
    (by linarith [mul_nonneg ok.lam_nonneg ok.kappa_nonneg, Real.sqrt_nonneg (20 * s.lam * ℓ * π)])⟩
  obtain ⟨g, rfl⟩ := exists_renaming_of_fiberCount_eq u₆ hX
  have down2 := shift_bound_rename (T.q_equivariant j hj).eqv (shift_bound_projected_six ok hp hj B sz hE hi hBoundE2 hMismatchBound5 hπ) g
  rw [← hx g _ u₆, h₆]
  exact fun E' hRenamed hi' => (down2 E' hRenamed hi').trans (le_of_eq (by ring))

end AdmissibleFamily

theorem exists_pair_fixed_tower_approximation : ∃ z : W.M.F, Invariant2 (pair2 B.X B.Y) z ∧
    (∀ E, PrimePowerApproximation s E (lift2 B.Y) → dist z (s.lambdaNNReal • partitionValue W B.X ⊞₂ s.lambdaNNReal • T.G j E) ≤ 2 * (s.lam * κ)) ∧
    ∀ π, norm2 (fixedProj (cutBoxAtSix (upperLevel s.etaOfScale s.lam) B z)) ≤ π →
      TaggedSlotIndex T j (17 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * (π + 6 * (s.lam * κ))))
        (orbitExtension B.pointAtSix (stabilizerProj B.pointAtSix (cutBoxAtSix (upperLevel s.etaOfScale s.lam) B z))) := by
  rw [show B.pointAtSix = shiftedX B 6 from rfl]
  have uXY := B.exists_uniform_multiplier_of_lifts sz.two sz.two_le_qPrime
  obtain ⟨hXNondeg, hYNondeg, hXYIndep⟩ := nondegenerate_pair_iff.1 uXY
  have hG := T.up_symmetric j hj.le
  obtain ⟨E₀, u₀, p₀⟩ := sz.approximate_Y B.Y hYNondeg
  obtain ⟨E, hE, hi, pE⟩ := exists_indep_coupling_le_error (V := project2 (p ^ n) (lift2 B.Y)) hXYIndep.symm
    (fun _ _ e => by simp only [project2, lift2, e]) u₀
  have hat : PrimePowerApproximation s E (lift2 B.Y) := ⟨hE, by linarith [pE.trans p₀, sz.share, sz.error_nonneg]⟩
  set u := s.lambdaNNReal • partitionValue W B.X ⊞₂ s.lambdaNNReal • T.G j E
  have controlled_approx_of_same_point : ∀ E', PrimePowerApproximation s E' (lift2 B.Y) →
      dist (stabilizerProj (pair2 B.X B.Y) u) (s.lambdaNNReal • partitionValue W B.X ⊞₂ s.lambdaNNReal • T.G j E') ≤ 2 * (s.lam * κ) :=
    fun E' hRenamed => ((dist_triangle_left _ _ u).trans (add_le_add
    (dist_proj_le_of_stabilizer_bound _ u fun g hg => by
      rw [smul_box2, smul_comm g, smul_partitionElement g hXNondeg.1, rename_eq_of_factors_through hg (fst_factors_through_pair _ _), smul_comm g,
        hG.eqv g E hE]
      exact (dist_box_le_right _ _ _).trans (dist_scaled_G_of_same_approximation ok hj (approx_rename_of_fixed hat uXY.1 (by prove_determined_by) hg) hat))
    ((dist_box_le_right _ _ _).trans (dist_scaled_G_of_same_approximation (T := T) ok hj hat hRenamed)))).trans_eq (two_mul _).symm
  refine ⟨_, fixed_proj _ _, controlled_approx_of_same_point, fun π hπ => ?_⟩
  obtain ⟨hBSpec17, hD⟩ := determinedBy_pair_box B E
  set cutAtSix := cutThreePointAtSix (upperLevel s.etaOfScale s.lam) fun v => s.lambdaNNReal • partitionValue W (shiftedX B (sampleDegrees v)) ⊞₂ s.lambdaNNReal • T.G j E with hBoundE2
  have close : dist cutAtSix (cutBoxAtSix (upperLevel s.etaOfScale s.lam) B (stabilizerProj (pair2 B.X B.Y) u)) ≤ 6 * (s.lam * κ) :=
    (dist_cut_three_point_le_sum hp (hi.2.1.pair2 hi.1) uXY.1 (fun v => fixed_box
      (fixed_smul ((partitionElement_fixedByStabilizer (nondegenerate_pair_iff.1 (sz.nondegenerate_shifted_pair B _)).1.1).mono (hBSpec17 _)) _)
      (fixed_smul ((hG.eqv.perm_apply_eq_of_fixes_torsion hE).mono hD) _)) (fun v => fixedByStabilizer_shift_action B (fixed_proj _ _) _) _).trans
      ((Finset.sum_le_card_nsmul _ _ (2 * (s.lam * κ)) fun v _ => by
        have := controlled_approx_of_same_point _ (sz.approx_Y_rename_inv B hat (sampleDegrees v))
        rwa [← _root_.dist_smul (B.g (sampleDegrees v)), smul_box2, smul_comm (B.g _), smul_comm (B.g _),
          smul_partitionElement _ hXNondeg.1, hG.eqv _ _ (hE.rename2 _), rename_inv_cancel, dist_comm] at this).trans_eq (by simp; ring))
  have u₆ : Uniform2 (shiftedX B 6) := (nondegenerate_pair_iff.1 (sz.nondegenerate_shifted_pair B 6)).1
  have e₁ := orbit_extension_eqv_and_base u₆ (fixed_proj _ cutAtSix)
  have e₂ := orbit_extension_eqv_and_base u₆ (fixed_proj (shiftedX B 6) (cutBoxAtSix (upperLevel s.etaOfScale s.lam) B (stabilizerProj (pair2 B.X B.Y) u)))
  refine ((tower_bound_projected_six ok hp hj B sz hE hi.symm hBoundE2 (pE.trans p₀) ((norm_global_proj_le_add_dist _ _).trans
    (add_le_add hπ close))).controlled_approx_of_same_point e₂.1 u₆ (e := 6 * (s.lam * κ)) ?_).mono (le_of_eq (by ring))
  rw [e₁.2, e₂.2]
  exact (dist_proj_le2 _ _ _).trans close

end EquivariantPartitions
end AuxiliaryTheory.PrimeCoordinates
