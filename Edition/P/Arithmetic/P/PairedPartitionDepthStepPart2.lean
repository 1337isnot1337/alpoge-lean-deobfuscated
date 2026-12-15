/- Reading edition
Shows how scaled partition elements combine with stabilizer-fixed vectors over paired
coordinate maps, relates level values to projections, and derives the next-depth statement
for tagged level functions using a nondegenerate independent extension.
-/

import P.Arithmetic.P.PreliminaryComparisonPrinciplesPart2

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions AuxiliaryTheory.PrimeCoordinates.TowerApproximation MetricCone

namespace ShiftLevelPartitionBound

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {Q : ℕ} [NeZero Q] {Δ Γ Θ : Type}

omit [NeZero p] in
theorem smul_partition_add_pair_eq {D : SampleDomain → Γ} {T : SampleDomain → Θ} {V : SampleDomain → Δ} (h : Indep D T) (hV : determinedBy V T) {a : W.M.F}
    (ha : PrimeCoordinates.Invariant2 T a) (l : ℝ≥0) : l • partitionValue W D ⊞₂ (a ⊞₂ l • partitionValue W V) = a ⊞₂ l • partitionValue W (pair2 D V) := by
  have hSmul := (polar_partitionElement (W := W) h.1).smul l
  have hFixedSmul : PrimeCoordinates.Invariant2 D (l • partitionValue W D) := fixed_smul (partitionElement_fixedByStabilizer h.1) l
  have hDetermined3 : PrimeCoordinates.Invariant2 T (l • partitionValue W V) := (fixed_smul (partitionElement_fixedByStabilizer (h.2.1.of_determined hV)) l).mono hV
  rw [(partitionElement_pair_of_indep (indep_of_determined_right h hV)).1, smul_box, box_comm a, (dist_box_and_assoc_of_indep h hSmul hFixedSmul hDetermined3 ha).2]
  exact box_comm _ _

omit [NeZero Q] in
theorem smul_partition_add_level_eq_proj {j : ℕ} {Z : SampleDomain → Δ} {x : Δ → ZMod Q} {a : W.M.F} {l : ℝ≥0} {Y : LevelFunction W j}
    (hY : isShiftModel Z x a l Y) (ha : PrimeCoordinates.Invariant2 Z a) {D E : SampleDomain → ZMod (p ^ j)} (hu : Uniform2 (pair2 D E))
    (hi : Indep (pair2 D E) Z) :
    l • partitionValue W D ⊞₂ Y E = stabilizerProj (pair2 D E) (a ⊞₂ l • partitionValue W (pair2 D (shift2 (x ∘ Z) (lift2 E)))) := by
  obtain ⟨-, hENondegenerate2, hIndepDE⟩ := nondegenerate_pair_iff.1 hu
  have hIndepDPair2 : Indep D (pair2 Z E) := indep_of_determined_right (indep_pair_of_pair_indep hIndepDE hi) (pair_determinedBy_restrict_union (snd_factors_through_pair _ _) (fst_factors_through_pair _ _))
  have hDetermined3 : determinedBy (shift2 (x ∘ Z) (lift2 E)) (pair2 Z E) := by prove_determined_by
  have hFixedPair : PrimeCoordinates.Invariant2 (pair2 Z E) (a ⊞₂ l • partitionValue W (shift2 (x ∘ Z) (lift2 E))) :=
    fixed_box (ha.mono (fst_factors_through_pair _ _)) (fixed_smul (partitionElement_fixedByStabilizer ((hIndepDPair2.2.1).of_determined hDetermined3)) l |>.mono hDetermined3)
  rw [hY.2 E hENondegenerate2 (indep_of_determined_left hi (snd_factors_through_pair _ _)), projectedShift2, stabilizer_proj_eq_of_mutual_dep (by prove_determined_by) (determined_by_integer_lift E),
    ← pair_proj_box_of_indep hIndepDPair2 (snd_factors_through_pair _ _) ((polar_partitionElement (W := W) hIndepDPair2.1).smul l) (fixed_smul (partitionElement_fixedByStabilizer hIndepDPair2.1) l) hFixedPair,
    smul_partition_add_pair_eq hIndepDPair2 hDetermined3 (ha.mono (fst_factors_through_pair _ _))]

theorem inv_cube_and_entropy_bound {n j : ℕ} {l θ R : ℝ≥0} {t J : ℝ} (hN : CutParameters p n l θ R t J) (hj : j ≤ n) (hQ : Real.log Q ≤ J) :
    J⁻¹ ^ 3 ≤ 1 / 2 ∧
      4 * l * √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q))) ≤ 1 := by
  obtain ⟨hn, ht, htJ⟩ := hN.partitionEntropy
  have hJGe : 16 ≤ J := by nlinarith
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have lp : 0 ≤ Real.log p := Real.log_nonneg hp
  have card : Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by exact_mod_cast NeZero.ne Q), Real.log_pow]
    have : (j : ℝ) * Real.log p ≤ n * Real.log p := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) lp
    linarith
  have hInvPos : 0 < J⁻¹ ^ 3 := by positivity
  have hInvLe : 2 * J⁻¹ ^ 3 ≤ 2⁻¹ := by
    have : J⁻¹ ≤ 16⁻¹ := inv_anti₀ (by norm_num) hJGe
    have : J⁻¹ ^ 3 ≤ 16⁻¹ ^ 3 := pow_le_pow_left₀ (by positivity) this 3
    norm_num at this ⊢
    linarith
  have mono : Real.binEntropy (J⁻¹ ^ 3) ≤ Real.binEntropy (2 * J⁻¹ ^ 3) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hInvPos.le, by linarith⟩ ⟨by linarith, hInvLe⟩ (by linarith)
  have inner : J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J⁻¹ ^ 3 * J := by
    nlinarith
  have root := Real.sqrt_le_sqrt (add_le_add mono inner)
  have := hN.conditionalEntropy_le_error_bound
  have hlNonneg : (0 : ℝ) ≤ l := l.2
  have s0 := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  exact ⟨by linarith, by nlinarith [mul_le_mul_of_nonneg_left root hlNonneg]⟩

end ShiftLevelPartitionBound

open ShiftLevelPartitionBound in
theorem compare_model_to_reference : ShiftLevelPartitionBound := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN hj hs hY hP
  obtain ⟨E, hENondegenerate2, hEProp⟩ := exists_nondegenerate_indep (ZMod (p ^ j)) hs.loc
  obtain ⟨D, uD, hIndepDPair2⟩ := exists_nondegenerate_indep (ZMod (p ^ j)) (hENondegenerate2.1.pair2 hs.loc)
  have hIndepDE : Indep D E := indep_of_determined_right hIndepDPair2 (fst_factors_through_pair _ _)
  have hIndep : Indep (pair2 D E) Z := (indep_pair_rotate hIndepDPair2 hEProp).symm
  set E' : SampleDomain → ZMod (p ^ j) := fun ω => E ω + D ω with hRenamed
  have hPair : determinedBy E' (pair2 D E) := by rw [hRenamed]; prove_determined_by
  obtain ⟨shifted, hShift⟩ := shift hENondegenerate2 hIndepDE.symm (factors_through_self D)
  have part : determinedBy (pair2 D E) (pair2 D E') := fun ω ω' e => by
    simp only [pair2, Prod.mk.injEq, hRenamed] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  have hIndepPairZ : Indep (pair2 D E') Z := indep_of_determined_left hIndep (pair_determinedBy_restrict_union (fst_factors_through_pair _ _) hPair)
  refine approx_le_of_one_uniform_pair hY.1 (eqv_smul partitionElement_equivariant l) (nondegenerate_pair_linear_forms hENondegenerate2 uD hIndepDE.symm) ?_
  rw [box_comm (Y _), box_comm (Y E), smul_partition_add_level_eq_proj hY hs.fix (nondegenerate_pair_linear_forms uD shifted hShift.symm) hIndepPairZ,
    smul_partition_add_level_eq_proj hY hs.fix (nondegenerate_pair_linear_forms uD hENondegenerate2 hIndepDE) hIndep, stabilizer_proj_eq_of_mutual_dep (pair_determinedBy_restrict_union (fst_factors_through_pair _ _) hPair) part]
  set S : ZMod (p ^ j) × ZMod (p ^ j) → ℤ := fun c => (c.1.val : ℤ) + c.2.val - ((c.2 + c.1).val : ℤ) with hS
  have size : ∀ ω, |(S (pair2 D E ω) : ℝ)| ≤ m ∧ (p : ℤ) ^ j ∣ S (pair2 D E ω) := fun ω => by
    refine ⟨?_, ?_⟩
    · have h₁ := (ZMod.val_lt (D ω)); have h₂ := ZMod.val_lt (E ω); have h₃ := ZMod.val_lt (E ω + D ω)
      have b₁ : ((D ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₁.le
      have b₂ : ((E ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₂.le
      have b₃ : ((E ω + D ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₃.le
      simp only [hS, pair2]
      push_cast
      rw [abs_le]
      constructor <;> linarith [hs.size.1, (Nat.cast_nonneg (D ω).val : (0 : ℝ) ≤ _),
        (Nat.cast_nonneg (E ω).val : (0 : ℝ) ≤ _), (Nat.cast_nonneg (E ω + D ω).val : (0 : ℝ) ≤ _)]
    · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [hS, pair2]
      push_cast
      simp
      abel
  obtain ⟨g, ⟨hgFactors, hgBound⟩, ga⟩ := hP (pair2 D E) S hIndep size
  have hRenameD : rename2 g D = D := rename_eq_of_factors_through hgFactors (fst_factors_through_pair _ _)
  have hRenameE : rename2 g E' = E' := rename_eq_of_factors_through hgFactors hPair
  set V := pair2 D (shift2 (x ∘ Z) (lift2 E')) with hV
  have hDetermined3 : determinedBy V (pair2 Z (pair2 D E)) := by rw [hV, hRenamed]; prove_determined_by
  have hLocV : Loc V := (hs.loc.pair2 hIndep.1).of_determined hDetermined3
  rw [← fixed_proj (pair2 D E) _ g hgFactors, smul_stabilizer_proj, hgFactors]
  refine (dist_proj_le2 _ _ _).trans ?_
  have hRenameV : rename2 g V = pair2 D (shift2 (rename2 g (x ∘ Z)) (lift2 E')) := by
    show pair2 (rename2 g D) (shift2 (rename2 g (x ∘ Z)) (lift2 (rename2 g E'))) = _
    rw [hRenameD, hRenameE]
  rw [smul_box2, smul_comm, smul_partitionElement g hLocV, hRenameV]
  refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
  have iX : Indep (x ∘ Z) (pair2 D E) := indep_of_determined_left hIndep.symm fun ω ω' e => by simp only [Function.comp, e]
  obtain ⟨u₁, i₁⟩ := nondegenerate_indep_integer_shift (V := lift2 E') hs.exists_uniform_multiplier_of_lifts iX (by rw [hRenamed]; prove_determined_by)
  obtain ⟨hIndepFirst, i₂⟩ := nondegenerate_indep_integer_shift (V := lift2 E) hs.exists_uniform_multiplier_of_lifts iX (by prove_determined_by)
  obtain ⟨u₃, i₃⟩ := nondegenerate_indep_integer_shift (V := lift2 D) hIndepFirst i₂ (by prove_determined_by)
  have hNondegV : Uniform2 V := nondegenerate_pair_linear_forms uD u₁ (indep_of_determined_right i₁ (fst_factors_through_pair _ _)).symm
  have hRenamed2 := hNondegV.rename2 g
  rw [hRenameV] at hRenamed2
  have hNondegThree := nondegenerate_pair_linear_forms uD u₃ (indep_of_determined_right i₃ (fst_factors_through_pair _ _)).symm
  have hPartitionEq : partitionValue W (pair2 D (shift2 (x ∘ Z) (lift2 E))) = partitionValue W (pair2 D (shift2 (shift2 (x ∘ Z) (lift2 E)) (lift2 D))) := by
    refine partitionElement_eq_of_refines (fun ω ω' e => ?_) fun ω ω' e => ?_ <;> simp only [pair2, shift2, lift2, Prod.mk.injEq] at e ⊢ <;>
      obtain ⟨e₁, e₂⟩ := e
    · rw [e₁] at e₂
      exact ⟨e₁, add_right_cancel e₂⟩
    · exact ⟨e₁, by rw [e₂, e₁]⟩
  have hpr : prob (fun ω => pair2 D (shift2 (rename2 g (x ∘ Z)) (lift2 E')) ω ≠ pair2 D (shift2 (shift2 (x ∘ Z) (lift2 E)) (lift2 D)) ω) ≤
      J⁻¹ ^ 3 := by
    refine (prob_mono fun ω hOmegaMem => ?_).trans hgBound
    intro heq
    apply hOmegaMem
    simp only [pair2, shift2, Prod.mk.injEq, true_and]
    rw [heq]
    simp only [shift2, hS, lift2, hRenamed, pair2, Function.comp]
    push_cast
    ring
  obtain ⟨hEntropyMono, hEntropyBound⟩ := inv_cube_and_entropy_bound hN hj hs.size.2.2
  have hControlledApprox := dist_le_entropy_of_approx_le (eqv_smul (partitionElement_equivariant (W := W)) l) (app_le_app_iff.1 ((partition_element_le_self (W := W)).smul l)) hRenamed2 hNondegThree hpr hEntropyMono
  rw [hPartitionEq]
  linarith

end ArithmeticCore.E.PreliminaryApproximation
