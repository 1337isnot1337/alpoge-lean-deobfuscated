/- Reading edition
Under CutParameters and log Q ≤ J, bounds dist (l • partitionValue W A) (l •
partitionValue W B) ≤ 1 via entropy when uniform A, B disagree on measure ≤ 2J⁻³, and
derives ShiftLevelApproximation from IndependentExtension using an approximate shift.
-/

import P.Arithmetic.P.PreliminaryComparisonPrinciples

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

namespace ShiftLevelApproximation

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense]

theorem dist_partition_le_one_of_close {n Q : ℕ} [NeZero Q] {l θ R : ℝ≥0} {t J : ℝ} (hN : CutParameters p n l θ R t J)
    (hQ : Real.log Q ≤ J) {A B : SampleDomain → ZMod Q} (hA : Uniform2 A) (hB : Uniform2 B)
    (hAB : prob (fun ω => A ω ≠ B ω) ≤ 2 * J⁻¹ ^ 3) : dist (l • partitionValue W A) (l • partitionValue W B) ≤ 1 := by
  have hSixteenLeJ : 16 ≤ J := by nlinarith [hN.logModulusBounds.2.1, hN.logModulusBounds.2.2]
  have hInvCubeLeQuarter : J⁻¹ ^ 3 ≤ 1 / 4 := by
    rw [inv_pow]
    have h4 : (4 : ℝ) ≤ J ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hSixteenLeJ 3)
    exact inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact h4)
  have hTwiceInvCubeNonneg : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
  have h := dist_le_entropy_of_approx_le (x := fun E : SampleDomain → ZMod Q => l • partitionValue W E) (eqv_smul partitionElement_equivariant l) (app_le_app_iff.1 (partition_element_le_self.smul l)) hA hB hAB (by linarith)
  rw [ZMod.card] at h
  have hs : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log Q) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
    gcongr
  have hl : 0 ≤ (l : ℝ) := l.coe_nonneg
  nlinarith [hN.scaled_binEntropy_bound, mul_le_mul_of_nonneg_left hs hl]

end ShiftLevelApproximation

open ShiftLevelApproximation in
theorem shiftLevelApproximation_of_independentExtension (hIndepExt : IndependentExtension) : ShiftLevelApproximation := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN _ hS hY hP V hVRange hV E hNondegE hat
  obtain ⟨g, hRenameV, hIndepPairZ⟩ := hIndepExt hVRange hNondegE.1
  have hNondegEPrime : Uniform2 (rename2 g E) := hNondegE.rename2 g
  have hRenameMismatchLe : prob (fun ω => rename2 g E ω ≠ project2 _ V ω) ≤ J⁻¹ ^ 4 := by
    have loc : Loc fun ω => E ω ≠ project2 (p ^ j) V ω := (hNondegE.1.pair2 hVRange.1).of_determined (by prove_determined_by)
    rw [← hRenameV]
    exact (prob_rename g loc).trans_le hat
  have red : dist (projectedShift2 Z x a l V) (Y E) = dist (projectedShift2 Z x a l V) (Y (rename2 g E)) := by
    have hSmulFixed : g • projectedShift2 Z x a l V = projectedShift2 Z x a l V := fixed_proj V _ g hRenameV
    rw [← hY.1 g E hNondegE, ← _root_.dist_smul g, hSmulFixed]
  rw [red, hY.2 _ hNondegEPrime (TowerApproximation.indep_of_determined_left hIndepPairZ (TowerApproximation.fst_factors_through_pair _ _))]
  clear red hat
  generalize rename2 g E = E' at hNondegEPrime hRenameMismatchLe hIndepPairZ
  let S : ZMod (p ^ j) × ℤ → ℤ := fun e => if e.1 = (e.2 : ZMod (p ^ j)) then e.2 - ((e.1.val : ℕ) : ℤ) else 0
  have hS' : ∀ ω, E' ω = project2 _ V ω → S (pair2 E' V ω) = V ω - lift2 E' ω := fun ω e => ite_eq_left e
  obtain ⟨h, ⟨hT, hTransform⟩, ha⟩ := hP (pair2 E' V) S hIndepPairZ fun ω => by
    have hm := hS.size.1
    have hVBounds := abs_le.1 (show |(V ω : ℝ)| ≤ m / 2 by linarith [hV ω])
    have h₁ : ((E' ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast (ZMod.val_lt (E' ω)).le
    by_cases e : E' ω = project2 _ V ω
    · rw [hS' ω e]
      refine ⟨?_, ?_⟩
      · simp only [lift2]
        push_cast
        rw [abs_le]
        constructor <;> linarith [(E' ω).val.cast_nonneg (α := ℝ)]
      · have c : ((V ω - lift2 E' ω : ℤ) : ZMod (p ^ j)) = 0 := by
          rw [Int.cast_sub, TowerApproximation.integer_lift_cast_eq, e, project2, sub_self]
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ j)).1 c
    · have : S (pair2 E' V ω) = 0 := ite_eq_right e
      rw [this]
      exact ⟨by rw [Int.cast_zero, abs_zero]; linarith [pow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) j], dvd_zero _⟩
  have hRenameEPrime : rename2 h E' = E' := rename_eq_of_factors_through hT (TowerApproximation.fst_factors_through_pair _ _)
  have iX : Indep (x ∘ Z) (pair2 E' V) := TowerApproximation.indep_of_determined_left hIndepPairZ.symm fun _ _ e => congrArg x e
  obtain ⟨hLiftShiftNondeg, -⟩ := TowerApproximation.nondegenerate_indep_integer_shift (V := lift2 E') hS.uniform iX (by prove_determined_by)
  obtain ⟨hVShiftNondeg, -⟩ := TowerApproximation.nondegenerate_indep_integer_shift (V := V) hS.uniform iX (by prove_determined_by)
  have hRenameShift : rename2 h (shift2 (x ∘ Z) (lift2 E')) = shift2 (rename2 h (x ∘ Z)) (lift2 E') := by
    conv_rhs => rw [← hRenameEPrime]
    rfl
  have hShiftMismatchLe : prob (fun ω => shift2 (rename2 h (x ∘ Z)) (lift2 E') ω ≠ shift2 (x ∘ Z) V ω) ≤ 2 * J⁻¹ ^ 3 := by
    have hOneLeJ : 1 ≤ J := by nlinarith [hN.logModulusBounds.2.1, hN.logModulusBounds.2.2]
    have hInvFourthLeCube : J⁻¹ ^ 4 ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hOneLeJ) (by norm_num)
    refine (TowerApproximation.event_measure_le_add_of_imp_or hTransform hRenameMismatchLe fun ω h₁ h₂ => ?_).trans (by linarith)
    push Not at h₁ h₂ ⊢
    simp only [shift2] at h₁ ⊢
    rw [h₁]
    simp only [Function.comp_apply]
    rw [hS' ω h₂]
    push_cast
    ring
  have hu : dist (h • (a ⊞₂ l • partitionValue W (shift2 (x ∘ Z) (lift2 E')))) (a ⊞₂ l • partitionValue W (shift2 (x ∘ Z) V)) ≤ d + 1 := by
    rw [smul_box2, smul_comm h l, partitionElement_equivariant h _ hLiftShiftNondeg, hRenameShift]
    exact (dist_box_le_add_dist _ _ _ _).trans (add_le_add ha
      (dist_partition_le_one_of_close hN hS.size.2.2 (hRenameShift ▸ hLiftShiftNondeg.rename2 h) hVShiftNondeg hShiftMismatchLe))
  have f₁ : Invariant2 (pair2 Z E') (a ⊞₂ l • partitionValue W (shift2 (x ∘ Z) (lift2 E'))) :=
    fixed_box (hS.fix.mono (TowerApproximation.fst_factors_through_pair _ _)) (fixed_smul ((partitionElement_equivariant.invariant_of_uniform hLiftShiftNondeg).mono (by prove_determined_by)) l)
  have f₂ : Invariant2 (pair2 Z V) (a ⊞₂ l • partitionValue W (shift2 (x ∘ Z) V)) :=
    fixed_box (hS.fix.mono (TowerApproximation.fst_factors_through_pair _ _)) (fixed_smul ((partitionElement_equivariant.invariant_of_uniform hVShiftNondeg).mono (by prove_determined_by)) l)
  have p₁ := proj_eq_of_indep_factor hIndepPairZ.symm (TowerApproximation.fst_factors_through_pair _ _) f₁
  rw [stabilizer_proj_eq_of_mutual_dep (TowerApproximation.determined_by_integer_lift E') (by prove_determined_by)] at p₁
  have p₂ := proj_eq_of_indep_factor hIndepPairZ.symm (TowerApproximation.snd_factors_through_pair _ _) f₂
  have p₃ := smul_stabilizer_proj h (pair2 E' V) (a ⊞₂ l • partitionValue W (shift2 (x ∘ Z) (lift2 E')))
  rw [hT, fixed_proj _ _ h hT] at p₃
  unfold projectedShift2
  rw [← p₁, ← p₂, p₃, dist_comm]
  exact (dist_proj_le2 _ _ _).trans hu

end ArithmeticCore.E.PreliminaryApproximation
