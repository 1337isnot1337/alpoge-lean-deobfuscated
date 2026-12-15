/- Reading edition
Proves the packaged statement that, under the standing parameter hypotheses, a level
function dominated by scaled partition elements reaches the next depth, starting from a
nondegenerate independent extension of the coordinates.
-/

import P.Arithmetic.P.PreliminaryComparisonPrinciples

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

theorem compare_approximation_to_model : ShiftLevelLowerBound := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y r hN hj hS hY hr hle hlo
  obtain ⟨P, hUnit2, hLocal2⟩ := exists_nondegenerate_indep (ZMod (p ^ j) × ZMod (p ^ j)) hS.loc
  set A : SampleDomain → ZMod (p ^ j) := fun ω => (P ω).1
  set E : SampleDomain → ZMod (p ^ j) := fun ω => (P ω).2
  have hP : pair2 A E = P := rfl
  rw [← hP] at hUnit2 hLocal2
  refine approx_le_of_one_uniform_pair hr.eqv hY.1 hUnit2 ?_
  obtain ⟨hFixed8, hENondegenerate2, hRest3⟩ := nondegenerate_pair_iff.1 hUnit2
  have iA : Indep A (pair2 E Z) := indep_pair_of_pair_indep hRest3 hLocal2
  have evenLinearForm : determinedBy E (pair2 E Z) := TowerApproximation.fst_factors_through_pair _ _
  have hLow2 : determinedBy Z (pair2 E Z) := TowerApproximation.snd_factors_through_pair _ _
  set X : SampleDomain → ZMod Q := x ∘ Z with hX
  set shifted : SampleDomain → ZMod Q := shift2 X (lift2 E) with hWProduct
  set F : W.M.F := l • partitionValue W shifted with hF
  have hFactorEZ : determinedBy shifted (pair2 E Z) := fun ω ω' h => by
    simp only [pair2, Prod.mk.injEq] at h
    simp [hWProduct, hX, shift2, lift2, h.1, h.2]
  have fa : Invariant2 (pair2 E Z) a := hS.fix.mono hLow2
  have fF2 : Invariant2 (pair2 E Z) F := fixed_smul ((partitionElement_fixedByStabilizer ((hENondegenerate2.1.pair2 hS.loc).of_determined hFactorEZ)).mono hFactorEZ) l
  have hFixed7 : Invariant2 (pair2 E Z) (a ⊞₂ F) := fixed_box fa fF2
  have hYE : Y E = stabilizerProj E (a ⊞₂ F) := by
    rw [hY.2 E hENondegenerate2 (TowerApproximation.indep_of_determined_left hLocal2 (TowerApproximation.snd_factors_through_pair A E)), projectedShift2]
    refine stabilizer_proj_eq_of_mutual_dep (fun ω ω' h => by simp [lift2, h]) (fun ω ω' h => ?_) _
    have := congrArg (Int.cast : ℤ → ZMod (p ^ j)) h
    rwa [TowerApproximation.integer_lift_cast_eq, TowerApproximation.integer_lift_cast_eq] at this
  have proj : ∀ S : SampleDomain → ZMod (p ^ j), Uniform2 S → Indep S (pair2 E Z) →
      stabilizerProj (pair2 S E) (r S ⊞₂ (a ⊞₂ F)) = r S ⊞₂ Y E := fun S uS hShiftIndep3 => by
    rw [hYE]
    exact pair_proj_box_of_indep hShiftIndep3 evenLinearForm (hr.outputNode S uS) (hr.eqv.perm_apply_eq_of_fixes_torsion uS) hFixed7
  obtain ⟨-, -, -, ⟨hlog, ht, htJ⟩, hEntropy⟩ := hN
  have hSixteenLeJ : 16 ≤ J := by nlinarith
  have hJNonneg : 0 < J := by linarith
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hinv : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) hSixteenLeJ
  have hInvPos : 0 ≤ J⁻¹ := inv_nonneg.2 hJNonneg.le
  have h3 : J⁻¹ ^ 3 ≤ J⁻¹ := pow_le_of_le_one hInvPos (by linarith) (by norm_num)
  have hPowLe5 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one hInvPos (by linarith) (by norm_num)
  have hpj : (0 : ℝ) ≤ (p : ℝ) ^ j := by positivity
  obtain ⟨hNondeg6, hShift3⟩ := TowerApproximation.shift hFixed8 iA evenLinearForm
  set Rx : SampleDomain → ZMod (p ^ j) := fun ω => ((x (Z ω)).val : ZMod (p ^ j)) with hRescale
  obtain ⟨uD, totalDepth⟩ := TowerApproximation.shift (f := fun ω => -Rx ω) hFixed8 iA fun ω ω' h => by
    simp only [pair2, Prod.mk.injEq] at h
    simp [hRescale, h.2]
  set D : SampleDomain → ZMod (p ^ j) := fun ω => A ω + -Rx ω with hD
  set κ : ZMod Q → ZMod (p ^ j) := fun w => (w.val : ZMod (p ^ j)) with hκ
  obtain ⟨hShift, hShiftSpec⟩ := TowerApproximation.shift (f := fun ω => κ (shifted ω)) uD totalDepth fun ω ω' h => congrArg κ (hFactorEZ ω ω' h)
  have wrap : prob (fun ω => A ω + E ω ≠ D ω + κ (shifted ω)) ≤ 2 * J⁻¹ ^ 3 := by
    have sub : ∀ ω, lift2 (shift2 X (lift2 E)) ω = lift2 X ω + lift2 E ω → A ω + E ω = D ω + κ (shifted ω) := fun ω hw => by
      have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ j)) hw
      simp only [lift2, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at h2
      simp only [hD, hκ, hRescale, hWProduct, hX]
      rw [show ((shift2 (x ∘ Z) (lift2 E) ω).val : ZMod (p ^ j)) = ((x (Z ω)).val : ZMod (p ^ j)) + E ω from h2]
      ring
    refine (TowerApproximation.prob_mono (B := fun ω => lift2 (shift2 X (lift2 E)) ω ≠ lift2 X ω + lift2 E ω)
      fun ω hNonzero hw => hNonzero (sub ω hw)).trans ?_
    have iX : Indep X (lift2 E) := TowerApproximation.indep_of_determined_right (TowerApproximation.indep_of_determined_left hLocal2.symm fun ω ω' h => by simp [hX, h])
      fun ω ω' h => by simp [pair2, lift2] at h ⊢; rw [h.2]
    refine (shift_wraparound_prob_le hS.exists_uniform_multiplier_of_lifts iX (m := m) fun ω => (TowerApproximation.abs_integerLift_le_modulus E ω).trans ?_).trans ?_
    · push_cast; linarith [hS.size.1]
    · rw [div_le_iff₀ hQ]
      have e : J⁻¹ ^ 5 * J ^ 5 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hJNonneg.ne', one_pow]
      have m0 : 0 ≤ m := by linarith [hS.size.1]
      nlinarith [hS.size.2.1, pow_nonneg hInvPos 5, pow_nonneg hInvPos 3]
  have c1 : dist (r (fun ω => A ω + E ω)) (r fun ω => D ω + κ (shifted ω)) ≤ 1 := by
    refine (dist_le_entropy_of_approx_le hr.eqv (app_le_app_iff.1 hle) hNondeg6 hShift wrap (by linarith)).trans ?_
    have card : Real.log (Fintype.card (ZMod (p ^ j))) ≤ J := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have := Real.log_nonneg (Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le)
      calc (j : ℝ) * Real.log p ≤ n * Real.log p := by gcongr
        _ ≤ J := hlog.trans htJ
    have le : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j)))) ≤
        √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
      gcongr
    have relativeMass : (0 : ℝ) ≤ l := l.coe_nonneg
    nlinarith [Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)]
  have hErr := hr.outputNode D uD
  have c2 : r (fun ω => D ω + κ (shifted ω)) ⊞₂ (a ⊞₂ F) = (r D ⊞₂ a) ⊞₂ F := by
    calc r (fun ω => D ω + κ (shifted ω)) ⊞₂ (a ⊞₂ F) = r (fun ω => D ω + κ (shifted ω)) ⊞₂ (F ⊞₂ a) := by rw [box_comm a F]
      _ = (r (fun ω => D ω + κ (shifted ω)) ⊞₂ F) ⊞₂ a :=
          (dist_box_and_assoc_of_indep hShiftSpec (hr.outputNode _ hShift) (hr.eqv.perm_apply_eq_of_fixes_torsion hShift) fF2 fa).2
      _ = (r D ⊞₂ F) ⊞₂ a := by rw [hF, shift_eq_of_le_partition hr.eqv hle uD (TowerApproximation.indep_of_determined_right totalDepth hFactorEZ)             κ]
      _ = r D ⊞₂ (a ⊞₂ F) := by rw [← (dist_box_and_assoc_of_indep totalDepth hErr (hr.eqv.perm_apply_eq_of_fixes_torsion uD) fF2 fa).2, box_comm F a]
      _ = (r D ⊞₂ a) ⊞₂ F := (dist_box_and_assoc_of_indep totalDepth hErr (hr.eqv.perm_apply_eq_of_fixes_torsion uD) fa fF2).2
  have finiteness_branch_of_auxiliary_results : dist ((r D ⊞₂ a) ⊞₂ F) (r A ⊞₂ (a ⊞₂ F)) ≤ d := by
    rw [(dist_box_and_assoc_of_indep iA (hr.outputNode A hFixed8) (hr.eqv.perm_apply_eq_of_fixes_torsion hFixed8) fa fF2).2]
    refine (dist_box_le_left _ _ _).trans ?_
    have back : (fun ω => D ω + ((x (Z ω)).val : ZMod (p ^ j))) = A := funext fun ω => by simp [hD, hRescale]
    have := hlo D uD (TowerApproximation.indep_of_determined_right totalDepth hLow2)
    beta_reduce at this
    rw [back] at this
    rwa [dist_comm]
  rw [← proj _ hNondeg6 hShift3, ← proj _ hFixed8 iA, stabilizer_proj_eq_of_mutual_dep (Z' := pair2 A E) (fun ω ω' h => by
      simp only [pair2, Prod.mk.injEq] at h ⊢; exact ⟨by rw [h.1, h.2], h.2⟩) (fun ω ω' h => by
      simp only [pair2, Prod.mk.injEq] at h ⊢; exact ⟨by simpa [h.2] using h.1, h.2⟩)]
  refine (dist_proj_le2 _ _ _).trans ((dist_triangle _ (r (fun ω => D ω + κ (shifted ω)) ⊞₂ (a ⊞₂ F)) _).trans ?_)
  have hNondegAll := (dist_box_le_left _ _ (a ⊞₂ F)).trans c1
  rw [c2] at hNondegAll ⊢
  linarith

end ArithmeticCore.E.PreliminaryApproximation
