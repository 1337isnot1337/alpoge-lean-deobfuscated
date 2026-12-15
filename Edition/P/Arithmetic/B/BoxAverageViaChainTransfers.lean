/- Reading edition
Combines the coordinate transfer and sheared chain transfer estimates to prove the box
average estimate, using norm bounds for partition elements, Lipschitz control under rare
disagreement, and extension of independent coordinate families.
-/

import P.Arithmetic.P.PreliminaryShiftAndLevelProperties
import P.PrimeCoordinates.S.StabilizerProjectionErrorBounds

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

theorem compare_approximation_to_model : ShiftLevelLowerBound := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y r hN hj hS hY hr hle hlo
  obtain ⟨P, hPairNondegenerate2, hPairIndep⟩ := exists_nondegenerate_indep (ZMod (p ^ j) × ZMod (p ^ j)) hS.loc
  set A : SampleDomain → ZMod (p ^ j) := fun ω => (P ω).1
  set E : SampleDomain → ZMod (p ^ j) := fun ω => (P ω).2
  have hP : pair2 A E = P := rfl
  rw [← hP] at hPairNondegenerate2 hPairIndep
  refine approx_le_of_one_uniform_pair hr.eqv hY.1 hPairNondegenerate2 ?_
  obtain ⟨hIndepLeft, hENondegenerate2, hAEIndep⟩ := nondegenerate_pair_iff.1 hPairNondegenerate2
  have iA : Indep A (pair2 E Z) := indep_pair_of_pair_indep hAEIndep hPairIndep
  have hEDetermined : determinedBy E (pair2 E Z) := TowerApproximation.fst_factors_through_pair _ _
  have hZDetermined : determinedBy Z (pair2 E Z) := TowerApproximation.snd_factors_through_pair _ _
  set X : SampleDomain → ZMod Q := x ∘ Z with hX
  set shifted : SampleDomain → ZMod Q := shift2 X (lift2 E) with hWProduct
  set F : W.M.F := l • partitionValue W shifted with hF
  have hShiftedDetermined : determinedBy shifted (pair2 E Z) := fun ω ω' h => by
    simp only [pair2, Prod.mk.injEq] at h
    simp [hWProduct, hX, shift2, lift2, h.1, h.2]
  have fa : Invariant2 (pair2 E Z) a := hS.fix.mono hZDetermined
  have hFFixed : Invariant2 (pair2 E Z) F := fixed_smul ((partitionElement_fixedByStabilizer ((hENondegenerate2.1.pair2 hS.loc).of_determined hShiftedDetermined)).mono hShiftedDetermined) l
  have hAddFFixed : Invariant2 (pair2 E Z) (a ⊞₂ F) := fixed_box fa hFFixed
  have hYE : Y E = stabilizerProj E (a ⊞₂ F) := by
    rw [hY.2 E hENondegenerate2 (TowerApproximation.indep_of_determined_left hPairIndep (TowerApproximation.snd_factors_through_pair A E)), projectedShift2]
    refine stabilizer_proj_eq_of_mutual_dep (fun ω ω' h => by simp [lift2, h]) (fun ω ω' h => ?_) _
    have := congrArg (Int.cast : ℤ → ZMod (p ^ j)) h
    rwa [TowerApproximation.integer_lift_cast_eq, TowerApproximation.integer_lift_cast_eq] at this
  have proj : ∀ S : SampleDomain → ZMod (p ^ j), Uniform2 S → Indep S (pair2 E Z) →
      stabilizerProj (pair2 S E) (r S ⊞₂ (a ⊞₂ F)) = r S ⊞₂ Y E := fun S uS hShiftIndep3 => by
    rw [hYE]
    exact pair_proj_box_of_indep hShiftIndep3 hEDetermined (hr.outputNode S uS) (hr.eqv.perm_apply_eq_of_fixes_torsion uS) hAddFFixed
  obtain ⟨-, -, -, ⟨hlog, ht, htJ⟩, hNAux⟩ := hN
  have hIndexJ : 16 ≤ J := by nlinarith
  have hJNonneg : 0 < J := by linarith
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hinv : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) hIndexJ
  have hInvJNonneg : 0 ≤ J⁻¹ := inv_nonneg.2 hJNonneg.le
  have h3 : J⁻¹ ^ 3 ≤ J⁻¹ := pow_le_of_le_one hInvJNonneg (by linarith) (by norm_num)
  have hInvFifthLeCube : J⁻¹ ^ 5 ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one hInvJNonneg (by linarith) (by norm_num)
  have hpj : (0 : ℝ) ≤ (p : ℝ) ^ j := by positivity
  obtain ⟨hShiftNondegenerate, hShiftIndep⟩ := TowerApproximation.shift hIndepLeft iA hEDetermined
  set Rx : SampleDomain → ZMod (p ^ j) := fun ω => ((x (Z ω)).val : ZMod (p ^ j)) with hRescale
  obtain ⟨uD, hDIndep⟩ := TowerApproximation.shift (f := fun ω => -Rx ω) hIndepLeft iA fun ω ω' h => by
    simp only [pair2, Prod.mk.injEq] at h
    simp [hRescale, h.2]
  set D : SampleDomain → ZMod (p ^ j) := fun ω => A ω + -Rx ω with hD
  set κ : ZMod Q → ZMod (p ^ j) := fun w => (w.val : ZMod (p ^ j)) with hκ
  obtain ⟨hShift, hShiftSpec⟩ := TowerApproximation.shift (f := fun ω => κ (shifted ω)) uD hDIndep fun ω ω' h =>
      congrArg κ (hShiftedDetermined ω ω' h)
  have wrap : prob (fun ω => A ω + E ω ≠ D ω + κ (shifted ω)) ≤ 2 * J⁻¹ ^ 3 := by
    have sub : ∀ ω, lift2 (shift2 X (lift2 E)) ω = lift2 X ω + lift2 E ω → A ω + E ω = D ω + κ (shifted ω) :=
        fun ω hw => by
      have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ j)) hw
      simp only [lift2, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at h2
      simp only [hD, hκ, hRescale, hWProduct, hX]
      rw [show ((shift2 (x ∘ Z) (lift2 E) ω).val : ZMod (p ^ j)) =
          ((x (Z ω)).val : ZMod (p ^ j)) + E ω from h2]
      ring
    refine (TowerApproximation.prob_mono (B := fun ω => lift2 (shift2 X (lift2 E)) ω ≠ lift2 X ω + lift2 E ω)
      fun ω hNonzero hw => hNonzero (sub ω hw)).trans ?_
    have iX : Indep X (lift2 E) := TowerApproximation.indep_of_determined_right
        (TowerApproximation.indep_of_determined_left hPairIndep.symm fun ω ω' h => by simp [hX, h])
      fun ω ω' h => by simp [pair2, lift2] at h ⊢; rw [h.2]
    refine (shift_wraparound_prob_le hS.exists_uniform_multiplier_of_lifts iX (m := m) fun ω => (TowerApproximation.abs_integerLift_le_modulus E ω).trans ?_).trans ?_
    · push_cast; linarith [hS.size.1]
    · rw [div_le_iff₀ hQ]
      have e : J⁻¹ ^ 5 * J ^ 5 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hJNonneg.ne', one_pow]
      have m0 : 0 ≤ m := by linarith [hS.size.1]
      nlinarith [hS.size.2.1, pow_nonneg hInvJNonneg 5, pow_nonneg hInvJNonneg 3]
  have c1 : dist (r (fun ω => A ω + E ω)) (r fun ω => D ω + κ (shifted ω)) ≤ 1 := by
    refine (dist_le_entropy_of_approx_le hr.eqv (app_le_app_iff.1 hle) hShiftNondegenerate hShift wrap (by linarith)).trans ?_
    have card : Real.log (Fintype.card (ZMod (p ^ j))) ≤ J := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have := Real.log_nonneg (Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le)
      calc (j : ℝ) * Real.log p ≤ n * Real.log p := by gcongr
        _ ≤ J := hlog.trans htJ
    have le : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log
        (Fintype.card (ZMod (p ^ j)))) ≤
        √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
      gcongr
    have hLNonneg : (0 : ℝ) ≤ l := l.coe_nonneg
    nlinarith [Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)]
  have hRD := hr.outputNode D uD
  have c2 : r (fun ω => D ω + κ (shifted ω)) ⊞₂ (a ⊞₂ F) = (r D ⊞₂ a) ⊞₂ F := by
    calc r (fun ω => D ω + κ (shifted ω)) ⊞₂ (a ⊞₂ F) = r (fun ω => D ω + κ (shifted ω)) ⊞₂ (F ⊞₂ a) := by
          rw [box_comm a F]
      _ = (r (fun ω => D ω + κ (shifted ω)) ⊞₂ F) ⊞₂ a :=
          (dist_box_and_assoc_of_indep hShiftSpec (hr.outputNode _ hShift) (hr.eqv.perm_apply_eq_of_fixes_torsion hShift) hFFixed fa).2
      _ = (r D ⊞₂ F) ⊞₂ a := by rw [hF, shift_eq_of_le_partition hr.eqv hle uD
                                  (TowerApproximation.indep_of_determined_right hDIndep hShiftedDetermined) κ]
      _ = r D ⊞₂ (a ⊞₂ F) := by rw [← (dist_box_and_assoc_of_indep hDIndep hRD (hr.eqv.perm_apply_eq_of_fixes_torsion uD) hFFixed fa).2, box_comm F a]
      _ = (r D ⊞₂ a) ⊞₂ F := (dist_box_and_assoc_of_indep hDIndep hRD (hr.eqv.perm_apply_eq_of_fixes_torsion uD) fa hFFixed).2
  have hDistLeD : dist ((r D ⊞₂ a) ⊞₂ F) (r A ⊞₂ (a ⊞₂ F)) ≤ d := by
    rw [(dist_box_and_assoc_of_indep iA (hr.outputNode A hIndepLeft) (hr.eqv.perm_apply_eq_of_fixes_torsion hIndepLeft) fa hFFixed).2]
    refine (dist_box_le_left _ _ _).trans ?_
    have back : (fun ω => D ω + ((x (Z ω)).val : ZMod (p ^ j))) = A := funext fun ω => by
      simp [hD, hRescale]
    have := hlo D uD (TowerApproximation.indep_of_determined_right hDIndep hZDetermined)
    beta_reduce at this
    rw [back] at this
    rwa [dist_comm]
  rw [← proj _ hShiftNondegenerate hShiftIndep, ← proj _ hIndepLeft iA, stabilizer_proj_eq_of_mutual_dep (Z' := pair2 A E) (fun ω ω' h => by
      simp only [pair2, Prod.mk.injEq] at h ⊢; exact ⟨by rw [h.1, h.2], h.2⟩) (fun ω ω' h => by
      simp only [pair2, Prod.mk.injEq] at h ⊢; exact ⟨by simpa [h.2] using h.1, h.2⟩)]
  refine (dist_proj_le2 _ _ _).trans ((dist_triangle _
      (r (fun ω => D ω + κ (shifted ω)) ⊞₂ (a ⊞₂ F)) _).trans ?_)
  have hDistShift := (dist_box_le_left _ _ (a ⊞₂ F)).trans c1
  rw [c2] at hDistShift ⊢
  linarith

end ArithmeticCore.E.PreliminaryApproximation

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense]

private theorem partition_norm_le_of_level_le {n j : ℕ} {l θ R : ℝ≥0} {t J : ℝ} (hN : CutParameters p n l θ R t J)
    (hj : j ≤ n)
    {E : SampleDomain → ZMod (p ^ j)} (hE : Uniform2 E) : norm2 (partitionValue W E) ≤ t := by
  refine (norm_le_sqrt_log_card partition_equivariant_polar partition_element_le_self hE).trans ?_
  have hp : (0 : ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
  have ht : (0 : ℝ) ≤ t := by linarith [hN.partitionEntropy.2.1]
  rw [ZMod.card, Nat.cast_pow, Real.log_pow, ← Real.sqrt_sq ht]
  refine Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hp).trans hN.partitionEntropy.1)

private theorem scaled_pair_partition_dist_le_one {n j Q : ℕ} [NeZero Q] {l θ R : ℝ≥0} {t J : ℝ}
    (hN : CutParameters p n l θ R t J)
    (hj : j ≤ n) (hQ : Real.log Q ≤ J) {U U' : SampleDomain → ZMod (p ^ j) × ZMod Q} (hU : Uniform2 U)
    (hU' : Uniform2 U')
    (hpr : prob (fun ω => U ω ≠ U' ω) ≤ J⁻¹ ^ 3) : l * dist (partitionValue W U) (partitionValue W U') ≤ 1 := by
  obtain ⟨hEntropyBound, h4, htJ⟩ := hN.partitionEntropy
  have hIndexJ : 16 ≤ J := by nlinarith
  have hJNonneg : 0 < J := by linarith
  have hInvCubeNonneg : 0 ≤ J⁻¹ ^ 3 := by positivity
  have hτ : J⁻¹ ^ 3 ≤ 1 / 16 := by
    have : J⁻¹ ≤ 1 / 16 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hIndexJ
    calc J⁻¹ ^ 3 ≤ J⁻¹ := pow_le_of_le_one (by positivity) (this.trans (by norm_num)) (by norm_num)
      _ ≤ 1 / 16 := this
  have hPartitionEstimate := dist_le_entropy_of_approx_le (x := partitionValue W) partitionElement_equivariant (TowerApproximation.approx_le_zero_of_le_partition partition_element_le_self) hU hU' hpr (by linarith)
  have hp : (0 : ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
  have card : Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
        Real.log_mul (by exact_mod_cast pow_ne_zero j (NeZero.ne p)) (by
      exact_mod_cast NeZero.ne Q), Nat.cast_pow, Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ n by exact_mod_cast hj) hp]
  have partitionEntropy : Real.binEntropy (J⁻¹ ^ 3) ≤ Real.binEntropy (2 * J⁻¹ ^ 3) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hInvCubeNonneg, by linarith⟩ ⟨by linarith, by linarith⟩
        (by linarith)
  have root : √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * Real.log
      (Fintype.card (ZMod (p ^ j) × ZMod Q))) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left card hInvCubeNonneg])
  have conditionalEntropy_le_error_bound := hN.conditionalEntropy_le_error_bound
  have hl : (0 : ℝ) ≤ l := l.coe_nonneg
  have hs := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  calc (l : ℝ) * dist (partitionValue W U) (partitionValue W U') ≤
        l * (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) := by
        refine mul_le_mul_of_nonneg_left (hPartitionEstimate.trans ?_) hl
        simp only [NNReal.coe_one, mul_zero, zero_add, mul_one]
        linarith
    _ ≤ 1 := by nlinarith

private theorem add_partition_elements_eq_add_pair {j : ℕ} {Δ Γ : Type} {q : LevelFunction W j} (hq : EquivariantPolarFamily q) (l : ℝ≥0)
    {A B : SampleDomain → ZMod (p ^ j)}
    {K : SampleDomain → Δ} {V : SampleDomain → Γ} (hAB : Uniform2 (pair2 A B)) (hK : Indep (pair2 A B) K) (hV : determinedBy V K)
    {a : W.M.F}
    (ha : Invariant2 K a) : (q B ⊞₂ l • partitionValue W (fun ω => A ω + B ω)) ⊞₂ (a ⊞₂ l • partitionValue W V) =
      (q B ⊞₂ a) ⊞₂ l • partitionValue W (pair2 (fun ω => A ω + B ω) V) := by
  obtain ⟨hIndepLeft, hIndepRight2, hNondeg14⟩ := nondegenerate_pair_iff.1 hAB
  obtain ⟨uS, hShiftIndep3⟩ := TowerApproximation.shift hIndepLeft hNondeg14 (TowerApproximation.factors_through_self B)
  have hK' : Indep (pair2 (fun ω => A ω + B ω) B) K := hK.mono (by prove_determined_by) (TowerApproximation.factors_through_self K)
  have hVLoc : Loc V := hK.2.1.of_determined hV
  rw [box_comm (q B) (l • partitionValue W _), box_comm a (l • partitionValue W V),
    box_interchange_of_indep hShiftIndep3 hK' ((polar_partitionElement uS.1).smul l) (fixed_smul (partitionElement_fixedByStabilizer uS.1) l) (hq.outputNode B hIndepRight2) (hq.eqv.perm_apply_eq_of_fixes_torsion hIndepRight2)
      (fixed_smul ((partitionElement_fixedByStabilizer hVLoc).mono hV) l) ha, ← smul_box,
          ← (partitionElement_pair_of_indep (hK'.mono (TowerApproximation.fst_factors_through_pair _ _) hV)).1]

theorem compare_scaled_model : ProjectedUpperComparison := by
  intro p _ _ W _ n j Q _ Δ l θ R ρ t J m d ν Z x a Y q hN hj hS hY hq hρ hJ hm hH hν
  have hDataZ : Loc Z := hS.loc
  obtain ⟨E, hENondegenerate2, hEIndepZ⟩ := exists_nondegenerate_indep (ZMod (p ^ j)) hDataZ
  obtain ⟨U, hUNondegenerate, iU⟩ := exists_nondegenerate_indep (ZMod (p ^ j) × ZMod (p ^ j)) (hENondegenerate2.1.pair2 hDataZ)
  obtain ⟨A, B, rfl⟩ : ∃ A B : SampleDomain → ZMod (p ^ j), U = pair2 A B :=
      ⟨fun ω => (U ω).1, fun ω => (U ω).2, rfl⟩
  obtain ⟨hIndepLeft, hIndepRight2, hNondeg14⟩ := nondegenerate_pair_iff.1 hUNondegenerate
  obtain ⟨hSumNondegenerate, hIndepShift⟩ := TowerApproximation.shift hIndepLeft hNondeg14 (TowerApproximation.factors_through_self B)
  obtain ⟨hTripleIndepZ, hEIndepPair⟩ := iU.box_assoc2 hEIndepZ
  have hABIndepZ : Indep (pair2 A B) Z := iU.mono (TowerApproximation.factors_through_self _) (TowerApproximation.snd_factors_through_pair E Z)
  obtain ⟨hEANondegenerate, hEAIndepPair⟩ := TowerApproximation.shift (f := A) hENondegenerate2 hEIndepPair (by prove_determined_by)
  have hABIndepZShift : Indep (pair2 A B) (pair2 Z fun ω => E ω + A ω) :=
    (hEAIndepPair.box_assoc2 hABIndepZ).2.mono (TowerApproximation.factors_through_self _) (by prove_determined_by)
  have hABIndepZE : Indep (pair2 A B) (pair2 Z E) := iU.mono (TowerApproximation.factors_through_self _) (by prove_determined_by)
  have hEAIndepZ : Indep (fun ω => E ω + A ω) Z :=
      hEAIndepPair.mono (TowerApproximation.factors_through_self _) (TowerApproximation.snd_factors_through_pair _ _)
  have hPairEANondegenerate : Uniform2 (pair2 E A) :=
    nondegenerate_pair_iff.2 ⟨hENondegenerate2, hIndepLeft, (iU.mono (TowerApproximation.fst_factors_through_pair A B) (TowerApproximation.fst_factors_through_pair E Z)).symm⟩
  have hOneLeRho : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have ht : (0 : ℝ) ≤ t := by linarith [hN.partitionEntropy.2.1]
  set boxedSum := q B ⊞₂ l • partitionValue W (fun ω => A ω + B ω)
  have fx : Invariant2 (pair2 A B) boxedSum :=
    fixed_box ((hq.eqv.perm_apply_eq_of_fixes_torsion hIndepRight2).mono (TowerApproximation.snd_factors_through_pair _ _))
        (fixed_smul ((partitionElement_fixedByStabilizer hSumNondegenerate.1).mono (by prove_determined_by)) l)
  have hxPolar : InFixedPolar boxedSum :=
    (invariantPart_and_polar_box_of_indep hIndepShift.symm (hq.outputNode B hIndepRight2) (hq.eqv.perm_apply_eq_of_fixes_torsion hIndepRight2) (fixed_smul (partitionElement_fixedByStabilizer hSumNondegenerate.1) l)).2
        ((polar_partitionElement hSumNondegenerate.1).smul l)
  have hD : norm2 boxedSum ≤ 3 * ρ * l * t := by
    have h₁ := hJ B hIndepRight2
    have h₂ := partition_norm_le_of_level_le (W := W) hN hj hSumNondegenerate
    have hl : (0 : ℝ) ≤ l := l.coe_nonneg
    refine (norm_box_le_add _ _).trans ?_
    rw [normOf_smul]
    nlinarith [mul_le_mul_of_nonneg_left h₂ hl, mul_le_mul_of_nonneg_right hOneLeRho (mul_nonneg hl ht)]
  have hBoxedSumEq : meet2 W l q A = stabilizerProj A boxedSum := projected_shift_eq_of_pair hq.eqv l hUNondegenerate
  have key : ∀ {E' : SampleDomain → ZMod (p ^ j)}, Uniform2 E' → Indep E' Z → Indep (pair2 A B) (pair2 Z E') →
      dist (stabilizerProj (pair2 A E') (boxedSum ⊞₂ (a ⊞₂ l • partitionValue W (shift2 (x ∘ Z) (lift2 E'))))) (meet2 W l q A ⊞₂ Y E') ≤
        √(6 * ρ * l * t * ν) := by
    intro E' u' i' h'
    have hShiftDeterminedByPair : determinedBy (shift2 (x ∘ Z) (lift2 E')) (pair2 Z E') := by prove_determined_by
    have hy : Invariant2 (pair2 Z E') (a ⊞₂ l • partitionValue W (shift2 (x ∘ Z) (lift2 E'))) :=
      fixed_box (hS.fix.mono (TowerApproximation.fst_factors_through_pair _ _))
          (fixed_smul ((partitionElement_fixedByStabilizer ((hDataZ.pair2 u'.1).of_determined hShiftDeterminedByPair)).mono hShiftDeterminedByPair) l)
    have ye : Y E' = stabilizerProj E' (a ⊞₂ l • partitionValue W (shift2 (x ∘ Z) (lift2 E'))) := by
      rw [hY.2 E' u' i', projectedShift2, stabilizer_proj_eq_of_mutual_dep (fun ω ω' e => by simp [lift2, e])
          (TowerApproximation.determined_by_integer_lift E')]
    have := TowerApproximation.dist_proj_box_le_of_indep h' (TowerApproximation.fst_factors_through_pair A B)
        (TowerApproximation.snd_factors_through_pair Z E') fx hy hxPolar (D := 3 * ρ * l * t) (ν := ν)
      (by rw [← hBoxedSumEq]; exact hm.outputNode A hIndepLeft) hD (by rw [← ye]; exact hν E' u')
    rwa [← hBoxedSumEq, ← ye, show 2 * (3 * (ρ : ℝ) * l * t) * ν = 6 * ρ * l * t * ν by ring] at this
  let S : (ZMod (p ^ j) × ZMod (p ^ j)) × ZMod (p ^ j) → ℤ := fun v =>
    ((v.1.1 + v.1.2).val : ℤ) + (v.2.val : ℤ) - ((v.2 + v.1.1).val : ℤ)
  have hSBound : ∀ ω, |(S ((pair2 (pair2 A B) E) ω) : ℝ)| ≤ m := fun ω => by
    have h₁ := TowerApproximation.integer_lift_le_modulus (fun ω => A ω + B ω) ω
    have h₂ := TowerApproximation.integer_lift_le_modulus E ω
    have h₃ := TowerApproximation.integer_lift_le_modulus (fun ω => E ω + A ω) ω
    have h₄ := TowerApproximation.integer_lift_nonneg (fun ω => A ω + B ω) ω
    have h₅ := TowerApproximation.integer_lift_nonneg E ω
    have h₆ := TowerApproximation.integer_lift_nonneg (fun ω => E ω + A ω) ω
    have e : (S ((pair2 (pair2 A B) E) ω) : ℝ) =
        lift2 (fun ω => A ω + B ω) ω + lift2 E ω - lift2 (fun ω => E ω + A ω) ω := by
      simp [S, pair2, lift2]
    have hm' := hS.size.1
    push_cast at h₁ h₂ h₃
    rw [e, abs_le]
    constructor <;> linarith
  have hrs : project2 (p ^ j) (S ∘ (pair2 (pair2 A B) E)) = B := funext fun ω => by
    simp only [project2, S, Function.comp_apply]
    push_cast [ZMod.natCast_val, ZMod.cast_id', id]
    ring
  obtain ⟨g, ⟨hFixTriple, hRenameError⟩, hRenameCondition⟩ := hH (pair2 (pair2 A B) E) S hTripleIndepZ hSBound (by rw [hrs]; exact hIndepRight2)
  rw [hrs] at hRenameCondition
  have hFixFactors : ∀ {Γ' : Type} {V : SampleDomain → Γ'}, determinedBy V (pair2 (pair2 A B) E) → rename2 g V = V :=
      fun hV => rename_eq_of_factors_through hFixTriple hV
  have hFixA : rename2 g A = A := hFixFactors (by prove_determined_by)
  have hFixB : rename2 g B = B := hFixFactors (by prove_determined_by)
  have quadraticStep : rename2 g E = E := hFixFactors (by prove_determined_by)
  have hXIndepTriple : Indep (x ∘ Z) (pair2 (pair2 A B) E) :=
      hTripleIndepZ.symm.mono (fun ω ω' e => by simp [e]) (TowerApproximation.factors_through_self _)
  obtain ⟨u₁, i₁⟩ := TowerApproximation.nondegenerate_indep_integer_shift (V := lift2 fun ω => E ω + A ω) hS.exists_uniform_multiplier_of_lifts hXIndepTriple (by prove_determined_by)
  obtain ⟨u₃, i₃⟩ :=
    TowerApproximation.nondegenerate_indep_integer_shift (V := fun ω => S ((pair2 (pair2 A B) E) ω) + lift2 (fun ω => E ω + A ω) ω)
        hS.exists_uniform_multiplier_of_lifts hXIndepTriple (by prove_determined_by)
  have hC : determinedBy (fun ω => A ω + B ω) (pair2 (pair2 A B) E) := by prove_determined_by
  have hShiftPairNondegenerate2 : Uniform2 (pair2 (fun ω => A ω + B ω) (shift2 (x ∘ Z) (lift2 fun ω => E ω + A ω))) :=
    nondegenerate_pair_iff.2 ⟨hSumNondegenerate, u₁, (i₁.mono (TowerApproximation.factors_through_self _) hC).symm⟩
  have hSShiftPairNondegenerate : Uniform2 (pair2 (fun ω => A ω + B ω)
      (shift2 (x ∘ Z) fun ω => S ((pair2 (pair2 A B) E) ω) + lift2 (fun ω => E ω + A ω) ω)) :=
    nondegenerate_pair_iff.2 ⟨hSumNondegenerate, u₃, (i₃.mono (TowerApproximation.factors_through_self _) hC).symm⟩
  have hg₁ : rename2 g (pair2 (fun ω => A ω + B ω) (shift2 (x ∘ Z) (lift2 fun ω => E ω + A ω))) =
      pair2 (fun ω => A ω + B ω) (shift2 (rename2 g (x ∘ Z)) (lift2 fun ω => E ω + A ω)) := by
    show pair2 (fun ω => rename2 g A ω + rename2 g B ω)
        (shift2 (rename2 g (x ∘ Z)) (lift2 fun ω => rename2 g E ω + rename2 g A ω)) = _
    rw [hFixA, hFixB, quadraticStep]
  have hScaledRenameDist : (l : ℝ) * dist (partitionValue W (rename2 g
      (pair2 (fun ω => A ω + B ω) (shift2 (x ∘ Z) (lift2 fun ω => E ω + A ω)))))
      (partitionValue W (pair2 (fun ω => A ω + B ω) (shift2 (x ∘ Z) fun ω =>
               S ((pair2 (pair2 A B) E) ω) + lift2 (fun ω => E ω + A ω) ω))) ≤ 1 := by
    refine scaled_pair_partition_dist_le_one hN hj hS.size.2.2 (hShiftPairNondegenerate2.rename2 g) hSShiftPairNondegenerate ?_
    rw [hg₁]
    refine (TowerApproximation.prob_mono fun ω hNonzero e => hNonzero (Prod.ext rfl ?_)).trans hRenameError
    show rename2 g (x ∘ Z) ω + _ = (x ∘ Z) ω + _
    rw [e]
    simp only [shift2, Function.comp_apply]
    push_cast
    ring
  have hV₃ : ∀ ω, shift2 (x ∘ Z) (fun ω => S ((pair2 (pair2 A B) E) ω) + lift2 (fun ω => E ω + A ω) ω) ω =
      shift2 (x ∘ Z) (lift2 E) ω + (((A ω + B ω).val : ℤ) : ZMod Q) := fun ω => by
    simp only [shift2, S, pair2, lift2]
    push_cast
    ring
  have hSShiftPartitionEq : partitionValue W (pair2 (fun ω => A ω + B ω)
      (shift2 (x ∘ Z) fun ω => S ((pair2 (pair2 A B) E) ω) + lift2 (fun ω => E ω + A ω) ω)) =
      partitionValue W (pair2 (fun ω => A ω + B ω) (shift2 (x ∘ Z) (lift2 E))) := by
    refine partitionElement_eq_of_refines (fun ω ω' e => ?_) (fun ω ω' e => ?_)
    · have e₁ : A ω + B ω = A ω' + B ω' := congrArg Prod.fst e
      have e₂ : shift2 (x ∘ Z) (lift2 E) ω = shift2 (x ∘ Z) (lift2 E) ω' := congrArg Prod.snd e
      exact Prod.ext e₁ (by
        show shift2 (x ∘ Z) (fun ω => S (pair2 (pair2 A B) E ω) + lift2 (fun ω => E ω + A ω) ω) ω =
          shift2 (x ∘ Z) (fun ω => S (pair2 (pair2 A B) E ω) + lift2 (fun ω => E ω + A ω) ω) ω'
        rw [hV₃, hV₃, e₂, e₁])
    · have e₁ : A ω + B ω = A ω' + B ω' := congrArg Prod.fst e
      have e₃ : shift2 (x ∘ Z) (fun ω => S ((pair2 (pair2 A B) E) ω) + lift2 (fun ω => E ω + A ω) ω) ω =
          shift2 (x ∘ Z) (fun ω => S ((pair2 (pair2 A B) E) ω) + lift2 (fun ω => E ω + A ω) ω) ω' :=
                   congrArg Prod.snd e
      rw [hV₃, hV₃, e₁] at e₃
      exact Prod.ext e₁ (add_right_cancel e₃)
  have levelProduct : g • ((q B ⊞₂ a) ⊞₂ l • partitionValue W (pair2 (fun ω => A ω + B ω)
      (shift2 (x ∘ Z) (lift2 fun ω => E ω + A ω)))) =
      (q B ⊞₂ g • a) ⊞₂ l • partitionValue W (rename2 g (pair2 (fun ω => A ω + B ω)
          (shift2 (x ∘ Z) (lift2 fun ω => E ω + A ω)))) := by
    rw [smul_box2, smul_box2, (hq.eqv.perm_apply_eq_of_fixes_torsion hIndepRight2) g hFixB, smul_comm, smul_partitionElement g hShiftPairNondegenerate2.1]
  have move : dist (g • ((q B ⊞₂ a) ⊞₂ l • partitionValue W
      (pair2 (fun ω => A ω + B ω) (shift2 (x ∘ Z) (lift2 fun ω => E ω + A ω)))))
      ((q B ⊞₂ a) ⊞₂ l • partitionValue W (pair2 (fun ω => A ω + B ω) (shift2 (x ∘ Z) (lift2 E)))) ≤ d + 1 := by
    rw [levelProduct, ← hSShiftPartitionEq]
    refine (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add ?_ ?_)
    · rw [box_comm (q B), box_comm (q B)]
      exact hRenameCondition
    · rw [MetricCone.dist_smul_smul]
      exact hScaledRenameDist
  have k₁ := key hEANondegenerate hEAIndepZ hABIndepZShift
  have k₂ := key hENondegenerate2 hEIndepZ hABIndepZE
  rw [add_partition_elements_eq_add_pair hq l hUNondegenerate hABIndepZShift (by prove_determined_by) (hS.fix.mono (TowerApproximation.fst_factors_through_pair _ _)),
    stabilizer_proj_eq_of_mutual_dep (Z' := pair2 A E) (fun ω ω' e => by
      simp only [pair2, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, by simp [e.1, e.2]⟩) (fun ω ω' e => by
      simp only [pair2, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, add_right_cancel (by rw [← e.1] at e; exact e.2)⟩)] at k₁
  rw [add_partition_elements_eq_add_pair hq l hUNondegenerate hABIndepZE (by prove_determined_by) (hS.fix.mono (TowerApproximation.fst_factors_through_pair _ _))] at k₂
  have hPairEq := fixed_proj (pair2 A E)
    ((q B ⊞₂ a) ⊞₂ l • partitionValue W (pair2 (fun ω => A ω + B ω) (shift2 (x ∘ Z) (lift2 fun ω => E ω + A ω)))) g
        (hFixFactors (by prove_determined_by))
  rw [smul_stabilizer_proj, hFixFactors (by prove_determined_by)] at hPairEq
  have mid := (dist_proj_le2 (pair2 A E) _ _).trans move
  rw [hPairEq] at mid
  refine approx_le_of_one_uniform_pair hY.1 (projected_shift_equivariant hq.eqv l) hPairEANondegenerate ?_
  rw [box_comm (Y _), box_comm (Y E)]
  rw [dist_comm] at k₁
  linarith [dist_triangle4 (meet2 W l q A ⊞₂ Y fun ω => E ω + A ω)
    (stabilizerProj (pair2 A E) ((q B ⊞₂ a) ⊞₂ l • partitionValue W
        (pair2 (fun ω => A ω + B ω) (shift2 (x ∘ Z) (lift2 fun ω => E ω + A ω)))))
    (stabilizerProj (pair2 A E) ((q B ⊞₂ a) ⊞₂ l • partitionValue W (pair2 (fun ω => A ω + B ω) (shift2 (x ∘ Z) (lift2 E)))))
    (meet2 W l q A ⊞₂ Y E)]

end ArithmeticCore.E.PreliminaryApproximation

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

namespace BoxAverageEstimate

theorem exists_nondegenerate_indep_succ {N n : ℕ} [NeZero N] {Δ : Type} {E : SampleDomain → Fin n → ZMod N} {Z : SampleDomain → Δ}
    (hE : Uniform2 E)
    (hi : Indep E Z) : ∃ E' : SampleDomain → Fin (n + 1) → ZMod N, Uniform2 E' ∧ Indep E' Z ∧
      ∀ ω (a : Fin n), E' ω a.castSucc = E ω a := by
  obtain ⟨F, hF, hFi⟩ := exists_nondegenerate_indep (ZMod N) (hE.1.pair2 hi.2.1)
  have hFE : Indep F E := hFi.mono (Locality.factors_through_self F) (Locality.fst_factors_through_pair E Z)
  have hu : Uniform2 (pair2 E F) := nondegenerate_pair_iff.2 ⟨hE, hF, hFE.symm⟩
  have hEF : Indep (pair2 E F) Z := (hFi.box_assoc2 hi).1.mono
    (fun ω ω' h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (Locality.factors_through_self Z)
  let e : (Fin n → ZMod N) × ZMod N ≃ (Fin (n + 1) → ZMod N) :=
    { toFun := fun x => Fin.snoc (α := fun _ => ZMod N) x.1 x.2
      invFun := fun f => (Fin.init f, f (Fin.last n))
      left_inv := fun x => by simp
      right_inv := fun f => by simp }
  refine ⟨fun ω => e (pair2 E F ω), Locality.nondegenerate_comp_equiv hu e,
    hEF.mono (fun ω ω' h => congrArg e h) (Locality.factors_through_self Z), fun ω a => ?_⟩
  simp [e, pair2]

end BoxAverageEstimate

theorem box_average_estimate (hBoxEstimate : coordinateTransferEstimate) (hPointwiseEstimate3 : ShearedChainTransferBound) : BoxAverageEstimate := by
  intro p _ _ W _ n k l θ R t J η δ D L q _ c I u i v hN hP hq hParameter hη hI hu hA hk hlk hV2 hinj
  have hsub : (c.box i).I ⊆ I := by
    intro x hx
    simp only [Box.I, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [(c.top_and_neg_decomposition i).1]
      exact hI i (by omega)
    · rw [(c.top_and_neg_decomposition i).2]
      exact hI (i + 1) (by omega)
  have label : ∀ a, Invariant2 (restrictTo I) ((c.box i).g (v a) • u) := fun a =>
    (hu.smul _).mono fun ω ω' e => ((((c.box i).reindex2 (v a)).mono hsub).inv2).2 ω ω' e
  have hGenCond : Function.Injective fun a => ((v a : ℤ) : ZMod p) :=
      fun a b h => hinj (by simpa using h)
  have hCastClosureInjective : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    hGenCond ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
            (by simpa only [map_intCast] using h))
  refine ⟨fixed_smul (fixed_by_stabilizer_eval_int hCastClosureInjective label 0) _, fun E hE hi => ?_⟩
  obtain ⟨E', hEPrime, hi', hEPrimeAux2⟩ := BoxAverageEstimate.exists_nondegenerate_indep_succ hE hi
  have hf : determinedBy (fun ω (a : Fin (n + 1)) => project2 (p ^ n) (lift2 (c.X a)) ω) (restrictTo I) :=
      fun ω ω' e => funext fun a => by
    have h := congrFun e ⟨c.name a, hI a (Nat.lt_succ_iff.1 a.2)⟩
    simp only [project2, lift2, ImportedChain.X, coord2, restrictTo] at h ⊢
    rw [h]
  have hEPrimeAux : Uniform2 (fun ω a => E' ω a + project2 (p ^ n) (lift2 (c.X a)) ω) :=
      (TowerApproximation.shift hEPrime hi' hf).1
  have hi'' : Indep (fun ω a => E' ω a + project2 (p ^ n) (lift2 (c.X a)) ω) (restrictTo I) :=
      (TowerApproximation.shift hEPrime hi' hf).2
  have s0 : shearAndTruncate E' i 0 = E := by
    funext ω a
    simp [shearAndTruncate, hEPrimeAux2]
  have hShiftedAtZero : shearAndTruncate (fun ω a => E' ω a + project2 (p ^ n) (lift2 (c.X a)) ω) i 0 =
      fun ω a => E ω a + project2 (p ^ n) (lift2 (c.X a)) ω := by
    funext ω a
    simp [shearAndTruncate, hEPrimeAux2]
  have ht : 0 < t := by linarith [hN.partitionEntropy.2.1]
  have one := hBoxEstimate L (c := fun a => (v a : ℤ))
      (y := fun a => (c.box i).g (v a) • u) i hP ht hη hk hlk
    hGenCond hEPrime hi' label
  have two := hBoxEstimate L (c := fun a => (v a : ℤ))
      (y := fun a => (c.box i).g (v a) • u) i hP ht hη hk hlk
    hGenCond hEPrimeAux hi'' label
  rw [s0] at one
  rw [hShiftedAtZero] at two
  have profile_le_add_abs := dist_eval_int_le_sum p hCastClosureInjective
    (fun a => scaledLevelSum L n (shearAndTruncate (fun ω a => E' ω a + project2 (p ^ n) (lift2 (c.X a)) ω) i (v a)) ⊞₂
        (c.box i).g (v a) • u)
    (fun a => scaledLevelSum L n (shearAndTruncate E' i (v a)) ⊞₂ (c.box i).g (v a) • u) 0
  have sum := Finset.sum_le_card_nsmul Finset.univ _ (δ + 1 / 2) fun a _ =>
    hPointwiseEstimate3 L c i (v a) hN hP hq hParameter hI hu hA (hV2 a) hEPrime hi'
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  have hKPos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have mid : dist ((k : ℝ≥0)⁻¹ • hDataZ p (fun a => (v a : ℤ)) (fun a =>
        scaledLevelSum L n (shearAndTruncate (fun ω a => E' ω a + project2 (p ^ n) (lift2 (c.X a)) ω) i (v a)) ⊞₂ (c.box i).g
            (v a) • u) 0)
      ((k : ℝ≥0)⁻¹ • hDataZ p (fun a => (v a : ℤ)) (fun a =>
        scaledLevelSum L n (shearAndTruncate E' i (v a)) ⊞₂ (c.box i).g (v a) • u) 0) ≤ δ + 1 / 2 := by
    rw [MetricCone.dist_smul_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hKPos]
    exact profile_le_add_abs.trans sum
  have h2t : 2 / t ≤ 1 / 2 := by
    rw [div_le_div_iff₀ ht (by norm_num)]
    linarith [hN.partitionEntropy.2.1]
  calc _ ≤ _ := dist_triangle4 _ _ _ _
    _ ≤ 2 / t + (δ + 1 / 2) + 2 / t := add_le_add
        (add_le_add (by rw [dist_comm]; exact two) mid) one
    _ ≤ δ + 2 := by linarith

end ArithmeticCore.E.PreliminaryApproximation

end

end
