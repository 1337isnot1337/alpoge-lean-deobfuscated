/- Reading edition
Combines partition norm and disagreement bounds with a decomposition of independent
coordinates to establish an approximate upper comparison for the projected level function.
-/

import P.Arithmetic.P.PreliminaryComparisonPrinciplesPart2
import P.PrimeCoordinates.F.FixedProjectionsAndAckermannDistanceBoundsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense]

private theorem partition_norm_le_of_level_le {n j : ℕ} {l θ R : ℝ≥0} {t J : ℝ} (hN : CutParameters p n l θ R t J) (hj : j ≤ n)
    {E : SampleDomain → ZMod (p ^ j)} (hE : Uniform2 E) : norm2 (partitionValue W E) ≤ t := by
  refine (norm_le_sqrt_log_card partition_equivariant_polar partition_element_le_self hE).trans ?_
  have hp : (0 : ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
  have ht : (0 : ℝ) ≤ t := by linarith [hN.partitionEntropy.2.1]
  rw [ZMod.card, Nat.cast_pow, Real.log_pow, ← Real.sqrt_sq ht]
  refine Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hp).trans hN.partitionEntropy.1)

private theorem scaled_pair_partition_dist_le_one {n j Q : ℕ} [NeZero Q] {l θ R : ℝ≥0} {t J : ℝ} (hN : CutParameters p n l θ R t J)
    (hj : j ≤ n) (hQ : Real.log Q ≤ J) {U U' : SampleDomain → ZMod (p ^ j) × ZMod Q} (hU : Uniform2 U) (hU' : Uniform2 U')
    (hpr : prob (fun ω => U ω ≠ U' ω) ≤ J⁻¹ ^ 3) : l * dist (partitionValue W U) (partitionValue W U') ≤ 1 := by
  obtain ⟨hEntropyBound, h4, htJ⟩ := hN.partitionEntropy
  have hSixteenLeJ : 16 ≤ J := by nlinarith
  have hJPos : 0 < J := by linarith
  have hInvCubeNonneg : 0 ≤ J⁻¹ ^ 3 := by positivity
  have hτ : J⁻¹ ^ 3 ≤ 1 / 16 := by
    have : J⁻¹ ≤ 1 / 16 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hSixteenLeJ
    calc J⁻¹ ^ 3 ≤ J⁻¹ := pow_le_of_le_one (by positivity) (this.trans (by norm_num)) (by norm_num)
      _ ≤ 1 / 16 := this
  have hPartitionEstimate := dist_le_entropy_of_approx_le (x := partitionValue W) partitionElement_equivariant (TowerApproximation.approx_le_zero_of_le_partition partition_element_le_self) hU hU' hpr (by linarith)
  have hp : (0 : ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
  have card : Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Real.log_mul (by exact_mod_cast pow_ne_zero j (NeZero.ne p)) (by
      exact_mod_cast NeZero.ne Q), Nat.cast_pow, Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ n by exact_mod_cast hj) hp]
  have partitionEntropy : Real.binEntropy (J⁻¹ ^ 3) ≤ Real.binEntropy (2 * J⁻¹ ^ 3) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hInvCubeNonneg, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have root : √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q))) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left card hInvCubeNonneg])
  have conditionalEntropy_le_error_bound := hN.conditionalEntropy_le_error_bound
  have hl : (0 : ℝ) ≤ l := l.coe_nonneg
  have hs := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  calc (l : ℝ) * dist (partitionValue W U) (partitionValue W U') ≤ l * (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) := by
        refine mul_le_mul_of_nonneg_left (hPartitionEstimate.trans ?_) hl
        simp only [NNReal.coe_one, mul_zero, zero_add, mul_one]
        linarith
    _ ≤ 1 := by nlinarith

private theorem add_partition_elements_eq_add_pair {j : ℕ} {Δ Γ : Type} {q : LevelFunction W j} (hq : EquivariantPolarFamily q) (l : ℝ≥0) {A B : SampleDomain → ZMod (p ^ j)}
    {K : SampleDomain → Δ} {V : SampleDomain → Γ} (hAB : Uniform2 (pair2 A B)) (hK : Indep (pair2 A B) K) (hV : determinedBy V K) {a : W.M.F}
    (ha : Invariant2 K a) : (q B ⊞₂ l • partitionValue W (fun ω => A ω + B ω)) ⊞₂ (a ⊞₂ l • partitionValue W V) =
      (q B ⊞₂ a) ⊞₂ l • partitionValue W (pair2 (fun ω => A ω + B ω) V) := by
  obtain ⟨hIndepLeft, hIndepRight2, hNondeg14⟩ := nondegenerate_pair_iff.1 hAB
  obtain ⟨uS, hIndepShift3⟩ := TowerApproximation.shift hIndepLeft hNondeg14 (TowerApproximation.factors_through_self B)
  have hK' : Indep (pair2 (fun ω => A ω + B ω) B) K := hK.mono (by prove_determined_by) (TowerApproximation.factors_through_self K)
  have hVLoc : Loc V := hK.2.1.of_determined hV
  rw [box_comm (q B) (l • partitionValue W _), box_comm a (l • partitionValue W V),
    box_interchange_of_indep hIndepShift3 hK' ((polar_partitionElement uS.1).smul l) (fixed_smul (partitionElement_fixedByStabilizer uS.1) l) (hq.outputNode B hIndepRight2) (hq.eqv.perm_apply_eq_of_fixes_torsion hIndepRight2)
      (fixed_smul ((partitionElement_fixedByStabilizer hVLoc).mono hV) l) ha, ← smul_box, ← (partitionElement_pair_of_indep (hK'.mono (TowerApproximation.fst_factors_through_pair _ _) hV)).1]

theorem compare_scaled_model : ProjectedUpperComparison := by
  intro p _ _ W _ n j Q _ Δ l θ R ρ t J m d ν Z x a Y q hN hj hS hY hq hρ hJ hm hH hν
  have hZLoc : Loc Z := hS.loc
  obtain ⟨E, hENondegenerate, hEIndepZ⟩ := exists_nondegenerate_indep (ZMod (p ^ j)) hZLoc
  obtain ⟨U, hUNondegenerate, iU⟩ := exists_nondegenerate_indep (ZMod (p ^ j) × ZMod (p ^ j)) (hENondegenerate.1.pair2 hZLoc)
  obtain ⟨A, B, rfl⟩ : ∃ A B : SampleDomain → ZMod (p ^ j), U = pair2 A B := ⟨fun ω => (U ω).1, fun ω => (U ω).2, rfl⟩
  obtain ⟨hIndepLeft, hIndepRight2, hNondeg14⟩ := nondegenerate_pair_iff.1 hUNondegenerate
  obtain ⟨hSumNondegenerate, hIndepShift⟩ := TowerApproximation.shift hIndepLeft hNondeg14 (TowerApproximation.factors_through_self B)
  obtain ⟨hTripleIndepZ, hEIndepPair⟩ := iU.box_assoc2 hEIndepZ
  have hABIndepZ : Indep (pair2 A B) Z := iU.mono (TowerApproximation.factors_through_self _) (TowerApproximation.snd_factors_through_pair E Z)
  obtain ⟨hEANondegenerate, hEAIndepPair⟩ := TowerApproximation.shift (f := A) hENondegenerate hEIndepPair (by prove_determined_by)
  have hABIndepZShift : Indep (pair2 A B) (pair2 Z fun ω => E ω + A ω) :=
    (hEAIndepPair.box_assoc2 hABIndepZ).2.mono (TowerApproximation.factors_through_self _) (by prove_determined_by)
  have hABIndepZE : Indep (pair2 A B) (pair2 Z E) := iU.mono (TowerApproximation.factors_through_self _) (by prove_determined_by)
  have hEAIndepZ : Indep (fun ω => E ω + A ω) Z := hEAIndepPair.mono (TowerApproximation.factors_through_self _) (TowerApproximation.snd_factors_through_pair _ _)
  have hPairEANondegenerate : Uniform2 (pair2 E A) :=
    nondegenerate_pair_iff.2 ⟨hENondegenerate, hIndepLeft, (iU.mono (TowerApproximation.fst_factors_through_pair A B) (TowerApproximation.fst_factors_through_pair E Z)).symm⟩
  have hOneLeRho : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have ht : (0 : ℝ) ≤ t := by linarith [hN.partitionEntropy.2.1]
  set boxedSum := q B ⊞₂ l • partitionValue W (fun ω => A ω + B ω)
  have fx : Invariant2 (pair2 A B) boxedSum :=
    fixed_box ((hq.eqv.perm_apply_eq_of_fixes_torsion hIndepRight2).mono (TowerApproximation.snd_factors_through_pair _ _)) (fixed_smul ((partitionElement_fixedByStabilizer hSumNondegenerate.1).mono (by prove_determined_by)) l)
  have hBoxedSumProperty : InFixedPolar boxedSum :=
    (invariantPart_and_polar_box_of_indep hIndepShift.symm (hq.outputNode B hIndepRight2) (hq.eqv.perm_apply_eq_of_fixes_torsion hIndepRight2) (fixed_smul (partitionElement_fixedByStabilizer hSumNondegenerate.1) l)).2 ((polar_partitionElement hSumNondegenerate.1).smul l)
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
      fixed_box (hS.fix.mono (TowerApproximation.fst_factors_through_pair _ _)) (fixed_smul ((partitionElement_fixedByStabilizer ((hZLoc.pair2 u'.1).of_determined hShiftDeterminedByPair)).mono hShiftDeterminedByPair) l)
    have ye : Y E' = stabilizerProj E' (a ⊞₂ l • partitionValue W (shift2 (x ∘ Z) (lift2 E'))) := by
      rw [hY.2 E' u' i', projectedShift2, stabilizer_proj_eq_of_mutual_dep (fun ω ω' e => by simp [lift2, e]) (TowerApproximation.determined_by_integer_lift E')]
    have := TowerApproximation.dist_proj_box_le_of_indep h' (TowerApproximation.fst_factors_through_pair A B) (TowerApproximation.snd_factors_through_pair Z E') fx hy hBoxedSumProperty (D := 3 * ρ * l * t) (ν := ν)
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
    have e : (S ((pair2 (pair2 A B) E) ω) : ℝ) = lift2 (fun ω => A ω + B ω) ω + lift2 E ω - lift2 (fun ω => E ω + A ω) ω := by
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
  have hFixFactors : ∀ {Γ' : Type} {V : SampleDomain → Γ'}, determinedBy V (pair2 (pair2 A B) E) → rename2 g V = V := fun hV => rename_eq_of_factors_through hFixTriple hV
  have hFixA : rename2 g A = A := hFixFactors (by prove_determined_by)
  have hFixB : rename2 g B = B := hFixFactors (by prove_determined_by)
  have hFixE : rename2 g E = E := hFixFactors (by prove_determined_by)
  have hXIndepTriple : Indep (x ∘ Z) (pair2 (pair2 A B) E) := hTripleIndepZ.symm.mono (fun ω ω' e => by simp [e]) (TowerApproximation.factors_through_self _)
  obtain ⟨u₁, i₁⟩ := TowerApproximation.nondegenerate_indep_integer_shift (V := lift2 fun ω => E ω + A ω) hS.exists_uniform_multiplier_of_lifts hXIndepTriple (by prove_determined_by)
  obtain ⟨u₃, i₃⟩ :=
    TowerApproximation.nondegenerate_indep_integer_shift (V := fun ω => S ((pair2 (pair2 A B) E) ω) + lift2 (fun ω => E ω + A ω) ω) hS.exists_uniform_multiplier_of_lifts hXIndepTriple (by prove_determined_by)
  have hC : determinedBy (fun ω => A ω + B ω) (pair2 (pair2 A B) E) := by prove_determined_by
  have hShiftPairNondegenerate2 : Uniform2 (pair2 (fun ω => A ω + B ω) (shift2 (x ∘ Z) (lift2 fun ω => E ω + A ω))) :=
    nondegenerate_pair_iff.2 ⟨hSumNondegenerate, u₁, (i₁.mono (TowerApproximation.factors_through_self _) hC).symm⟩
  have hSShiftPairNondegenerate : Uniform2 (pair2 (fun ω => A ω + B ω) (shift2 (x ∘ Z) fun ω => S ((pair2 (pair2 A B) E) ω) + lift2 (fun ω => E ω + A ω) ω)) :=
    nondegenerate_pair_iff.2 ⟨hSumNondegenerate, u₃, (i₃.mono (TowerApproximation.factors_through_self _) hC).symm⟩
  have hg₁ : rename2 g (pair2 (fun ω => A ω + B ω) (shift2 (x ∘ Z) (lift2 fun ω => E ω + A ω))) =
      pair2 (fun ω => A ω + B ω) (shift2 (rename2 g (x ∘ Z)) (lift2 fun ω => E ω + A ω)) := by
    show pair2 (fun ω => rename2 g A ω + rename2 g B ω) (shift2 (rename2 g (x ∘ Z)) (lift2 fun ω => rename2 g E ω + rename2 g A ω)) = _
    rw [hFixA, hFixB, hFixE]
  have hScaledRenameDist : (l : ℝ) * dist (partitionValue W (rename2 g (pair2 (fun ω => A ω + B ω) (shift2 (x ∘ Z) (lift2 fun ω => E ω + A ω)))))
      (partitionValue W (pair2 (fun ω => A ω + B ω) (shift2 (x ∘ Z) fun ω => S ((pair2 (pair2 A B) E) ω) + lift2 (fun ω => E ω + A ω) ω))) ≤ 1 := by
    refine scaled_pair_partition_dist_le_one hN hj hS.size.2.2 (hShiftPairNondegenerate2.rename2 g) hSShiftPairNondegenerate ?_
    rw [hg₁]
    refine (TowerApproximation.prob_mono fun ω hPairNe e => hPairNe (Prod.ext rfl ?_)).trans hRenameError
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
  have hSShiftPartitionEq : partitionValue W (pair2 (fun ω => A ω + B ω) (shift2 (x ∘ Z) fun ω => S ((pair2 (pair2 A B) E) ω) + lift2 (fun ω => E ω + A ω) ω)) =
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
          shift2 (x ∘ Z) (fun ω => S ((pair2 (pair2 A B) E) ω) + lift2 (fun ω => E ω + A ω) ω) ω' := congrArg Prod.snd e
      rw [hV₃, hV₃, e₁] at e₃
      exact Prod.ext e₁ (add_right_cancel e₃)
  have hSmulBoxEq : g • ((q B ⊞₂ a) ⊞₂ l • partitionValue W (pair2 (fun ω => A ω + B ω) (shift2 (x ∘ Z) (lift2 fun ω => E ω + A ω)))) =
      (q B ⊞₂ g • a) ⊞₂ l • partitionValue W (rename2 g (pair2 (fun ω => A ω + B ω) (shift2 (x ∘ Z) (lift2 fun ω => E ω + A ω)))) := by
    rw [smul_box2, smul_box2, (hq.eqv.perm_apply_eq_of_fixes_torsion hIndepRight2) g hFixB, smul_comm, smul_partitionElement g hShiftPairNondegenerate2.1]
  have move : dist (g • ((q B ⊞₂ a) ⊞₂ l • partitionValue W (pair2 (fun ω => A ω + B ω) (shift2 (x ∘ Z) (lift2 fun ω => E ω + A ω)))))
      ((q B ⊞₂ a) ⊞₂ l • partitionValue W (pair2 (fun ω => A ω + B ω) (shift2 (x ∘ Z) (lift2 E)))) ≤ d + 1 := by
    rw [hSmulBoxEq, ← hSShiftPartitionEq]
    refine (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add ?_ ?_)
    · rw [box_comm (q B), box_comm (q B)]
      exact hRenameCondition
    · rw [MetricCone.dist_smul_smul]
      exact hScaledRenameDist
  have k₁ := key hEANondegenerate hEAIndepZ hABIndepZShift
  have k₂ := key hENondegenerate hEIndepZ hABIndepZE
  rw [add_partition_elements_eq_add_pair hq l hUNondegenerate hABIndepZShift (by prove_determined_by) (hS.fix.mono (TowerApproximation.fst_factors_through_pair _ _)),
    stabilizer_proj_eq_of_mutual_dep (Z' := pair2 A E) (fun ω ω' e => by
      simp only [pair2, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, by simp [e.1, e.2]⟩) (fun ω ω' e => by
      simp only [pair2, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, add_right_cancel (by rw [← e.1] at e; exact e.2)⟩)] at k₁
  rw [add_partition_elements_eq_add_pair hq l hUNondegenerate hABIndepZE (by prove_determined_by) (hS.fix.mono (TowerApproximation.fst_factors_through_pair _ _))] at k₂
  have hPairAction := fixed_proj (pair2 A E)
    ((q B ⊞₂ a) ⊞₂ l • partitionValue W (pair2 (fun ω => A ω + B ω) (shift2 (x ∘ Z) (lift2 fun ω => E ω + A ω)))) g (hFixFactors (by prove_determined_by))
  rw [smul_stabilizer_proj, hFixFactors (by prove_determined_by)] at hPairAction
  have mid := (dist_proj_le2 (pair2 A E) _ _).trans move
  rw [hPairAction] at mid
  refine approx_le_of_one_uniform_pair hY.1 (projected_shift_equivariant hq.eqv l) hPairEANondegenerate ?_
  rw [box_comm (Y _), box_comm (Y E)]
  rw [dist_comm] at k₁
  linarith [dist_triangle4 (meet2 W l q A ⊞₂ Y fun ω => E ω + A ω)
    (stabilizerProj (pair2 A E) ((q B ⊞₂ a) ⊞₂ l • partitionValue W (pair2 (fun ω => A ω + B ω) (shift2 (x ∘ Z) (lift2 fun ω => E ω + A ω)))))
    (stabilizerProj (pair2 A E) ((q B ⊞₂ a) ⊞₂ l • partitionValue W (pair2 (fun ω => A ω + B ω) (shift2 (x ∘ Z) (lift2 E)))))
    (meet2 W l q A ⊞₂ Y E)]

end ArithmeticCore.E.PreliminaryApproximation
