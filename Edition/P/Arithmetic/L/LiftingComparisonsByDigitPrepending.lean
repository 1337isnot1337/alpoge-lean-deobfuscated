/- Reading edition
Shows that digit prepending commutes with lifting levels and uses its order and
decomposition properties to lift a comparison when θ + R = 3l.
-/

import P.Arithmetic.P.PreliminaryComparisonPrinciples
import P.PrimeCoordinates.W.WeightedDigitSumLinearity
import P.PrimeCoordinates.I.IndependentDigitPartitionDecomposition

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

private theorem symmetric_up_succ {x : LevelFunction W j} (hx : EquivariantPolarFamily x) : EquivariantPolarFamily (x.up (j + 1)) :=
  ⟨hx.eqv.comp (balanced_reduce (Nat.le_succ j)), fun _ hE => hx.outputNode _ (hE.comp (balanced_reduce (Nat.le_succ j)))⟩

private theorem prependDigit_eq_pre_one (x : LevelFunction W j) : prependDigit x = pre 1 x := funext fun L => by simp [prependDigit, pre]

private theorem up_prependDigit_eq_prependDigit_up (x : LevelFunction W j) : (prependDigit x).up (j + 1 + 1) = prependDigit (x.up (j + 1)) := funext fun L => by
  have low : slotCompression p 0 ∘ reduce2 p (j + 1) ∘ L = slotCompression p 0 ∘ L := funext fun ω => digit_reduce (by omega) (by omega) _
  have high : down3 p j ∘ reduce2 p (j + 1) ∘ L = reduce2 p j ∘ down3 p (j + 1) ∘ L :=
    funext fun ω => (DigitPartitionGeometry.reduce_down (Nat.le_succ j) _).symm
  simp only [LevelFunction.up, prependDigit, low, high]

theorem preserve_relation_under_pre (hPreLineDecomposition2 : PreLineDecomposition) (hPreBounds : PreTransformBounds) : PrependDigitComparisonLift := by
  intro p _ _ W _ j l θ R t x q x' hp hsum h
  obtain ⟨⟨hXPolar, hNormSq, hPolar⟩, ⟨lx, hLy, lq⟩, split⟩ := h
  have one : ∀ {k} {y : LevelFunction W k}, Le y (partitionValue W) → Le y fun E => (1 : ℝ≥0) • partitionValue W E := fun hy => by simpa using hy
  have hXPolarBound := hPreBounds hXPolar (one lx)
  have hNormSqBound := hPreBounds hNormSq (one hLy)
  have hPolarBound := hPreBounds hPolar lq
  have nu := symmetric_up_succ hNormSq
  refine ⟨⟨prependDigit_eq_pre_one x ▸ hXPolarBound.1, prependDigit_eq_pre_one x' ▸ hNormSqBound.1, hPolarBound.1⟩, ⟨?_, ?_, hPolarBound.2.1⟩, ?_⟩
  · rw [prependDigit_eq_pre_one]
    simpa using hXPolarBound.2.1
  · rw [prependDigit_eq_pre_one]
    simpa using hNormSqBound.2.1
  intro Δ A₁ A₂ Z c hA hi hc
  have all : Uniform2 (pair2 (pair2 (slotCompression p 0 ∘ A₁) (slotCompression p 0 ∘ A₂)) (pair2 (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂))) :=
    (DigitPartitionGeometry.nondegenerate_comp_bijective hA ((digit_zero_down_bijective (j + 1)).prodMap (digit_zero_down_bijective (j + 1)))).comp
      (uniform_fibers_equiv (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨hN, hB, hNB⟩ := nondegenerate_pair_iff.1 all
  have hIndepZ : Indep (pair2 (pair2 (slotCompression p 0 ∘ A₁) (slotCompression p 0 ∘ A₂)) (pair2 (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂))) Z :=
    hi.mono (DigitPartitionGeometry.determined_comp (fun a : ZMod (p ^ (j + 1 + 1)) × ZMod (p ^ (j + 1 + 1)) =>
      ((slotCompression p 0 a.1, slotCompression p 0 a.2), (down3 p (j + 1) a.1, down3 p (j + 1) a.2))) (pair2 A₁ A₂)) fun _ _ e => e
  have hIndepSplit := indep_pair_of_pair_indep hNB hIndepZ
  have hDownPairIndepZ := TowerApproximation.indep_of_determined_left hIndepZ (TowerApproximation.snd_factors_through_pair _ _)
  have hDownLeftDetermined : determinedBy (down3 p (j + 1) ∘ A₁) (pair2 (pair2 (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.fst (congrArg Prod.fst e)
  have hDownRightDetermined : determinedBy (down3 p (j + 1) ∘ A₂) (pair2 (pair2 (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.snd (congrArg Prod.fst e)
  have hShiftAux : ∀ (y : LevelFunction W (j + 1)), EquivariantPolarFamily y → ∀ s : ℤ,
      Invariant2 (pair2 (pair2 (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂)) Z) (y (linearCombo (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂) s)) :=
    fun y hy s => (hy.eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hB s)).1).mono (line_point_factors_through hDownLeftDetermined hDownRightDetermined s)
  have hEquivMono := (nu.eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_pair_iff.1 hB).2.1).mono hDownRightDetermined
  have hCFixed : ∀ v, Invariant2 (pair2 (pair2 (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂)) Z) (c v) :=
    fun v => (hc v).mono (TowerApproximation.snd_factors_through_pair _ _)
  have hTripleFixed : ∀ v : Fin 3, Invariant2 (pair2 (pair2 (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂)) Z)
      ((l • x (linearCombo (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂) (sampleDegrees v)) ⊞₂ l • x'.up (j + 1) (down3 p (j + 1) ∘ A₂)) ⊞₂ c v) :=
    fun v => fixed_box (fixed_box (fixed_smul (hShiftAux x hXPolar _) l) (fixed_smul hEquivMono l)) (hCFixed v)
  have label : ∀ v : Fin 3, (l • prependDigit x (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ l • (prependDigit x').up (j + 1 + 1) A₂) ⊞₂ c v =
      l • partitionValue W (pair2 (slotCompression p 0 ∘ A₁) (slotCompression p 0 ∘ A₂)) ⊞₂
        ((l • x (linearCombo (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂) (sampleDegrees v)) ⊞₂ l • x'.up (j + 1) (down3 p (j + 1) ∘ A₂)) ⊞₂ c v) := by
    intro v
    rw [up_prependDigit_eq_prependDigit_up, prependDigit_eq_pre_one, prependDigit_eq_pre_one, ← smul_box, hPreLineDecomposition2 hXPolar (one lx) nu A₁ A₂ hA, one_smul, smul_box, smul_box]
    exact (dist_box_and_assoc_of_indep hIndepSplit ((polar_partitionElement hN.1).smul l) (fixed_smul (partitionElement_fixedByStabilizer hN.1) l)
      (fixed_box (fixed_smul (hShiftAux x hXPolar _) l) (fixed_smul hEquivMono l)) (hCFixed v)).2.symm
  have hCutEq : (cutThreePointAtSix θ fun v => (l • prependDigit x (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ l • (prependDigit x').up (j + 1 + 1) A₂) ⊞₂ c v) =
      R • partitionValue W (pair2 (slotCompression p 0 ∘ A₁) (slotCompression p 0 ∘ A₂)) ⊞₂ cutThreePointAtSix θ fun v =>
        (l • x (linearCombo (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂) (sampleDegrees v)) ⊞₂ l • x'.up (j + 1) (down3 p (j + 1) ∘ A₂)) ⊞₂ c v := by
    have weight : θ ≤ 3 * l := hsum ▸ le_self_add
    have hTripleSubTheta : 3 * l - θ = R := by rw [← hsum, add_tsub_cancel_left]
    simp only [label]
    rw [cutThreePointAtSix, eval_int_add_indep_partition (injective_cast_zero_two_three hp) hN hIndepSplit hTripleFixed l 6, Nat.cast_ofNat,
      weight_cut_scaled_partition_box hN hIndepSplit (fixed_by_stabilizer_eval_int (injective_cast_zero_two_three hp) hTripleFixed 6) weight, hTripleSubTheta]
  have hPreCutEq : (pre R q (linearCombo A₁ A₂ 6) ⊞₂ R • (prependDigit x').up (j + 1 + 1) A₂) ⊞₂ cutThreePointAtSix θ c =
      R • partitionValue W (pair2 (slotCompression p 0 ∘ A₁) (slotCompression p 0 ∘ A₂)) ⊞₂
        ((q (linearCombo (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂) 6) ⊞₂ R • x'.up (j + 1) (down3 p (j + 1) ∘ A₂)) ⊞₂ cutThreePointAtSix θ c) := by
    have hSmulPrepend : R • prependDigit (x'.up (j + 1)) A₂ = pre R (fun E => R • x'.up (j + 1) E) A₂ := by
      simp only [prependDigit, pre, smul_box]
    rw [up_prependDigit_eq_prependDigit_up, hSmulPrepend, hPreLineDecomposition2 hPolar lq (DigitPartitions.symmetric_smul nu R) A₁ A₂ hA 6]
    exact (dist_box_and_assoc_of_indep hIndepSplit ((polar_partitionElement hN.1).smul R) (fixed_smul (partitionElement_fixedByStabilizer hN.1) R)
      (fixed_box (hShiftAux q hPolar 6) (fixed_smul hEquivMono R)) (fixed_cut_three_point hp hIndepSplit.2.1 hCFixed θ)).2.symm
  rw [hCutEq, hPreCutEq]
  exact (pow_le_pow_left₀ dist_nonneg (EquivariantPartitions.dist_box_le_right _ _ _) 2).trans (split _ _ Z c hB hDownPairIndepZ hc)

end ArithmeticCore.E.PreliminaryApproximation
