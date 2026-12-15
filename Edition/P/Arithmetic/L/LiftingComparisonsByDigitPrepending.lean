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

theorem preserve_relation_under_pre (hPreAdd : PreLineDecomposition) (hPreBounds : PreTransformBounds) : PrependDigitComparisonLift := by
  intro p _ _ W _ j l θ R t x q x' hp hsum h
  obtain ⟨⟨hxPolar, hNormSq2, hPolar⟩, ⟨lx, hLy, lq⟩, split⟩ := h
  have one : ∀ {k} {y : LevelFunction W k}, Le y (partitionValue W) → Le y fun E => (1 : ℝ≥0) • partitionValue W E := fun hy => by simpa using hy
  have hMembership := hPreBounds hxPolar (one lx)
  have hRes1 := hPreBounds hNormSq2 (one hLy)
  have tower_three_point_movement := hPreBounds hPolar lq
  have nu := symmetric_up_succ hNormSq2
  refine ⟨⟨prependDigit_eq_pre_one x ▸ hMembership.1, prependDigit_eq_pre_one x' ▸ hRes1.1, tower_three_point_movement.1⟩, ⟨?_, ?_, tower_three_point_movement.2.1⟩, ?_⟩
  · rw [prependDigit_eq_pre_one]
    simpa using hMembership.2.1
  · rw [prependDigit_eq_pre_one]
    simpa using hRes1.2.1
  intro Δ A₁ A₂ Z c hA hi hc
  have all : Uniform2 (pair2 (pair2 (slotCompression p 0 ∘ A₁) (slotCompression p 0 ∘ A₂)) (pair2 (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂))) :=
    (DigitPartitionGeometry.nondegenerate_comp_bijective hA ((digit_zero_down_bijective (j + 1)).prodMap (digit_zero_down_bijective (j + 1)))).comp
      (uniform_fibers_equiv (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨hN, hB, hNB⟩ := nondegenerate_pair_iff.1 all
  have hIndepZ : Indep (pair2 (pair2 (slotCompression p 0 ∘ A₁) (slotCompression p 0 ∘ A₂)) (pair2 (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂))) Z :=
    hi.mono (DigitPartitionGeometry.determined_comp (fun a : ZMod (p ^ (j + 1 + 1)) × ZMod (p ^ (j + 1 + 1)) =>
      ((slotCompression p 0 a.1, slotCompression p 0 a.2), (down3 p (j + 1) a.1, down3 p (j + 1) a.2))) (pair2 A₁ A₂)) fun _ _ e => e
  have hNAux2 := indep_pair_of_pair_indep hNB hIndepZ
  have hPairNondeg2 := TowerApproximation.indep_of_determined_left hIndepZ (TowerApproximation.snd_factors_through_pair _ _)
  have hFirstFactor : determinedBy (down3 p (j + 1) ∘ A₁) (pair2 (pair2 (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.fst (congrArg Prod.fst e)
  have hFactorA2 : determinedBy (down3 p (j + 1) ∘ A₂) (pair2 (pair2 (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.snd (congrArg Prod.fst e)
  have hUp2 : ∀ (y : LevelFunction W (j + 1)), EquivariantPolarFamily y → ∀ s : ℤ,
      Invariant2 (pair2 (pair2 (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂)) Z) (y (linearCombo (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂) s)) :=
    fun y hy s => (hy.eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hB s)).1).mono (line_point_factors_through hFirstFactor hFactorA2 s)
  have hMono3 := (nu.eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_pair_iff.1 hB).2.1).mono hFactorA2
  have hFixC : ∀ v, Invariant2 (pair2 (pair2 (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂)) Z) (c v) :=
    fun v => (hc v).mono (TowerApproximation.snd_factors_through_pair _ _)
  have hCoord3 : ∀ v : Fin 3, Invariant2 (pair2 (pair2 (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂)) Z)
      ((l • x (linearCombo (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂) (sampleDegrees v)) ⊞₂ l • x'.up (j + 1) (down3 p (j + 1) ∘ A₂)) ⊞₂ c v) :=
    fun v => fixed_box (fixed_box (fixed_smul (hUp2 x hxPolar _) l) (fixed_smul hMono3 l)) (hFixC v)
  have label : ∀ v : Fin 3, (l • prependDigit x (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ l • (prependDigit x').up (j + 1 + 1) A₂) ⊞₂ c v =
      l • partitionValue W (pair2 (slotCompression p 0 ∘ A₁) (slotCompression p 0 ∘ A₂)) ⊞₂
        ((l • x (linearCombo (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂) (sampleDegrees v)) ⊞₂ l • x'.up (j + 1) (down3 p (j + 1) ∘ A₂)) ⊞₂ c v) := by
    intro v
    rw [up_prependDigit_eq_prependDigit_up, prependDigit_eq_pre_one, prependDigit_eq_pre_one, ← smul_box, hPreAdd hxPolar (one lx) nu A₁ A₂ hA, one_smul, smul_box, smul_box]
    exact (dist_box_and_assoc_of_indep hNAux2 ((polar_partitionElement hN.1).smul l) (fixed_smul (partitionElement_fixedByStabilizer hN.1) l)
      (fixed_box (fixed_smul (hUp2 x hxPolar _) l) (fixed_smul hMono3 l)) (hFixC v)).2.symm
  have hLineEq : (cutThreePointAtSix θ fun v => (l • prependDigit x (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ l • (prependDigit x').up (j + 1 + 1) A₂) ⊞₂ c v) =
      R • partitionValue W (pair2 (slotCompression p 0 ∘ A₁) (slotCompression p 0 ∘ A₂)) ⊞₂ cutThreePointAtSix θ fun v =>
        (l • x (linearCombo (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂) (sampleDegrees v)) ⊞₂ l • x'.up (j + 1) (down3 p (j + 1) ∘ A₂)) ⊞₂ c v := by
    have weight : θ ≤ 3 * l := hsum ▸ le_self_add
    have combined_hypotheses : 3 * l - θ = R := by rw [← hsum, add_tsub_cancel_left]
    simp only [label]
    rw [cutThreePointAtSix, eval_int_add_indep_partition (injective_cast_zero_two_three hp) hN hNAux2 hCoord3 l 6, Nat.cast_ofNat,
      weight_cut_scaled_partition_box hN hNAux2 (fixed_by_stabilizer_eval_int (injective_cast_zero_two_three hp) hCoord3 6) weight, combined_hypotheses]
  have hPreEq : (pre R q (linearCombo A₁ A₂ 6) ⊞₂ R • (prependDigit x').up (j + 1 + 1) A₂) ⊞₂ cutThreePointAtSix θ c =
      R • partitionValue W (pair2 (slotCompression p 0 ∘ A₁) (slotCompression p 0 ∘ A₂)) ⊞₂
        ((q (linearCombo (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂) 6) ⊞₂ R • x'.up (j + 1) (down3 p (j + 1) ∘ A₂)) ⊞₂ cutThreePointAtSix θ c) := by
    have scaledSeq : R • prependDigit (x'.up (j + 1)) A₂ = pre R (fun E => R • x'.up (j + 1) E) A₂ := by
      simp only [prependDigit, pre, smul_box]
    rw [up_prependDigit_eq_prependDigit_up, scaledSeq, hPreAdd hPolar lq (DigitPartitions.symmetric_smul nu R) A₁ A₂ hA 6]
    exact (dist_box_and_assoc_of_indep hNAux2 ((polar_partitionElement hN.1).smul R) (fixed_smul (partitionElement_fixedByStabilizer hN.1) R)
      (fixed_box (hUp2 q hPolar 6) (fixed_smul hMono3 R)) (fixed_cut_three_point hp hNAux2.2.1 hFixC θ)).2.symm
  rw [hLineEq, hPreEq]
  exact (pow_le_pow_left₀ dist_nonneg (EquivariantPartitions.dist_box_le_right _ _ _) 2).trans (split _ _ Z c hB hPairNondeg2 hc)

end ArithmeticCore.E.PreliminaryApproximation
