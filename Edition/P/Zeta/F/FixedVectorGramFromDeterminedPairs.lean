/- Reading edition
Shows fixed vectors are Gram-orthogonal to independent partition elements and bounds the
Gram pairing with any fixed mean-zero vector using mutually determined coordinate pairs.
-/

module

public import P.Zeta.P.PartitionElementBracketCalculus
public import P.Zeta.I.IndependentPartitionBoxDistance

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SelectedCoordinatePairs.FixedVectorGramBound

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone CompleteCATZeroSpace

variable (A : ArithmeticModel) {Γ Δ Θ SecondTarget : Type}

private theorem gram_fixed_partition_indep_eq_zero {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') (hZ' : Loc Z') {y : A.M.F}
    (hy : y.mean2 = 0) (hfix : Invariant2 Z y) : pairing2 y (partitionValue A.toEquivariantModel Z') = 0 := by
  have hNPos7 : InFixedPolar (0 : A.M.F) := fun p _ => by simp
  have h' := (indep_product_formulas h (polar_of_firstMoment_eq_zero hy) hNPos7 (by rw [box_zero]; exact polar_of_firstMoment_eq_zero hy) hfix (stabilizer_fixed_closed_subcone Z).1.zero
    (stabilizer_fixed_closed_subcone Z').1.zero (partitionElement_fixedByStabilizer (W := A.toEquivariantModel) hZ')).2.1
  rw [box_zero, zero_box, inner_zero_right2, gram_zero_left4, add_zero] at h'
  exact h'

theorem gram_fixed_le_of_determined_pair {X₀ : SampleDomain → Γ} {D : SampleDomain → Δ} {B' : SampleDomain → Θ} {B'' : SampleDomain → SecondTarget}
    (hXZeroLoc : Loc X₀) (hD : Loc D) (hB' : Loc B') (hBSecondLoc : Loc B'')
    (hi₁ : Indep (pair2 X₀ D) B') (hi₂ : Indep X₀ (pair2 B'' D))
    (hf₁ : determinedBy (pair2 B'' X₀) (pair2 B' X₀)) (hf₂ : determinedBy (pair2 B' X₀) (pair2 B'' X₀))
    {H₀ : ℝ} (hHeightLe24 : H X₀ ≤ H₀) (hH₁ : H B' ≤ H₀) (hH₂ : H B'' ≤ H₀)
    {x f : A.M.F} (hx₀ : x.mean2 = 0) (hxInFixedPolar : InFixedPolar x) (hx : Invariant2 (pair2 X₀ D) x)
    (hf₀ : f.mean2 = 0) (hf : Invariant2 (pair2 B'' D) f)
    {e₁ e' Λ : ℝ} (he₁ : 0 ≤ e₁) (hOneLeE4 : 0 ≤ e') (hΛ : 1 ≤ Λ)
    (hd : dist (x ⊞₂ partitionValue A.toEquivariantModel B') (f ⊞₂ partitionValue A.toEquivariantModel B') ≤ e₁)
    (hfB : pairing2 f (partitionValue A.toEquivariantModel B'') ≤ e') :
    ∀ u : A.M.F, u.mean2 = 0 → Invariant2 X₀ u →
      pairing2 x u ≤ (e₁ + Real.sqrt (2 * (2 * Λ * e' + H₀ / (2 * Λ) + e₁ * (1 + Λ) * Real.sqrt H₀) +
        2 * e₁ * Real.sqrt H₀)) * norm2 u := by
  intro u huMem hu
  have hH0Nonneg : 0 ≤ H₀ := le_trans (entropy_nonneg X₀) hHeightLe24
  have hSqrtH0Nonneg : 0 ≤ Real.sqrt H₀ := Real.sqrt_nonneg _
  have hXD : Loc (pair2 X₀ D) := FiniteProbability.loc_comp_binary hXZeroLoc hD Prod.mk
  have hIndepX0 : Indep X₀ B' := Indep.mono hi₁ (fst_factors_through_pair X₀ D) (factors_through_self B')
  have hIndep : Indep B'' X₀ := Indep.mono (Indep.symm hi₂) (fst_factors_through_pair B'' D) (factors_through_self X₀)
  have hB'X : Indep B' X₀ := Indep.symm hIndepX0
  have hIndepPair9 : Indep (pair2 (pair2 X₀ D) X₀) B' :=
    Indep.mono hi₁ (fun ω ω' h => by simp only [pair2, Prod.mk.injEq] at h ⊢; tauto) (factors_through_self B')
  have hNPos7 : InFixedPolar (0 : A.M.F) := fun p _ => by simp
  have hPN : InFixedPolar (partitionValue A.toEquivariantModel X₀) := polar_partitionElement hXZeroLoc
  have hPolarB : InFixedPolar (partitionValue A.toEquivariantModel B'') := polar_partitionElement hBSecondLoc
  have hFixed : Invariant2 (pair2 X₀ D) (partitionValue A.toEquivariantModel X₀) := Invariant2.mono (partitionElement_fixedByStabilizer hXZeroLoc) (fst_factors_through_pair X₀ D)
  have hFixedB : Invariant2 (pair2 B'' D) (partitionValue A.toEquivariantModel B'') := Invariant2.mono (partitionElement_fixedByStabilizer hBSecondLoc) (fst_factors_through_pair B'' D)
  have hfN : InFixedPolar f := polar_of_firstMoment_eq_zero hf₀
  have hPolarSum : InFixedPolar (f ⊞₂ partitionValue A.toEquivariantModel B'') := polar_of_firstMoment_eq_zero (by rw [Filtration2.degree_box, hf₀, hPolarB.mean2, add_zero])
  have hPolarX : InFixedPolar (x ⊞₂ partitionValue A.toEquivariantModel X₀) := polar_of_firstMoment_eq_zero (by rw [Filtration2.degree_box, hxInFixedPolar.mean2, hPN.mean2, add_zero])
  have hfP : pairing2 f (partitionValue A.toEquivariantModel X₀) = 0 := gram_fixed_partition_indep_eq_zero A (Indep.symm hi₂) hXZeroLoc hf₀ hf
  have hPartitionAdd : partitionValue A.toEquivariantModel (pair2 B' X₀) = partitionValue A.toEquivariantModel B'' ⊞₂ partitionValue A.toEquivariantModel X₀ := by
    rw [partitionElement_eq_of_refines (W := A.toEquivariantModel) hf₂ hf₁]; exact (partitionElement_pair_of_indep hIndep).1
  have hswap : partitionValue A.toEquivariantModel (pair2 X₀ B') = partitionValue A.toEquivariantModel (pair2 B' X₀) :=
    partitionElement_eq_of_refines (fun ω ω' h => by simp only [pair2, Prod.mk.injEq] at h ⊢; tauto)
      (fun ω ω' h => by simp only [pair2, Prod.mk.injEq] at h ⊢; tauto)
  have hFormulasB := indep_product_formulas (Indep.symm hi₂) hfN hPolarB hPolarSum hf hFixedB (stabilizer_fixed_closed_subcone X₀).1.zero
    (partitionElement_fixedByStabilizer (W := A.toEquivariantModel) hXZeroLoc)
  have hGramLe : pairing2 f (partitionValue A.toEquivariantModel (pair2 X₀ B')) ≤ e' := by
    rw [hswap, hPartitionAdd]
    have h := hFormulasB.2.1
    rw [box_zero, gram_zero_left4, add_zero] at h
    rw [h]; exact hfB
  have hSumNonneg : 0 ≤ pairing2 f (partitionValue A.toEquivariantModel X₀) + e' := by rw [hfP]; linarith
  have hMain := gram_le_of_close_partition_sums A.toEquivariantModel hXZeroLoc hB' hXD hIndepX0 hIndepPair9 hf₀ hxInFixedPolar hx hΛ hOneLeE4 hHeightLe24 hH₁
    ((dist_comm _ _).trans_le hd) hGramLe hSumNonneg
  have hFormulasX := indep_product_formulas hi₁ hxInFixedPolar hPN hPolarX hx hFixed (partitionElement_fixedByStabilizer (W := A.toEquivariantModel) hB') (stabilizer_fixed_closed_subcone B').1.zero
  have hGramShift : pairing2 (x ⊞₂ partitionValue A.toEquivariantModel B') (partitionValue A.toEquivariantModel X₀) = pairing2 x (partitionValue A.toEquivariantModel X₀) := by
    have h := hFormulasX.2.1
    rw [box_zero, inner_zero_right2, add_zero] at h
    exact h
  have hNormLe : norm2 (partitionValue A.toEquivariantModel X₀) ≤ Real.sqrt H₀ :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt (by rw [normFromZero_partitionElement_sq hXZeroLoc]; exact hHeightLe24))
  have hGramBound : pairing2 (f ⊞₂ partitionValue A.toEquivariantModel B') (partitionValue A.toEquivariantModel X₀) ≤ (2 * Λ * e' + H₀ / (2 * Λ) + e₁ * (1 + Λ) * Real.sqrt H₀) + e₁ * Real.sqrt H₀ := by
    have h1 := inner_sub_le_norm_mul_dist (partitionValue A.toEquivariantModel X₀) (f ⊞₂ partitionValue A.toEquivariantModel B') (x ⊞₂ partitionValue A.toEquivariantModel B')
    have h2 : norm2 (partitionValue A.toEquivariantModel X₀) * dist (f ⊞₂ partitionValue A.toEquivariantModel B') (x ⊞₂ partitionValue A.toEquivariantModel B') ≤ Real.sqrt H₀ * e₁ :=
      mul_le_mul hNormLe ((dist_comm _ _).trans_le hd) dist_nonneg hSqrtH0Nonneg
    have c1 := inner_comm (f ⊞₂ partitionValue A.toEquivariantModel B') (partitionValue A.toEquivariantModel X₀)
    have c2 := inner_comm (x ⊞₂ partitionValue A.toEquivariantModel B') (partitionValue A.toEquivariantModel X₀)
    linarith
  have hAssoc : f ⊞₂ (partitionValue A.toEquivariantModel B'' ⊞₂ partitionValue A.toEquivariantModel X₀) = (f ⊞₂ partitionValue A.toEquivariantModel B'') ⊞₂ partitionValue A.toEquivariantModel X₀ := by
    have h := hFormulasB.2.2
    rw [box_zero, zero_box] at h
    exact h
  have hInner := PartitionIteration.dist_sq_box_pair_le_gram_increase A hB'X f
  rw [hPartitionAdd, hAssoc, hfP] at hInner
  have hDistSqLe : dist ((f ⊞₂ partitionValue A.toEquivariantModel B') ⊞₂ partitionValue A.toEquivariantModel X₀) ((f ⊞₂ partitionValue A.toEquivariantModel B'') ⊞₂ partitionValue A.toEquivariantModel X₀) ^ 2 ≤ 2 * (2 * Λ * e' + H₀ / (2 * Λ) + e₁ * (1 + Λ) * Real.sqrt H₀) + 2 * e₁ * Real.sqrt H₀ := by
    linarith
  have hdist : dist ((f ⊞₂ partitionValue A.toEquivariantModel B') ⊞₂ partitionValue A.toEquivariantModel X₀) ((f ⊞₂ partitionValue A.toEquivariantModel B'') ⊞₂ partitionValue A.toEquivariantModel X₀) ≤ Real.sqrt (2 * (2 * Λ * e' + H₀ / (2 * Λ) + e₁ * (1 + Λ) * Real.sqrt H₀) + 2 * e₁ * Real.sqrt H₀) :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt hDistSqLe)
  have hPolar := indep_product_formulas (Indep.symm hi₂) hPolarSum hNPos7 (by rw [box_zero]; exact hPolarSum)
    ((stabilizer_fixed_closed_subcone (pair2 B'' D)).1.box _ hf _ hFixedB) (stabilizer_fixed_closed_subcone (pair2 B'' D)).1.zero
    (partitionElement_fixedByStabilizer (W := A.toEquivariantModel) hXZeroLoc) hu
  have hfu : pairing2 ((f ⊞₂ partitionValue A.toEquivariantModel B'') ⊞₂ partitionValue A.toEquivariantModel X₀) u = pairing2 (partitionValue A.toEquivariantModel X₀) u := by
    have h := hPolar.2.1
    rw [zero_box, inner_zero_right2, zero_add] at h
    exact h
  have hGramZero : pairing2 u (partitionValue A.toEquivariantModel B') = 0 := gram_fixed_partition_indep_eq_zero A hIndepX0 hB' huMem hu
  have c1 := inner_box_left_of_compatible u x (partitionValue A.toEquivariantModel B')
  have c2 := inner_box_left_of_compatible u (x ⊞₂ partitionValue A.toEquivariantModel B') (partitionValue A.toEquivariantModel X₀)
  have hInnerDiffLe := inner_sub_le_norm_mul_dist u ((x ⊞₂ partitionValue A.toEquivariantModel B') ⊞₂ partitionValue A.toEquivariantModel X₀) ((f ⊞₂ partitionValue A.toEquivariantModel B') ⊞₂ partitionValue A.toEquivariantModel X₀)
  have hDistLeE : dist ((x ⊞₂ partitionValue A.toEquivariantModel B') ⊞₂ partitionValue A.toEquivariantModel X₀) ((f ⊞₂ partitionValue A.toEquivariantModel B') ⊞₂ partitionValue A.toEquivariantModel X₀) ≤ e₁ := by
    have h := dist_box_eq_of_compatible (x ⊞₂ partitionValue A.toEquivariantModel B') (partitionValue A.toEquivariantModel X₀) (f ⊞₂ partitionValue A.toEquivariantModel B') (partitionValue A.toEquivariantModel X₀)
    rw [dist_self, add_zero] at h
    linarith
  have hInnerDiffLeB := inner_sub_le_norm_mul_dist u ((f ⊞₂ partitionValue A.toEquivariantModel B') ⊞₂ partitionValue A.toEquivariantModel X₀) ((f ⊞₂ partitionValue A.toEquivariantModel B'') ⊞₂ partitionValue A.toEquivariantModel X₀)
  have hNormNonneg := normOf_nonneg u
  have hMulLe := mul_le_mul_of_nonneg_left hDistLeE hNormNonneg
  have hMulDistLe := mul_le_mul_of_nonneg_left hdist hNormNonneg
  have hInnerComm := inner_comm x u
  have hInnerCommSum := inner_comm ((f ⊞₂ partitionValue A.toEquivariantModel B'') ⊞₂ partitionValue A.toEquivariantModel X₀) u
  have hInnerCommX := inner_comm (partitionValue A.toEquivariantModel X₀) u
  rw [add_mul]
  linarith

end ZetaTheory.SelectedCoordinatePairs.FixedVectorGramBound
