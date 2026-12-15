/- Reading edition
Bounds the norm of a suffix product built from bounded nonnegative coefficients applied to
nondegenerate data by r·s·√(|D|·log q).
-/

module

public import P.Zeta.I.IndexedProfilePairingBound
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds
import P.PrimeCoordinates.F.FixedProjectionsAndAckermannDistanceBounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.LocalCoverAssembly.PiSuffixNormBound

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem norm_piSuffixProd_le (E : ZeroDensityData2 L) {r q : ℕ} [NeZero q] (σ : ℕ → ℝ) {s : ℝ} (hSigmaNonneg9 : ∀ j, 0 ≤ σ j)
    (hσ : ∀ j, σ j ≤ s) (X : SampleDomain → ResidueVector E.w.D q) (hX : Uniform2 X) :
    norm2 (E.piSuffixProd σ r X) ≤ r * s * Real.sqrt (Fintype.card E.w.D * Real.log q) := by
  have hs0 : 0 ≤ s := (hSigmaNonneg9 0).trans (hσ 0)
  have hF : ∀ j : ℕ, norm2 (partitionValue E.w.W (E.upper_companion (j + 1) X)) ≤ Real.sqrt (Fintype.card E.w.D * Real.log q) := by
    intro j
    have hNextDeterminedByX : determinedBy (E.upper_companion (j + 1) X) X := by
      intro ω ω' h
      have e1 : E.upper_companion (j + 1) X ω = E.upper_companion (j + 1) (fun _ => X ω) ω := rfl
      have e2 : E.upper_companion (j + 1) X ω' = E.upper_companion (j + 1) (fun _ => X ω') ω := rfl
      rw [e1, e2, h]
    have hsq : norm2 (partitionValue E.w.W (E.upper_companion (j + 1) X)) ^ 2 ≤ Fintype.card E.w.D * Real.log q := by
      rw [normFromZero_partitionElement_sq (hX.1.of_determined hNextDeterminedByX)]
      refine (entropy_le_of_measurable hX.1 hNextDeterminedByX).trans_eq ?_
      rw [hX.H, Fintype.card_fun, ZMod.card]
      push_cast
      rw [Real.log_pow]
    exact (le_abs_self _).trans (Real.abs_le_sqrt hsq)
  have hw : ∀ j : ℕ, (((σ j - σ (j + 1)).toNNReal : ℝ≥0) : ℝ) ≤ s := by
    intro j
    rw [Real.coe_toNNReal']
    exact max_le (by linarith [hσ j, hSigmaNonneg9 (j + 1)]) hs0
  have hNormFoldLeSum : ∀ (l : List ℕ) (u : ℕ → E.w.W.M.F),
      norm2 ((l.map u).foldr (· ⊞₂ ·) 0) ≤ (l.map fun j => norm2 (u j)).sum := by
    intro l u
    induction l with
    | nil => simp [norm2]
    | cons i l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact (TowerApproximation.norm_box_le_add _ _).trans (add_le_add le_rfl ih)
  have hScaledPartitionNormLe : ∀ j : ℕ, norm2 ((σ j - σ (j + 1)).toNNReal • partitionValue E.w.W (E.upper_companion (j + 1) X)) ≤
      s * Real.sqrt (Fintype.card E.w.D * Real.log q) := by
    intro j
    rw [normOf_smul]
    exact mul_le_mul (hw j) (hF j) dist_nonneg hs0
  unfold ZeroDensityData2.piSuffixProd coneSum
  refine (hNormFoldLeSum _ _).trans ?_
  rw [Finset.sum_map_toList (s := Finset.range r) (f := fun j => norm2 ((σ j - σ (j + 1)).toNNReal •
    partitionValue E.w.W (E.upper_companion (j + 1) X)))]
  refine (Finset.sum_le_sum fun j _ => hScaledPartitionNormLe j).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

end ZetaTheory.LocalCoverAssembly.PiSuffixNormBound

end
