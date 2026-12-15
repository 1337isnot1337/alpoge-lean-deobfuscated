/- Reading edition
Shows that the stacked combination of layer-indexed weight approximants is asymptotically
monotone with parameters growing quadratically in the layer count and an error involving
the square root of the index cardinality.
-/

module
public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ShiftStabilityOfApproximants
public import P.Zeta.A.AsymptoticModulusStability
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.MonotoneStack

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.DefectVanishesOn

theorem dist_box_sum_le_sum_dist {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (coneSum s u) (coneSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold coneSum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add le_rfl ih)

theorem asymp_monotone_stack {w : Setup2} {N : ℕ} {Γ : Type} [Fintype Γ] {F : Fin N → StructuralData w Γ} {S Λ e : ℝ}
    (h : ∀ l, AsympMonotone (F l) S Λ e) : AsympMonotone (StructuralData.stack F) S (N * Λ) (N * e) := by
  intro X X' hX hX' τ hTauNonneg hτ1 hpr
  have hXCoordNondegenerate : ∀ l, Uniform2 fun o => X o l := fun l =>
    ((nondegenerate_family_iff (E := fun l o => X o l)).mp hX).1 l
  have hXPrimeCoordNondegenerate : ∀ l, Uniform2 fun o => X' o l := fun l =>
    ((nondegenerate_family_iff (E := fun l o => X' o l)).mp hX').1 l
  have hCoordMismatchLeTau : ∀ l, prob (fun o => X o l ≠ X' o l) ≤ τ := fun l =>
    le_trans (measureReal_mono fun o (ho : X o l ≠ X' o l) (hc : X o = X' o) => ho (congrFun hc l)) hpr
  have hl : ∀ l, dist ((F l).Y fun o => X o l) ((F l).Y fun o => X' o l) ≤ e + Λ * hKBound6 τ S :=
    fun l => h l _ _ (hXCoordNondegenerate l) (hXPrimeCoordNondegenerate l) τ hTauNonneg hτ1 (hCoordMismatchLeTau l)
  show dist (StructuralData.lowerProfile F X) (StructuralData.lowerProfile F X') ≤ N * e + N * Λ * hKBound6 τ S
  unfold StructuralData.lowerProfile
  refine (dist_box_sum_le_sum_dist _ _ _).trans ?_
  calc ∑ l ∈ Finset.univ, dist ((F l).Y fun o => X o l) ((F l).Y fun o => X' o l)
      ≤ ∑ _l : Fin N, (e + Λ * hKBound6 τ S) := Finset.sum_le_sum fun l _ => hl l
    _ = N * e + N * Λ * hKBound6 τ S := by simp; ring

theorem asympMonotone_of_weight_stack {w : Setup2} {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) {σ : Type} [Fintype σ] [DecidableEq σ] (r : ℕ)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q : ℕ} [NeZero Q]
    (hQ : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc Q (a α)) {S : ℝ}
    (hS : Fintype.card σ * Real.log Q ≤ S) :
    AsympMonotone (descendingWeightedStack r (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)) S (8 * ((r : ℝ) + 1) * r)
      (((r : ℝ) + 1) * r * (PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt (Fintype.card σ))) := by
  set E : ℝ := PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt (Fintype.card σ) with hE
  have hENonneg : 0 ≤ E := mul_nonneg (Real.rpow_nonneg (by linarith [sc.hundred_le_T]) _) (Real.sqrt_nonneg _)
  have hS' : ∑ _α : σ, Real.log Q ≤ S := by
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hS
  have hy : AsympMonotone (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData) S 8 E :=
    PrimePowerApproximation.asympMonotone_stack (Q := fun _ => Q) hT hσ (fun _ => hQ) J hS'
  have hScaledFamilyBound : ∀ l : Fin (r + 1),
      AsympMonotone (StructuralData.smul ((r - (l : ℕ) : ℕ) : ℝ≥0) (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)) S (8 * r) (r * E) := by
    intro l
    have hc : (((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) ≤ r := by
      rw [NNReal.coe_natCast]; exact_mod_cast Nat.sub_le r l
    have hc0 : (0 : ℝ) ≤ (((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    refine asympMonotone_mono (asympMonotone_smul3 _ hy) ?_ ?_
    · nlinarith
    · exact mul_le_mul_of_nonneg_right hc hENonneg
  have hpi := asymp_monotone_stack hScaledFamilyBound
  have hPiConsequence := asympMonotone_comap (TransferCertificate.uniform_fibers_equiv (stageBoxEquiv σ r Q)) hpi
  refine asympMonotone_mono hPiConsequence (le_of_eq ?_) (le_of_eq ?_) <;> push_cast <;> ring

end ZetaTheory.DefectVanishesOn.MonotoneStack
