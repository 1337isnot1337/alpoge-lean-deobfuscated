/- Reading edition
Shows that simultaneous reindexing of decreasing profiles and nondegenerate residue
coordinates preserves combined layered digit sums and the good combined point condition.
-/

module

public import P.AuxiliaryBounds.C.ConeSumGramAndDistanceBounds
public import P.AuxiliaryBounds.L.LayeredDigitSumGeometry
public import P.AuxiliaryBounds.S.ShiftIncrementCommutation
public import P.AuxiliaryBounds.W.WeightedRationalApproximationConditions
public import P.AuxiliaryBounds.E.ExponentialGridApproximationData
public import P.Auxiliary.F.FiniteBoxSumsAndGramPairings
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem Cone.layered_digit_sum_family_reindex {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W}
    (S : AuxiliaryTheory.CoordinateModels.Scheme2 D) {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {a : κ → ℕ → ℝ → ℝ≥0} (ha : ∀ k, IsDecreasingProfile n (a k)) {F : SampleDomain → κ → ZMod (p ^ n)} (hF : Uniform2 F) :
    Cone.coneSum2 S n (fun i => a (e i)) (fun ω i => F ω (e i)) = Cone.coneSum2 S n a F := by
  have hU := (nondegenerate_family_iff (E := fun k ω => F ω k)).1 hF
  obtain ⟨𝒦, hFlat, hmem, -⟩ := exists_flatSubcone_of_indep hU.2 (x := fun k => layeredDigitSum S n (a k) fun ω => F ω k) fun k =>
    ⟨(Cone.equivariant_polar_layered_digit_sum S (ha k)).outputNode _ (hU.1 k), (Cone.equivariant_polar_layered_digit_sum S (ha k)).eqv.perm_apply_eq_of_fixes_torsion (hU.1 k)⟩
  have h := hFlat.cone_sum_map e.toEmbedding (t := Finset.univ) (u := fun k => layeredDigitSum S n (a k) fun ω => F ω k)
    fun i _ => hmem _
  rw [Finset.map_univ_equiv] at h
  exact h.symm

theorem Setup2.layered_digit_sum_family_reindex (w : Setup2) (P : Nat.Primes) (n : ℕ) {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {a : κ → ℕ → ℝ → ℝ≥0} (ha : ∀ k, IsDecreasingProfile n (a k))
    {E : κ → SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 fun ω k => E k ω) :
    w.coneSum2 P n (fun i => a (e i)) (fun i => E (e i)) = w.coneSum2 P n a E := by
  by_cases hP : 7 ≤ (P : ℕ)
  · unfold Setup2.coneSum2 Setup2.cone2
    simp only [dif_pos hP]
    rw [← shift_increment_finset_box_sum, ← shift_increment_finset_box_sum]
    congr 1
    exact Cone.layered_digit_sum_family_reindex (w.sys P hP) e ha hE
  · unfold Setup2.coneSum2 Setup2.cone2
    simp only [dif_neg hP]
    rw [DigitPartitions.finsetBoxSum_eq_zero (fun _ _ => rfl), DigitPartitions.finsetBoxSum_eq_zero (fun _ _ => rfl)]

theorem Setup2.IsGoodCombinedPoint.reindex3 {w : Setup2} {sc : InfiniteDepthScaling} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {a : κ → ℕ → ℝ → ℝ≥0} {V : κ → SampleDomain → ℤ} {x : w.A.M.F}
    (ha : ∀ k, IsDecreasingProfile sc.n (a k)) (h : w.IsGoodCombinedPoint sc a V x) :
    w.IsGoodCombinedPoint sc (fun i => a (e i)) (fun i => V (e i)) x := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, h1, ?_⟩
  unfold PrimeWeights2.ForMostGoodPrimes at h2 ⊢
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => sc.ω.nonneg P) h2
  intro P hP
  simp only [Finset.mem_filter] at hP ⊢
  refine ⟨hP.1, fun hQ => hP.2 ?_⟩
  intro E hE hEBounds
  have hReindexedNondeg : Uniform2 fun ω k => E (e.symm k) ω := by
    have := Locality.nondegenerate_comp_equiv hE (Equiv.arrowCongr e (Equiv.refl _))
    convert this using 1
    funext ω k
    rfl
  have hMismatchLeTau : ∀ k, prob (fun ω => E (e.symm k) ω ≠ project2 _ (V k) ω) ≤ sc.τ := by
    intro k
    simpa [Equiv.apply_symm_apply] using hEBounds (e.symm k)
  have key := hQ (fun k => E (e.symm k)) hReindexedNondeg hMismatchLeTau
  have hReindexedSpec := w.layered_digit_sum_family_reindex P sc.n e ha (E := fun k => E (e.symm k)) hReindexedNondeg
  simp only [Equiv.symm_apply_apply] at hReindexedSpec
  unfold Setup2.coneSum2 at hReindexedSpec
  rw [hReindexedSpec]
  exact key

end ZeroEstimates
