/- Reading edition
For primes at least seven, bounds the distance between full and threshold-split dense
point constructions by terms in θ, T and an approximation error.
-/

module
public import P.AuxiliaryBounds.U.UniformPrimeProfileBounds
public import P.AuxiliaryBounds.N.NeZeroForSumElim
public import P.AuxiliaryBounds.T.ThresholdSplittingOfCones
public import P.AuxiliaryBounds.C.ConeStabilityUnderPerturbation
public import P.AuxiliaryBounds.C.ConePointAlgebraicIdentities
public import P.AuxiliaryBounds.C.ConeSumMomentsAndDistances
public import P.AuxiliaryBounds.S.ShiftIncrementCommutation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem Setup2.dist_threshold_split_le (w : Setup2) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, IsDecreasingProfile n (A α)) {θ T : ℝ≥0} (hT : ∀ α μ, A α 0 μ ≤ T) {ϱ : ℝ≥0} (hGammaLe10 : ∀ α i μ, A α i μ ≤ ϱ)
    {I I' : Finset CoordSlot} (hd : Disjoint I I') {Γ Γ' : Type} {Z : SampleDomain → Γ} {X' : SampleDomain → Γ'} (hLocZ4 : Loc Z)
    (hLocX6 : Loc X') (hDataZ : determinedBy Z (restrictTo I)) (hZ' : determinedBy (restrictTo I) Z) (hX : determinedBy X' (restrictTo I')) (hX' : determinedBy (restrictTo I') X')
    {Θ targetType : Type} [Fintype Θ] [Fintype targetType] {F F' : SampleDomain → σ → ZMod ((P : ℕ) ^ n)} {Q : SampleDomain → Θ} {Q' : SampleDomain → targetType}
    (hU : Uniform2 (pair2 (pair2 F Q) (pair2 F' Q'))) {η₁ : ℝ}
    (h₁ : dist (partitionValue (w.core P).W' Z) (partitionValue (w.core P).W' (pair2 F Q)) ≤ η₁)
    (h₁' : dist (partitionValue (w.core P).W' X') (partitionValue (w.core P).W' (pair2 F' Q')) ≤ η₁)
    {f : σ → Γ → ZMod ((P : ℕ) ^ n)} {f' : σ → Γ' → ZMod ((P : ℕ) ^ n)} {τ' : ℝ} (hTauBound7 : 0 ≤ τ') (hτ₁ : τ' ≤ 1 / 4)
    (hf : ∀ α, prob (fun o => F o α ≠ f α (Z o)) ≤ τ') (hf' : ∀ α, prob (fun o => F' o α ≠ f' α (X' o)) ≤ τ') :
    dist ((((w.coneSum2 P n A (fun α o => F o α + F' o α) ⊞₂ θ • partitionValue (w.A.res P) X') ⊞₂ T • partitionValue (w.A.res P) Z) ⊞₂
        T • indexElement (w.A.res P) I) ⊞₂ θ • indexElement (w.A.res P) I')
      (w.coneSum2 P n (fun α i μ => min (A α i μ) θ) (fun α o => F o α) ⊞₂
        w.coneSum2 P n (fun α i μ => A α i μ - θ) (fun α o => F' o α)) ≤
      (2 * θ + 2 * T) * η₁ + 4 * (4 * ϱ * Fintype.card σ * hKBound6 (2 * τ') (n * Real.log P)) := by
  have hFNondeg : Uniform2 F := (nondegenerate_pair_iff.1 (nondegenerate_pair_iff.1 hU).1).1
  have hFPrimeNondeg : Uniform2 F' := (nondegenerate_pair_iff.1 (nondegenerate_pair_iff.1 hU).2.1).1
  have hMinThetaProp : ∀ α, IsDecreasingProfile n (fun i μ => min (A α i μ) θ) := fun α =>
    ⟨fun m => (hA α).1 m |>.min measurable_const, ⟨θ, fun _ _ => min_le_right _ _⟩,
      fun m μ => min_le_min_right θ ((hA α).2.2.1 m μ),
      fun m hm => funext fun μ => by simp [(hA α).2.2.2 m hm]⟩
  have hAs : ∀ α, IsDecreasingProfile n (fun i μ => A α i μ - θ) := fun α =>
    ⟨fun m => ((continuous_sub_right θ).measurable).comp ((hA α).1 m),
      ⟨ϱ, fun m μ => tsub_le_self.trans (hGammaLe10 α m μ)⟩,
      fun m μ => tsub_le_tsub_right ((hA α).2.2.1 m μ) θ,
      fun m hm => funext fun μ => by simp [(hA α).2.2.2 m hm]⟩
  have h₂ := cone_dist_conditional_le (w.sys P hP) hMinThetaProp (ϱ := ϱ)
    (fun α i μ => (min_le_left _ _).trans (hGammaLe10 α i μ)) hFNondeg hLocZ4 hTauBound7 hτ₁ hf
  have h₂' := cone_dist_conditional_le (w.sys P hP) hAs (ϱ := ϱ)
    (fun α i μ => tsub_le_self.trans (hGammaLe10 α i μ)) hFPrimeNondeg hLocX6 hTauBound7 hτ₁ hf'
  have key := dist_cone_split_le (w.sys P hP) hA (θ := θ) (fun α μ _ => hT α μ) hd hDataZ hZ' hX hX' hU h₁ h₁' h₂ h₂'
  rw [Setup2.conePoint_eq_core_shift w P hP, Setup2.conePoint_eq_core_shift w P hP, Setup2.conePoint_eq_core_shift w P hP,
    ← (w.core P).pushforward_partition_element hLocX6, ← (w.core P).pushforward_partition_element hLocZ4, ← shift_increment_index_element2 (w.core P) I, ← shift_increment_index_element2 (w.core P) I',
    ← (w.core P).shift_increment_smul, ← (w.core P).shift_increment_smul, ← (w.core P).shift_increment_smul, ← (w.core P).shift_increment_smul,
    ← (w.core P).shift_increment_box, ← (w.core P).shift_increment_box, ← (w.core P).shift_increment_box, ← (w.core P).shift_increment_box,
    ← (w.core P).shift_increment_box, (w.core P).isometry_shift_increment.dist_eq]
  exact key

end ZeroEstimates
