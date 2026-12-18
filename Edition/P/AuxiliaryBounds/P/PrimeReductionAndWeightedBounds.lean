/- Reading edition
Establishes compatibility properties of prime reduction, derives bounds on the field
degree from scale assumptions, and converts weighted sum estimates into exceptional prime
bounds.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldWeightedApproximationConditions
public import P.ZeroEstimates.F.FiltrationReductionMetricEstimates
public import P.ZeroEstimates.R.ReductionOfFiltrationOperations
public import P.ZeroEstimates.R.ReductionOfIntegerStepsAndJets
public import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi
public import P.AuxiliaryBounds.E.EntropyBoundsForConePerturbations
public import P.PrimeCoordinates.F.FiniteStabilizerProjectionSampling
import P.Auxiliary.B.BoundedStepProfilesAndIntegrals
import P.Auxiliary.F.FiltrationTruncationAndDiscretizationPart3

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

namespace Setup2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

theorem prime_reduction_eq_reduce_filtration {P : Nat.Primes} (hP : P ∈ w.SubFamily) (y : w.W.M.F) : w.reduce2 P y = w.restrictValue (w.primePoint P hP) y := by
  simp [reduce2, primePoint, hP]

theorem dist_reduceAt_le (P : Nat.Primes) (y z : w.W.M.F) : dist (w.reduce2 P y) (w.reduce2 P z) ≤ dist y z := by
  by_cases hP : P ∈ w.SubFamily
  · simp only [reduce2, dif_pos hP]
    exact LocalExpansionData.lipschitz_reduce _ _ y z
  · simp only [reduce2, dif_neg hP, dist_self]
    exact dist_nonneg

theorem prime_reduction_smul (P : Nat.Primes) (t : ℝ≥0) (y : w.W.M.F) : w.reduce2 P (t • y) = t • w.reduce2 P y := by
  by_cases hP : P ∈ w.SubFamily
  · simp only [reduce2, dif_pos hP, LocalExpansionData.restrictValue]
    exact ReductionData6.reduce_smul _ t y
  · simp only [reduce2, dif_neg hP]
    simp

theorem reduceAt_centered (P : Nat.Primes) (y : w.W.M.F) : w.reduce2 P y.center2 = (w.reduce2 P y).center2 := by
  by_cases hP : P ∈ w.SubFamily
  · simp only [reduce2, dif_pos hP, LocalExpansionData.restrictValue]
    exact ReductionData6.reduce_centered _ y
  · simp only [reduce2, dif_neg hP]
    exact Filtration2.truncation_zero.symm

theorem primeReduction_zero (P : Nat.Primes) : w.reduce2 P 0 = 0 := by
  by_cases hP : P ∈ w.SubFamily
  · simp only [reduce2, dif_pos hP, LocalExpansionData.restrictValue]
    have h0 := ReductionData6.reduce_smul (w.res ⟨⟨P, w.ι P hP⟩, w.hPrimeCondition4 P hP⟩) 0 (0 : w.W.M.F)
    simpa only [MetricCone.zero_smul2] using h0
  · simp only [reduce2, dif_neg hP]

section PrimeFixed
variable {P : Nat.Primes} (hP : P ∈ w.SubFamily)
include hP

theorem reduceAt_smul_renaming (g : RenamingGroup) (y : w.W.M.F) : w.reduce2 P (g • y) = g • w.reduce2 P y := by
  rw [EquivariantModel.smul_eq_actOn, EquivariantModel.smul_eq_actOn, w.prime_reduction_eq_reduce_filtration hP, w.prime_reduction_eq_reduce_filtration hP]
  exact LocalExpansionData.reduce_action _ _ g y

theorem prime_reduction_modular_action (g : finiteRenamingGroup CoordSlot) (y : w.W.M.F) : w.reduce2 P (w.W.modularAction g y) = (w.A.res P).modularAction g (w.reduce2 P y) := by
  rw [w.prime_reduction_eq_reduce_filtration hP, w.prime_reduction_eq_reduce_filtration hP]
  exact LocalExpansionData.reduce_action _ _ g y

theorem reduceAt_firstMoment_and_norm (y : w.W.M.F) : (w.reduce2 P y).mean2 = y.mean2 ∧ norm2 (w.reduce2 P y) = norm2 y := by
  rw [w.prime_reduction_eq_reduce_filtration hP]
  exact LocalExpansionData.degree_reduce _ _ y

theorem isIntegerStep_reduceAt {y : w.W.M.F} {R : ℕ} (h : LocalModels.IsIntegerStep y R) : LocalModels.IsIntegerStep (w.reduce2 P y) R := by
  rw [w.prime_reduction_eq_reduce_filtration hP]
  exact ReductionData6.isIntegerStep_reduce _ h

theorem redStep (x : PartitionPath CoordSlot) (hx : x.IsFinitelyAdapted) : w.reduce2 P (w.W.F x) = (w.A.res P).F x := by
  rw [w.prime_reduction_eq_reduce_filtration hP]
  exact LocalExpansionData.reduce_filtration_of_adapted _ _ x hx

theorem reduceAt_partitionElement {Γ : Type} {Z : SampleDomain → Γ} (h : Loc Z) : w.reduce2 P (partitionValue w.W Z) = partitionValue (w.A.res P) Z := by
  exact w.redStep hP _ (PrimeCoordinates.partitionPath_isAdapted h)

theorem reduceAt_indexElement (I : Finset CoordSlot) : w.reduce2 P (indexElement w.W I) = indexElement (w.A.res P) I := by
  exact w.redStep hP _ (PrimeCoordinates.negStep_top_adapted I)

end PrimeFixed

theorem IsRat.g {y : w.W.M.F} {R B : ℝ} (h : w.IsRat y R B) (g : RenamingGroup) : w.IsRat (g • y) R B := by
  rw [EquivariantModel.smul_eq_actOn]
  exact h.modularAction g

theorem card_slotIndex : 0 < Fintype.card w.D := by
  rw [← Module.finrank_eq_card_basis w.b]
  exact Module.finrank_pos

theorem card_index_le_scale : (Fintype.card w.D : ℝ) ≤ w.supportedSet := by
  exact w.reduction8.filtrationScore_le_genericInner

theorem card_index_eq_finrank2 : Fintype.card w.D = Module.finrank ℚ L := by
  exact (Module.finrank_eq_card_basis w.b).symm

theorem one_le_card_index : 1 ≤ Fintype.card w.D := w.card_slotIndex

section GrowthScale
variable {ω : PrimeWeights2} {S G : ℝ} (h : w.GrowthScale ω S G)
include h

theorem GrowthScale.toBase5 : ZeroEstimates.GrowthScale ω S G := h.1

theorem GrowthScale.supported4 : w.Support2 ω := h.2.1

theorem GrowthScale.scale_le_S : w.supportedSet ≤ S := by
  have h1 : (1 : ℝ) ≤ w.supportedSet := le_trans (by norm_num) w.reduction8.hundred
  exact le_trans (le_self_pow₀ h1 (by norm_num)) h.2.2

theorem GrowthScale.card_le_pow_two_of_fixed_squares : (Fintype.card w.D : ℝ) ≤ S := by
  exact le_trans w.card_index_le_scale h.scale_le_S

theorem GrowthScale.card_mul_sqrt_le_half : (Fintype.card w.D : ℝ) * Real.sqrt S ≤ S / 2 := by
  have hc := w.reduction8.hundred
  have hS : w.supportedSet ^ 10 ≤ S := h.2.2
  have hPow8Le : (100 : ℝ) ^ 8 ≤ w.supportedSet ^ 8 := pow_le_pow_left₀ (by norm_num) hc 8
  have h4 : 4 * w.supportedSet ^ 2 ≤ S := by
    have : w.supportedSet ^ 10 = w.supportedSet ^ 8 * w.supportedSet ^ 2 := by ring
    nlinarith [sq_nonneg w.supportedSet]
  have hS0 : 0 ≤ S := le_trans (by positivity) h4
  set s := Real.sqrt S with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg S
  have hss : s ^ 2 = S := Real.sq_sqrt hS0
  have h2 : 2 * w.supportedSet ≤ s := by nlinarith
  have hd : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.card_index_le_scale
  nlinarith

end GrowthScale

section SizeParams
variable {σ : Type} [Fintype σ] [DecidableEq σ] {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {q : σ → ℕ}

theorem SizeParams.toBase5 (h : w.SizeParams ω S n q) : ZeroEstimates.SizeParams ω S n q := by
  intro α
  refine ⟨?_, (h α).2⟩
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  exact le_trans (le_mul_of_one_le_left (Real.log_natCast_nonneg _) hd) (h α).1

end SizeParams

theorem forMostGoodPrimes_lt_of_sum_bound {ω : PrimeWeights2} (hω : w.Support2 ω) (f : Place2 L → ℝ) (hf : ∀ q, 0 ≤ f q) {B K : ℝ}
    (hB : ∀ T : Finset (Place2 L), ∑ q ∈ T, f q * w.logPrimeWeight q ≤ B) (hK : 0 < K) :
    ω.ForMostGoodPrimes ((Fintype.card w.D : ℝ) * B / (K * ω.Λ)) fun P => ∀ hP : P ∈ w.SubFamily, f (w.primePoint P hP) < K := by
  classical
  have hCardPos : (0 : ℝ) < Fintype.card w.D := by exact_mod_cast w.card_slotIndex
  let g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.SubFamily then f (w.primePoint P hP) else 0
  have hg : ∀ P, 0 ≤ g P := fun P => by
    simp only [g]
    split_ifs
    · exact hf _
    · exact le_rfl
  let φ : {P // P ∈ ω.S} → Place2 L := fun P => w.primePoint P.1 (hω P.2)
  have hinj : Set.InjOn φ (ω.S.attach : Set {P // P ∈ ω.S}) := by
    intro P _ Q _ hPQ
    exact Subtype.ext (congrArg (fun p : Place2 L => p.1.P) hPQ)
  have hsum : ∑ P ∈ ω.S, g P * Real.log P ≤ (Fintype.card w.D : ℝ) * B := by
    calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P.1 * Real.log P.1 :=
          (Finset.sum_attach ω.S (fun P => g P * Real.log P)).symm
      _ = ∑ P ∈ ω.S.attach, (Fintype.card w.D : ℝ) * (f (φ P) * w.logPrimeWeight (φ P)) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          simp only [g, φ, dif_pos (hω P.2), Ext.logPrimeWeight, primePoint]
          field_simp
      _ = (Fintype.card w.D : ℝ) * ∑ q ∈ ω.S.attach.image φ, f q * w.logPrimeWeight q := by
          rw [Finset.mul_sum, Finset.sum_image hinj]
      _ ≤ (Fintype.card w.D : ℝ) * B := mul_le_mul_of_nonneg_left (hB _) hCardPos.le
  have hm := ω.forMost_lt_of_weighted_log_sum g hg hK hsum
  refine PrimeWeights2.ForMostGoodPrimes.mono (ω := ω) (h := hm) (hε := le_rfl) (hQ := fun P _ hlt hP => ?_)
  simpa only [g, dif_pos hP] using hlt

end Setup2

end ZeroEstimates.Field.Quantitative2
