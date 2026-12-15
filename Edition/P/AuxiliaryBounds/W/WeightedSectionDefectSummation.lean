/- Reading edition
For a word-generated submodule system, shows every rank-distance block gives a finite
defect and that log-prime weighted sums of those defects stay below a normalized global
value.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroEstimates.Field.ReductionErrorBounds.ExpansionHeightCosts.ReductionErrors.ReductionDefect
open AuxiliaryTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem tau_ne_top_and_weighted_sum_le {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) (hS : h.W.Generated S) :
    (∀ q : Place2 L, (h.matrixBlock q).tau2 t S ≠ ∞) ∧ ∀ s : Finset (Place2 L),
      ∑ q ∈ s, ((h.matrixBlock q).tau2 t S).toReal * h.logPrimeWeight q ≤ h.A.tau2 (reg2 h.ω t) (h.e κ S) / Fintype.card h.D := by
  classical
  have hW : h.A.Generated (h.e κ S) := h.generated_e S hS
  have hGlobalFinite : h.A.globalMapDefect (reg2 h.ω t) (h.e κ S) ≠ ∞ := h.deg.summable _ _ hW
  have hLocalFinite : ∀ P : Nat.Primes, h.A.localMapDefect P (reg2 h.ω t) (h.e κ S) ≠ ∞ := fun P =>
    ArithmeticModel.extendedLocalDefect_ne_top P hGlobalFinite
  have hTauFinite : ∀ q : Place2 L, (h.matrixBlock q).tau2 t S ≠ ∞ := by
    intro q
    have hs := h.base_change3 q.1.P {q} (by simp) t S
    rw [Finset.sum_singleton] at hs
    exact ne_top_of_le_ne_top (hLocalFinite _) hs
  refine ⟨hTauFinite, fun s => ?_⟩
  set T := s.image fun p : Place2 L => p.1.P with hT
  have hP : ∀ P : Nat.Primes, ∑ q ∈ s with q.1.P = P, ((h.matrixBlock q).tau2 t S).toReal ≤
      h.A.localDefect P (reg2 h.ω t) (h.e κ S) := by
    intro P
    have hs := h.base_change3 P (s.filter fun q => q.1.P = P) (fun q hq => (Finset.mem_filter.1 hq).2) t S
    rw [ArithmeticModel.localDefect_eq_toReal, ← ENNReal.toReal_sum (fun q _ => hTauFinite q)]
    exact ENNReal.toReal_mono (hLocalFinite P) hs
  have hLogPrimeNonneg : ∀ P : Nat.Primes, 0 ≤ Real.log (P : ℕ) := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have hWeightedTauSum : ∑ q ∈ s, ((h.matrixBlock q).tau2 t S).toReal * h.logPrimeWeight q =
      (∑ P ∈ T, Real.log (P : ℕ) * ∑ q ∈ s with q.1.P = P, ((h.matrixBlock q).tau2 t S).toReal) /
        (Fintype.card h.D : ℝ) := by
    rw [Finset.sum_div]
    conv_lhs => rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Place2 L => p.1.P) (t := T)
      (fun p hp => Finset.mem_image_of_mem _ hp)]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hFilterCond := (Finset.mem_filter.1 hq).2
    simp only [Ext.logPrimeWeight, hFilterCond]
    ring
  rw [hWeightedTauSum]
  gcongr
  calc ∑ P ∈ T, Real.log (P : ℕ) * ∑ q ∈ s with q.1.P = P, ((h.matrixBlock q).tau2 t S).toReal
      ≤ ∑ P ∈ T, Real.log (P : ℕ) * h.A.localDefect P (reg2 h.ω t) (h.e κ S) :=
        Finset.sum_le_sum fun P _ => mul_le_mul_of_nonneg_left (hP P) (hLogPrimeNonneg P)
    _ ≤ ∑' P : Nat.Primes, Real.log (P : ℕ) * h.A.localDefect P (reg2 h.ω t) (h.e κ S) :=
        Summable.sum_le_tsum T (fun P _ => mul_nonneg (hLogPrimeNonneg P)
          (by rw [ArithmeticModel.localDefect_eq_toReal]; exact ENNReal.toReal_nonneg)) (ArithmeticModel.summable_log_mul_localDefect hGlobalFinite)
    _ = h.A.tau2 (reg2 h.ω t) (h.e κ S) := rfl

end ZeroEstimates.Field.ReductionErrorBounds.ExpansionHeightCosts.ReductionErrors.ReductionDefect
