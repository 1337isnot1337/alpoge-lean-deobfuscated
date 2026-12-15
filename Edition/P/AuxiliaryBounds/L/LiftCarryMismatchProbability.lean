/- Reading edition
Bounds the probability that carry corrections in integer lifts or mixed radix digit
arithmetic fail to match the expected shift by explicit ratios of modulus sizes.
-/

module

public import P.ZeroEstimates.F.FiniteEventUnionMeasureBound
public import P.AuxiliaryBounds.M.ModularDigitApproximationBounds
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroEstimates.Field.LiftCarry
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ShiftRepacking

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem carry_shift_mismatch_le (b : Module.Basis D ℤ O) {q N M : ℕ} [NeZero q] [NeZero N] [NeZero M] (π : O)
    {X X' : SampleDomain → ResidueVector D q} {Y : SampleDomain → ResidueVector D N} {W : SampleDomain → ResidueVector D M} (hY : Uniform2 Y)
    (hX' : ∀ ω, X' ω = X ω + coordReduce b q (π * lift2 b (Y ω)) -
      coordReduce b q (π * lift2 b (fun j => Y ω j + (((W ω j).val : ℕ) : ZMod N))))
    {τ : ℝ} (hM : (M : ℝ) ≤ τ * N) :
    prob (fun ω => X' ω ≠ shiftByElement b (X ω) (-(π * lift2 b (W ω)))) ≤ (Fintype.card D : ℝ) * τ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have key : ∀ ω, X' ω ≠ shiftByElement b (X ω) (-(π * lift2 b (W ω))) → ∃ j, N - M ≤ (Y ω j).val := by
    intro ω hOmega
    by_contra hno
    push_neg at hno
    apply hOmega
    have hValAdd : ∀ j, (Y ω j + (((W ω j).val : ℕ) : ZMod N)).val = (Y ω j).val + (W ω j).val := by
      intro j
      have hW : (W ω j).val < M := ZMod.val_lt _
      have hlt := hno j
      have hsum : (Y ω j).val + (W ω j).val < N := by omega
      have hWValLtN : (W ω j).val < N := by omega
      rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_natCast, Nat.mod_eq_of_lt hWValLtN]
      exact hsum
    have hiv : lift2 b (fun j => Y ω j + (((W ω j).val : ℕ) : ZMod N)) = lift2 b (Y ω) + lift2 b (W ω) := by
      simp only [ZeroEstimates.Field.lift2, hValAdd, Nat.cast_add, add_smul, Finset.sum_add_distrib]
    have hneg : coordReduce b q (-(π * lift2 b (W ω))) = -coordReduce b q (π * lift2 b (W ω)) := by
      rw [← coordReduceHom_apply, map_neg, coordReduceHom_apply]
    rw [hX' ω, hiv, mul_add, coordReduce_add, shiftByElement, hneg]
    abel
  have hY' : ∀ j, Uniform2 fun ω => Y ω j := fun j => ((nondegenerate_family_iff (E := fun j ω => Y ω j)).1 hY).1 j
  calc prob _ ≤ prob (fun ω => ∃ j, N - M ≤ (Y ω j).val) := DigitApproximation.prob_mono10 key
    _ ≤ ∑ j, prob (fun ω => N - M ≤ (Y ω j).val) := measure_exists_le_sum (fun j ω => N - M ≤ (Y ω j).val)
    _ ≤ ∑ _j : D, τ := by
        apply Finset.sum_le_sum
        intro j _
        have hMN : N - (N - M) ≤ M := by omega
        calc prob _ ≤ ((N - (N - M) : ℕ) : ℝ) / N := DigitApproximation.prob_le_val_le (hY' j) _
          _ ≤ (M : ℝ) / N := by
              apply div_le_div_of_nonneg_right _ hN.le
              exact_mod_cast hMN
          _ ≤ τ := by rw [div_le_iff₀ hN]; exact hM
    _ = (Fintype.card D : ℝ) * τ := by simp [Finset.sum_const, nsmul_eq_mul]

theorem mixed_radix_carry_mismatch_le {h n : ℕ} [NeZero h] [NeZero n] [NeZero (n * h ^ 2)] [NeZero (h * n)]
    {V₀ : SampleDomain → ResidueVector D (h ^ 2)} {H : SampleDomain → ResidueVector D h} {Lt Y₀ : SampleDomain → ResidueVector D n} (hH : Uniform2 H) :
    prob (fun ω => (fun j => (((V₀ ω j).val * n + (Y₀ ω j).val : ℕ) : ZMod (n * h ^ 2)) +
             ((((((H ω j).val * n + (Lt ω j).val : ℕ) : ZMod (h * n)) - (((Y₀ ω j).val : ℕ) : ZMod (h * n))).val : ℕ) :
               ZMod (n * h ^ 2))) ≠
      fun j => (((V₀ ω j + (((H ω j).val : ℕ) : ZMod (h ^ 2))).val * n + (Lt ω j).val : ℕ) : ZMod (n * h ^ 2))) ≤
      (Fintype.card D : ℝ) / h := by
  have gen : ∀ f g : SampleDomain → ResidueVector D (n * h ^ 2),
      prob (fun ω => f ω ≠ g ω) ≤ ∑ j, prob (fun ω => f ω j ≠ g ω j) := fun f g =>
    (DigitApproximation.prob_mono10 fun ω hfg => Function.ne_iff.mp hfg).trans
      (measure_exists_le_sum (fun j ω => f ω j ≠ g ω j))
  have hNondegenerateColumns : ∀ j, Uniform2 fun ω => H ω j := fun j => ((nondegenerate_family_iff (E := fun j ω => H ω j)).1 hH).1 j
  refine (gen _ _).trans ?_
  calc ∑ j, _ ≤ ∑ _j : D, (1 : ℝ) / h := by
        apply Finset.sum_le_sum
        intro j _
        exact DigitApproximation.prob_digit_recombine_ne_le (D := n) (V₀ := fun ω => V₀ ω j) (L := fun ω => Lt ω j)
          (Y₀ := fun ω => Y₀ ω j) (hNondegenerateColumns j)
    _ = (Fintype.card D : ℝ) / h := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

end ZeroEstimates.Field.LiftCarry
