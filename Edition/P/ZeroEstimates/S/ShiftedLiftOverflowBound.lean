/- Reading edition
Expands sums of integer lifts in basis coordinates and bounds the probability that
reduction and lifting change a shifted sum with an independent nondegenerate summand.
-/

module
public import P.ZeroEstimates.C.CoordinateReductionMod
public import P.ZeroEstimates.I.IntegerLiftShiftOverflowProbability

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroEstimates.Field.CoordinateLifts
open AuxiliaryTheory PrimeCoordinates ZeroEstimates.Field

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace LiftOverflow

theorem lift_add_scaled_lift_eq_sum (b : Module.Basis D ℤ O) {q M : ℕ} (s : ℕ) (y : ResidueVector D q) (z : ResidueVector D M) :
    lift2 b y + (s : O) * lift2 b z = ∑ c, (((y c).val : ℤ) + s * (z c).val) • b c := by
  simp only [lift2, Finset.mul_sum, add_smul, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem lift_reduce_sum_of_coeff_bounds (b : Module.Basis D ℤ O) {N : ℕ} [NeZero N] (n : D → ℤ)
    (h0 : ∀ c, 0 ≤ n c) (hN : ∀ c, n c < N) :
    lift2 b (coordReduce b N (∑ c, n c • b c)) = ∑ c, n c • b c := by
  simp only [lift2, coordReduce, b.repr_sum_self]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ZMod.val_intCast, Int.emod_eq_of_lt (h0 c) (hN c)]

theorem card_wraparound_le_abs {s M N₁ : ℕ} [NeZero M] (hSDvdN : s ∣ N₁) (hs : 0 < s) {a : ℕ} (ha : a < N₁)
    {_ : DecidablePred fun c : ZMod M => s * M ≤ a + s * c.val} :
    ((Finset.univ.filter fun c : ZMod M => s * M ≤ a + s * c.val).card : ℝ) ≤ (N₁ / s : ℕ) := by
  obtain ⟨k, rfl⟩ := hSDvdN
  rw [Nat.mul_div_cancel_left k hs]
  have hle : (Finset.univ.filter fun c : ZMod M => s * M ≤ a + s * c.val).card ≤
      (Finset.Ico (M - k) M).card := by
    refine Finset.card_le_card_of_injOn (fun c => c.val) ?_ ?_
    · intro c hc
      have hc' : s * M ≤ a + s * c.val := (Finset.mem_filter.1 hc).2
      have hlt : c.val < M := ZMod.val_lt c
      have hMk : M < k + c.val + 1 := by
        by_contra hh
        push_neg at hh
        have h1 : s * (k + c.val + 1) ≤ s * M := Nat.mul_le_mul_left s hh
        nlinarith
      simp only [Finset.coe_Ico, Set.mem_Ico]
      omega
    · intro c _ c' _ h
      exact ZMod.val_injective M h
  rw [Nat.card_Ico] at hle
  exact_mod_cast hle.trans (by omega)

end LiftOverflow

open LiftOverflow ZeroEstimates.Field.IntegerLiftShift in
theorem shifted_lift_overflow_prob_le (b : Module.Basis D ℤ O) {s N N₁ M : ℕ} [NeZero N] [NeZero N₁] [NeZero M]
    (hNM : N = s * M) (hSDvdN : s ∣ N₁) {X₁ : SampleDomain → ResidueVector D N₁} {T : SampleDomain → O} {Z' : SampleDomain → ResidueVector D M}
    (hDataZ : Uniform2 Z') (hi : Indep Z' fun ω => (X₁ ω, T ω)) :
    prob (fun ω => lift2 b (coordReduce b N (lift2 b (shiftByElement b (X₁ ω) (T ω)) + (s : O) * lift2 b (Z' ω))) ≠
      lift2 b (shiftByElement b (X₁ ω) (T ω)) + (s : O) * lift2 b (Z' ω)) ≤ Fintype.card D * (N₁ : ℝ) / N := by
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · exact absurd (by rw [hNM, h, zero_mul]) (NeZero.ne N)
    · exact h
  have hProbLe : ∀ j, prob (fun ω => s * M ≤ (shiftByElement b (X₁ ω) (T ω) j).val + s * (Z' ω j).val) ≤
      (N₁ : ℝ) / N := by
    intro j
    have hij : Indep (fun ω => Z' ω j) (fun ω => (X₁ ω, T ω)) :=
      hi.mono (fun ω ω' h => by rw [h]) (fun ω ω' h => h)
    refine (FiniteProbability.prob_le_of_card_filter_le2 (nondegenerate_coord_family hDataZ j) hij
      (fun pairArg c => s * M ≤ (shiftByElement b pairArg.1 pairArg.2 j).val + s * c.val) (m := ((N₁ / s : ℕ) : ℝ))
      fun ω => card_wraparound_le_abs hSDvdN hs (ZMod.val_lt (shiftByElement b (X₁ ω) (T ω) j))).trans
      (le_of_eq ?_)
    rw [ZMod.card, Nat.cast_div hSDvdN (by exact_mod_cast hs.ne'), hNM, Nat.cast_mul]
    field_simp
  calc prob _ ≤ prob (fun ω => ∃ j ∈ (Finset.univ : Finset D),
        s * M ≤ (shiftByElement b (X₁ ω) (T ω) j).val + s * (Z' ω j).val) := by
        refine FiniteProbability.prob_mono fun ω hω => ?_
        by_contra hc
        push_neg at hc
        apply hω
        rw [lift_add_scaled_lift_eq_sum]
        refine lift_reduce_sum_of_coeff_bounds b _ (fun c => by positivity) fun c => ?_
        have := hc c (Finset.mem_univ c)
        rw [hNM]
        exact_mod_cast this
    _ ≤ ∑ j ∈ (Finset.univ : Finset D),
        prob (fun ω => s * M ≤ (shiftByElement b (X₁ ω) (T ω) j).val + s * (Z' ω j).val) := prob_exists_finset_le_sum _ _
    _ ≤ ∑ _j ∈ (Finset.univ : Finset D), ((N₁ : ℝ) / N) := Finset.sum_le_sum fun j _ => hProbLe j
    _ = Fintype.card D * (N₁ : ℝ) / N := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end ZeroEstimates.Field.CoordinateLifts
