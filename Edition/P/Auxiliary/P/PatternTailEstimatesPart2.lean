/- Reading edition
Defines pattern tensors and their tails over color assignments exceeding a threshold,
proving integrality, divisibility by powers of N, explicit absolute bounds, and a
valuation bound linear in ν and k.
-/

module

public import P.Auxiliary.G.GridAssignmentContractionBasicsPart2
public import P.Auxiliary.T.TensorPowerBinomialExpansionPart2
import P.Auxiliary.G.GridContractionValuationBoundPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PowerBounds
set_option linter.unusedSectionVars false
variable {V A : Type} {X : V → Type} [Fintype V] [DecidableEq V] [Fintype A] [∀ v, Fintype (X v)]
  {m ν : ℕ} {Y E : (∀ v, X v) → ℚ} (r : (V → Fin m) → A → ∀ v, Fin ν → X v)
  {θ : (V → Fin m) → A → ℚ}

variable (Y E θ) in
def pattern (c : (V → Fin (m + 1)) → Fin (ν + 1)) : (∀ s : GridBoundary V m, Fin ν → X s.1.2) → ℚ :=
  siegelBlockMatrices (Ξ := fun v => Fin ν → X v) r θ fun t => cmFieldPropertiesProof Y E ν (c t)

variable (Y E θ) in
def patternTail (k : ℝ) : (∀ s : GridBoundary V m, Fin ν → X s.1.2) → ℚ :=
  ∑ c : (V → Fin (m + 1)) → Fin (ν + 1), if k ≤ ∑ t, ((c t : ℕ) : ℝ) then pattern Y E r θ c else 0

private theorem sum_int_multiples {ι : Type} [Fintype ι] {f : ι → ℚ} {D : ℚ} (h : ∀ i, ∃ n : ℤ, f i = D * n) :
    ∃ n : ℤ, ∑ i, f i = D * n := by
  choose n hn using h
  exact ⟨∑ i, n i, by simp [hn, mul_sum]⟩

section integers
variable (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1)
include hθ

private theorem pattern_divisible_pow_sum (hY : Integral Y) {N : ℕ} (hE : ∀ x, ∃ n : ℤ, E x = N * n)
    (c : (V → Fin (m + 1)) → Fin (ν + 1)) (x : ∀ s : GridBoundary V m, Fin ν → X s.1.2) :
    ∃ n : ℤ, pattern Y E r θ c x = N ^ (∑ t, (ν - (c t : ℕ))) * n :=
  gridContraction_int_multiple r hθ (fun t => tensorLayer_int_multiple hY hE ν (c t)) x

theorem integral_patternTail (hY : Integral Y) (hE : Integral E) (k : ℝ) : Integral (patternTail Y E r θ k) := by
  intro x
  rw [patternTail, Finset.sum_apply]
  refine (sum_int_multiples (D := 1) fun c => ?_).imp fun n h => h.trans (one_mul _)
  split_ifs
  · obtain ⟨n, hn⟩ := pattern_divisible_pow_sum r hθ hY (E := E) (N := 1) (fun x => by simpa using hE x) c x
    exact ⟨n, by simp [hn]⟩
  · exact ⟨0, by simp⟩

theorem gridContraction_sub_tail_int_multiple (hY : Integral Y) {N : ℕ} (hE : ∀ x, ∃ n : ℤ, E x = N * n) {k : ℝ} {e : ℕ}
    (he : e + k ≤ ν * (m + 1) ^ Fintype.card V) (x : ∀ s : GridBoundary V m, Fin ν → X s.1.2) :
    ∃ n : ℤ, siegelBlockMatrices (Ξ := fun v => Fin ν → X v) r θ (fun _ => scale2 ν (Y + E)) x - patternTail Y E r θ k x =
      N ^ e * n := by
  rw [tensorPow_add_eq_sum_layers, gridContraction_sum_expansion, patternTail, Finset.sum_apply, Finset.sum_apply, ← sum_sub_distrib]
  refine sum_int_multiples fun c => ?_
  split_ifs with hc
  · exact ⟨0, by simp [pattern]⟩
  · obtain ⟨n, hn⟩ := pattern_divisible_pow_sum r hθ hY hE c x
    have : (e : ℝ) ≤ ∑ t, ((ν - (c t : ℕ) : ℕ) : ℝ) := by
      simp [Nat.cast_sub, Fin.is_le, sum_sub_distrib]
      linarith [not_le.mp hc]
    refine ⟨N ^ (∑ t, (ν - (c t : ℕ)) - e) * n, ?_⟩
    rw [Pi.zero_apply, sub_zero]
    refine hn.trans ?_
    push_cast
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by exact_mod_cast this)]

theorem abs_patternTail_le {M : ℝ} (hM : ∀ x, |(Y x : ℝ)| + |(E x : ℝ)| ≤ M) (hMNonneg9 : 0 ≤ M) (k : ℝ)
    (x : ∀ s : GridBoundary V m, Fin ν → X s.1.2) : |(patternTail Y E r θ k x : ℝ)| ≤
      (Fintype.card A : ℝ) ^ m ^ Fintype.card V * ((2 * M) ^ (m + 1) ^ Fintype.card V) ^ ν := by
  rw [patternTail, Finset.sum_apply, Rat.cast_sum, pow_right_comm (2 * M), mul_pow]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _c : (V → Fin (m + 1)) → Fin (ν + 1), ∑ _z : (V → Fin m) → A,
        (M ^ ν) ^ (m + 1) ^ Fintype.card V := by
        refine sum_le_sum fun c _ => ?_
        split_ifs
        · refine (abs_gridContraction_le_sum_prod r hθ _ x).trans (sum_le_sum fun z _ => ?_)
          refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun t _ =>
            abs_tensorLayer_le hM ν _ _).trans_eq ?_
          rw [prod_const, card_univ, Fintype.card_fun, Fintype.card_fin]
        · simp only [Pi.zero_apply, Rat.cast_zero, abs_zero]
          positivity
    _ ≤ _ := by
        simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rw [mul_left_comm, ← mul_pow (ν + 1 : ℝ)]
        gcongr
        exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self

end integers

theorem val_patternTail_le (F : Flat) (y : V → EuclideanPlane) {β η : ℝ} (hη : 0 ≤ η)
    (hY : Y ≠ 0 → F.val (mkLabeled Y y) ≤ β - η) (hE : E ≠ 0 → F.val (mkLabeled E y) ≤ β) {k : ℝ}
    (h : patternTail Y E r θ k ≠ 0) :
    F.val (mkLabeled (patternTail Y E r θ k) fun s => gridLabel y s.1) ≤
      ν * (m + 1) ^ Fintype.card V * (β + F.g y * Real.log 2) - k * η +
        (F.g fun s : GridBoundary V m => gridLabel y s.1) *
          ((m + 1) ^ Fintype.card V * Real.log (ν + 1)) := by
  refine (F.val_sum_le_log_card _ _ (s := ν * (m + 1) ^ Fintype.card V * (β + F.g y * Real.log 2) - k * η)
    (fun c hc => ?_) h).trans_eq ?_
  · split_ifs at hc ⊢ with hk
    · refine (val_gridContraction_le_sum r θ y F hc).trans ((sum_le_sum fun t _ =>
        val_tensorLayer_le F.toTensorValuation y hY hE (factor_ne_zero_of_contraction_ne_zero r θ hc t)).trans ?_)
      rw [sum_sub_distrib, sum_const, card_univ, ← sum_mul, nsmul_eq_mul, Fintype.card_fun,
        Fintype.card_fin]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hk hη]
    · exact absurd rfl hc
  · simp [Real.log_pow]

end AuxiliaryTheory.PlanarValuation.PowerBounds
