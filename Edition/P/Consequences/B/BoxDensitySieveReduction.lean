/- Reading edition
Uses divisibility of polynomial evaluation differences under coordinate shifts to combine
the assumed estimates into a sieve reduction for density in boxes.
-/

module
public import P.Consequences.P.PowerFreeValueDensityReductions

public section

noncomputable section

namespace ArithmeticResults

open Finset Filter Topology

private lemma dvd_eval_sub_of_congr {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (q : ℤ)
    (x y : Fin n → ℤ) (h : ∀ i, q ∣ x i - y i) :
    q ∣ MvPolynomial.eval x F - MvPolynomial.eval y F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr =>
    simp only [map_add, add_sub_add_comm]
    exact dvd_add hp hr
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    have e : MvPolynomial.eval x p * x i - MvPolynomial.eval y p * y i =
        (MvPolynomial.eval x p - MvPolynomial.eval y p) * x i +
          MvPolynomial.eval y p * (x i - y i) := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (h i) _)

private lemma dvd_eval_add_single_sub {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (q : ℤ)
    (x : Fin n → ℤ) (i : Fin n) :
    q ∣ MvPolynomial.eval (x + Pi.single i q) F - MvPolynomial.eval x F := by
  apply dvd_eval_sub_of_congr
  intro j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

theorem box_density_sieve_reduction : BoxDensitySieveReduction := by
  intro hEstimate49 hFirstStep hCurveAux n F k hk hTailContraction η hη δ hδ
  obtain ⟨z₁, X₁, hX₁⟩ := hTailContraction η hη (δ / 3) (by positivity)
  obtain ⟨z₂, hz₂⟩ := Metric.tendsto_atTop.1 (hEstimate49 n F k) (δ / 3) (by positivity)
  set z := max z₁ z₂ with hz
  set Q : ℕ := ∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k with hQ
  have hQPos : 0 < Q :=
    Finset.prod_pos fun p hp => pow_pos (Nat.Prime.pos (mem_filter.1 hp).2) _
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop hη).eventually_ge_atTop (6 * n * Q / δ))
  refine ⟨max (max X₁ X₂) 1, fun X hX a b hIntegralBound5 => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hPos3 : 0 < X := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hX)
  have hL : 0 < X ^ η := Real.rpow_pos_of_pos hPos3 η
  obtain ⟨Good, hGrowth9⟩ : ∃ Good : (Fin n → ℤ) → Prop, Good = fun x =>
      ∀ p ∈ (range (z + 1)).filter Nat.Prime, ¬ (p : ℤ) ^ k ∣ MvPolynomial.eval x F :=
    ⟨_, rfl⟩
  classical
  have hPeriodic11 : ∀ (x : Fin n → ℤ) (i : Fin n),
      Good (x + Pi.single i (Q : ℤ)) ↔ Good x := by
    intro x i
    subst hGrowth9
    refine forall₂_congr fun p hp => not_congr ?_
    apply dvd_iff_dvd_of_dvd_sub
    refine dvd_trans ?_ (dvd_eval_add_single_sub F (Q : ℤ) x i)
    exact_mod_cast Finset.dvd_prod_of_mem (fun p => p ^ k) hp
  have hG₀ : (#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (Q : ℤ) - 1) | Good x} : ℝ) =
      (Q : ℝ) ^ n * powerFreePartialProduct F k z := by
    subst hGrowth9
    convert hFirstStep n F k z
  have hQAux6 : (0 : ℝ) < (Q : ℝ) ^ n := pow_pos (by exact_mod_cast hQPos) n
  have hMainApp := hCurveAux n Good Q hQPos hPeriodic11 a b (X ^ η) hL fun i => (hIntegralBound5 i).2.2
  rw [hG₀, mul_div_assoc, mul_div_cancel_left₀ _ hQAux6.ne'] at hMainApp
  have hT : (largePrimeSquareCount F z a b : ℝ) ≤ δ / 3 * #(Icc a b) := by
    refine le_trans ?_ (hX₁ X hX1 a b hIntegralBound5)
    unfold largePrimeSquareCount
    refine Nat.cast_le.2 (card_le_card fun x hx => ?_)
    simp only [mem_filter] at hx ⊢
    obtain ⟨hxB, p, hp, hFAux6, hd⟩ := hx
    exact ⟨hxB, p, hp, lt_of_le_of_lt (le_max_left _ _) hFAux6, hd⟩
  have hKeyLe : (powerFreeBoxCount F k a b : ℝ) ≤ #{x ∈ Icc a b | Good x} := by
    unfold powerFreeBoxCount
    refine Nat.cast_le.2 (card_le_card fun x hx => ?_)
    simp only [mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    subst hGrowth9
    exact fun p hp => hx.2.2 p (mem_filter.1 hp).2
  have hG0 : (#{x ∈ Icc a b | Good x} : ℝ) ≤
      (powerFreeBoxCount F k a b : ℝ) + largePrimeSquareCount F z a b := by
    unfold powerFreeBoxCount largePrimeSquareCount
    rw [← Nat.cast_add, Nat.cast_le]
    refine le_trans (card_le_card fun x hx => ?_) (card_union_le _ _)
    simp only [mem_filter, mem_union] at hx ⊢
    obtain ⟨hxB, hPairMem9⟩ := hx
    by_cases hpf : IsPowerFree k (MvPolynomial.eval x F)
    · exact Or.inl ⟨hxB, hpf⟩
    · refine Or.inr ⟨hxB, ?_⟩
      by_cases h0 : MvPolynomial.eval x F = 0
      · obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (z + 1)
        exact ⟨p, hpp, hp, by rw [h0]; exact dvd_zero _⟩
      · have : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ^ k ∣ MvPolynomial.eval x F := by
          by_contra hNonzero
          push Not at hNonzero
          exact hpf ⟨h0, hNonzero⟩
        obtain ⟨p, hp, hd⟩ := this
        refine ⟨p, hp, ?_, dvd_trans (pow_dvd_pow _ hk) hd⟩
        by_contra hpz
        push Not at hpz
        subst hGrowth9
        exact hPairMem9 p (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le hpz), hp⟩) hd
  have hN : (0 : ℝ) ≤ #(Icc a b) := Nat.cast_nonneg _
  have he : 2 * n * Q / X ^ η ≤ δ / 3 := by
    have h6 := (div_le_iff₀ hδ).1 (hX₂ X hX2)
    rw [div_le_iff₀ hL]
    nlinarith
  have heBound2 := mul_le_mul_of_nonneg_right he hN
  have hPc := abs_lt.1 (by simpa [Real.dist_eq] using hz₂ z (le_max_right _ _))
  have hP1 := mul_le_mul_of_nonneg_right hPc.1.le hN
  have hP2 := mul_le_mul_of_nonneg_right hPc.2.le hN
  have hB := abs_le.1 hMainApp
  rw [abs_le]
  constructor <;> nlinarith
