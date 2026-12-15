/- Reading edition
Shows the correlation vanishes beyond T, rewrites prime power factors through
exponentials, regroups sums by power classes, and combines these to prove a prime power
series has an explicit finite sum.
-/

module

public import P.Zeta.T.TruncatedLaplaceCorrelation

@[expose] public section

namespace ZetaTheory.ExplicitFormula

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

namespace AuxiliaryLemmas11

theorem correlation_eq_zero_of_lt {T : ℝ} (hT : 0 ≤ T) {F : G → ℝ → ℝ} (hF : IsBoundedVariationSupported T F) (σ : G) {y : ℝ}
    (hy : T < y) : shiftedCorrelation T F σ y = 0 := by
  unfold shiftedCorrelation
  refine Finset.sum_eq_zero fun τ _ => ?_
  have h : Set.EqOn (fun u => F τ (u - y) * F (σ * τ) u) (fun _ => (0 : ℝ)) (Set.uIcc 0 T) := by
    intro u hu
    rw [Set.uIcc_of_le hT] at hu
    have hout : u - y ∉ Set.Icc 0 T := fun h' => by linarith [h'.1, hu.2]
    simp only [(hF τ).2.2 _ hout, zero_mul]
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_zero]

theorem prime_rpow_eq_exp_mul_exp {p : ℕ} (hp : 0 < p) (j : ℕ) (δ : ℝ) :
    (p : ℝ) ^ (-((j : ℝ) * (1 / 2 + δ))) =
      Real.exp (-((j : ℝ) * Real.log p) / 2) * Real.exp (-(δ * j * Real.log p)) := by
  rw [Real.rpow_def_of_pos (by exact_mod_cast hp), ← Real.exp_add]
  congr 1
  ring

theorem weighted_integral_exp_shift (T : ℝ) (F : G → ℝ → ℝ) (τ τ' : G) (y : ℝ) :
    ∫ u in (0 : ℝ)..T, expHalfTwist F τ (u - y) * expHalfTwist F τ' u * Real.exp (-u) =
      Real.exp (-y / 2) * ∫ u in (0 : ℝ)..T, F τ (u - y) * F τ' u := by
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext u
  have h : Real.exp ((u - y) / 2) * Real.exp (u / 2) * Real.exp (-u) = Real.exp (-y / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  simp only [expHalfTwist]
  rw [← h]
  ring

open scoped Classical in
theorem sum_regroup_by_power_class (T : ℝ) (F : G → ℝ → ℝ) (sh : G → ℕ → ℝ) (p j : ℕ) (y : ℝ) :
    ∑ c : G, sh c p * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ (u - y) * F (c ^ j * τ) u =
      ∑ σ : G, (∑ c with c ^ j = σ, sh c p) * shiftedCorrelation T F σ y := by
  rw [← Finset.sum_fiberwise Finset.univ (fun c : G => c ^ j)
    (fun c => sh c p * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ (u - y) * F (c ^ j * τ) u)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [(Finset.mem_filter.1 hc).2]
  rfl

open scoped Classical in
theorem sum_prime_pow_mul_shifted_correlation {T δ : ℝ} (F : G → ℝ → ℝ) (sh : G → ℕ → ℝ) {p j : ℕ} (hp : p.Prime)
    (hj : 1 ≤ j) :
    ∑ σ : G, frobeniusPowerTerm sh σ (1 / 2 + δ) (p, j) * (shiftedCorrelation T F σ (j * Real.log p) : ℂ) =
      ((Real.log p * Real.exp (-(δ * j * Real.log p)) * ∑ c : G, sh c p * ∑ τ : G,
        ∫ u in (0 : ℝ)..T, expHalfTwist F τ (u - j * Real.log p) * expHalfTwist F (c ^ j * τ) u *
          Real.exp (-u) : ℝ) : ℂ) := by
  have hp0 : 0 < p := hp.pos
  have h1 : ∑ c : G, sh c p * ∑ τ : G, ∫ u in (0 : ℝ)..T,
      expHalfTwist F τ (u - j * Real.log p) * expHalfTwist F (c ^ j * τ) u * Real.exp (-u) =
      Real.exp (-(j * Real.log p) / 2) * ∑ c : G, sh c p * ∑ τ : G,
        ∫ u in (0 : ℝ)..T, F τ (u - j * Real.log p) * F (c ^ j * τ) u := by
    simp only [Finset.mul_sum, weighted_integral_exp_shift]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun τ _ => ?_
    ring
  have h2 : Real.log p * Real.exp (-(δ * j * Real.log p)) * ∑ c : G, sh c p * ∑ τ : G,
      ∫ u in (0 : ℝ)..T, expHalfTwist F τ (u - j * Real.log p) * expHalfTwist F (c ^ j * τ) u *
        Real.exp (-u) =
      ∑ σ : G, (Real.log p * ∑ c with c ^ j = σ, sh c p) *
        (p : ℝ) ^ (-((j : ℝ) * (1 / 2 + δ))) * shiftedCorrelation T F σ (j * Real.log p) := by
    rw [h1, sum_regroup_by_power_class, prime_rpow_eq_exp_mul_exp hp0]
    calc _ = (Real.log p * (Real.exp (-(j * Real.log p) / 2) *
            Real.exp (-(δ * j * Real.log p)))) *
          ∑ σ : G, (∑ c with c ^ j = σ, sh c p) * shiftedCorrelation T F σ (j * Real.log p) := by ring
      _ = ∑ σ : G, (Real.log p * (Real.exp (-(j * Real.log p) / 2) *
            Real.exp (-(δ * j * Real.log p)))) *
          ((∑ c with c ^ j = σ, sh c p) * shiftedCorrelation T F σ (j * Real.log p)) := Finset.mul_sum _ _ _
      _ = _ := Finset.sum_congr rfl fun σ _ => by ring
  have hc : (((p : ℝ) ^ (-((j : ℝ) * (1 / 2 + δ))) : ℝ) : ℂ) =
      (p : ℂ) ^ (-((j : ℂ) * (1 / 2 + δ))) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]
    push_cast
    ring_nf
  rw [h2, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [frobeniusPowerTerm]
  rw [if_pos ⟨hp, hj⟩, ← hc]
  push_cast
  ring

end AuxiliaryLemmas11

open AuxiliaryLemmas11

theorem hasSum_prime_power_terms {T δ : ℝ} (hT : 0 < T) {F : G → ℝ → ℝ} (hF : IsBoundedVariationSupported T F)
    (sh : G → ℕ → ℝ) :
    HasSum (fun pj : ℕ × ℕ => ∑ σ : G,
        frobeniusPowerTerm sh σ (1 / 2 + δ) pj * (shiftedCorrelation T F σ (pj.2 * Real.log pj.1) : ℂ))
      (primeSumFunctional sh 0 T δ (expHalfTwist F) : ℂ) := by
  classical
  have hTLe := hT.le
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hSumZeroLarge : ∀ p j : ℕ, T < (j : ℝ) * Real.log p →
      ∑ σ : G, frobeniusPowerTerm sh σ (1 / 2 + δ) (p, j) * (shiftedCorrelation T F σ (j * Real.log p) : ℂ) = 0 := by
    intro p j h
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [correlation_eq_zero_of_lt hTLe hF σ h, Complex.ofReal_zero, mul_zero]
  have hSumZeroNonPrime : ∀ p j : ℕ, ¬ (p.Prime ∧ 1 ≤ j) →
      ∑ σ : G, frobeniusPowerTerm sh σ (1 / 2 + δ) (p, j) * (shiftedCorrelation T F σ (j * Real.log p) : ℂ) = 0 := by
    intro p j h
    refine Finset.sum_eq_zero fun σ _ => ?_
    simp only [frobeniusPowerTerm, if_neg h, zero_mul]
  have hTLtLarge : ∀ p j : ℕ, p.Prime → ⌊T / Real.log p⌋₊ < j → T < (j : ℝ) * Real.log p := by
    intro p j hp hj
    have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
    have := (Nat.floor_lt (div_nonneg hTLe hl.le)).1 hj
    rwa [div_lt_iff₀ hl] at this
  have hsub : ∀ p : ℕ, p.Prime → ⌊T / Real.log p⌋₊ ≤ ⌊T / Real.log 2⌋₊ := by
    intro p hp
    apply Nat.floor_le_floor
    apply div_le_div_of_nonneg_left hTLe hLogTwoPos
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  have hSupport : ∀ pj ∉ ((Finset.Iic ⌊Real.exp T⌋₊).filter (fun p => p.Prime ∧ 0 < p)) ×ˢ
      Finset.Icc 1 ⌊T / Real.log 2⌋₊,
      ∑ σ : G, frobeniusPowerTerm sh σ (1 / 2 + δ) pj * (shiftedCorrelation T F σ (pj.2 * Real.log pj.1) : ℂ) = 0 := by
    rintro ⟨p, j⟩ h
    by_cases hpj : p.Prime ∧ 1 ≤ j
    · apply hSumZeroLarge
      by_cases hpLeFloorExpT : p ≤ ⌊Real.exp T⌋₊
      · have hFloorLt : ⌊T / Real.log 2⌋₊ < j := by
          by_contra hc
          exact h (Finset.mem_product.2 ⟨Finset.mem_filter.2
            ⟨Finset.mem_Iic.2 hpLeFloorExpT, hpj.1, hpj.1.pos⟩, Finset.mem_Icc.2 ⟨hpj.2, not_lt.1 hc⟩⟩)
        exact hTLtLarge p j hpj.1 ((hsub p hpj.1).trans_lt hFloorLt)
      · have hp0 : (0 : ℝ) < p := by exact_mod_cast hpj.1.pos
        have hTLtLogP : T < Real.log p := by
          rw [Real.lt_log_iff_exp_lt hp0]
          exact (Nat.floor_lt (Real.exp_pos T).le).1 (not_le.1 hpLeFloorExpT)
        have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hpj.2
        nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hpj.1.one_lt.le)]
    · exact hSumZeroNonPrime p j hpj
  convert hasSum_sum_of_ne_finset_zero hSupport using 1
  rw [Finset.sum_product]
  dsimp only
  unfold primeSumFunctional
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpp : p.Prime := (Finset.mem_filter.1 hp).2.1
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (hsub p hpp))
    (fun j hj2 hj => hSumZeroLarge p j (hTLtLarge p j hpp (by rw [Finset.mem_Icc] at hj hj2; omega))),
    Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun j hj => (sum_prime_pow_mul_shifted_correlation F sh hpp (Finset.mem_Icc.1 hj).1).symm
  infer_instance

end ZetaTheory.ExplicitFormula
