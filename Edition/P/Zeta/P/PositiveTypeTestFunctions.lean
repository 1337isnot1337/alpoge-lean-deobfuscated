/- Reading edition
Proves sum identities on finite groups and shows two delta combinations are of positive
type, deducing nonnegativity of half-trace quantities for positivity-compatible class
functions.
-/

module

public import P.Zeta.T.TrivialCharacterPositivity

@[expose] public section

namespace ZetaTheory.AuxiliaryInterpolation

open NumberField

variable {G : Type} [Group G] [Fintype G]

theorem sum_delta_combination [DecidableEq G] (a b d : ℂ) (τ : G) (f : G → ℂ) :
    ∑ g, (a * (if g = 1 then 1 else 0) + b * (if g = τ then 1 else 0) + d) * f g =
      a * f 1 + b * f τ + d * ∑ g, f g := by
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem sum_normSq_mul_left (φ : G → ℂ) (τ : G) :
    ∑ t, Complex.normSq (φ (τ * t)) = ∑ t, Complex.normSq (φ t) :=
  Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun _ => rfl)

theorem autocorrelation_sum_eq_normSq (φ : G → ℂ) :
    ∑ σ, ∑ t, φ (σ * t) * starRingEnd ℂ (φ t) = ((Complex.normSq (∑ t, φ t) : ℝ) : ℂ) := by
  rw [Finset.sum_comm, ← Complex.mul_conj, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight t) _ _ (fun _ => rfl)

theorem normSq_sum_le_card_mul (ψ : G → ℂ) :
    Complex.normSq (∑ t, ψ t) ≤ Nat.card G * ∑ t, Complex.normSq (ψ t) := by
  simp only [Complex.normSq_eq_norm_sq]
  calc ‖∑ t, ψ t‖ ^ 2 ≤ (∑ t, ‖ψ t‖) ^ 2 := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ _ := by
        rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
        exact sq_sum_le_card_mul_sum_sq

theorem positiveType_delta_sub [DecidableEq G] (τ : G) :
    isPositiveType (fun g : G => 1 * (if g = 1 then (1 : ℂ) else 0) + -1 * (if g = τ then 1 else 0) + 0) := by
  intro φ
  simp only [sum_delta_combination]
  simp only [one_mul, zero_mul, add_zero, neg_one_mul]
  have h0 : 0 ≤ ∑ t, Complex.normSq (φ (τ * t) - φ t) :=
    Finset.sum_nonneg fun t _ => Complex.normSq_nonneg _
  simp only [Complex.normSq_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_normSq_mul_left, ← Finset.mul_sum] at h0
  simp only [Complex.add_re, Complex.neg_re, Complex.re_sum, Complex.mul_conj, Complex.ofReal_re]
  linarith

theorem positiveType_delta_add_sub_mean [DecidableEq G] (τ : G) :
    isPositiveType (fun g : G => 1 * (if g = 1 then (1 : ℂ) else 0) + 1 * (if g = τ then 1 else 0) +
      ((-(2 / (Nat.card G : ℝ)) : ℝ) : ℂ)) := by
  intro φ
  simp only [sum_delta_combination]
  simp only [one_mul, autocorrelation_sum_eq_normSq]
  have hcs := normSq_sum_le_card_mul (fun t => φ (τ * t) + φ t)
  have hsum : ∑ t, (φ (τ * t) + φ t) = 2 * ∑ t, φ t := by
    rw [Finset.sum_add_distrib, two_mul]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun _ => rfl)
  rw [hsum, Complex.normSq_mul] at hcs
  simp only [Complex.normSq_add, Finset.sum_add_distrib, sum_normSq_mul_left, ← Finset.mul_sum]
    at hcs
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum, Complex.mul_conj,
    Complex.ofReal_re]
  have hn : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have h2 : Complex.normSq 2 = 4 := by norm_num [Complex.normSq_apply]
  rw [h2] at hcs
  have key : 2 / (Nat.card G : ℝ) * Complex.normSq (∑ t, φ t) ≤
      ∑ t, Complex.normSq (φ t) + ∑ t, (φ (τ * t) * starRingEnd ℂ (φ t)).re := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hn]
    nlinarith
  linarith

theorem positivity_half_trace_bounds {G : Type} [Group G] [Fintype G] (χ : G → ℂ) (hχ : isPositivityCompatible χ) (τ : G)
    (hτ : τ * τ = 1) :
    0 ≤ ((χ 1 - χ τ) / 2).re ∧ 0 ≤ ((χ 1 + χ τ) / 2 - (Nat.card G : ℂ)⁻¹ * ∑ g, χ g).re := by
  classical
  constructor
  · have h := hχ _ (positiveType_delta_sub τ)
    simp only [sum_delta_combination] at h
    have e : (χ 1 - χ τ) / 2 = (1 * χ 1 + -1 * χ τ + 0 * ∑ g, χ g) / 2 := by ring
    rw [e, Complex.div_ofNat_re]
    linarith
  · have h := hχ _ (positiveType_delta_add_sub_mean τ)
    simp only [sum_delta_combination] at h
    have hn : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    have e : (χ 1 + χ τ) / 2 - (Nat.card G : ℂ)⁻¹ * ∑ g, χ g =
        (1 * χ 1 + 1 * χ τ + ((-(2 / (Nat.card G : ℝ)) : ℝ) : ℂ) * ∑ g, χ g) / 2 := by
      push_cast
      field_simp
      ring
    rw [e, Complex.div_ofNat_re]
    linarith

end ZetaTheory.AuxiliaryInterpolation
