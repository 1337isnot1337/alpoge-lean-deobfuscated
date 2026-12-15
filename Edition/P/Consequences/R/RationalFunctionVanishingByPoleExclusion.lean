/- Reading edition
Shows that a rational differential expression vanishes when its reduced denominator is
nonzero at every candidate pole and its numerator has strictly smaller degree than its
denominator.
-/

module
public import P.Consequences.I.IsogenyXMapDifferentialEquation

@[expose] public section

namespace ArithmeticResults

open Polynomial

variable {L : Type} [Field L]

private def ClearedByPower (Ψ : L[X]) (r : RatFunc L) : Prop :=
  ∃ n : ℕ, ∃ q : L[X], r * algebraMap L[X] (RatFunc L) (Ψ ^ n) = algebraMap L[X] (RatFunc L) q

private lemma cleared_by_power_algebraMap (Ψ q : L[X]) : ClearedByPower Ψ (algebraMap L[X] (RatFunc L) q) :=
  ⟨0, q, by simp⟩

private lemma ClearedByPower.add {Ψ : L[X]} {r s : RatFunc L} (hr : ClearedByPower Ψ r) (hs : ClearedByPower Ψ s) :
    ClearedByPower Ψ (r + s) := by
  obtain ⟨a, q₁, h₁⟩ := hr
  obtain ⟨b, q₂, h₂⟩ := hs
  refine ⟨a + b, q₁ * Ψ ^ b + q₂ * Ψ ^ a, ?_⟩
  simp only [pow_add, map_mul, map_add, map_pow] at h₁ h₂ ⊢
  rw [← h₁, ← h₂]
  ring

private lemma ClearedByPower.mul {Ψ : L[X]} {r s : RatFunc L} (hr : ClearedByPower Ψ r) (hs : ClearedByPower Ψ s) :
    ClearedByPower Ψ (r * s) := by
  obtain ⟨a, q₁, h₁⟩ := hr
  obtain ⟨b, q₂, h₂⟩ := hs
  refine ⟨a + b, q₁ * q₂, ?_⟩
  simp only [pow_add, map_mul, map_pow] at h₁ h₂ ⊢
  rw [← h₁, ← h₂]
  ring

private lemma ClearedByPower.neg2 {Ψ : L[X]} {r : RatFunc L} (hr : ClearedByPower Ψ r) : ClearedByPower Ψ (-r) := by
  obtain ⟨a, q, h⟩ := hr
  exact ⟨a, -q, by rw [map_neg, ← h]; ring⟩

private lemma ClearedByPower.sub2 {Ψ : L[X]} {r s : RatFunc L} (hr : ClearedByPower Ψ r) (hs : ClearedByPower Ψ s) :
    ClearedByPower Ψ (r - s) := by
  rw [sub_eq_add_neg]
  exact hr.add hs.neg2

private lemma ClearedByPower.pow {Ψ : L[X]} {r : RatFunc L} (hr : ClearedByPower Ψ r) (m : ℕ) :
    ClearedByPower Ψ (r ^ m) := by
  induction m with
  | zero => simpa using cleared_by_power_algebraMap Ψ 1
  | succ m ih => rw [pow_succ]; exact ih.mul hr

private lemma cleared_by_power_C (Ψ : L[X]) (c : L) : ClearedByPower Ψ (RatFunc.C c) := by
  rw [← RatFunc.algebraMap_C]
  exact cleared_by_power_algebraMap Ψ _

private lemma cleared_by_power_X (Ψ : L[X]) : ClearedByPower Ψ (RatFunc.X : RatFunc L) := by
  rw [← RatFunc.algebraMap_X]
  exact cleared_by_power_algebraMap Ψ _

private lemma cleared_by_power_inv_linear_factor {Ψ R : L[X]} {e : L} (h : Ψ = (X - C e) * R) :
    ClearedByPower Ψ (RatFunc.X - RatFunc.C e)⁻¹ := by
  refine ⟨1, R, ?_⟩
  have hNonzero : (RatFunc.X - RatFunc.C e : RatFunc L) ≠ 0 := by
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective L)).mpr (X_sub_C_ne_zero e)
  rw [pow_one, h, map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, ← mul_assoc,
    inv_mul_cancel₀ hNonzero, one_mul]

private lemma cleared_by_power_sum {Ψ : L[X]} (s : Finset ℕ) (f : ℕ → RatFunc L)
    (h : ∀ k ∈ s, ClearedByPower Ψ (f k)) : ClearedByPower Ψ (∑ k ∈ s, f k) :=
  Finset.sum_induction f (ClearedByPower Ψ) (fun _ _ ha hb => ha.add hb)
    (by simpa using cleared_by_power_algebraMap Ψ 0) h

private lemma ClearedByPower.of_eq2 {Ψ : L[X]} {r s : RatFunc L} (hr : ClearedByPower Ψ r) (h : r = s) :
    ClearedByPower Ψ s :=
  h ▸ hr

private lemma cleared_by_power_ofNat (Ψ : L[X]) (m : ℕ) [m.AtLeastTwo] :
    ClearedByPower Ψ (OfNat.ofNat m : RatFunc L) :=
  (cleared_by_power_algebraMap Ψ (OfNat.ofNat m : L[X])).of_eq2 (map_ofNat _ m)

private lemma differential_error_cleared_by_prod (A B : L) (p : ℕ) (x : ℕ → L) :
    ClearedByPower (∏ k ∈ Finset.Ico 1 p, (X - C (x k))) (xMapDifferentialDefect A B p x) := by
  set Ψ := ∏ k ∈ Finset.Ico 1 p, (X - C (x k)) with hΨ
  have hinv : ∀ k ∈ Finset.Ico 1 p, ClearedByPower Ψ (RatFunc.X - RatFunc.C (x k))⁻¹ := by
    intro k hk
    exact cleared_by_power_inv_linear_factor (R := ∏ i ∈ (Finset.Ico 1 p).erase k, (X - C (x i)))
      (Finset.mul_prod_erase _ (fun i => X - C (x i)) hk).symm
  have hStep : ∀ k ∈ Finset.Ico 1 p, ∀ (c : RatFunc L) (m : ℕ), ClearedByPower Ψ c →
      ClearedByPower Ψ (c / (RatFunc.X - RatFunc.C (x k)) ^ m) := by
    intro k hk c m hc
    rw [div_eq_mul_inv, ← inv_pow]
    exact hc.mul ((hinv k hk).pow m)
  have hI : ClearedByPower Ψ (veluXMap A B p x) := by
    unfold veluXMap
    refine (cleared_by_power_X Ψ).add (cleared_by_power_sum _ _ fun k hk => ?_)
    exact ((hStep k hk _ 1 (cleared_by_power_C Ψ _)).of_eq2 (by rw [pow_one])).add
      (hStep k hk _ 2 ((cleared_by_power_ofNat Ψ 2).mul (cleared_by_power_C Ψ _)))
  have hI' : ClearedByPower Ψ (ratFuncDerivative3 (veluXMap A B p x)) := by
    rw [derivative_xMap_eq_sum]
    refine (cleared_by_power_algebraMap Ψ 1 |>.of_eq2 (by simp)).add (cleared_by_power_sum _ _ fun k hk => ?_)
    exact (hStep k hk _ 2 (cleared_by_power_C Ψ _).neg2).sub2
      (hStep k hk _ 3 ((cleared_by_power_ofNat Ψ 4).mul (cleared_by_power_C Ψ _)))
  have hf : ClearedByPower Ψ (weierstrassCubic2 A B) := by
    unfold weierstrassCubic2
    exact (((cleared_by_power_X Ψ).pow 3).add ((cleared_by_power_C Ψ A).mul (cleared_by_power_X Ψ))).add (cleared_by_power_C Ψ B)
  unfold xMapDifferentialDefect
  exact (hf.mul (hI'.pow 2)).sub2 ((((hI.pow 3).add ((cleared_by_power_C Ψ _).mul hI))).add
    (cleared_by_power_C Ψ _))

theorem differential_error_eq_zero (A B : L) (p : ℕ) (x : ℕ → L)
    (hDenomEvalNeZero : ∀ k ∈ Finset.Ico 1 p, (xMapDifferentialDefect A B p x).denom.eval (x k) ≠ 0)
    (hNumDegreeLtDenom : (xMapDifferentialDefect A B p x).num.degree < (xMapDifferentialDefect A B p x).denom.degree) :
    xMapDifferentialDefect A B p x = 0 := by
  set D := xMapDifferentialDefect A B p x with hD
  set Ψ := ∏ k ∈ Finset.Ico 1 p, (X - C (x k)) with hΨ
  obtain ⟨n, q, hq⟩ := differential_error_cleared_by_prod A B p x
  have hPsiPowNe : Ψ ^ n ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun k _ => X_sub_C_ne_zero (x k))
  have hMapPsiNe : algebraMap L[X] (RatFunc L) (Ψ ^ n) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective L)).mpr hPsiPowNe
  have hdvd : D.denom ∣ Ψ ^ n :=
    (RatFunc.denom_dvd hPsiPowNe).mpr ⟨q, (eq_div_iff hMapPsiNe).mpr hq⟩
  have hcop : IsCoprime D.denom (Ψ ^ n) := by
    refine IsCoprime.pow_right (IsCoprime.prod_right fun k hk => ?_)
    refine ((Polynomial.irreducible_X_sub_C (x k)).coprime_iff_not_dvd.mpr ?_).symm
    rw [Polynomial.dvd_iff_isRoot]
    exact hDenomEvalNeZero k hk
  have hunit : IsUnit D.denom := hcop.isUnit_of_dvd' dvd_rfl hdvd
  have h1 : D.denom = 1 := (RatFunc.monic_denom D).isUnit_iff.mp hunit
  rw [h1, Polynomial.degree_one] at hNumDegreeLtDenom
  have hnum : D.num = 0 := by
    by_contra hNonzero
    exact absurd (Polynomial.zero_le_degree_iff.mpr hNonzero) (not_le.mpr hNumDegreeLtDenom)
  exact RatFunc.num_eq_zero_iff.mp hnum

end ArithmeticResults
