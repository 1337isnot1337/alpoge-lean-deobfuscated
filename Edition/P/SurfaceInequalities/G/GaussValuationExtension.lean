/- Reading edition
Builds the Gauss valuation on polynomials and rational functions from Gauss norm
properties, relates it to Gauss units, and proves its extension to transcendental field
extensions.
-/

import P.AdditionalResults.D.DualInternalImportBarrel
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Valuation.ExtendToLocalization

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val

open ValuedFunctionFields IntermediateField Polynomial
open scoped NNReal

namespace GaussExtension2

variable {k : Type} [Field k]

theorem gauss_norm_nonneg (hP : GaussNormProperties2) (β : Valuation k ℝ≥0) (c : k) {ρ : ℝ} (hρ : 0 < ρ)
    (p : k[X]) : 0 ≤ taylorGaussNorm (valuationReal β) p c ρ := by
  obtain ⟨j, hj⟩ := (hP k β c ρ hρ).exists_gauss_norm_eq_weighted_coeff p
  rw [hj]
  exact mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hρ.le _)

def gaussPolyValuation (hP : GaussNormProperties2) (β : Valuation k ℝ≥0) (c : k) (ρ : ℝ) (hρ : 0 < ρ) :
    Valuation k[X] ℝ≥0 where
  toFun p := (taylorGaussNorm (valuationReal β) p c ρ).toNNReal
  map_zero' := by
    show (taylorGaussNorm (valuationReal β) 0 c ρ).toNNReal = 0
    rw [((hP k β c ρ hρ).zero 0).2 rfl, Real.toNNReal_zero]
  map_one' := by
    show (taylorGaussNorm (valuationReal β) 1 c ρ).toNNReal = 1
    have h := (hP k β c ρ hρ).const 1
    rw [map_one, map_one, NNReal.coe_one] at h
    rw [h, Real.toNNReal_one]
  map_mul' p q := by
    show (taylorGaussNorm (valuationReal β) (p * q) c ρ).toNNReal =
      (taylorGaussNorm (valuationReal β) p c ρ).toNNReal * (taylorGaussNorm (valuationReal β) q c ρ).toNNReal
    rw [(hP k β c ρ hρ).mul p q, Real.toNNReal_mul (gauss_norm_nonneg hP β c hρ p)]
  map_add_le_max' p q := by
    show (taylorGaussNorm (valuationReal β) (p + q) c ρ).toNNReal ≤
      max (taylorGaussNorm (valuationReal β) p c ρ).toNNReal (taylorGaussNorm (valuationReal β) q c ρ).toNNReal
    exact (Real.toNNReal_le_toNNReal ((hP k β c ρ hρ).add p q)).trans
      (Monotone.map_max (fun _ _ h => Real.toNNReal_le_toNNReal h)).le

theorem gauss_poly_valuation_coe (hP : GaussNormProperties2) (β : Valuation k ℝ≥0) (c : k) (ρ : ℝ) (hρ : 0 < ρ)
    (p : k[X]) : (gaussPolyValuation hP β c ρ hρ p : ℝ) = taylorGaussNorm (valuationReal β) p c ρ :=
  Real.coe_toNNReal _ (gauss_norm_nonneg hP β c hρ p)

theorem non_zero_divisors_le_prime_compl (hP : GaussNormProperties2) (β : Valuation k ℝ≥0) (c : k) (ρ : ℝ) (hρ : 0 < ρ) :
    nonZeroDivisors k[X] ≤ (gaussPolyValuation hP β c ρ hρ).supp.primeCompl := by
  intro p hp
  rw [mem_nonZeroDivisors_iff_ne_zero] at hp
  change p ∉ (gaussPolyValuation hP β c ρ hρ).supp
  rw [Valuation.mem_supp_iff]
  intro h0
  apply hp
  apply ((hP k β c ρ hρ).zero p).1
  rw [← gauss_poly_valuation_coe hP β c ρ hρ, h0, NNReal.coe_zero]

def gaussRatFuncValuation2 (hP : GaussNormProperties2) (β : Valuation k ℝ≥0) (c : k) (ρ : ℝ) (hρ : 0 < ρ) :
    Valuation (RatFunc k) ℝ≥0 :=
  (gaussPolyValuation hP β c ρ hρ).extendToLocalization (non_zero_divisors_le_prime_compl hP β c ρ hρ) (RatFunc k)

theorem exists_gauss_valuation_at (hE : GluingAndGenusBound.AlgebraicValuationExtension) (hP : GaussNormProperties2) {K : Type} [Field K] [Algebra k K]
    (β : Valuation k ℝ≥0) (x : K) (c : k) (ρ : ℝ) (hρ : 0 < ρ) (hx : Transcendental k x)
    (halg : Algebra.IsAlgebraic k⟮x⟯ K) : ∃ w, IsGaussValuationAt β x c ρ w := by
  let e := RatFunc.algEquivOfTranscendental x hx
  let v : Valuation k⟮x⟯ ℝ≥0 := (gaussRatFuncValuation2 hP β c ρ hρ).comap e.symm.toRingEquiv.toRingHom
  obtain ⟨w, hw⟩ := hE k⟮x⟯ K v
  refine ⟨w, fun p => ?_⟩
  have h1 : aeval x p = algebraMap k⟮x⟯ K (aeval (AdjoinSimple.gen k x) p) := by
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  rw [h1, hw, ← gauss_poly_valuation_coe hP β c ρ hρ]
  congr 1
  simp [v, e, gaussRatFuncValuation2, Valuation.comap_apply]

theorem valuation_pos_of_ne_zero5 (β : Valuation k ℝ≥0) {e : k} (he : e ≠ 0) : (0 : ℝ) < β e := by
  have h : β e ≠ 0 := (Valuation.ne_zero_iff β).2 he
  exact_mod_cast pos_iff_ne_zero.2 h

theorem is_gauss_unit_of_gauss_valuation (hP : GaussNormProperties2) {K : Type} [Field K] [Algebra k K]
    (β : Valuation k ℝ≥0) (x : K) (c e : k) (he : e ≠ 0) (w : Valuation K ℝ≥0)
    (hD : IsGaussValuationAt β x c (β e) w) :
    IsGaussValuation2 β w ((x - algebraMap k K c) / algebraMap k K e) := by
  have L := hP k β c (β e) (valuation_pos_of_ne_zero5 β he)
  have hBetaNe12 : β e ≠ 0 := (Valuation.ne_zero_iff β).2 he
  have hc : ∀ a, w (algebraMap k K a) = β a := by
    intro a
    have h := hD (C a)
    rw [aeval_C, L.const] at h
    exact_mod_cast h
  intro c'
  refine ⟨hc c', ?_⟩
  have hK : algebraMap k K e ≠ 0 := (_root_.map_ne_zero _).2 he
  have h2 : (x - algebraMap k K c) / algebraMap k K e - algebraMap k K c' =
      aeval x (X - C (c + e * c')) / algebraMap k K e := by
    rw [map_sub, aeval_X, aeval_C, map_add, map_mul]
    field_simp
    ring
  rw [h2, map_div₀, hc e]
  have h3 := hD (X - C (c + e * c'))
  rw [L.lin, show c - (c + e * c') = -(e * c') by ring, Valuation.map_neg, map_mul] at h3
  have h5 : w (aeval x (X - C (c + e * c'))) = β e * max 1 (β c') := by
    apply NNReal.coe_injective
    rw [h3]
    push_cast
    rw [mul_max_of_nonneg _ _ (NNReal.coe_nonneg _), mul_one]
  rw [h5, mul_div_cancel_left₀ _ hBetaNe12]

theorem gauss_valuation_of_is_gauss_unit (hP : GaussNormProperties2) {K : Type} [Field K] [Algebra k K] [IsAlgClosed k]
    (β : Valuation k ℝ≥0) (x : K) (c e : k) (he : e ≠ 0) (w : Valuation K ℝ≥0)
    (hG : IsGaussValuation2 β w ((x - algebraMap k K c) / algebraMap k K e)) : IsGaussValuationAt β x c (β e) w := by
  have L := hP k β c (β e) (valuation_pos_of_ne_zero5 β he)
  have hBetaNe12 : β e ≠ 0 := (Valuation.ne_zero_iff β).2 he
  have hK : algebraMap k K e ≠ 0 := (_root_.map_ne_zero _).2 he
  have hc : ∀ a, w (algebraMap k K a) = β a := fun a => (hG a).1
  have hC : ∀ a, (w (aeval x (C a)) : ℝ) = taylorGaussNorm (valuationReal β) (C a) c (β e) := by
    intro a
    rw [aeval_C, hc, L.const]
  have hM : ∀ p q, (w (aeval x p) : ℝ) = taylorGaussNorm (valuationReal β) p c (β e) →
      (w (aeval x q) : ℝ) = taylorGaussNorm (valuationReal β) q c (β e) →
      (w (aeval x (p * q)) : ℝ) = taylorGaussNorm (valuationReal β) (p * q) c (β e) := by
    intro p q hp hq
    rw [map_mul, map_mul, NNReal.coe_mul, hp, hq, L.mul]
  have hL : ∀ r, (w (aeval x (X - C r)) : ℝ) = taylorGaussNorm (valuationReal β) (X - C r) c (β e) := by
    intro r
    have h2 : aeval x (X - C r) = algebraMap k K e *
        ((x - algebraMap k K c) / algebraMap k K e - algebraMap k K ((r - c) / e)) := by
      rw [map_sub, aeval_X, aeval_C, map_div₀, map_sub]
      field_simp
      ring
    rw [h2, map_mul, (hG _).2, hc, L.lin, map_div₀, Valuation.map_sub_swap β c r,
      NNReal.coe_mul, NNReal.coe_max, NNReal.coe_one, NNReal.coe_div,
      mul_max_of_nonneg _ _ (NNReal.coe_nonneg _), mul_one,
      mul_div_cancel₀ _ (NNReal.coe_ne_zero.2 hBetaNe12)]
  intro p
  have hProdWeight : ∀ s : Multiset k, (w (aeval x (s.map fun a => X - C a).prod) : ℝ) =
      taylorGaussNorm (valuationReal β) (s.map fun a => X - C a).prod c (β e) := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      rw [Multiset.map_zero, Multiset.prod_zero, ← C_1]
      exact hC 1
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact hM _ _ (hL a) ih
  rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := p))]
  exact hM _ _ (hC _) (hProdWeight _)

end GaussExtension2

open GaussExtension2 in
theorem gauss_extension_proof2 : GaussExtensionStep := by
  intro hE hP k K _ _ _ β x c
  refine ⟨fun ρ hρ hx halg => exists_gauss_valuation_at hE hP β x c ρ hρ hx halg, fun _ e he w => ?_⟩
  exact ⟨is_gauss_unit_of_gauss_valuation hP β x c e he w, gauss_valuation_of_is_gauss_unit hP β x c e he w⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val
