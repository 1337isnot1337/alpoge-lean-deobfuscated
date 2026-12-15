/- Reading edition
Shows that integral-coefficient polynomial evaluations lie in any subring containing the
integral constants and generators, then bounds the l-power needed to make derivations
preserve a Dedekind subring.
-/

module
public import P.AbelianHeights.G.GaussValuationDerivationBounds
public import Mathlib.RingTheory.DedekindDomain.AdicValuation

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Neron2.derivationChartImpliesScaled.boundedDerivationChartExists

open IsDedekindDomain NumberField
open scoped WithZero

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}

theorem le_exp_neg_one_of_lt_one {a : ℤᵐ⁰} (ha : a < 1) : a ≤ WithZero.exp (-1 : ℤ) := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact zero_le'
  · rw [← WithZero.exp_log h0] at ha ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at ha
    rw [WithZero.exp_le_exp]
    omega

theorem aeval_mem_of_integral_coeffs (w : HeightOneSpectrum (𝓞 L)) (u : Fin g → K) (S : Subring K)
    (hc : ∀ c : L, w.valuation L c ≤ 1 → algebraMap L K c ∈ S) (hS : ∀ i, u i ∈ S)
    (P : MvPolynomial (Fin g) L) (hP : ∀ d, w.valuation L (P.coeff d) ≤ 1) :
    MvPolynomial.aeval u P ∈ S := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact Subring.sum_mem _ fun d _ => Subring.mul_mem _ (hc _ (hP d))
    (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hS i) _)

theorem prime_pow_mul_derivation_mem_range (hloc : derivationDenominatorBound)
    (w : HeightOneSpectrum (𝓞 L)) (u : Fin g → K) {δ l : ℕ} (hl : l.Prime)
    (hlLt3 : w.valuation L (l : L) < 1) (hu : AlgebraicIndependent L u)
    (hfin : FiniteDimensional (IntermediateField.adjoin L (Set.range u)) K)
    (hδ : Module.finrank (IntermediateField.adjoin L (Set.range u)) K ≤ δ)
    {π : L} (hπ : w.valuation L π = WithZero.exp (-1 : ℤ))
    (C : Type) [CommRing C] [IsDedekindDomain C] [Algebra C K] [IsFractionRing C K]
    (hconst : ∀ c : L, w.valuation L c ≤ 1 → algebraMap L K c ∈ (algebraMap C K).range)
    (hRange26 : ∀ i, u i ∈ (algebraMap C K).range)
    (hprim : ∀ P : MvPolynomial (Fin g) L, (∀ d, w.valuation L (P.coeff d) ≤ 1) →
      (∃ d, w.valuation L (P.coeff d) = 1) → (MvPolynomial.aeval u P)⁻¹ ∈ (algebraMap C K).range)
    (hValLt16 : ∀ v : HeightOneSpectrum C, v.valuation K (algebraMap L K π) < 1)
    (D : Derivation L K K) (hD : ∀ k, D (u k) ∈ ({0, 1} : Set K))
    {x : K} (hx : x ∈ (algebraMap C K).range) :
    (l : K) ^ (2 * padicValNat l δ.factorial + 2) * D x ∈ (algebraMap C K).range := by
  classical
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [map_zero, mul_zero]; exact zero_mem _
  have hinj := algebraicIndependent_iff_injective_aeval.mp hu
  have hPiNe : π ≠ 0 := by
    rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have hPiLt : w.valuation L π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  refine HeightOneSpectrum.mem_integers_of_valuation_le_one _ _ fun v => ?_
  set O := (v.valuation K).valuationSubring
  have hMemIff2 : ∀ z, z ∈ O ↔ v.valuation K z ≤ 1 := fun z => Iff.rfl
  have hRangeSubsetO : ∀ z ∈ (algebraMap C K).range, z ∈ O := by
    rintro _ ⟨c, rfl⟩; exact v.valuation_le_one c
  have hunit : ∀ z ∈ (algebraMap C K).range, z⁻¹ ∈ (algebraMap C K).range → z ≠ 0 →
      v.valuation K z = 1 := by
    intro z hz hz' hzVal
    refine le_antisymm (hRangeSubsetO z hz) ?_
    have h1 := hRangeSubsetO _ hz'
    rw [hMemIff2, map_inv₀] at h1
    have hValNe : v.valuation K z ≠ 0 := (Valuation.ne_zero_iff _).mpr hzVal
    calc (1 : ℤᵐ⁰) = v.valuation K z * (v.valuation K z)⁻¹ := (mul_inv_cancel₀ hValNe).symm
      _ ≤ v.valuation K z * 1 := mul_le_mul_right h1 _
      _ = v.valuation K z := mul_one _
  have hPiValNe : v.valuation K (algebraMap L K π) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((map_ne_zero _).mpr hPiNe)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, v.valuation K (algebraMap L K π) = WithZero.exp n :=
    ⟨_, (WithZero.exp_log hPiValNe).symm⟩
  have hNeg : n < 0 := by
    have h := hValLt16 v
    rw [hn, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    exact h
  have hMemIff : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1 := by
    intro c
    rcases eq_or_ne c 0 with rfl | hc
    · simp only [map_zero, zero_le', iff_true]; exact zero_mem _
    obtain ⟨k, e, he, rfl⟩ := exists_uniformizer_pow_mul_unit3 w hπ hc
    have he0 : e ≠ 0 := by rintro rfl; rw [map_zero] at he; exact zero_ne_one he
    have hValOne : v.valuation K (algebraMap L K e) = 1 := by
      refine hunit _ (hconst e he.le) ?_ ((map_ne_zero _).mpr he0)
      rw [← map_inv₀]; exact hconst _ (by rw [map_inv₀, he, inv_one])
    rw [hMemIff2, map_mul, map_zpow₀, map_mul, map_zpow₀, hValOne, mul_one, map_mul, map_zpow₀, he, mul_one, hπ, hn,
      ← WithZero.exp_zsmul, ← WithZero.exp_zsmul, WithZero.exp_le_one_iff, WithZero.exp_le_one_iff,
      smul_eq_mul, smul_eq_mul]
    constructor <;> intro h <;> nlinarith
  have hG : integralAtPlace w u O := by
    intro P
    rcases eq_or_ne P 0 with rfl | hP
    · rw [map_zero]; exact ⟨fun _ d => by simp, fun _ => O.zero_mem⟩
    obtain ⟨c, P₀, hc, rfl, hP₀, hP₁⟩ := exists_primitive_factorization3 w P hP
    have hPZeroNe : P₀ ≠ 0 := by
      rintro rfl; obtain ⟨d, hd⟩ := hP₁
      simp at hd
    have h1 : v.valuation K (MvPolynomial.aeval u P₀) = 1 := by
      refine hunit _ (aeval_mem_of_integral_coeffs w u _ hconst hRange26 P₀ hP₀) (hprim P₀ hP₀ hP₁) ?_
      intro h; exact hPZeroNe (hinj (by rw [h, map_zero]))
    rw [map_mul, MvPolynomial.aeval_C, hMemIff2, map_mul, h1, mul_one, ← hMemIff2, hMemIff]
    constructor
    · intro h d
      rw [MvPolynomial.coeff_C_mul, map_mul]
      calc w.valuation L c * w.valuation L (P₀.coeff d) ≤ 1 * 1 := mul_le_mul' h (hP₀ d)
        _ = 1 := one_mul 1
    · intro h
      obtain ⟨d, hd⟩ := hP₁
      have := h d
      rwa [MvPolynomial.coeff_C_mul, map_mul, hd, mul_one] at this
  have hrank : ∀ z ∈ O, z⁻¹ ∉ O → ∃ k : ℕ, z ^ k * (algebraMap L K π)⁻¹ ∈ O := by
    intro z hz hz'
    rw [hMemIff2] at hz
    rw [hMemIff2, map_inv₀] at hz'
    have hlt : v.valuation K z < 1 := by
      refine lt_of_le_of_ne hz fun h => hz' ?_
      rw [h, inv_one]
    refine ⟨n.natAbs, ?_⟩
    rw [hMemIff2, map_mul, map_pow, map_inv₀, hn]
    have hle : v.valuation K z ^ n.natAbs ≤ WithZero.exp (-1 : ℤ) ^ n.natAbs :=
      pow_le_pow_left₀ zero_le' (le_exp_neg_one_of_lt_one hlt) _
    calc v.valuation K z ^ n.natAbs * (WithZero.exp n)⁻¹
        ≤ WithZero.exp (-1 : ℤ) ^ n.natAbs * (WithZero.exp n)⁻¹ := mul_le_mul_left hle _
      _ = 1 := by
        rw [← WithZero.exp_nsmul, ← WithZero.exp_neg, ← WithZero.exp_add, nsmul_eq_mul]
        rw [← WithZero.exp_zero]
        congr 1
        omega
  have hlMem : (l : K) ∈ O := by
    rw [← map_natCast (algebraMap L K), hMemIff]; exact hlLt3.le
  have key := pow_mul_logDerivative_mem hloc u w π O hl hlLt3 hu hfin hδ hG hMemIff hPiNe hPiLt hrank D hD x hx0
  have hle : (if δ < l then 0 else 2 * padicValNat l δ.factorial + 2) ≤
      2 * padicValNat l δ.factorial + 2 := by split_ifs <;> omega
  have e : (l : K) ^ (2 * padicValNat l δ.factorial + 2) * D x =
      x * ((l : K) ^ (2 * padicValNat l δ.factorial + 2 -
        (if δ < l then 0 else 2 * padicValNat l δ.factorial + 2)) *
        ((l : K) ^ (if δ < l then 0 else 2 * padicValNat l δ.factorial + 2) * (x⁻¹ * D x))) := by
    rw [← mul_assoc ((l : K) ^ _), ← pow_add, Nat.sub_add_cancel hle]
    field_simp
  change _ ∈ O
  rw [e]
  exact mul_mem (hRangeSubsetO x hx) (mul_mem (pow_mem hlMem _) key)

end ArithmeticCore.AbelianHeights2.Neron2.derivationChartImpliesScaled.boundedDerivationChartExists
