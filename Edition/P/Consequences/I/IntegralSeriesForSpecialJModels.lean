/- Reading edition
Uses the image of integral power series in Laurent series to establish coefficient
integrality for a curve expression near j = 0 or 1728 away from 6.
-/

module

public import P.Consequences.S.SpecialJAdaptedLiftIntegralityCriteria

@[expose] public section

namespace ArithmeticResults

open IsDedekindDomain NumberField PowerSeries WeierstrassCurve

section Integral

variable {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))

private noncomputable def integralSeriesToLaurent :
    (w.valuation K).integer⟦X⟧ →+* LaurentSeries K :=
  (HahnSeries.ofPowerSeries ℤ K).comp (PowerSeries.map (w.valuation K).integer.subtype)

private lemma mem_range_of_integral_coeffs (y : K⟦X⟧) (hy : ∀ n, w.valuation K (coeff n y) ≤ 1) :
    HahnSeries.ofPowerSeries ℤ K y ∈ (integralSeriesToLaurent w).range := by
  refine ⟨PowerSeries.mk fun n => ⟨coeff n y, hy n⟩, ?_⟩
  simp only [integralSeriesToLaurent, RingHom.coe_comp, Function.comp_apply]
  congr 1
  ext n
  simp

private lemma exists_integral_series_of_mem_range {f : LaurentSeries K}
    (hf : f ∈ (integralSeriesToLaurent w).range) :
    ∃ G : K⟦X⟧, f = HahnSeries.ofPowerSeries ℤ K G ∧ ∀ n, w.valuation K (coeff n G) ≤ 1 := by
  obtain ⟨g, rfl⟩ := hf
  refine ⟨PowerSeries.map (w.valuation K).integer.subtype g, rfl, fun n => ?_⟩
  rw [coeff_map]
  exact (coeff n g).2

private lemma inv_mem_range_of_isUnit {g : (w.valuation K).integer⟦X⟧} (hg : IsUnit g) :
    (integralSeriesToLaurent w g)⁻¹ ∈ (integralSeriesToLaurent w).range := by
  obtain ⟨u, rfl⟩ := hg
  refine ⟨(u⁻¹ : (w.valuation K).integer⟦X⟧ˣ), ?_⟩
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← map_mul, Units.mul_inv, map_one]

private lemma isUnit_1259712_of_six_unit (hValSixOne : w.valuation K (6 : K) = 1) :
    IsUnit (1259712 : (w.valuation K).integer) := by
  have h : IsUnit (6 : (w.valuation K).integer) := by
    by_contra hn
    have e : ((6 : (w.valuation K).integer) : K) = 6 :=
      map_ofNat (w.valuation K).integer.subtype 6
    have := Valuation.Integer.not_isUnit_iff_valuation_lt_one.1 hn
    rw [e, hValSixOne] at this
    exact lt_irrefl _ this
  have h23 : (6 : (w.valuation K).integer) = 2 * 3 := by norm_num
  rw [h23, IsUnit.mul_iff] at h
  have : (1259712 : (w.valuation K).integer) = 2 ^ 6 * 3 ^ 9 := by norm_num
  rw [this]
  exact (h.1.pow 6).mul (h.2.pow 9)

private lemma special_model_inv_discr_mem_range (j₀ : ℤ) (hValSixOne : w.valuation K (6 : K) = 1) :
    (specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries K)).Δ⁻¹ ∈ (integralSeriesToLaurent w).range := by
  have ht : (HahnSeries.single 1 1 : LaurentSeries K) = integralSeriesToLaurent w X := by
    simp [integralSeriesToLaurent, HahnSeries.ofPowerSeries_X]
  have hc := isUnit_1259712_of_six_unit w hValSixOne
  by_cases hj : j₀ = 1728
  · have hΔ : (specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries K)).Δ =
        integralSeriesToLaurent w (1259712 * (1 - X ^ 2)) := by
      simp only [specialJFamily, hj, ↓reduceIte, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, ht, map_mul, map_sub,
        map_pow, map_one, map_ofNat]
      ring
    rw [hΔ]
    refine inv_mem_range_of_isUnit w ?_
    rw [isUnit_iff_constantCoeff, map_mul, map_ofNat]
    simpa using hc
  · have hΔ : (specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries K)).Δ =
        integralSeriesToLaurent w (1259712 * (X ^ 3 - 1)) := by
      simp only [specialJFamily, hj, ↓reduceIte, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, ht, map_mul, map_sub,
        map_pow, map_one, map_ofNat]
      ring
    rw [hΔ]
    refine inv_mem_range_of_isUnit w ?_
    rw [isUnit_iff_constantCoeff, map_mul, map_ofNat]
    simpa using hc.neg

private lemma special_model_invariants_mem_range (j₀ : ℤ) :
    (specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries K)).c₄ ∈ (integralSeriesToLaurent w).range ∧
    (specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₂ ∈ (integralSeriesToLaurent w).range ∧
    (specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₄ ∈ (integralSeriesToLaurent w).range ∧
    (specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₆ ∈ (integralSeriesToLaurent w).range := by
  have ht : (HahnSeries.single 1 1 : LaurentSeries K) ∈ (integralSeriesToLaurent w).range :=
    ⟨X, by simp [integralSeriesToLaurent, HahnSeries.ofPowerSeries_X]⟩
  have h₄ :
      (specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries K)).a₄ ∈ (integralSeriesToLaurent w).range := by
    unfold specialJFamily; split_ifs <;> simp only <;>
      first | exact neg_mem (ofNat_mem _ _) | exact mul_mem (neg_mem (ofNat_mem _ _)) ht
  have h₆ :
      (specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries K)).a₆ ∈ (integralSeriesToLaurent w).range := by
    unfold specialJFamily; split_ifs <;> simp only <;>
      first | exact neg_mem (ofNat_mem _ _) | exact mul_mem (neg_mem (ofNat_mem _ _)) ht
  have h₁ : (specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries K)).a₁ = 0 := by
    unfold specialJFamily; split_ifs <;> rfl
  have h₂ : (specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries K)).a₂ = 0 := by
    unfold specialJFamily; split_ifs <;> rfl
  have h₃ : (specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries K)).a₃ = 0 := by
    unfold specialJFamily; split_ifs <;> rfl
  have hb₂ :
      (specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₂ ∈ (integralSeriesToLaurent w).range := by
    rw [WeierstrassCurve.b₂, h₁, h₂]; simp
  have hBFourMemRange :
      (specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₄ ∈ (integralSeriesToLaurent w).range := by
    rw [WeierstrassCurve.b₄, h₁, h₃]
    exact add_mem (mul_mem (ofNat_mem _ _) h₄) (by simp)
  have hBSixMemRange :
      (specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₆ ∈ (integralSeriesToLaurent w).range := by
    rw [WeierstrassCurve.b₆, h₃]
    exact add_mem (by simp) (mul_mem (ofNat_mem _ _) h₆)
  refine ⟨?_, hb₂, hBFourMemRange, hBSixMemRange⟩
  rw [WeierstrassCurve.c₄]
  exact sub_mem (pow_mem hb₂ 2) (mul_mem (ofNat_mem _ _) hBFourMemRange)

end Integral

theorem special_j_series_integrality : SpecialJTorsionInvariantIntegrality := by
  classical
  intro K _ _ w j₀ p T _ _ hValSixOne hx
  have hJBounds := special_model_inv_discr_mem_range w j₀ hValSixOne
  obtain ⟨hc₄, hb₂, hBFourMemRange, hBSixMemRange⟩ := special_model_invariants_mem_range w j₀
  generalize specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries K) = W at *
  have hk : ∀ k ∈ Finset.Ico 1 p, (k • T).xRep 0 ∈ (integralSeriesToLaurent w).range := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    obtain ⟨y, hy, hyw⟩ := hx k (by omega) hk.2
    rw [hy]
    exact mem_range_of_integral_coeffs w y hyw
  apply exists_integral_series_of_mem_range
  have hN : W.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p,
      (6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄) ∈ (integralSeriesToLaurent w).range := by
    refine add_mem hc₄ (mul_mem (ofNat_mem _ _) (sum_mem fun k hk' => ?_))
    have := hk k hk'
    exact add_mem (add_mem (mul_mem (ofNat_mem _ _) (pow_mem this 2)) (mul_mem hb₂ this)) hBFourMemRange
  have hP : ∏ k ∈ Finset.Ico 1 p, importedTwoCubic W ((k • T).xRep 0) ∈ (integralSeriesToLaurent w).range := by
    refine prod_mem fun k hk' => ?_
    have := hk k hk'
    unfold importedTwoCubic
    exact add_mem (add_mem (add_mem (mul_mem (ofNat_mem _ _) (pow_mem this 3))
      (mul_mem hb₂ (pow_mem this 2))) (mul_mem (mul_mem (ofNat_mem _ _) hBFourMemRange) this)) hBSixMemRange
  rw [torsionInvariant, normalizedTorsionProduct, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
  exact mul_mem (mul_mem (pow_mem hN 3) (mul_mem (pow_mem hP 2) (pow_mem hJBounds _))) hJBounds

end ArithmeticResults
