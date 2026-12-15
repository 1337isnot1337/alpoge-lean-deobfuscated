/- Reading edition
Computes c4 and c6 of the quotient curve by a p-torsion point and writes the special j=0
and j=1728 families over Laurent series. Constant coefficients are then specialized to the
fiber at t=0.
-/

module
public import P.Consequences.S.SpecialJQuotientInvariantReductions

@[expose] public section

namespace ArithmeticResults

open StatementData PowerSeries WeierstrassCurve

open Classical in
private lemma quotientCurve_c4_formula {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    (p : ℕ) (T : W.toAffine.Point) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) :
    (cyclicQuotientCurve W p T).c₄ =
      -48 * W.a₄ + 120 * ∑ k ∈ Finset.Ico 1 p, (6 * (k • T).xRep 0 ^ 2 + 2 * W.a₄) := by
  simp only [cyclicQuotientCurve, torsionQuadraticSum, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, h₁, h₂, h₃]
  ring_nf

open Classical in
private lemma quotientCurve_c6_formula {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    (p : ℕ) (T : W.toAffine.Point) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) :
    (cyclicQuotientCurve W p T).c₆ = -864 * W.a₆ + 3024 * ∑ k ∈ Finset.Ico 1 p,
      (10 * (k • T).xRep 0 ^ 3 + 6 * W.a₄ * (k • T).xRep 0 + 4 * W.a₆) := by
  simp only [cyclicQuotientCurve, torsionCubicSum, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, h₁, h₂, h₃]
  ring_nf

private noncomputable def specialA4Series (K : Type) [Field K] (j₀ : ℤ) : K⟦X⟧ :=
  if j₀ = 1728 then -27 else -27 * X

private noncomputable def specialA6Series (K : Type) [Field K] (j₀ : ℤ) : K⟦X⟧ :=
  if j₀ = 1728 then -54 * X else -54

private lemma laurentSpecialCurve_coeffs (K : Type) [Field K] (j₀ : ℤ) :
    (specialJLaurentCurve K j₀).a₁ = 0 ∧ (specialJLaurentCurve K j₀).a₂ = 0 ∧
      (specialJLaurentCurve K j₀).a₃ = 0 ∧
      (specialJLaurentCurve K j₀).a₄ = HahnSeries.ofPowerSeries ℤ K (specialA4Series K j₀) ∧
      (specialJLaurentCurve K j₀).a₆ = HahnSeries.ofPowerSeries ℤ K (specialA6Series K j₀) := by
  unfold specialJLaurentCurve specialJFamily specialA4Series specialA6Series
  split_ifs <;> simp [HahnSeries.ofPowerSeries_X, map_ofNat]

private lemma familyCurve_zero_coeffs (K : Type) [Field K] (j₀ : ℤ) :
    (specialJFamily j₀ (0 : K)).a₁ = 0 ∧ (specialJFamily j₀ (0 : K)).a₂ = 0 ∧
      (specialJFamily j₀ (0 : K)).a₃ = 0 ∧
      (specialJFamily j₀ (0 : K)).a₄ = constantCoeff (specialA4Series K j₀) ∧
      (specialJFamily j₀ (0 : K)).a₆ = constantCoeff (specialA6Series K j₀) := by
  unfold specialJFamily specialA4Series specialA6Series
  split_ifs <;> simp [map_ofNat]

open Classical in
private lemma quotientCurve_constantCoeff_specialize {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (p : ℕ)
    (T : (specialJLaurentCurve K j₀).toAffine.Point) (T₀ : (specialJFamily j₀ (0 : K)).toAffine.Point)
    (xs : ℕ → K⟦X⟧)
    (hxs : ∀ k : ℕ, 0 < k → k < p → (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K (xs k))
    (hXsConstantCoeff : ∀ k : ℕ, 0 < k → k < p → constantCoeff (xs k) = (k • T₀).xRep 0) (C A : K⟦X⟧)
    (hC : (cyclicQuotientCurve (specialJLaurentCurve K j₀) p T).c₄ = HahnSeries.ofPowerSeries ℤ K C)
    (hA : (cyclicQuotientCurve (specialJLaurentCurve K j₀) p T).c₆ = HahnSeries.ofPowerSeries ℤ K A) :
    constantCoeff C = (cyclicQuotientCurve (specialJFamily j₀ (0 : K)) p T₀).c₄ ∧
      constantCoeff A = (cyclicQuotientCurve (specialJFamily j₀ (0 : K)) p T₀).c₆ := by
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := laurentSpecialCurve_coeffs K j₀
  obtain ⟨g₁, g₂, g₃, g₄, hgSpec⟩ := familyCurve_zero_coeffs K j₀
  have hC' : C = -48 * specialA4Series K j₀ + 120 * ∑ k ∈ Finset.Ico 1 p,
      (6 * xs k ^ 2 + 2 * specialA4Series K j₀) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    have hsum : ∑ k ∈ Finset.Ico 1 p,
        (6 * (k • T).xRep 0 ^ 2 + 2 * HahnSeries.ofPowerSeries ℤ K (specialA4Series K j₀)) =
        ∑ k ∈ Finset.Ico 1 p, (6 * HahnSeries.ofPowerSeries ℤ K (xs k) ^ 2 +
          2 * HahnSeries.ofPowerSeries ℤ K (specialA4Series K j₀)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hk
      rw [hxs k hk₁ hk₂]
    rw [← hC, quotientCurve_c4_formula _ p T h₁ h₂ h₃, h₄, hsum]
    simp only [map_add, map_mul, map_sum, map_pow, map_neg, map_ofNat]
  have hA' : A = -864 * specialA6Series K j₀ + 3024 * ∑ k ∈ Finset.Ico 1 p,
      (10 * xs k ^ 3 + 6 * specialA4Series K j₀ * xs k + 4 * specialA6Series K j₀) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    have hsum : ∑ k ∈ Finset.Ico 1 p, (10 * (k • T).xRep 0 ^ 3 +
        6 * HahnSeries.ofPowerSeries ℤ K (specialA4Series K j₀) * (k • T).xRep 0 +
        4 * HahnSeries.ofPowerSeries ℤ K (specialA6Series K j₀)) =
        ∑ k ∈ Finset.Ico 1 p, (10 * HahnSeries.ofPowerSeries ℤ K (xs k) ^ 3 +
          6 * HahnSeries.ofPowerSeries ℤ K (specialA4Series K j₀) * HahnSeries.ofPowerSeries ℤ K (xs k) +
          4 * HahnSeries.ofPowerSeries ℤ K (specialA6Series K j₀)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hk
      rw [hxs k hk₁ hk₂]
    rw [← hA, quotientCurve_c6_formula _ p T h₁ h₂ h₃, h₄, h₆, hsum]
    simp only [map_add, map_mul, map_sum, map_pow, map_neg, map_ofNat]
  have hs₀ : ∀ f : K → K, ∑ k ∈ Finset.Ico 1 p, f (constantCoeff (xs k)) =
      ∑ k ∈ Finset.Ico 1 p, f ((k • T₀).xRep 0) := fun f =>
    Finset.sum_congr rfl fun k hk => by
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hk
      rw [hXsConstantCoeff k hk₁ hk₂]
  refine ⟨?_, ?_⟩
  · rw [hC', quotientCurve_c4_formula _ p T₀ g₁ g₂ g₃, g₄]
    simp only [map_add, map_mul, map_sum, map_pow, map_neg, map_ofNat]
    rw [hs₀ fun x => 6 * x ^ 2 + 2 * constantCoeff (specialA4Series K j₀)]
  · rw [hA', quotientCurve_c6_formula _ p T₀ g₁ g₂ g₃, g₄, hgSpec]
    simp only [map_add, map_mul, map_sum, map_pow, map_neg, map_ofNat]
    rw [hs₀ fun x => 10 * x ^ 3 + 6 * constantCoeff (specialA4Series K j₀) * x +
      4 * constantCoeff (specialA6Series K j₀)]

private lemma index_not_dvd_of_primeNormData {K : Type} [Field K] {p : ℕ} {j₀ a b : ℤ} {l : ℕ} {θ : K}
    (hp : p.Prime) (h : SpecialJPrimeNormData p j₀ a b l θ) : l % p ≠ 0 := by
  intro h0
  have hdvd : (p : ℤ) ∣ (l : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h0)
  have hsq : (p : ℤ) ∣ (l : ℤ) ^ 2 := dvd_pow hdvd two_ne_zero
  have hpDvdOne : (p : ℤ) ∣ 1 := by
    rcases h.1 with ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩
    · exact (dvd_add_right hsq).mp h
    · exact (dvd_add_right (dvd_add hsq hdvd)).mp h
  have : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using hpDvdOne)
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

open Classical in
theorem specialJ_prime_norm_result : QuotientExpansionOfSpecialization := by
  intro hReducedPoint hThetaReduction exists_local_bounds K _ _ p j₀ a b l θ T x₁ xL hp hFifth hAlong hT hx₁ hxMul hMeasure
  obtain ⟨T₀, hT₀, hmul⟩ := hReducedPoint K j₀ p T x₁ hp hFifth hT hx₁
  choose! xs hxs hXsConstantCoeff using hmul
  have h1 : xs 1 = x₁ := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    rw [← hxs 1 one_pos hp.one_lt, one_nsmul, hx₁]
  have hk := index_not_dvd_of_primeNormData hp hAlong
  have hk₀ : 0 < l % p := Nat.pos_of_ne_zero hk
  have hkp : l % p < p := Nat.mod_lt l hp.pos
  have hModOrder : l • T = (l % p) • T := by
    have := (mod_addOrderOf_nsmul T l).symm
    rwa [hT] at this
  have hModNsmul : l • T₀ = (l % p) • T₀ := by
    have := (mod_addOrderOf_nsmul T₀ l).symm
    rwa [hT₀] at this
  have hxl : xs (l % p) = xL := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    rw [← hxs _ hk₀ hkp, ← hModOrder, hxMul]
  have hXRepSmul : (l • T₀).xRep 0 = specialJAutomorphismX j₀ θ (T₀.xRep 0) := by
    rw [hModNsmul, ← hXsConstantCoeff _ hk₀ hkp, hxl, hMeasure, ← h1, hXsConstantCoeff 1 one_pos hp.one_lt, one_nsmul]
  obtain ⟨θ', hThetaSpec⟩ := hThetaReduction K p j₀ a b l θ T₀ hp hFifth hAlong hT₀ hXRepSmul
  obtain ⟨C, A, hC, hA, h1728, h0⟩ := exists_local_bounds K p j₀ a b l θ T x₁ xL hp hFifth hAlong hT hx₁ hxMul hMeasure
    fun k hk hkp => ⟨xs k, hxs k hk hkp⟩
  obtain ⟨hQuotCurve, hMemA⟩ := quotientCurve_constantCoeff_specialize j₀ p T T₀ xs hxs hXsConstantCoeff C A hC hA
  refine ⟨C, A, θ', hC, hA, ?_⟩
  rcases hThetaSpec with ⟨hj, hDiscCase, hc₄, hc6Eq⟩ | ⟨hj, hDiscCase, hc₄, hc6Eq⟩
  · exact Or.inl ⟨hj, hDiscCase, hQuotCurve.trans hc₄, hMemA.trans hc6Eq, h1728 hj⟩
  · exact Or.inr ⟨hj, hDiscCase, hQuotCurve.trans hc₄, hMemA.trans hc6Eq, h0 hj⟩

end ArithmeticResults
