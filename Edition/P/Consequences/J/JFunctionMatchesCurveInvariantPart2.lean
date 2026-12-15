/- Reading edition
Shows that the modular j-function at the period ratio equals the j-invariant of a
nonsingular complex Weierstrass curve with compatible period lattice, via homothety
scaling of Eisenstein sums.
-/

module
public import P.Consequences.F.FrobeniusConditionAndFrickeInputsPart2

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



private noncomputable def latticeScalingEquiv2 (L M : PeriodPair) (c : ℂ) (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ M.lattice ↔ c * x ∈ L.lattice) : M.lattice ≃ L.lattice where
  toFun l := ⟨c * l, (h l).1 l.2⟩
  invFun l := ⟨c⁻¹ * l, (h _).2 (by rw [mul_inv_cancel_left₀ hc]; exact l.2)⟩
  left_inv l := Subtype.ext (by simp [hc])
  right_inv l := Subtype.ext (by simp [hc])

private lemma lattice_G_scale (L M : PeriodPair) (c : ℂ) (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ M.lattice ↔ c * x ∈ L.lattice) (n : ℕ) :
    L.G n = (c ^ n)⁻¹ * M.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (latticeScalingEquiv2 L M c hc h).tsum_eq, ← tsum_mul_left]
  congr 1 with l
  simp [latticeScalingEquiv2, mul_pow]
  ring

private lemma mem_normalized_lattice_iff (Λ : PeriodPair) (τ : ℍ) (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂)
    (hω : Λ.ω₂ ≠ 0) (x : ℂ) : x ∈ (periodPairOf τ).lattice ↔ Λ.ω₂ * x ∈ Λ.lattice := by
  simp only [PeriodPair.mem_lattice, periodPairOf, mul_one]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨n, m, ?_⟩
    rw [hτ]
    field_simp
    ring
  · rintro ⟨m, n, e⟩
    refine ⟨n, m, mul_left_cancel₀ hω ?_⟩
    rw [← e, hτ]
    field_simp
    ring


theorem jFunction_eq_jInvariant_of_ratio (hIndexJ : latticeJEqJ) (W : WeierstrassCurve ℂ) (hΔ : W.Δ ≠ 0)
    (Λ : PeriodPair) (hΛ : IsCompatiblePeriodPair W Λ) (τ : ℍ) (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) :
    modularJ τ = jInv2 W := by
  have hω : Λ.ω₂ ≠ 0 := by simpa using Λ.indep.ne_zero 1
  have h := mem_normalized_lattice_iff Λ τ hτ hω
  have h4 := lattice_G_scale Λ (periodPairOf τ) Λ.ω₂ hω h 4
  have hScaleSix := lattice_G_scale Λ (periodPairOf τ) Λ.ω₂ hω h 6
  obtain ⟨h2, h3⟩ := hΛ
  have hC4Scale : W.c₄ = (Λ.ω₂ ^ 4)⁻¹ * latticeC4 τ := by
    have e : W.c₄ = 12 * Λ.g₂ := by rw [h2]; ring
    rw [e, PeriodPair.g₂, h4, latticeC4, PeriodPair.g₂]
    ring
  have hC6Scale : W.c₆ = (Λ.ω₂ ^ 6)⁻¹ * latticeC6 τ := by
    have e : W.c₆ = 216 * Λ.g₃ := by rw [h3]; ring
    rw [e, PeriodPair.g₃, hScaleSix, latticeC6, PeriodPair.g₃]
    ring
  have hD : W.Δ = ((Λ.ω₂ ^ 4)⁻¹) ^ 3 * latticeDiscriminant τ := by
    refine mul_left_cancel₀ (by norm_num : (1728 : ℂ) ≠ 0) ?_
    rw [W.c_relation, hC4Scale, hC6Scale, latticeDiscriminant]
    field_simp
  have hk : ((Λ.ω₂ ^ 4)⁻¹) ^ 3 ≠ 0 := by simp [hω]
  rw [← hIndexJ τ, latticeJ, jInv2, hD, hC4Scale, mul_pow, mul_div_mul_left _ _ hk]

end ArithmeticResults
