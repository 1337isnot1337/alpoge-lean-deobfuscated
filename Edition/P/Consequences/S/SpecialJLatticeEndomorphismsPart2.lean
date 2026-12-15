/- Reading edition
Uses lattice symmetries at the elliptic points and modular orbit classification to
construct noninteger lattice endomorphisms when j equals 0 or 1728.
-/

module
public import P.Consequences.F.FrobeniusConditionAndFrickeInputsPart3

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma period_pair_of_omega_one (τ : ℍ) : (periodPairOf τ).ω₁ = 1 := rfl

private lemma period_pair_of_omega_two (τ : ℍ) : (periodPairOf τ).ω₂ = τ := rfl

private lemma mul_mem_lattice_of_basis {L : PeriodPair} {α : ℂ} (h₁ : α * L.ω₁ ∈ L.lattice)
    (h₂ : α * L.ω₂ ∈ L.lattice) {ω : ℂ} (hω : ω ∈ L.lattice) : α * ω ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
  have e : α * (m * L.ω₁ + n * L.ω₂) = m • (α * L.ω₁) + n • (α * L.ω₂) := by
    simp only [zsmul_eq_mul]; ring
  rw [e]
  exact add_mem (Submodule.smul_mem _ m h₁) (Submodule.smul_mem _ n h₂)

private lemma eisenstein_sum_of_lattice_unit {L : PeriodPair} {α β : ℂ} (hαβ : α * β = 1)
    (hα : ∀ ω ∈ L.lattice, α * ω ∈ L.lattice) (hβ : ∀ ω ∈ L.lattice, β * ω ∈ L.lattice)
    (n : ℕ) : L.G n = (α ^ n)⁻¹ * L.G n := by
  let e : L.lattice ≃ L.lattice :=
    { toFun := fun l => ⟨α * l, hα l l.2⟩
      invFun := fun l => ⟨β * l, hβ l l.2⟩
      left_inv := fun l => Subtype.ext (by
        change β * (α * l) = l
        rw [← mul_assoc, mul_comm β, hαβ, one_mul])
      right_inv := fun l => Subtype.ext (by
        change α * (β * l) = l
        rw [← mul_assoc, hαβ, one_mul]) }
  calc L.G n = ∑' l : L.lattice, (((e l : L.lattice) : ℂ) ^ n)⁻¹ :=
        (e.tsum_eq fun l : L.lattice => ((l : ℂ) ^ n)⁻¹).symm
    _ = ∑' l : L.lattice, (α ^ n)⁻¹ * ((l : ℂ) ^ n)⁻¹ := by
        refine tsum_congr fun l => ?_
        change ((α * l) ^ n)⁻¹ = _
        rw [mul_pow, mul_inv]
    _ = (α ^ n)⁻¹ * L.G n := tsum_mul_left

private noncomputable def ellipticRho : ℍ :=
  ⟨⟨-1 / 2, Real.sqrt 3 / 2⟩, by
    change 0 < Real.sqrt 3 / 2
    positivity⟩

private lemma coe_elliptic_rho : (ellipticRho : ℂ) = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := rfl

private lemma elliptic_rho_sq : (ellipticRho : ℂ) ^ 2 = -1 - ellipticRho := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [coe_elliptic_rho, pow_two]
    linear_combination (-1 / 4 : ℝ) * h3
  · simp [coe_elliptic_rho, pow_two]
    ring

private lemma rho_mul_mem_lattice :
    ∀ ω ∈ (periodPairOf ellipticRho).lattice,
      (ellipticRho : ℂ) * ω ∈ (periodPairOf ellipticRho).lattice := fun _ hω =>
  mul_mem_lattice_of_basis
    (PeriodPair.mem_lattice.2 ⟨0, 1, by simp [period_pair_of_omega_one, period_pair_of_omega_two]⟩)
    (PeriodPair.mem_lattice.2 ⟨-1, -1, by
      rw [period_pair_of_omega_one, period_pair_of_omega_two]; push_cast
      linear_combination (-1 : ℂ) * elliptic_rho_sq⟩) hω

private lemma eisenstein_four_rho_eq_zero2 : (periodPairOf ellipticRho).G 4 = 0 := by
  set ρ : ℂ := (ellipticRho : ℂ) with hRhoDef
  have hρ : ρ ^ 2 = -1 - ρ := elliptic_rho_sq
  have hβ : ∀ ω ∈ (periodPairOf ellipticRho).lattice,
      (-1 - ρ) * ω ∈ (periodPairOf ellipticRho).lattice := fun _ hω =>
    mul_mem_lattice_of_basis
      (PeriodPair.mem_lattice.2 ⟨-1, -1, by rw [period_pair_of_omega_one, period_pair_of_omega_two]; push_cast; ring⟩)
      (PeriodPair.mem_lattice.2 ⟨1, 0, by
        rw [period_pair_of_omega_one, period_pair_of_omega_two]; push_cast
        linear_combination hρ⟩) hω
  have h := eisenstein_sum_of_lattice_unit (α := ρ) (by linear_combination (-1 : ℂ) * hρ)
    rho_mul_mem_lattice hβ 4
  rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ ellipticRho.ne_zero)] at h
  have h1 : ρ - 1 ≠ 0 := by
    intro h0
    have hMapAux4 := congrArg Complex.im h0
    simp [hRhoDef, coe_elliptic_rho] at hMapAux4
  have h2 : (ρ - 1) * (periodPairOf ellipticRho).G 4 = 0 := by
    linear_combination h - (ρ ^ 2 - ρ) * (periodPairOf ellipticRho).G 4 * hρ
  exact (mul_eq_zero.1 h2).resolve_left h1

private lemma I_mul_mem_lattice :
    ∀ ω ∈ (periodPairOf UpperHalfPlane.I).lattice,
      Complex.I * ω ∈ (periodPairOf UpperHalfPlane.I).lattice := fun _ hω =>
  mul_mem_lattice_of_basis
    (PeriodPair.mem_lattice.2 ⟨0, 1, by simp [period_pair_of_omega_one, period_pair_of_omega_two]⟩)
    (PeriodPair.mem_lattice.2 ⟨-1, 0, by simp [period_pair_of_omega_one, period_pair_of_omega_two]⟩) hω

private lemma eisenstein_six_I_eq_zero2 : (periodPairOf UpperHalfPlane.I).G 6 = 0 := by
  have hβ : ∀ ω ∈ (periodPairOf UpperHalfPlane.I).lattice,
      (-Complex.I) * ω ∈ (periodPairOf UpperHalfPlane.I).lattice := fun _ hω =>
    mul_mem_lattice_of_basis
      (PeriodPair.mem_lattice.2 ⟨0, -1, by simp [period_pair_of_omega_one, period_pair_of_omega_two]⟩)
      (PeriodPair.mem_lattice.2 ⟨1, 0, by simp [period_pair_of_omega_one, period_pair_of_omega_two]⟩) hω
  have h := eisenstein_sum_of_lattice_unit (α := Complex.I) (by simp) I_mul_mem_lattice hβ 6
  rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ Complex.I_ne_zero)] at h
  linear_combination (-1 / 2 : ℂ) * h + (1 / 2 : ℂ) * (periodPairOf UpperHalfPlane.I).G 6 *
    (Complex.I ^ 4 - Complex.I ^ 2 + 1) * Complex.I_sq

private lemma sl_denom_ne_zero (g : SL(2, ℤ)) (τ : ℍ) : (g 1 0 : ℂ) * τ + g 1 1 ≠ 0 := by
  have hDetAux4 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.det_coe
  intro h0
  have hMapAux4 := congrArg Complex.im h0
  have hTailBound := congrArg Complex.re h0
  simp [τ.im_ne_zero] at hMapAux4 hTailBound
  simp [hMapAux4] at hTailBound
  rw [hMapAux4, hTailBound] at hDetAux4
  simp at hDetAux4

private lemma coe_sl_smul (g : SL(2, ℤ)) (τ : ℍ) :
    ((g • τ : ℍ) : ℂ) = ((g 0 0 : ℂ) * τ + g 0 1) / ((g 1 0 : ℂ) * τ + g 1 1) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp

private lemma mem_lattice_sl_smul_iff (g : SL(2, ℤ)) (τ : ℍ) (x : ℂ) :
    x ∈ (periodPairOf (g • τ)).lattice ↔
      ((g 1 0 : ℂ) * τ + g 1 1) * x ∈ (periodPairOf τ).lattice := by
  have hDetAux4 : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact g.det_coe
    exact_mod_cast h
  have hμ := sl_denom_ne_zero g τ
  have hgTau := coe_sl_smul g τ
  simp only [PeriodPair.mem_lattice, period_pair_of_omega_one, period_pair_of_omega_two, hgTau]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨m * g 1 1 + n * g 0 1, m * g 1 0 + n * g 0 0, ?_⟩
    push_cast
    field_simp
    ring
  · rintro ⟨m, n, h⟩
    refine ⟨m * g 0 0 - n * g 0 1, n * g 1 1 - m * g 1 0, ?_⟩
    have hx : x = (m * 1 + n * (τ : ℂ)) / ((g 1 0 : ℂ) * τ + g 1 1) := by
      rw [h]; field_simp
    rw [hx]
    push_cast
    field_simp
    linear_combination (m + n * (τ : ℂ)) * hDetAux4

private lemma sl_smul_rho_ne_I (g : SL(2, ℤ)) : g • ellipticRho ≠ UpperHalfPlane.I := by
  intro hg
  have hDetAux4 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.det_coe
  have h := congrArg (fun z : ℍ => (z : ℂ)) hg
  simp only [coe_sl_smul, UpperHalfPlane.coe_I] at h
  rw [div_eq_iff (sl_denom_ne_zero g ellipticRho)] at h
  have hTailBound := congrArg Complex.re h
  have hMapAux4 := congrArg Complex.im h
  simp [coe_elliptic_rho] at hTailBound hMapAux4
  have hirr := (irrational_iff_ne_rational _).1 (by simpa using Nat.prime_three.irrational_sqrt)
  have hc : g 1 0 = 0 := by
    by_contra hc
    apply hirr (g 0 0 - 2 * g 0 1) (g 1 0) hc
    field_simp
    push_cast
    linarith
  have ha : g 0 0 = 0 := by
    by_contra ha
    apply hirr (2 * g 1 1 - g 1 0) (g 0 0) ha
    field_simp
    push_cast
    linarith
  rw [ha, hc] at hDetAux4
  simp at hDetAux4

private lemma modular_j_rho_eq_zero2 (hIndexJ : latticeJEqJ) : modularJ ellipticRho = 0 := by
  rw [← hIndexJ, latticeJ, latticeC4, PeriodPair.g₂, eisenstein_four_rho_eq_zero2]
  simp

private lemma jFunction_I (hF : jSurjectiveOrbits) (hIndexJ : latticeJEqJ) : modularJ UpperHalfPlane.I = 1728 := by
  have hC6 : latticeC6 UpperHalfPlane.I = 0 := by
    rw [latticeC6, PeriodPair.g₃, eisenstein_six_I_eq_zero2]
    simp
  by_cases hc₄ : latticeC4 UpperHalfPlane.I = 0
  · exfalso
    have h0 : modularJ ellipticRho = modularJ UpperHalfPlane.I := by
      rw [modular_j_rho_eq_zero2 hIndexJ, ← hIndexJ, latticeJ, hc₄]
      simp
    obtain ⟨g, hg⟩ := (hF.2 ellipticRho UpperHalfPlane.I).1 h0
    exact sl_smul_rho_ne_I g hg
  · rw [← hIndexJ, latticeJ, latticeDiscriminant, hC6]
    field_simp
    ring

theorem exists_noninteger_lattice_multiplier (hF : jSurjectiveOrbits) (hIndexJ : latticeJEqJ) (τ : ℍ)
    (hj : modularJ τ = 0 ∨ modularJ τ = 1728) :
    ∃ α : ℂ, (∀ ω ∈ (periodPairOf τ).lattice, α * ω ∈ (periodPairOf τ).lattice) ∧ ∀ n : ℤ, α ≠ n := by
  obtain ⟨τ₀, α, hTauHalf, hα, hNormPos8⟩ : ∃ τ₀ : ℍ, ∃ α : ℂ, modularJ τ₀ = modularJ τ ∧
      (∀ ω ∈ (periodPairOf τ₀).lattice, α * ω ∈ (periodPairOf τ₀).lattice) ∧ ∀ n : ℤ, α ≠ n := by
    rcases hj with h | h
    · refine ⟨ellipticRho, ellipticRho, by rw [modular_j_rho_eq_zero2 hIndexJ, h],
        rho_mul_mem_lattice, fun n hn => ?_⟩
      have hMapAux4 := congrArg Complex.im hn
      simp [coe_elliptic_rho] at hMapAux4
    · refine ⟨UpperHalfPlane.I, Complex.I, by rw [jFunction_I hF hIndexJ, h], I_mul_mem_lattice, fun n hn => ?_⟩
      simpa using congrArg Complex.im hn
  obtain ⟨g, rfl⟩ := (hF.2 τ₀ τ).1 hTauHalf
  refine ⟨α, fun ω hω => ?_, hNormPos8⟩
  rw [mem_lattice_sl_smul_iff] at hω ⊢
  rw [mul_left_comm]
  exact hα _ hω

end ArithmeticResults
