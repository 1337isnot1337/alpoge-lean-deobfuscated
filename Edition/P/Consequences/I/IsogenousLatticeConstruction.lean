/- Reading edition
Constructs from a unimodular integer matrix and prime p a superlattice of index p with
explicit coset description, and relates the imaginary part of the new period ratio by a
Möbius formula.
-/

module
public import P.Consequences.I.IsogenyEstimateStatements

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.IsogenyEstimate

open Complex

namespace IsogenousLatticeExists

lemma int_coeffs_eq_zero (Λ : PeriodPair) {a b : ℤ} (h : (a : ℂ) * Λ.ω₁ + b * Λ.ω₂ = 0) :
    a = 0 ∧ b = 0 := by
  have := LinearIndependent.pair_iff.mp Λ.indep (a : ℝ) (b : ℝ) (by simpa [Complex.real_smul] using h)
  exact_mod_cast this

lemma linear_independent_isogenous_basis (Λ : PeriodPair) {p : ℕ} (hp : p ≠ 0) {originData ν₁ α β : ℤ}
    (hDetAux4 : originData * β - ν₁ * α = 1) :
    LinearIndependent ℝ ![(originData * Λ.ω₁ + ν₁ * Λ.ω₂) / p, α * Λ.ω₁ + β * Λ.ω₂] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have hpAux3 : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have hDetReal : (originData : ℝ) * β - ν₁ * α = 1 := by exact_mod_cast hDetAux4
  obtain ⟨h₁, h₂⟩ := LinearIndependent.pair_iff.mp Λ.indep (s / p * originData + t * α)
    (s / p * ν₁ + t * β) (by
      simp only [Complex.real_smul] at hst ⊢
      push_cast
      linear_combination hst)
  have hs : s / p = 0 := by linear_combination β * h₁ - α * h₂ - s / p * hDetReal
  refine ⟨by simpa [hpAux3] using hs, ?_⟩
  linear_combination originData * h₂ - ν₁ * h₁ - t * hDetReal

lemma isogenous_lattice_mem_iff (Λ : PeriodPair) {p : ℕ} (hp : 0 < p) {originData ν₁ α β : ℤ}
    (hDetAux4 : originData * β - ν₁ * α = 1) {u : ℂ} (hu : (p : ℂ) * u = originData * Λ.ω₁ + ν₁ * Λ.ω₂) (w : ℂ) :
    (∃ m n : ℤ, m * u + n * (α * Λ.ω₁ + β * Λ.ω₂) = w) ↔
      ∃ k < p, w - k * u ∈ Λ.lattice := by
  constructor
  · rintro ⟨m, n, rfl⟩
    have h₀ : 0 ≤ m % p := Int.emod_nonneg m (by omega)
    have h₁ : m % p < p := Int.emod_lt_of_pos m (by omega)
    have hm : m = m % p + p * (m / p) := by rw [Int.emod_def]; ring
    generalize m % p = r at h₀ h₁ hm
    generalize m / p = q at hm
    refine ⟨r.toNat, by omega, PeriodPair.mem_lattice.mpr ⟨q * originData + n * α, q * ν₁ + n * β, ?_⟩⟩
    have hr : ((r.toNat : ℕ) : ℂ) = r := by exact_mod_cast Int.toNat_of_nonneg h₀
    have hMeas : (m : ℂ) = r + p * q := by exact_mod_cast hm
    rw [hr]
    push_cast
    linear_combination (-(q : ℂ)) * hu - u * hMeas
  · rintro ⟨k, -, hmem⟩
    obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hmem
    have hDetEq : (originData : ℂ) * β - ν₁ * α = 1 := by exact_mod_cast hDetAux4
    refine ⟨k + p * (a * β - b * α), b * originData - a * ν₁, ?_⟩
    push_cast
    linear_combination (a * β - b * α : ℂ) * hu + (originData * β - ν₁ * α : ℂ) * hab +
      (w - k * u) * hDetEq

lemma coset_index_unique (Λ : PeriodPair) {p : ℕ} {originData ν₁ α β : ℤ}
    (hDetAux4 : originData * β - ν₁ * α = 1) {u : ℂ} (hu : (p : ℂ) * u = originData * Λ.ω₁ + ν₁ * Λ.ω₂)
    {k k' : ℕ} (hk : k < p) (hk' : k' < p) (hmem : ((k : ℂ) - k') * u ∈ Λ.lattice) : k = k' := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hmem
  obtain ⟨ha, hb⟩ := int_coeffs_eq_zero Λ (a := p * a - ((k : ℤ) - k') * originData)
    (b := p * b - ((k : ℤ) - k') * ν₁) (by
      push_cast
      linear_combination (p : ℂ) * hab + ((k : ℂ) - k') * hu)
  have hdvd : (p : ℤ) ∣ (k : ℤ) - k' :=
    ⟨a * β - b * α, by linear_combination (-β) * ha + α * hb - ((k : ℤ) - k') * hDetAux4⟩
  have habs : |(k : ℤ) - k'| < p := by rw [abs_lt]; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hdvd habs
  omega

lemma im_mobius_transform (τ : ℂ) {originData ν₁ α β : ℤ} (hDetAux4 : originData * β - ν₁ * α = 1)
    (hD : (originData : ℂ) + ν₁ * τ ≠ 0) :
    (((α : ℂ) + β * τ) / (originData + ν₁ * τ)).im = τ.im / normSq ((originData : ℂ) + ν₁ * τ) := by
  have hN : normSq ((originData : ℂ) + ν₁ * τ) ≠ 0 := normSq_eq_zero.not.mpr hD
  have hDetReal : (originData : ℝ) * β - ν₁ * α = 1 := by exact_mod_cast hDetAux4
  rw [div_im]
  simp only [add_re, add_im, mul_re, mul_im, intCast_re, intCast_im, zero_mul, sub_zero,
    add_zero, zero_add]
  field_simp
  linear_combination τ.im * hDetReal

end IsogenousLatticeExists

open IsogenousLatticeExists in
theorem isogenous_lattice_exists_holds : IsogenousLatticeExists := by
  intro Λ p originData ν₁ α β hp hDetAux4
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  set u : ℂ := (originData * Λ.ω₁ + ν₁ * Λ.ω₂) / p with huDef
  have hu : (p : ℂ) * u = originData * Λ.ω₁ + ν₁ * Λ.ω₂ := by rw [huDef]; field_simp
  refine ⟨⟨u, α * Λ.ω₁ + β * Λ.ω₂, linear_independent_isogenous_basis Λ hp.ne_zero hDetAux4⟩, rfl, rfl,
    fun w => ?_, fun k hk k' hk' h => coset_index_unique Λ hDetAux4 hu hk hk' h, ?_⟩
  · rw [PeriodPair.mem_lattice]
    exact isogenous_lattice_mem_iff Λ hp.pos hDetAux4 hu w
  · have hω₁ : Λ.ω₁ ≠ 0 := by simpa using Λ.indep.ne_zero 0
    set τ := Λ.ω₂ / Λ.ω₁ with hτ
    have hD : (originData : ℂ) + ν₁ * τ ≠ 0 := by
      intro h0
      have h' : (originData : ℂ) * Λ.ω₁ + ν₁ * Λ.ω₂ = 0 := by
        rw [hτ] at h0
        field_simp at h0
        linear_combination h0
      obtain ⟨h₀, h₁⟩ := int_coeffs_eq_zero Λ h'
      simp [h₀, h₁] at hDetAux4
    have hDivBound : (α * Λ.ω₁ + β * Λ.ω₂) / u = (p : ℝ) * (((α : ℂ) + β * τ) / (originData + ν₁ * τ)) := by
      rw [huDef, hτ]
      rw [hτ] at hD
      push_cast
      field_simp
    have hN : 0 < normSq ((originData : ℂ) + ν₁ * τ) := normSq_pos.mpr hD
    change |((α * Λ.ω₁ + β * Λ.ω₂) / u).im| * ‖(originData : ℂ) + ν₁ * τ‖ ^ 2 = p * |τ.im|
    rw [hDivBound, im_ofReal_mul, im_mobius_transform τ hDetAux4 hD, Complex.sq_norm, abs_mul, abs_div,
      abs_of_pos hN, Nat.abs_cast]
    field_simp

end ArithmeticResults.EllipticTorsionTheory.IsogenyEstimate
