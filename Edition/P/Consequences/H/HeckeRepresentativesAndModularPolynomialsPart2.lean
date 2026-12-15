/- Reading edition
Identifies the Hecke representative triples with the divisor-antidiagonal version, then
derives prime and nonsquare diagonal modular polynomials, integrality of j at nonsquare
fixed points, and Hecke orbit height sum bounds.
-/

module

public import P.Consequences.M.ModularPolynomialAndOrbitHeightStatementsPart2
public import P.AdditionalResults.P.PrimeDiagonalModularPolynomialCongruence
public import P.AdditionalResults.H.HeckeOrbitHeightSumBound

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane ModularForm

theorem j_eq_modular_j : modularJ = jInvariant := rfl

theorem heckeRepresentatives_eq_divisorsAntidiagonal {m : ℕ} (hm : 0 < m) :
    heckeRepresentatives m = ModularInvariant.heckeReps m := by
  ext x
  rw [ModularInvariant.mem_heckeReps_iff]
  simp only [heckeRepresentatives, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨h1, hm.ne', h2⟩
  · rintro ⟨h1, -, h2⟩
    have ha : 0 < x.1 := Nat.pos_of_ne_zero fun h ↦ by rw [h, zero_mul] at h1; omega
    have hd : 0 < x.2.2 := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at h1; omega
    have h3 : x.1 ≤ x.1 * x.2.2 := Nat.le_mul_of_pos_right x.1 hd
    have h4 : x.2.2 ≤ x.1 * x.2.2 := Nat.le_mul_of_pos_left x.2.2 ha
    exact ⟨⟨by omega, by omega, by omega⟩, h1, h2⟩

theorem heckePoint_eq_smul {m : ℕ} (hm : 0 < m) {τ : ℍ} {pt : ℕ × ℕ × ℕ → ℍ}
    (hPointValues : ∀ x ∈ heckeRepresentatives m, (pt x : ℂ) = (x.1 * τ + x.2.1) / x.2.2) :
    ∀ x ∈ ModularInvariant.heckeReps m, pt x = ModularInvariant.heckeAct x τ := by
  intro x hx
  apply UpperHalfPlane.ext
  rw [ModularInvariant.coe_heckeAct hx, hPointValues x (by rwa [heckeRepresentatives_eq_divisorsAntidiagonal hm])]

theorem prime_diagonal_modular_polynomial : PrimeDiagonalModularPolynomial := by
  intro l hl
  refine ⟨ModularInvariant.diagonalModularPoly l,
    ModularInvariant.natDegree_diagonalModularPoly_prime hl,
    ModularInvariant.leadingCoeff_diagonalModularPoly_prime hl,
    ModularInvariant.diagonalModularPoly_mod_prime hl, ?_⟩
  intro τ pt hPointValues
  rw [heckeRepresentatives_eq_divisorsAntidiagonal hl.pos, j_eq_modular_j, ModularInvariant.eval_diagonalModularPoly]
  exact Finset.prod_congr rfl fun x hx ↦ by rw [heckePoint_eq_smul hl.pos hPointValues x hx]

theorem nonsquare_diagonal_modular_polynomial : NonsquareDiagonalModularPolynomial := by
  intro m hm hsq
  refine ⟨ModularInvariant.diagonalModularPoly m,
    ModularInvariant.isUnit_leadingCoeff_of_nonsquare hm hsq, ?_⟩
  intro τ pt hPointValues
  rw [heckeRepresentatives_eq_divisorsAntidiagonal hm, j_eq_modular_j, ModularInvariant.eval_diagonalModularPoly]
  exact Finset.prod_congr rfl fun x hx ↦ by rw [heckePoint_eq_smul hm hPointValues x hx]

theorem nonsquare_fixed_point_j_integral : NonsquareFixedPointJIntegrality :=
  fun A hA τ hτ ↦ ModularInvariant.isIntegral_j_of_nonsquare_fixed A hA τ hτ

theorem hecke_orbit_height_sum_bound : HeckeOrbitHeightSumBound := by
  intro m hm τ hτ hτ2 pt hPointValues
  rw [heckeRepresentatives_eq_divisorsAntidiagonal hm]
  calc ∑ x ∈ ModularInvariant.heckeReps m, ArithmeticResults.orbitHeight (pt x)
      = ∑ x ∈ ModularInvariant.heckeReps m,
          ModularInvariant.orbitHeight (ModularInvariant.heckeAct x τ) :=
        Finset.sum_congr rfl fun x hx ↦ by rw [heckePoint_eq_smul hm hPointValues x hx]; rfl
    _ ≤ 10 ^ 4 * ArithmeticFunction.sigma 1 m * Real.log (2 * m) :=
        ModularInvariant.sum_orbitHeight_heckeAct_le hm hτ hτ2

end ArithmeticResults
