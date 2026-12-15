/- Reading edition
Combines Fricke expansions, Fricke invariance and Galois action to show Hecke transformed
polynomials of torsion modular functions have cyclotomic integral coefficients, giving a
Kronecker congruence.
-/

module
public import P.Consequences.F.FrickeHeckeProductCongruencePart2
public import P.Consequences.F.FrickeHeckePolynomialCongruencePart2
public import P.Consequences.K.KroneckerPolynomialModularActionPart2

@[expose] public section
namespace ArithmeticResults

open UpperHalfPlane
open scoped MatrixGroups

private theorem integral_qexp_of_fricke (hE : frickeIntegralExpansion) (k : Fin 3) (p : ℕ) [Fact p.Prime]
    {v : Fin 2 → ZMod p} (hWitness : v ≠ 0) :
    HasQExpansionIn p (cyclotomicIntegers p).toAddSubgroup fun τ => scaledFrickeFunction k p v τ := by
  obtain ⟨β, hβ, h⟩ := hE k p v hWitness
  exact ⟨p, β, hβ, h⟩

private theorem natCast_prime_ne_zero_mod {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (hLogHeight2 : l ≠ p) :
    (l : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact hLogHeight2 ((Nat.prime_dvd_prime_iff_eq Fact.out hl).1 h).symm

private theorem heckeMatrix_mulVec_ne_zero {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (hLogHeight2 : l ≠ p)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    ((heckeMatrix l none).map ((↑) : ℤ → ZMod p)).mulVec a ≠ 0 := by
  intro h
  apply ha
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [heckeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have hl' := natCast_prime_ne_zero_mod (p := p) hl hLogHeight2
  funext i
  fin_cases i
  · simpa [hl'] using h0
  · simpa using h1

private theorem hecke_linear_polynomial_integral (hE : frickeIntegralExpansion) (k : Fin 3) (p l : ℕ)
    [Fact p.Prime] (hl : l.Prime) (hLogHeight2 : l ≠ p) :
    HasCoeffQExpansionsIn p (cyclotomicIntegers p).toAddSubgroup fun τ =>
      MvPolynomial.X none - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) * MvPolynomial.C (scaledFrickeFunction k p
            (((heckeMatrix l none).map ((↑) : ℤ → ZMod p)).mulVec a) (heckeAction l none τ)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine (coeffwise_X _).sub2 (HasCoeffQExpansionsIn.sum2 _ fun a ha => ?_)
  have ha : a ≠ 0 := (Finset.mem_filter.1 ha).2
  exact HasCoeffQExpansionsIn.mul hp (fun x hx y hy => (cyclotomicIntegers p).mul_mem hx hy)
    (coeffwise_X _) (coeffwise_C ((integral_qexp_of_fricke hE k p
      (heckeMatrix_mulVec_ne_zero hl hLogHeight2 ha)).hecke_action_none hl.pos))

private theorem hecke_power_polynomial_integral (hE : frickeIntegralExpansion) (k : Fin 3) (p l : ℕ)
    [Fact p.Prime] (hl : l.Prime) (hLogHeight2 : l ≠ p) :
    HasCoeffQExpansionsIn p (cyclotomicIntegers p).toAddSubgroup fun τ =>
      MvPolynomial.X none ^ l - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) ^ l * MvPolynomial.C (scaledFrickeFunction k p ((l : ZMod p) • a) τ) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine ((coeffwise_X _).pow hp l).sub2 (HasCoeffQExpansionsIn.sum2 _ fun a ha => ?_)
  have ha : a ≠ 0 := (Finset.mem_filter.1 ha).2
  exact HasCoeffQExpansionsIn.mul hp (fun x hx y hy => (cyclotomicIntegers p).mul_mem hx hy)
    ((coeffwise_X _).pow hp l)
    (coeffwise_C (integral_qexp_of_fricke hE k p
      (smul_ne_zero (natCast_prime_ne_zero_mod hl hLogHeight2) ha)))

private theorem kronecker_polynomial_integral (hW : frickeInvariance) (hE : frickeIntegralExpansion) (hG : frickeGaloisAction)
    (k : Fin 3) (p l : ℕ) [Fact p.Prime] (hl : l.Prime) (hLogHeight2 : l ≠ p) :
    HasCoeffQExpansionsIn p (multipleSubgroup (cyclotomicIntegers p) l) fun τ => kroneckerPolynomial k p l τ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hI : ∀ x ∈ cyclotomicIntegers p, ∀ y ∈ multipleSubgroup (cyclotomicIntegers p) l,
      x * y ∈ multipleSubgroup (cyclotomicIntegers p) l := fun x hx y hy => mul_mem_scaledSubgroup hx hy
  have key := ((fricke_hecke_poly_congruence_mod_l hE hG k p l hl hLogHeight2).mul' hp hI
    (hecke_power_polynomial_integral hE k p l hl hLogHeight2)).add
    ((hecke_linear_polynomial_integral hE k p l hl hLogHeight2).mul hp hI
      (fricke_hecke_product_congruence hW hE hG k p l hl hLogHeight2))
  convert key using 2 with τ
  simp only [kroneckerPolynomial, Fintype.prod_option, scaledFrickeFunction]
  ring

theorem kronecker_congruence (hW : frickeInvariance) (hE : frickeIntegralExpansion) (hG : frickeGaloisAction) :
    kroneckerCongruence := by
  intro k p l _ hl hLogLePow2
  have hLogHeight2 : l ≠ p := by
    rintro rfl
    exact hLogLePow2 (dvd_mul_left l 6)
  refine ⟨kronecker_polynomial_smul_eq_rename hW k p l hl, fun m g => ?_⟩
  have hDetAux4 : (g.1.map ((↑) : ℤ → ZMod p)).det ≠ 0 := by
    rw [show (g.1.map ((↑) : ℤ → ZMod p)).det = 1 from
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g).2]
    exact one_ne_zero
  have hinj : Function.Injective
      (Option.map ((g.1.map ((↑) : ℤ → ZMod p)).mulVec ·)) :=
    Option.map_injective (Matrix.mulVec_injective_of_det_ne_zero hDetAux4)
  have h := (kronecker_polynomial_integral hW hE hG k p l hl hLogHeight2).rename hinj m
  obtain ⟨A, β, hβ, hExp⟩ := h
  refine ⟨A, β, fun n => hβ n, ?_⟩
  simpa only [kronecker_polynomial_smul_eq_rename hW k p l hl] using hExp

end ArithmeticResults
