/- Reading edition
Assuming integral and Galois compatible Fricke expansions, shows a Hecke transformed
polynomial in scaled Fricke functions differs from its l-th power version by q-expansions
with coefficients in l times cyclotomic integers.
-/

module
public import P.Consequences.Q.QExpansionFrobeniusCongruencePart2
public import P.Consequences.C.CoeffwiseIntegralExpansionAlgebraPart3
public import P.Consequences.C.ComplexAutomorphismsOfPrimeRootsPart3

@[expose] public section
namespace ArithmeticResults

open UpperHalfPlane

theorem fricke_hecke_poly_congruence_mod_l (hE : frickeIntegralExpansion) (hG : frickeGaloisAction) (k : Fin 3)
    (p l : ℕ) [Fact p.Prime] (hl : l.Prime) (hLogHeight2 : l ≠ p) :
    HasCoeffQExpansionsIn p (multipleSubgroup (cyclotomicIntegers p) l) fun τ =>
      (MvPolynomial.X none - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) * MvPolynomial.C (scaledFrickeFunction k p
            (((heckeMatrix l none).map ((↑) : ℤ → ZMod p)).mulVec a) (heckeAction l none τ))) -
        (MvPolynomial.X none - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) * MvPolynomial.C (scaledFrickeFunction k p a τ ^ l)) := by
  have hpPos2 : 0 < p := (Fact.out : p.Prime).pos
  have hLogAux5 : ((l : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hLogHeight2 ((Nat.prime_dvd_prime_iff_eq Fact.out hl).mp h).symm
  obtain ⟨σ, hσ⟩ := exists_aut_root_of_unity_pow p l ((Nat.coprime_primes hl Fact.out).mpr hLogHeight2)
  have hσ' : σ (rootOfUnity p) = rootOfUnity p ^ ((l : ZMod p)).val := by
    rw [hσ, ZMod.val_natCast]
    refine pow_eq_pow_mod l ?_
    rw [rootOfUnity, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  have hmul : ∀ a : Fin 2 → ZMod p,
      ((heckeMatrix l none).map ((↑) : ℤ → ZMod p)).mulVec a = ![(l : ZMod p) * a 0, a 1] := by
    intro a
    funext i
    fin_cases i <;> simp [heckeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have key : ∀ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
      HasQExpansionIn p (multipleSubgroup (cyclotomicIntegers p) l) fun τ =>
        scaledFrickeFunction k p a τ ^ l -
          scaledFrickeFunction k p ![(l : ZMod p) * a 0, a 1] (heckeAction l none τ) := by
    intro a ha
    have ha : a ≠ 0 := (Finset.mem_filter.mp ha).2
    have ha' : ![(l : ZMod p) * a 0, a 1] ≠ 0 := by
      intro h
      apply ha
      funext i
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
      fin_cases i
      · exact (mul_eq_zero.mp h0).resolve_left hLogAux5
      · exact h1
    obtain ⟨β, hβ, hf⟩ := hE k p a ha
    obtain ⟨β', -, hf'⟩ := hE k p _ ha'
    have hββ' : (fun n => σ (β n)) = β' :=
      funext (hG k p a (l : ZMod p) σ β β' ha hLogAux5 hσ' hf hf')
    exact HasQExpansionIn.pow_sub_twist_of_shifted_qexp p l hl hσ hβ hf (hββ' ▸ hf')
  have H : HasCoeffQExpansionsIn p (multipleSubgroup (cyclotomicIntegers p) l) fun τ =>
      ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
        MvPolynomial.X (some a) * MvPolynomial.C (scaledFrickeFunction k p a τ ^ l -
          scaledFrickeFunction k p ![(l : ZMod p) * a 0, a 1] (heckeAction l none τ)) :=
    HasCoeffQExpansionsIn.sum2 _ fun a ha => HasCoeffQExpansionsIn.mul hpPos2
      (fun _ hx _ hy => mul_mem_scaledSubgroup hx hy) (coeffwise_X _)
      (coeffwise_C (key a ha))
  convert H using 1
  funext τ
  simp only [hmul, map_sub, mul_sub, Finset.sum_sub_distrib]
  ring

end ArithmeticResults
