/- Reading edition
Combines Fricke invariance, integral expansions and Galois compatibility to establish a
coefficientwise congruence modulo l for the product over translated Hecke arguments at
distinct primes p and l.
-/

module
public import P.Consequences.T.TranslatedProductFrobeniusCongruencePart2
public import P.Consequences.F.FrickeFunctionHeckeCosetPermutationPart3
public import P.Consequences.C.ComplexAutomorphismsOfPrimeRootsPart3
public import P.Consequences.Q.QExpansionShiftAltPredicatePart2

@[expose] public section
namespace ArithmeticResults

open UpperHalfPlane

private lemma root_of_unity_pow_eq_std_add_char (p : ℕ) [NeZero p] (n : ℕ) :
    rootOfUnity p ^ n = ZMod.stdAddChar (n : ZMod p) := by
  rw [rootOfUnity, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]

private lemma prime_cast_ne_zero_of_ne {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (hLogHeight2 : l ≠ p) :
    (l : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => hLogHeight2 ((Nat.prime_dvd_prime_iff_eq Fact.out hl).mp h).symm

private lemma scale_second_coord_ne_zero {p : ℕ} [Fact p.Prime] {u : ZMod p} (hu : u ≠ 0)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) : ![a 0, u * a 1] ≠ 0 := by
  intro h
  apply ha
  have h0 : a 0 = 0 := by simpa using congrFun h 0
  have h1 : a 1 = 0 := by simpa [hu] using congrFun h 1
  funext i
  fin_cases i <;> simp [h0, h1]

theorem fricke_hecke_product_congruence (hW : frickeInvariance) (hE : frickeIntegralExpansion)
    (hG : frickeGaloisAction) (k : Fin 3) (p l : ℕ) [Fact p.Prime] (hl : l.Prime) (hLogHeight2 : l ≠ p) :
    HasCoeffQExpansionsIn p (multipleSubgroup (cyclotomicIntegers p) l) fun τ =>
      ∏ b : Fin l, (MvPolynomial.X none -
        ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) * MvPolynomial.C (scaledFrickeFunction k p
            (((heckeMatrix l (some b)).map ((↑) : ℤ → ZMod p)).mulVec a) (heckeAction l (some b) τ))) -
        (MvPolynomial.X none ^ l - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) ^ l * MvPolynomial.C (scaledFrickeFunction k p ((l : ZMod p) • a) τ)) := by
  classical
  have hu : (l : ZMod p) ≠ 0 := prime_cast_ne_zero_of_ne hl hLogHeight2
  obtain ⟨e, he⟩ := frickeFunction_heckeAction_perm hW k p l hl hLogHeight2
  obtain ⟨σ, hσ⟩ := exists_aut_root_of_unity_pow p l
    ((Nat.coprime_primes hl Fact.out).mpr hLogHeight2)
  have hσ' : σ (rootOfUnity p) = rootOfUnity p ^ (l : ZMod p).val := by
    rw [hσ, root_of_unity_pow_eq_std_add_char, root_of_unity_pow_eq_std_add_char, ZMod.natCast_zmod_val]
  have hex : ∀ a : Fin 2 → ZMod p, ∃ β : ℕ → ℂ, a ≠ 0 → (∀ n, β n ∈ cyclotomicIntegers p) ∧
      HasShiftedQExpansion p p (scaledFrickeFunction k p ![a 0, (l : ZMod p) * a 1]) β := by
    intro a
    by_cases ha : a = 0
    · exact ⟨0, fun h => (h ha).elim⟩
    · obtain ⟨β, hβ, hRecovery⟩ := hE k p _ (scale_second_coord_ne_zero hu ha)
      exact ⟨β, fun _ => ⟨hβ, hRecovery⟩⟩
  choose c hc using hex
  have hLamBound2 : 1 ≤ l := hl.one_lt.le
  have hA : p + (l - 1) * p = l * p := by
    have hl' : l = l - 1 + 1 := by omega
    conv_rhs => rw [hl']
    ring
  let c' : (Fin 2 → ZMod p) → ℕ → ℂ := fun a n =>
    if (l - 1) * p ≤ n then c a (n - (l - 1) * p) else 0
  have hc' : ∀ a ∈ (Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0)),
      ∀ n, c' a n ∈ cyclotomicIntegers p := by
    intro a ha n
    have ha' : a ≠ 0 := (Finset.mem_filter.mp ha).2
    simp only [c']
    split_ifs
    · exact (hc a ha').1 _
    · exact (cyclotomicIntegers p).zero_mem
  have hF : ∀ a ∈ (Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0)),
      HasShiftedQExpansion p (l * p) (scaledFrickeFunction k p ![a 0, (l : ZMod p) * a 1]) (c' a) := by
    intro a ha
    have h := ((hc a (Finset.mem_filter.mp ha).2).2).shift13 ((l - 1) * p)
    rwa [hA] at h
  have hH : ∀ a ∈ (Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0)),
      HasShiftedQExpansion p (l * p) (scaledFrickeFunction k p ((l : ZMod p) • a))
      fun n => σ (c' a n) := by
    intro a ha
    have ha' : a ≠ 0 := (Finset.mem_filter.mp ha).2
    obtain ⟨β, -, hRecovery⟩ := hE k p ((l : ZMod p) • a) (smul_ne_zero hu ha')
    have thetaLevel : ![(l : ZMod p) * ![a 0, (l : ZMod p) * a 1] 0, ![a 0, (l : ZMod p) * a 1] 1] =
        (l : ZMod p) • a := by
      funext i
      fin_cases i <;> simp
    have hGalois2 := hG k p ![a 0, (l : ZMod p) * a 1] (l : ZMod p) σ (c a) β
      (scale_second_coord_ne_zero hu ha') hu hσ' (hc a ha').2 (by rw [thetaLevel]; exact hRecovery)
    have h0 : HasShiftedQExpansion p p (scaledFrickeFunction k p ((l : ZMod p) • a)) fun n => σ (c a n) := by
      simp only [hGalois2]
      exact hRecovery
    have h := h0.shift13 ((l - 1) * p)
    rw [hA] at h
    convert h using 2 with n
    simp only [c']
    split_ifs <;> simp
  have key := prod_translates_frobenius_congruence p l hl hσ _ hc' hF hH
  convert key using 3 with τ
  refine Fintype.prod_equiv e _ _ fun b => ?_
  refine congrArg (HSub.hSub _) (Finset.sum_congr rfl fun a _ => ?_)
  simp only [scaledFrickeFunction, he]

end ArithmeticResults
