/- Reading edition
Proves that a prime lying over a principal prime in an integral extension of a factorial
ring is height one, hence in the integrally closed Noetherian coordinate ring a single
element locally generates it.
-/

module
public import P.AbelianHeights.J.JacobianMinorIngredients
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.UniqueFactorizationDomain.Ideal
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.primeAvoidsJacobianMinor

open MvPolynomial IsLocalRing

private lemma prime_eq_of_le_over_prime_element {R S : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CommRing S] [IsDomain S] [Algebra R S] [Algebra.IsIntegral R S] {P : Ideal S} {f : R} (hf : Prime f)
    (hP : P.under R = Ideal.span {f}) (Q : Ideal S) (hQ : Q.IsPrime) (hQNeBot5 : Q ≠ ⊥) (hQP : Q ≤ P) :
    Q = P := by
  have hUnderNe : Q.under R ≠ ⊥ := fun h => hQNeBot5 (Ideal.eq_bot_of_under_eq_bot h)
  have hUnderPrime : (Q.under R).IsPrime := Ideal.comap_isPrime _ Q
  obtain ⟨p, hpQ, hp⟩ := hUnderPrime.exists_mem_prime_of_ne_bot hUnderNe
  have hpP : p ∈ Ideal.span {f} := hP ▸ Ideal.comap_mono hQP hpQ
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hpP
  have hcu : IsUnit c := (hp.irreducible.isUnit_or_isUnit hc).resolve_left hf.not_unit
  have hFMem : f ∈ Q.under R := by
    have hfp : f = p * ↑hcu.unit⁻¹ := by rw [hc, mul_assoc, IsUnit.mul_val_inv, mul_one]
    rw [hfp]
    exact Ideal.mul_mem_right _ _ hpQ
  have heq : Q.under R = P.under R := by
    refine le_antisymm (Ideal.comap_mono hQP) ?_
    rw [hP]
    exact (Ideal.span_singleton_le_iff_mem _).mpr hFMem
  by_contra hne'
  obtain ⟨x, hxP, hxQ⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hQP hne')
  exact (Ideal.under_lt_under_of_integral_mem_sdiff hQP ⟨hxP, hxQ⟩
    (Algebra.IsIntegral.isIntegral x)).ne heq

private lemma exists_local_uniformizer_of_height_one {S : Type*} [CommRing S] [IsDomain S] [IsNoetherianRing S]
    [IsIntegrallyClosed S] (P : Ideal S) [P.IsPrime] (hP0 : P ≠ ⊥)
    (hdim : ∀ Q : Ideal S, Q.IsPrime → Q ≠ ⊥ → Q ≤ P → Q = P) :
    ∃ x ∈ P, ∀ a ∈ P, ∃ s ∉ P, ∃ b, s * a = b * x := by
  let L := Localization.AtPrime P
  have hM := P.primeCompl_le_nonZeroDivisors
  haveI : IsDomain L := IsLocalization.isDomain_localization hM
  haveI : IsNoetherianRing L := IsLocalization.isNoetherianRing P.primeCompl L inferInstance
  haveI : IsIntegrallyClosed L := isIntegrallyClosed_of_isLocalization L P.primeCompl hM
  have hinj : Function.Injective (algebraMap S L) := IsLocalization.injective L hM
  have hmem : ∀ x, algebraMap S L x ∈ maximalIdeal L ↔ x ∈ P :=
    fun x => IsLocalization.AtPrime.to_map_mem_maximal_iff L P x
  have hMaxNe : maximalIdeal L ≠ ⊥ := by
    intro h
    obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
    have hx := (hmem x).mpr hxP
    rw [h, Ideal.mem_bot, ← map_zero (algebraMap S L)] at hx
    exact hx0 (hinj hx)
  have hNotField : ¬ IsField L := fun h => hMaxNe (isField_iff_maximalIdeal_eq.mp h)
  have huniq : ∃! Q : Ideal L, Q ≠ ⊥ ∧ Q.IsPrime := by
    refine ⟨maximalIdeal L, ⟨hMaxNe, inferInstance⟩, fun Q hQ' => ?_⟩
    obtain ⟨hQNeBot5, hQ⟩ := hQ'
    have hUnderPrime2 : (Q.under S).IsPrime := Ideal.comap_isPrime _ Q
    have hUnderLe : Q.under S ≤ P := fun x hx => (hmem x).mp (le_maximalIdeal hQ.ne_top hx)
    have hUnderNeBot : Q.under S ≠ ⊥ := by
      intro h
      apply hQNeBot5
      rw [← IsLocalization.map_under P.primeCompl L Q, h, Ideal.map_bot]
    rw [← IsLocalization.map_under P.primeCompl L Q, hdim _ hUnderPrime2 hUnderNeBot hUnderLe,
      IsLocalization.AtPrime.map_eq_maximalIdeal]
  have hprinc : (maximalIdeal L).IsPrincipal :=
    ((IsDiscreteValuationRing.TFAE L hNotField).out 4 5).mp
      (⟨inferInstance, huniq⟩ : IsIntegrallyClosed L ∧ ∃! Q : Ideal L, Q ≠ ⊥ ∧ Q.IsPrime)
  obtain ⟨w, hw⟩ := hprinc.principal
  obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.mk'_surjective P.primeCompl w
  dsimp only at hxs
  have hx : algebraMap S L x = w * algebraMap S L s := by rw [← hxs, IsLocalization.mk'_spec]
  refine ⟨x, (hmem x).mp ?_, fun a ha => ?_⟩
  · rw [hx, hw]
    exact Ideal.mul_mem_right _ _ (Submodule.mem_span_singleton_self w)
  · have hAMem := (hmem a).mpr ha
    rw [hw] at hAMem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hAMem
    obtain ⟨⟨b, u⟩, hbu⟩ := IsLocalization.mk'_surjective P.primeCompl c
    dsimp only at hbu
    have hb : algebraMap S L b = c * algebraMap S L u := by rw [← hbu, IsLocalization.mk'_spec]
    rw [smul_eq_mul] at hc
    refine ⟨s * u, P.primeCompl.mul_mem s.2 u.2, b, hinj ?_⟩
    rw [map_mul, map_mul, map_mul, ← hc, hb, hx]
    ring

public theorem local_uniformizer_exists : LocalUniformizerExists := by
  intro K κ σ _ _ _ _ z t q f hind hint hic hq hQAux hf hqf
  let g : κ → Specialization12.rationalAdjoin z := fun k => ⟨z k, Algebra.subset_adjoin ⟨k, rfl⟩⟩
  let φ : MvPolynomial κ ℚ →ₐ[ℚ] Specialization12.rationalAdjoin z := aeval g
  have hφ : ∀ p, (φ p : K) = aeval z p := fun p => by
    have hc : (Specialization12.rationalAdjoin z).val.comp φ = aeval z :=
      MvPolynomial.algHom_ext fun k => by simp [φ, g]
    exact congrArg (fun F : MvPolynomial κ ℚ →ₐ[ℚ] K => F p) hc
  have hsurj : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    have hy' : y ∈ (aeval (R := ℚ) z).range := by rw [MvPolynomial.aeval_range]; exact hy
    obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).mp hy'
    exact ⟨p, Subtype.ext (hφ p)⟩
  have hKerEq : RingHom.ker φ = RingHom.ker (aeval (R := ℚ) z) := by
    ext p
    simp only [RingHom.mem_ker]
    constructor <;> intro h
    · rw [← hφ, h]; rfl
    · exact Subtype.ext (by rw [hφ, h]; rfl)
  haveI := hic
  haveI : IsNoetherianRing (Specialization12.rationalAdjoin z) :=
    isNoetherianRing_of_surjective (MvPolynomial κ ℚ) _ φ.toRingHom hsurj
  let P : Ideal (Specialization12.rationalAdjoin z) := q.map φ
  haveI hPp : P.IsPrime := Ideal.map_isPrime_of_surjective hsurj (hKerEq ▸ hQAux)
  have hcomap : P.comap φ = q := by
    rw [Ideal.comap_map_of_surjective' φ hsurj, hKerEq, sup_eq_left.mpr hQAux]
  letI : Algebra (MvPolynomial σ ℚ) (Specialization12.rationalAdjoin z) := (φ.comp (rename t)).toRingHom.toAlgebra
  have halg : ∀ x, algebraMap (MvPolynomial σ ℚ) (Specialization12.rationalAdjoin z) x = φ (rename t x) := fun _ => rfl
  have hAlgMapEq : ∀ x, (algebraMap (MvPolynomial σ ℚ) (Specialization12.rationalAdjoin z) x : K) = aeval (z ∘ t) x :=
    fun x => by rw [halg, hφ, aeval_rename]
  have hgen : ∀ k, IsIntegral (MvPolynomial σ ℚ) (g k) := by
    intro k
    obtain ⟨p, hPMonic, hp⟩ := hint k
    let e := hind.aevalEquiv
    refine ⟨p.map (e.symm : Specialization12.rationalAdjoin (z ∘ t) →+* MvPolynomial σ ℚ), hPMonic.map _, ?_⟩
    apply Subtype.val_injective
    change ((Specialization12.rationalAdjoin z).val : Specialization12.rationalAdjoin z →+* K) (Polynomial.eval₂ _ _ _) =
      ((Specialization12.rationalAdjoin z).val : Specialization12.rationalAdjoin z →+* K) 0
    rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, map_zero]
    have h1 : (((Specialization12.rationalAdjoin z).val : Specialization12.rationalAdjoin z →+* K).comp
        (algebraMap (MvPolynomial σ ℚ) (Specialization12.rationalAdjoin z))).comp
        (e.symm : Specialization12.rationalAdjoin (z ∘ t) →+* MvPolynomial σ ℚ) =
        algebraMap (Specialization12.rationalAdjoin (z ∘ t)) K := by
      refine RingHom.ext fun b => ?_
      show (algebraMap (MvPolynomial σ ℚ) (Specialization12.rationalAdjoin z) (e.symm b) : K) = (b : K)
      rw [hAlgMapEq, ← hind.algebraMap_aevalEquiv, AlgEquiv.apply_symm_apply]
      rfl
    rw [h1]
    exact hp
  haveI : Algebra.IsIntegral (MvPolynomial σ ℚ) (Specialization12.rationalAdjoin z) := ⟨fun y => by
    obtain ⟨p, rfl⟩ := hsurj y
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [show φ (C a) = algebraMap (MvPolynomial σ ℚ) (Specialization12.rationalAdjoin z) (C a) by rw [halg, rename_C]]
      exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p k hp =>
      rw [map_mul, show φ (X k) = g k from aeval_X _ _]
      exact hp.mul (hgen k)⟩
  have hUnderSpan : P.under (MvPolynomial σ ℚ) = Ideal.span {f} := by
    rw [← hqf]
    ext x
    change φ (rename t x) ∈ P ↔ rename t x ∈ q
    rw [← Ideal.mem_comap, hcomap]
  have hP0 : P ≠ ⊥ := by
    intro h
    have hfP : algebraMap (MvPolynomial σ ℚ) (Specialization12.rationalAdjoin z) f ∈ P := by
      have hfu : f ∈ P.under (MvPolynomial σ ℚ) := hUnderSpan ▸ Ideal.mem_span_singleton_self f
      exact hfu
    rw [h, Ideal.mem_bot] at hfP
    have h0 : aeval (z ∘ t) f = 0 := by rw [← hAlgMapEq, hfP]; rfl
    exact hf.ne_zero (algebraicIndependent_iff_injective_aeval.mp hind (h0.trans (map_zero _).symm))
  obtain ⟨x, hxP, hXSpec⟩ := exists_local_uniformizer_of_height_one P hP0 (prime_eq_of_le_over_prime_element hf hUnderSpan)
  obtain ⟨π, rfl⟩ := hsurj x
  refine ⟨π, ?_, fun a ha => ?_⟩
  · rw [← hcomap]; exact hxP
  · obtain ⟨s, hs, b, hBEq⟩ := hXSpec (φ a) (Ideal.mem_map_of_mem φ ha)
    obtain ⟨s', rfl⟩ := hsurj s
    obtain ⟨b', rfl⟩ := hsurj b
    refine ⟨s', fun h => hs (Ideal.mem_map_of_mem φ h), b', ?_⟩
    rw [← hKerEq, RingHom.mem_ker, map_sub, map_mul, map_mul, hBEq, sub_self]

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.primeAvoidsJacobianMinor
