/- Reading edition
Extends subfield automorphisms to the complex numbers and realizes every coprime power of
a chosen prime-order root of unity by such an automorphism.
-/

module
public import P.Consequences.Q.QSeriesSectionsAndFrickeScalingPart2

@[expose] public section
namespace ArithmeticResults

open IntermediateField

private theorem exists_complex_automorphism_extension {K : Type} [Field K] [Algebra K ℂ] (s : K ≃+* K) :
    ∃ σ : ℂ ≃+* ℂ, ∀ a : K, σ (algebraMap K ℂ a) = algebraMap K ℂ (s a) := by
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis K ℂ
  set F := adjoin K (Set.range ((↑) : B → ℂ))
  let e := hB.1.aevalEquivField
  let t : F ≃+* F := e.symm.toRingEquiv.trans
    ((IsFractionRing.ringEquivOfRingEquiv (MvPolynomial.mapEquiv B s)).trans e.toRingEquiv)
  have := hB.isAlgebraic_field
  have : IsAlgClosure F ℂ := IsAlgClosure.mk Complex.isAlgClosed inferInstance
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ t, fun a => ?_⟩
  have hc : ∀ b : K, algebraMap K ℂ b =
      algebraMap F ℂ (e (algebraMap _ (FractionRing (MvPolynomial B K))
        (MvPolynomial.C b : MvPolynomial B K))) := by
    intro b
    simp [e, hB.1.aevalEquivField_algebraMap_apply_coe]
  rw [hc, IsAlgClosure.equivOfEquiv_algebraMap, hc]
  congr 1
  simp [t]

theorem exists_aut_root_of_unity_pow (p l : ℕ) [Fact p.Prime] (hl : l.Coprime p) :
    ∃ σ : ℂ ≃+* ℂ, σ (rootOfUnity p) = rootOfUnity p ^ l := by
  have hp : p.Prime := Fact.out
  have hζ : IsPrimitiveRoot (rootOfUnity p) p := by
    have h := ZMod.stdAddChar_coe (N := p) 1
    simp only [Int.cast_one, mul_one] at h
    rw [rootOfUnity, h]
    exact Complex.isPrimitiveRoot_exp p hp.ne_zero
  set ζ := rootOfUnity p
  set E := ℚ⟮ζ⟯
  have : IsCyclotomicExtension {p} ℚ E := by
    change IsCyclotomicExtension {p} ℚ E.toSubalgebra
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic
      (IsIntegral.tower_top (A := ℚ) (hζ.isIntegral hp.pos)).isAlgebraic]
    exact hζ.adjoin_isCyclotomicExtension ℚ
  set zetaE : E := ⟨ζ, mem_adjoin_simple_self ℚ ζ⟩
  have hZetaPrimitive : IsPrimitiveRoot zetaE p := by
    rwa [← IsPrimitiveRoot.coe_submonoidClass_iff]
  have hZetaPowPrimitive : IsPrimitiveRoot (zetaE ^ l) p := hZetaPrimitive.pow_of_coprime l hl
  have hirr := Polynomial.cyclotomic.irreducible_rat hp.pos
  let f : E ≃ₐ[ℚ] E := (hZetaPrimitive.powerBasis ℚ).equivOfMinpoly (hZetaPowPrimitive.powerBasis ℚ) (by
    rw [IsPrimitiveRoot.powerBasis_gen, IsPrimitiveRoot.powerBasis_gen,
      ← hZetaPrimitive.minpoly_eq_cyclotomic_of_irreducible hirr,
      ← hZetaPowPrimitive.minpoly_eq_cyclotomic_of_irreducible hirr])
  have hf : f zetaE = zetaE ^ l := by
    have := (hZetaPrimitive.powerBasis ℚ).equivOfMinpoly_gen (hZetaPowPrimitive.powerBasis ℚ) (by
      rw [IsPrimitiveRoot.powerBasis_gen, IsPrimitiveRoot.powerBasis_gen,
        ← hZetaPrimitive.minpoly_eq_cyclotomic_of_irreducible hirr,
      ← hZetaPowPrimitive.minpoly_eq_cyclotomic_of_irreducible hirr])
    simpa only [IsPrimitiveRoot.powerBasis_gen] using this
  obtain ⟨σ, hσ⟩ := exists_complex_automorphism_extension f.toRingEquiv
  refine ⟨σ, ?_⟩
  have := hσ zetaE
  simpa [hf] using this

end ArithmeticResults
