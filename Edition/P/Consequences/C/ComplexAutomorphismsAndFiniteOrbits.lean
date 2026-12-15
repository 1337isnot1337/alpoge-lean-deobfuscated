/- Reading edition
Extends subfield automorphisms to ℂ and shows that a complex number with finite orbit
under automorphisms fixing an embedded algebraic closure belongs to its image.
-/

module
public import P.Consequences.T.ThetaSeriesAndCyclotomicHeightEstimates

@[expose] public section

namespace ArithmeticResults.ThetaRealizationOfModularData.AutomorphismExtension

open IntermediateField

private theorem extend_aut_of_algebraic_complex {K : Type} [Field K] [Algebra K ℂ] [Algebra.IsAlgebraic K ℂ]
    (t : K ≃+* K) : ∃ σ : ℂ ≃+* ℂ, ∀ x : K, σ (algebraMap K ℂ x) = algebraMap K ℂ (t x) := by
  have : IsAlgClosure K ℂ := IsAlgClosure.mk Complex.isAlgClosed inferInstance
  exact ⟨IsAlgClosure.equivOfEquiv ℂ ℂ t, fun x => IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ t x⟩

private theorem extend_poly_aut_to_adjoin (E : Subfield ℂ) {ι : Type} {x : ι → ℂ}
    (hx : AlgebraicIndependent E x) (f : MvPolynomial ι E ≃+* MvPolynomial ι E) :
    ∃ t : adjoin E (Set.range x) ≃+* adjoin E (Set.range x), ∀ P : MvPolynomial ι E,
      (t (hx.aevalEquivField (algebraMap _ (FractionRing (MvPolynomial ι E)) P)) : ℂ) =
        MvPolynomial.aeval x (f P) := by
  refine ⟨hx.aevalEquivField.symm.toRingEquiv.trans
    ((IsFractionRing.ringEquivOfRingEquiv f).trans hx.aevalEquivField.toRingEquiv), fun P => ?_⟩
  simp [hx.aevalEquivField_algebraMap_apply_coe]

theorem exists_ringEquiv_extension_complex (E : Subfield ℂ) (s : E ≃+* E) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x : E, σ x = s x := by
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis E ℂ
  obtain ⟨t, ht⟩ := extend_poly_aut_to_adjoin E hB.1 (MvPolynomial.mapEquiv B s)
  have := hB.isAlgebraic_field
  obtain ⟨σ, hσ⟩ := extend_aut_of_algebraic_complex t
  refine ⟨σ, fun a => ?_⟩
  have h1 := hB.1.aevalEquivField_algebraMap_apply_coe (MvPolynomial.C a)
  have h2 := hσ (hB.1.aevalEquivField (algebraMap _ (FractionRing (MvPolynomial B E)) (MvPolynomial.C a : MvPolynomial B E)))
  simp only [IntermediateField.algebraMap_apply] at h2
  rw [h1, ht] at h2
  simp at h2
  exact h2

theorem extend_algebraic_closure_aut {F : Type} [Field F] (ι : AlgebraicClosure F →+* ℂ)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    ∃ σ' : ℂ ≃+* ℂ, ∀ x, σ' (ι x) = ι (σ x) := by
  let e := ι.rangeRestrictFieldEquiv
  obtain ⟨σ', h⟩ := exists_ringEquiv_extension_complex ι.fieldRange (e.symm.trans (σ.toRingEquiv.trans e))
  refine ⟨σ', fun x => ?_⟩
  have := h (e x)
  simp only [RingEquiv.trans_apply, RingEquiv.symm_apply_apply] at this
  simpa [e, RingHom.rangeRestrictFieldEquiv_apply_coe] using this

private theorem transcendental_of_not_mem_range {F : Type} [Field F] (ι : AlgebraicClosure F →+* ℂ) (z : ℂ)
    (hz : z ∉ Set.range ι) : Transcendental ι.fieldRange z := by
  have : IsAlgClosed ι.fieldRange := IsAlgClosed.of_ringEquiv _ _ ι.rangeRestrictFieldEquiv
  intro ha
  have hi := ha.isIntegral
  have hd := IsAlgClosed.degree_eq_one_of_irreducible ι.fieldRange (minpoly.irreducible hi)
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one ι.fieldRange z hd
  obtain ⟨w, hw⟩ := y.2
  exact hz ⟨w, by rw [hw, ← hy]; rfl⟩

theorem mem_range_of_finite_aut_orbit {F : Type} [Field F] (ι : AlgebraicClosure F →+* ℂ) (z : ℂ)
    (S : Set ℂ) (hS : S.Finite) (h : ∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) → σ z ∈ S) :
    z ∈ Set.range ι := by
  by_contra hz
  let E := ι.fieldRange
  have hx : AlgebraicIndependent E (fun _ : Unit => z) :=
    algebraicIndependent_unique_type_iff.mpr (transcendental_of_not_mem_range ι z hz)
  have key : ∀ n : ℕ, z + n ∈ S := by
    intro n
    let f : MvPolynomial Unit E ≃ₐ[E] MvPolynomial Unit E :=
      AlgEquiv.ofAlgHom (MvPolynomial.aeval fun _ => MvPolynomial.X () + MvPolynomial.C (n : E))
        (MvPolynomial.aeval fun _ => MvPolynomial.X () - MvPolynomial.C (n : E))
        (by ext; simp) (by ext; simp)
    obtain ⟨t, ht⟩ := extend_poly_aut_to_adjoin E hx f.toRingEquiv
    obtain ⟨σ, hσ⟩ := exists_ringEquiv_extension_complex (adjoin E (Set.range fun _ : Unit => z)).toSubfield t
    have hSigmaAeval : ∀ P : MvPolynomial Unit E,
        σ (MvPolynomial.aeval (fun _ : Unit => z) P) = MvPolynomial.aeval (fun _ : Unit => z) (f P) := by
      intro P
      rw [← hx.aevalEquivField_algebraMap_apply_coe P]
      exact (hσ _).trans (ht P)
    have hfix : ∀ y, σ (ι y) = ι y := by
      intro y
      have := hSigmaAeval (MvPolynomial.C ⟨ι y, y, rfl⟩)
      simp [f] at this
      exact this
    have := h σ hfix
    have hz' := hSigmaAeval (MvPolynomial.X ())
    simp [f] at hz'
    rwa [hz'] at this
  exact Set.infinite_of_injective_forall_mem (fun a b hab => by exact_mod_cast add_left_cancel hab) key hS

end ArithmeticResults.ThetaRealizationOfModularData.AutomorphismExtension
