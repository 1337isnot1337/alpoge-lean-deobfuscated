/- Reading edition
Proves that polynomial rings over normal domains are normal and that étale extensions of
normal domains are normal. Deduces that smooth essentially finite type local algebras over
number rings are integrally closed.
-/

module
public import P.AbelianHeights.F.FractionDominationStatements
public import Mathlib.RingTheory.Smooth.IntegralClosure
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Mathlib.RingTheory.Localization.LocalizationLocalization

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Neron2.formIntegralFromValuationRings.SmoothLocalNormal

open nonZeroDivisors IsLocalRing TensorProduct

theorem mvPolynomial_isIntegrallyClosed (R : Type*) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] :
    ∀ n : ℕ, IsIntegrallyClosed (MvPolynomial (Fin n) R)
  | 0 => IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).symm.toRingEquiv
  | n + 1 => by
    have := mvPolynomial_isIntegrallyClosed R n
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv R n).symm.toRingEquiv

theorem isIntegrallyClosed_of_etale (P T : Type*) [CommRing P] [IsDomain P] [IsIntegrallyClosed P]
    [CommRing T] [IsDomain T] [Algebra P T] [Algebra.Etale P T] : IsIntegrallyClosed T := by
  let F := FractionRing P
  have hle : Algebra.algebraMapSubmonoid T P⁰ ≤ T⁰ := by
    rintro _ ⟨r, hr, rfl⟩
    refine mem_nonZeroDivisors_of_ne_zero fun h0 => one_ne_zero (α := T) ?_
    refine Module.Flat.isSMulRegular_of_nonZeroDivisors (M := T) hr ?_
    simp [Algebra.smul_def, h0]
  let D := T ⊗[P] F
  have hinj : Function.Injective (algebraMap T D) :=
    IsLocalization.injective (R := T) (S := D) (M := Algebra.algebraMapSubmonoid T P⁰) hle
  have : IsDomain D := IsLocalization.isDomain_of_le_nonZeroDivisors (R := T) (S := D) (M := Algebra.algebraMapSubmonoid T P⁰) hle
  have hF : IsField D := by
    let E := F ⊗[P] T
    let e : E ≃ₐ[P] D := Algebra.TensorProduct.comm P F T
    have : IsDomain E := Function.Injective.isDomain (e.toRingEquiv : E →+* D) e.injective
    have : Module.Finite F E := Algebra.FormallyUnramified.finite_of_free F E
    have : IsArtinianRing E := IsArtinianRing.of_finite F E
    exact MulEquiv.isField (IsArtinianRing.isField_of_isDomain E) e.symm.toRingEquiv.toMulEquiv
  have hD : IsIntegrallyClosed D := by
    letI := hF.toField
    infer_instance
  have hbot : integralClosure P F = ⊥ := IsIntegrallyClosed.integralClosure_eq_bot P (K := F)
  have key : ∀ z : T ⊗[P] integralClosure P F,
      ((TensorProduct.toIntegralClosure P T F z : integralClosure T D) : D) ∈ (algebraMap T D).range := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add a b ha hb => simpa [map_add] using add_mem ha hb
    | tmul t b =>
      obtain ⟨r, hr⟩ : ∃ r, algebraMap P F r = (b : F) := by
        have : (b : F) ∈ (⊥ : Subalgebra P F) := by rw [← hbot]; exact b.2
        exact Algebra.mem_bot.1 this
      refine ⟨t * algebraMap P T r, ?_⟩
      change _ = (Algebra.TensorProduct.map (AlgHom.id T T) (integralClosure P F).val) (t ⊗ₜ b)
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Subalgebra.coe_val, ← hr,
        Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        Algebra.algebraMap_eq_smul_one (A := T), Algebra.algebraMap_eq_smul_one (A := F),
        Algebra.mul_smul_comm, mul_one, TensorProduct.smul_tmul]
  have hIntClosed : IsIntegrallyClosedIn T D := by
    rw [isIntegrallyClosedIn_iff]
    refine ⟨hinj, fun {x} hx => ?_⟩
    obtain ⟨y, hy⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := P) (S := T) (B := F)).2 ⟨x, hx⟩
    obtain ⟨t, ht⟩ := key y
    exact ⟨t, by rw [ht, hy]⟩
  have : FaithfulSMul T D := (faithfulSMul_iff_algebraMap_injective T D).2 hinj
  exact IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn T D

theorem isIntegrallyClosed_of_smooth_local (R B : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] [CommRing B] [IsDomain B] [IsLocalRing B] [Algebra R B]
    [Algebra.EssFiniteType R B] [Algebra.FormallySmooth R B] : IsIntegrallyClosed B := by
  let S := Algebra.EssFiniteType.subalgebra R B
  let p : Ideal S := (maximalIdeal B).comap (algebraMap S B)
  have : IsLocalization.AtPrime B (maximalIdeal B) := IsLocalization.of_le_isUnit fun x hx =>
    (IsUnit.mem_submonoid_iff x).2 (by by_contra h; exact hx ((IsLocalRing.mem_maximalIdeal x).2 h))
  have : IsLocalization.AtPrime B p :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (Algebra.EssFiniteType.submonoid R B)
      (T := B) (maximalIdeal B)
  have : Algebra.FinitePresentation R S := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.IsSmoothAt R p :=
    Algebra.FormallySmooth.of_equiv ((IsLocalization.algEquiv p.primeCompl B (Localization.AtPrime p)).restrictScalars R)
  obtain ⟨f, hfp, n, _, _, _⟩ := Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := R) (p := p)
  have hfNeZero : f ≠ 0 := fun h => hfp (h ▸ p.zero_mem)
  have : IsDomain (Localization.Away f) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hfNeZero)
  have := mvPolynomial_isIntegrallyClosed R n
  have : IsIntegrallyClosed (Localization.Away f) := isIntegrallyClosed_of_etale (MvPolynomial (Fin n) R) _
  have hdis : Disjoint (Submonoid.powers f : Set S) p := (Ideal.disjoint_powers_iff_notMem_of_isPrime _).mpr hfp
  let q : Ideal (Localization.Away f) := p.map (algebraMap S _)
  have : q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (.powers f) _ _ inferInstance hdis
  have hq : q.comap (algebraMap S _) = p := IsLocalization.comap_map_of_isPrime_disjoint (.powers f) _ inferInstance hdis
  have : IsIntegrallyClosed (Localization.AtPrime q) :=
    isIntegrallyClosed_of_isLocalization _ q.primeCompl q.primeCompl_le_nonZeroDivisors
  have hpc : p.primeCompl = (q.comap (algebraMap S (Localization.Away f))).primeCompl := by
    ext x
    rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hq]
  have : IsLocalization p.primeCompl (Localization.AtPrime q) := by
    rw [hpc]
    exact IsLocalization.isLocalization_atPrime_localization_atPrime (Submonoid.powers f) q
  exact IsIntegrallyClosed.of_equiv (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime q) B).toRingEquiv

end ArithmeticCore.AbelianHeights2.Neron2.formIntegralFromValuationRings.SmoothLocalNormal

namespace ArithmeticCore.AbelianHeights2.Neron2.formIntegralFromValuationRings

open NumberField

public theorem smooth_local_integrally_closed : SmoothLocalNormal := by
  intro L K _ _ _ _ B hB
  have : IsLocalRing B := hB.1
  have : Algebra.EssFiniteType (𝓞 L) B := hB.2.2.1
  have : Algebra.FormallySmooth (𝓞 L) B := hB.2.2.2
  exact ⟨Algebra.EssFiniteType.isNoetherianRing (𝓞 L) B,
    SmoothLocalNormal.isIntegrallyClosed_of_smooth_local (𝓞 L) B⟩

end ArithmeticCore.AbelianHeights2.Neron2.formIntegralFromValuationRings
