/- Reading edition
Extends mutual specialisations of finite tuples to field automorphisms and proves that
elements fixed by every automorphism fixing a tuple are algebraic over its generated
field.
-/

module
public import P.Vojta.A.AlgebraicSizeEstimateAssembly

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.FramePeriodReduction
open ArithmeticCore.V.Vojta MvPolynomial

private def aevalRangeEquivOfMutualSpecialisation {Ω ι : Type} [Field Ω] (u v : ι → Ω) (huv : Specialises2 u v) (hvu : Specialises2 v u) :
    (aeval u : MvPolynomial ι ℤ →ₐ[ℤ] Ω).range ≃ₐ[ℤ] (aeval v : MvPolynomial ι ℤ →ₐ[ℤ] Ω).range :=
  have hKerEq : RingHom.ker (aeval u : MvPolynomial ι ℤ →ₐ[ℤ] Ω).rangeRestrict =
      RingHom.ker (aeval v : MvPolynomial ι ℤ →ₐ[ℤ] Ω).rangeRestrict := by
    ext p
    simp only [RingHom.mem_ker, Subtype.ext_iff, AlgHom.rangeRestrict, AlgHom.coe_codRestrict, ZeroMemClass.coe_zero]
    exact ⟨huv p, hvu p⟩
  (Ideal.quotientKerAlgEquivOfSurjective (AlgHom.rangeRestrict_surjective _)).symm.trans
    ((Ideal.quotientEquivAlgOfEq ℤ hKerEq).trans
      (Ideal.quotientKerAlgEquivOfSurjective (AlgHom.rangeRestrict_surjective _)))

private theorem range_equiv_apply_aeval {Ω ι : Type} [Field Ω] (u v : ι → Ω) (huv : Specialises2 u v)
    (hvu : Specialises2 v u) (p : MvPolynomial ι ℤ) :
    aevalRangeEquivOfMutualSpecialisation u v huv hvu ((aeval u : MvPolynomial ι ℤ →ₐ[ℤ] Ω).rangeRestrict p) =
      (aeval v : MvPolynomial ι ℤ →ₐ[ℤ] Ω).rangeRestrict p := by
  have h : (Ideal.quotientKerAlgEquivOfSurjective (AlgHom.rangeRestrict_surjective
      (aeval u : MvPolynomial ι ℤ →ₐ[ℤ] Ω))).symm ((aeval u : MvPolynomial ι ℤ →ₐ[ℤ] Ω).rangeRestrict p) =
      Ideal.Quotient.mk _ p :=
    (AlgEquiv.symm_apply_eq _).2 (Ideal.quotientKerAlgEquivOfSurjective_mk _ p).symm
  simp only [aevalRangeEquivOfMutualSpecialisation, AlgEquiv.trans_apply, h, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]

private theorem trdeg_aeval_range_add_and_finite {Ω ι : Type} [Field Ω] [CharZero Ω] [Finite ι] (u : ι → Ω) :
    Algebra.trdeg ℤ (aeval u : MvPolynomial ι ℤ →ₐ[ℤ] Ω).range +
      Algebra.trdeg (aeval u : MvPolynomial ι ℤ →ₐ[ℤ] Ω).range Ω = Algebra.trdeg ℤ Ω ∧
    Algebra.trdeg ℤ (aeval u : MvPolynomial ι ℤ →ₐ[ℤ] Ω).range < Cardinal.aleph0 := by
  have : FaithfulSMul (aeval u : MvPolynomial ι ℤ →ₐ[ℤ] Ω).range Ω :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  have : FaithfulSMul ℤ (aeval u : MvPolynomial ι ℤ →ₐ[ℤ] Ω).range :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 fun m n h =>
      Int.cast_injective (α := Ω) (by simpa using congrArg Subtype.val h)
  have : Algebra.FiniteType ℤ (aeval u : MvPolynomial ι ℤ →ₐ[ℤ] Ω).range :=
    .of_surjective _ (AlgHom.rangeRestrict_surjective _)
  exact ⟨trdeg_add_eq _ _, trdeg_lt_aleph0_of_finiteType⟩

theorem exists_aut_of_mutual_specialisation {Ω ι : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Finite ι]
    (u v : ι → Ω) (huv : Specialises2 u v) (hvu : Specialises2 v u) : ∃ s : Ω ≃+* Ω, ∀ i, s (u i) = v i := by
  classical
  set R₁ := (aeval u : MvPolynomial ι ℤ →ₐ[ℤ] Ω).range
  set R₂ := (aeval v : MvPolynomial ι ℤ →ₐ[ℤ] Ω).range
  have : FaithfulSMul R₁ Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  have : FaithfulSMul R₂ Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  obtain ⟨b, hb⟩ := exists_isTranscendenceBasis R₁ Ω
  obtain ⟨c, hc⟩ := exists_isTranscendenceBasis R₂ Ω
  have hcard : Cardinal.mk b = Cardinal.mk c := by
    obtain ⟨h₁, hfin⟩ := trdeg_aeval_range_add_and_finite u
    obtain ⟨h₂, -⟩ := trdeg_aeval_range_add_and_finite v
    rw [hb.cardinalMk_eq_trdeg, hc.cardinalMk_eq_trdeg]
    rw [← h₂, ← (aevalRangeEquivOfMutualSpecialisation u v huv hvu).trdeg_eq, add_comm, add_comm (Algebra.trdeg ℤ R₁)] at h₁
    exact (Cardinal.add_right_inj_of_lt_aleph0 hfin).1 h₁
  obtain ⟨e⟩ := Cardinal.eq.1 hcard
  let hSR := hb.1.aevalEquiv.symm.toRingEquiv.trans ((renameEquiv R₁ e).toRingEquiv.trans
    ((MvPolynomial.mapEquiv c (aevalRangeEquivOfMutualSpecialisation u v huv hvu).toRingEquiv).trans hc.1.aevalEquiv.toRingEquiv))
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hb
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hc
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω hSR, fun i => ?_⟩
  have hu : u i = algebraMap _ Ω (algebraMap R₁ (Algebra.adjoin R₁ (Set.range ((↑) : b → Ω)))
      ((aeval u : MvPolynomial ι ℤ →ₐ[ℤ] Ω).rangeRestrict (X i))) := by simp
  rw [hu, IsAlgClosure.equivOfEquiv_algebraMap]
  simp [hSR, ← MvPolynomial.algebraMap_eq, range_equiv_apply_aeval]

private def aevalToGen {Ω ι : Type} [Field Ω] [CharZero Ω] (z : ι → Ω) : MvPolynomial ι ℤ →+* gen z :=
  (aeval fun i => (⟨z i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : gen z)).toRingHom

private theorem aeval_option_elim_eq_aeval_map_gen {Ω ι : Type} [Field Ω] [CharZero Ω] (z : ι → Ω) (t : Ω)
    (f : MvPolynomial (Option ι) ℤ) :
    aeval (fun o => o.elim t z) f = Polynomial.aeval t ((optionEquivLeft ℤ ι f).map (aevalToGen z)) := by
  have h : (aeval (fun o : Option ι => o.elim t z) : MvPolynomial (Option ι) ℤ →ₐ[ℤ] Ω).toRingHom =
      (Polynomial.aeval t : Polynomial (gen z) →ₐ[gen z] Ω).toRingHom.comp
        ((Polynomial.mapRingHom (aevalToGen z)).comp (optionEquivLeft ℤ ι).toRingEquiv.toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun r => by simp) fun o => ?_
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some, aevalToGen]
  exact DFunLike.congr_fun h f

theorem is_algebraic_of_fixed_by_stabilizer {Ω ι : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Finite ι] (z : ι → Ω) (y : Ω)
    (h : ∀ s : Ω ≃+* Ω, (∀ i, s (z i) = z i) → s y = y) : IsAlgebraic (gen z) y := by
  by_contra hy
  have key : ∀ t t' : Ω, ¬ IsAlgebraic (gen z) t →
      Specialises2 (fun o : Option ι => o.elim t z) (fun o => o.elim t' z) := by
    intro t t' ht f hf
    rw [aeval_option_elim_eq_aeval_map_gen] at hf ⊢
    have h0 : (optionEquivLeft ℤ ι f).map (aevalToGen z) = 0 := by
      by_contra hNonzero
      exact ht ⟨_, hNonzero, hf⟩
    rw [h0, map_zero]
  have hy1 : ¬ IsAlgebraic (gen z) (y + 1) := fun h1 =>
    hy (by simpa using (h1.isIntegral.sub (isIntegral_one (R := gen z))).isAlgebraic)
  obtain ⟨s, hs⟩ := exists_aut_of_mutual_specialisation (fun o : Option ι => o.elim y z)
    (fun o => o.elim (y + 1) z) (key _ _ hy) (key _ _ hy1)
  have hsy := hs none
  rw [show (none : Option ι).elim y z = y from rfl, h s fun i => hs (some i)] at hsy
  simp at hsy

theorem exists_restriction_to_algebraic_closure {E Ω : Type} [Field E] [CharZero E] [IsAlgClosed E] [Algebra.IsAlgebraic ℚ E] [Field Ω]
    [Algebra E Ω] (s : Ω ≃+* Ω) : ∃ τ : E ≃+* E, ∀ a, s (algebraMap E Ω a) = algebraMap E Ω (τ a) := by
  have hmem : ∀ (t : Ω ≃+* Ω) (a : E), ∃ b, algebraMap E Ω b = t (algebraMap E Ω a) := by
    intro t a
    obtain ⟨p, hp0, hpa⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a
    have hMapNe : p.map (algebraMap ℚ E) ≠ 0 := Polynomial.map_ne_zero hp0
    have hx : Polynomial.aeval (t (algebraMap E Ω a)) (p.map (algebraMap ℚ E)) = 0 := by
      have h0 : Polynomial.aeval (algebraMap E Ω a) (p.map (algebraMap ℚ E)) = 0 := by
        rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_map_algebraMap, hpa, map_zero]
      rw [Polynomial.aeval_def] at h0 ⊢
      have h1 := congrArg (t : Ω →+* Ω) h0
      rw [Polynomial.hom_eval₂, map_zero, Polynomial.eval₂_map] at h1
      rw [Polynomial.eval₂_map]
      convert h1 using 2
      · exact Subsingleton.elim _ _
      · rfl
    have hint : IsIntegral E (t (algebraMap E Ω a)) := (show IsAlgebraic E _ from ⟨_, hMapNe, hx⟩).isIntegral
    exact minpoly.mem_range_of_degree_eq_one E _
      (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hint))
  choose g hg using hmem s
  choose g' hg' using hmem s.symm
  have inj := (algebraMap E Ω).injective
  refine ⟨{ toFun := g, invFun := g'
            left_inv := fun a => inj (by rw [hg', hg, RingEquiv.symm_apply_apply])
            right_inv := fun a => inj (by rw [hg, hg', RingEquiv.apply_symm_apply])
            map_mul' := fun a b => inj (by simp only [map_mul, hg])
            map_add' := fun a b => inj (by simp only [map_add, hg]) }, fun a => (hg a).symm⟩

end ArithmeticResults.LogCotangent2.FramePeriodReduction
