/- Reading edition
Shows that the root-of-unity subalgebra of a normal theta presentation is integral over
the integers and combines complex automorphism transport with linear-independence transfer
to prove every complex base change is an integral domain.
-/

module
public import P.AbelianHeights.N.NormalThetaEtaleChartCoverPart2
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial
open scoped TensorProduct

variable {g M : ℕ}

abbrev NormalThetaPresentation.rootSubalgebra (P : NormalThetaPresentation g M) : Subalgebra ℤ P.differenceQuotient :=
  Algebra.adjoin ℤ {Ideal.Quotient.mk P.relationIdeal2 (X (Sum.inr P.root))}

private theorem nonempty_algEquiv_of_card_eq {A L L' : Type} [CommRing A] [Countable A] [Field L] [Field L']
    [IsAlgClosed L] [IsAlgClosed L'] [iL : Algebra A L] [iM2 : Algebra A L'] [fL : FaithfulSMul A L]
    [fL' : FaithfulSMul A L'] (hL : Cardinal.aleph0 < Cardinal.mk L) (hCardEq19 : Cardinal.mk L = Cardinal.mk L') :
    Nonempty (L ≃ₐ[A] L') := by
  have : IsDomain A := (FaithfulSMul.algebraMap_injective A L).isDomain _
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis A L
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis A L'
  have h1 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
    (Cardinal.mk_le_aleph0 (α := A)) hL
  have h2 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
    (Cardinal.mk_le_aleph0 (α := A)) (hCardEq19 ▸ hL)
  obtain ⟨e⟩ : Nonempty (s ≃ t) := Cardinal.eq.1 (h1.symm.trans (hCardEq19.trans h2))
  let E : Algebra.adjoin A (Set.range ((↑) : s → L)) ≃ₐ[A] Algebra.adjoin A (Set.range ((↑) : t → L')) :=
    hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv A e).trans ht.1.aevalEquiv)
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  refine ⟨AlgEquiv.ofRingEquiv (f := IsAlgClosure.equivOfEquiv L L' E.toRingEquiv) fun a => ?_⟩
  have h := IsAlgClosure.equivOfEquiv_algebraMap L L' E.toRingEquiv (algebraMap A _ a)
  rw [AlgEquiv.coe_ringEquiv, AlgEquiv.commutes] at h
  exact h

private theorem isDomain_tensorProduct_of_algEquiv {R B C C' : Type*} [CommRing R] [CommRing B] [CommRing C]
    [CommRing C'] [Algebra R B] [iC : Algebra R C] [hThird : Algebra R C'] (e : C ≃ₐ[R] C')
    [IsDomain (C' ⊗[R] B)] : IsDomain (C ⊗[R] B) :=
  (Algebra.TensorProduct.congr e AlgEquiv.refl).toMulEquiv.isDomain _

private theorem exists_common_denominator16 {ι : Type*} (s : Finset ι) (v : ι → FunctionField3 g)
    (hWitness : ∀ i, v i ∈ thetaJacobianField g M) :
    ∃ d ∈ thetaJacobianAlgebraImage g M, d ≠ 0 ∧ ∀ i ∈ s, d * v i ∈ thetaJacobianAlgebraImage g M := by
  classical
  have hClosureSub : ∀ y ∈ Subring.closure (thetaJacobianAlgebraImage g M : Set (FunctionField3 g)), y ∈ thetaJacobianAlgebraImage g M :=
    fun y hy => (Subring.closure_le (t := (thetaJacobianAlgebraImage g M).toSubring)).2 (fun x hx => hx) hy
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, one_ne_zero, by simp⟩
  | insert a s ha ih =>
    obtain ⟨d, hd, hPowDvdPow, hds⟩ := ih
    obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.1 (hWitness a)
    by_cases hZNonneg3 : z = 0
    · refine ⟨d, hd, hPowDvdPow, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [← hyz, hZNonneg3, div_zero, mul_zero]; exact zero_mem _
      · exact hds i hi
    · refine ⟨d * z, mul_mem hd (hClosureSub z hz), mul_ne_zero hPowDvdPow hZNonneg3, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [← hyz, mul_assoc, mul_div_cancel₀ _ hZNonneg3]; exact mul_mem hd (hClosureSub y hy)
      · rw [mul_comm d z, mul_assoc]; exact mul_mem (hClosureSub z hz) (hds i hi)

private theorem linearIndependent_complex_of_subfield (hModuleInput : thetaJacobianIndependenceTransfer g M) {ι : Type} (v : ι → FunctionField3 g)
    (hWitness : ∀ i, v i ∈ thetaJacobianField g M)
    (hli : LinearIndependent (IntermediateField.adjoin ℚ {thetaRootOfUnity M}) v) : LinearIndependent ℂ v := by
  classical
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  obtain ⟨d, -, hPowDvdPow, hds⟩ := exists_common_denominator16 s v hWitness
  have hF : ∀ i : s, ∃ F ∈ thetaJacobianAlgebra g M, algebraMap (SiegelChartAlgebra g) (FunctionField3 g) F = d * v i :=
    fun i => Subalgebra.mem_map.1 (hds i i.2)
  choose F hFSpec15 hFEq2 using hF
  have hsum : ∀ (t : Finset s) (c : s → ℂ),
      algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (∑ i ∈ t, c i • F i) = d * ∑ i ∈ t, c i • v i := by
    intro t c
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply ℂ (SiegelChartAlgebra g) (FunctionField3 g), hFEq2,
      Algebra.smul_def]
    ring
  have hK : LinearIndependent (IntermediateField.adjoin ℚ {thetaRootOfUnity M}) F := by
    rw [linearIndependent_iff']
    intro t c hc i hi
    have h1 := hsum t (fun j => (c j : ℂ))
    rw [show ∑ j ∈ t, (c j : ℂ) • F j = ∑ j ∈ t, c j • F j from rfl, hc, map_zero] at h1
    have h2 : ∑ j ∈ t, c j • (v ∘ Subtype.val) j = 0 :=
      (mul_eq_zero.1 h1.symm).resolve_left hPowDvdPow
    exact linearIndependent_iff'.1 (hli.comp Subtype.val Subtype.val_injective) t c h2 i hi
  have hC := hModuleInput s F hFSpec15 hK
  rw [linearIndependent_iff'] at hC ⊢
  intro t c hc i hi
  refine hC t c ?_ i hi
  apply IsFractionRing.injective (SiegelChartAlgebra g) (FunctionField3 g)
  rw [hsum, map_zero]
  simp only [Function.comp_apply] at hc
  rw [hc, mul_zero]


private theorem isDomain_complex_tensor_of_linIndep {A S H : Type} [CommRing A] [IsDomain A] [CommRing S]
    [Algebra A S] [Field H] [Algebra ℂ H] (ψ : A →+* ℂ) (hPsiInv : Function.Injective ψ) (ev : S →+* H)
    (homogeneousEvaluation : Function.Injective ev) (hψ : ∀ a, algebraMap ℂ H (ψ a) = ev (algebraMap A S a))
    (F : Subfield H) (hF : ∀ x, ev x ∈ F) (K' : IntermediateField ℚ ℂ)
    (hK' : ∀ c ∈ K', ∃ k : FractionRing A, IsFractionRing.lift hPsiInv k = c)
    (hLinIndepTransfer : ∀ {ι : Type} (v : ι → H), (∀ i, v i ∈ F) → LinearIndependent K' v → LinearIndependent ℂ v) :
    letI := ψ.toAlgebra; IsDomain (ℂ ⊗[A] S) := by
  let := ψ.toAlgebra
  let j := algebraMap ℂ H
  let : Algebra (FractionRing A) ℂ := (IsFractionRing.lift hPsiInv).toAlgebra
  have : IsScalarTower A (FractionRing A) ℂ :=
    IsScalarTower.of_algebraMap_eq fun a => (IsFractionRing.lift_algebraMap hPsiInv a).symm
  let : Algebra (FractionRing A) H := (j.comp (algebraMap (FractionRing A) ℂ)).toAlgebra
  have : IsScalarTower (FractionRing A) ℂ H := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra A H := (j.comp ψ).toAlgebra
  have : IsScalarTower A (FractionRing A) H := IsScalarTower.of_algebraMap_eq fun a => by
    change j (ψ a) = j (IsFractionRing.lift hPsiInv (algebraMap A (FractionRing A) a))
    rw [IsFractionRing.lift_algebraMap]
  let evAlg : S →ₐ[A] H := { ev with commutes' := fun a => (hψ a).symm }
  let β : FractionRing A ⊗[A] S →ₐ[FractionRing A] H :=
    Algebra.TensorProduct.lift (Algebra.ofId (FractionRing A) H) evAlg fun _ _ => Commute.all _ _
  have hβ : ∀ k x, β (k ⊗ₜ x) = j (IsFractionRing.lift hPsiInv k) * ev x := fun k x =>
    Algebra.TensorProduct.lift_tmul _ _ _ k x
  have hSmulTmul : ∀ (c : A) (x : S),
      algebraMap A (FractionRing A) c • ((1 : FractionRing A) ⊗ₜ[A] x) = 1 ⊗ₜ (c • x) := by
    intro c x
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul]
  have hden : ∀ z : FractionRing A ⊗[A] S, ∃ b : A, b ≠ 0 ∧
      ∃ x : S, algebraMap A (FractionRing A) b • z = 1 ⊗ₜ x := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul k x =>
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) k
      refine ⟨b, nonZeroDivisors.coe_ne_zero b, a • x, ?_⟩
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm, hab, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul]
    | add z w hz hw =>
      obtain ⟨b, hb, x, hx⟩ := hz
      obtain ⟨b', hb', x', hx'⟩ := hw
      refine ⟨b * b', mul_ne_zero hb hb', b' • x + b • x', ?_⟩
      have e1 : (algebraMap A (FractionRing A) b * algebraMap A (FractionRing A) b') • z =
          1 ⊗ₜ (b' • x) := by rw [mul_comm, mul_smul, hx, hSmulTmul]
      have e2 : (algebraMap A (FractionRing A) b * algebraMap A (FractionRing A) b') • w =
          1 ⊗ₜ (b • x') := by rw [mul_smul, hx', hSmulTmul]
      rw [map_mul, smul_add, e1, e2, TensorProduct.tmul_add]
  have hBetaInj : Function.Injective β := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨b, hb, x, hx⟩ := hden z
    have h1 : β (1 ⊗ₜ x) = 0 := by rw [← hx, map_smul, hz, smul_zero]
    rw [hβ, map_one, map_one, one_mul, ← map_zero ev] at h1
    rw [homogeneousEvaluation h1, TensorProduct.tmul_zero] at hx
    have hb' : algebraMap A (FractionRing A) b ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact hb
    exact (smul_eq_zero.1 hx).resolve_left hb'
  have hBetaMem : ∀ z, β z ∈ F := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul k x =>
      rw [hβ]
      refine mul_mem ?_ (hF x)
      obtain ⟨a, b, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) k
      rw [IsFractionRing.lift_mk', map_div₀, hψ, hψ]
      exact div_mem (hF _) (hF _)
    | add z w hz hw => rw [map_add]; exact add_mem hz hw
  let b := Module.Basis.ofVectorSpace (FractionRing A) (FractionRing A ⊗[A] S)
  have hLinIndep2 : LinearIndependent (FractionRing A) fun i => β (b i) :=
    b.linearIndependent.map' β.toLinearMap (LinearMap.ker_eq_bot.2 hBetaInj)
  have hLinIndepK : LinearIndependent K' fun i => β (b i) := by
    rw [linearIndependent_iff'] at hLinIndep2 ⊢
    intro t c hc i hi
    choose k hk using fun i => hK' (c i) (c i).2
    have h := hLinIndep2 t k (by
      rw [← hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def]
      change j (IsFractionRing.lift hPsiInv (k i)) * _ = (c i : ℂ) • β (b i)
      rw [Algebra.smul_def, hk])
    have := hk i
    rw [h i hi, map_zero] at this
    exact Subtype.ext this.symm
  have hli := hLinIndepTransfer _ (fun i => hBetaMem (b i)) hLinIndepK
  let L := AlgHom.liftEquiv (FractionRing A) ℂ (FractionRing A ⊗[A] S) H β
  have hL : Function.Injective L := by
    classical
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨c, rfl⟩ := (TensorProduct.equivFinsuppOfBasisRight b).symm.surjective z
    rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply] at hz ⊢
    have hc : c = 0 := by
      apply linearIndependent_iff.1 hli
      rw [Finsupp.linearCombination_apply, ← hz, map_finsuppSum]
      refine Finsupp.sum_congr fun i _ => ?_
      rw [AlgHom.liftEquiv_tmul]
    simp [hc]
  have : IsDomain (ℂ ⊗[FractionRing A] (FractionRing A ⊗[A] S)) := Function.Injective.isDomain L hL
  exact (Algebra.TensorProduct.cancelBaseChange A (FractionRing A) (FractionRing A) ℂ S).symm.toMulEquiv.isDomain _

namespace NormalThetaPresentation

variable (P : NormalThetaPresentation g M)

private abbrev quotientLiftAlg : P.differenceQuotient →ₐ[ℤ] FunctionField3 g :=
  Ideal.kerLiftAlg (aeval P.generator4 : MvPolynomial P.PresentationVariable2 ℤ →ₐ[ℤ] FunctionField3 g)

private theorem quotientLiftAlg_injective : Function.Injective P.quotientLiftAlg :=
  Ideal.kerLiftAlg_injective _

private theorem quotientLiftAlg_mk (G : MvPolynomial P.PresentationVariable2 ℤ) :
    P.quotientLiftAlg (Ideal.Quotient.mk P.relationIdeal2 G) = aeval P.generator4 G :=
  Ideal.kerLiftAlg_mk _ _

private theorem quotientLiftAlg_mem_subfield (x : P.differenceQuotient) : P.quotientLiftAlg x ∈ thetaJacobianField g M := by
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotientLiftAlg_mk]
  induction G using MvPolynomial.induction_on with
  | C n => rw [aeval_C, algebraMap_int_eq, eq_intCast]; exact intCast_mem _ n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p v hp =>
    rw [map_mul, aeval_X]
    refine mul_mem hp ?_
    rcases v with a | y
    · exact algebra_image_subset_jacobian_field g M
        (Subalgebra.mem_map.2 ⟨_, theta_constant_mem_jacobian_algebra M a, rfl⟩)
    · exact P.memAmbient y

instance : P.relationIdeal2.IsPrime := RingHom.ker_isPrime (aeval P.generator4 : MvPolynomial P.PresentationVariable2 ℤ →ₐ[ℤ] FunctionField3 g)

private def rootElem : P.rootSubalgebra := ⟨Ideal.Quotient.mk P.relationIdeal2 (X (Sum.inr P.root)), Algebra.subset_adjoin rfl⟩

private theorem quotientLiftAlg_rootElem : P.quotientLiftAlg (P.rootElem : P.differenceQuotient) = algebraMap ℂ (FunctionField3 g) (thetaRootOfUnity M) := by
  rw [rootElem, quotientLiftAlg_mk, aeval_X]
  exact P.genRootEq

private theorem exists_pow_root_eq_one : ∃ N : ℕ, 0 < N ∧ thetaRootOfUnity M ^ N = 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact ⟨1, one_pos, by simp [thetaRootOfUnity]⟩
  · refine ⟨8 * M ^ 2, by positivity, ?_⟩
    have h := (Complex.isPrimitiveRoot_exp (8 * M ^ 2) (by positivity)).pow_eq_one
    rw [thetaRootOfUnity]
    push_cast at h
    exact h

private theorem isIntegral_rootElem : IsIntegral ℤ (P.rootElem : P.differenceQuotient) := by
  obtain ⟨N, hN, hζ⟩ := exists_pow_root_eq_one (M := M)
  have h : (P.rootElem : P.differenceQuotient) ^ N = 1 :=
    P.quotientLiftAlg_injective (by rw [map_pow, quotientLiftAlg_rootElem, ← map_pow, hζ, map_one, map_one])
  refine ⟨Polynomial.X ^ N - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hN.ne', ?_⟩
  simp [h]

private theorem isIntegral_rootSubalgebra : Algebra.IsIntegral ℤ P.rootSubalgebra :=
  Algebra.IsIntegral.adjoin fun x hx => by
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact P.isIntegral_rootElem

private theorem rootSubalgebra_hom_injective (φ : P.rootSubalgebra →+* ℂ) : Function.Injective φ := by
  have := P.isIntegral_rootSubalgebra
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ha0
  obtain ⟨r, hr, c, hc⟩ := (Algebra.IsIntegral.isIntegral (R := ℤ) a).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero ha0)
  apply hr
  have h := congrArg φ hc
  rw [map_mul, ha, zero_mul, eq_intCast, map_intCast] at h
  exact_mod_cast h

private theorem exists_canonical_rootSubalgebra_hom : ∃ ψ : P.rootSubalgebra →+* ℂ,
    ∀ a, algebraMap ℂ (FunctionField3 g) (ψ a) = P.quotientLiftAlg (a : P.differenceQuotient) := by
  let j := algebraMap ℂ (FunctionField3 g)
  have hj : Function.Injective j := j.injective
  have hmem : ∀ a : P.rootSubalgebra, P.quotientLiftAlg (a : P.differenceQuotient) ∈ j.range := by
    rintro ⟨a, ha⟩
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨thetaRootOfUnity M, (P.quotientLiftAlg_rootElem).symm⟩
    | algebraMap n => exact ⟨n, by simp⟩
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  let e := RingEquiv.ofLeftInverse (Function.leftInverse_invFun hj)
  refine ⟨e.symm.toRingHom.comp
    (((P.quotientLiftAlg : P.differenceQuotient →+* FunctionField3 g).comp P.rootSubalgebra.val.toRingHom).codRestrict j.range hmem),
    fun a => ?_⟩
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [RingEquiv.ofLeftInverse_symm_apply]
  exact Function.invFun_eq (hmem a)


private theorem isDomain_tensorProduct_canonical (hModuleInput : thetaJacobianIndependenceTransfer g M) (ψ : P.rootSubalgebra →+* ℂ)
    (hψ : ∀ a, algebraMap ℂ (FunctionField3 g) (ψ a) = P.quotientLiftAlg (a : P.differenceQuotient)) :
    letI := ψ.toAlgebra; IsDomain (ℂ ⊗[P.rootSubalgebra] P.differenceQuotient) := by
  have hPsiInv : Function.Injective ψ := fun a b h =>
    Subtype.ext (P.quotientLiftAlg_injective (by rw [← hψ, ← hψ, h]))
  refine isDomain_complex_tensor_of_linIndep ψ hPsiInv (P.quotientLiftAlg : P.differenceQuotient →+* FunctionField3 g) P.quotientLiftAlg_injective
    hψ (thetaJacobianField g M) P.quotientLiftAlg_mem_subfield (IntermediateField.adjoin ℚ {thetaRootOfUnity M}) ?_
    (fun v hWitness hli => linearIndependent_complex_of_subfield hModuleInput v hWitness hli)
  let E : IntermediateField ℚ ℂ :=
    Subfield.toIntermediateField (IsFractionRing.lift (K := FractionRing P.rootSubalgebra) hPsiInv).fieldRange
      fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q
  have hζ : thetaRootOfUnity M ∈ E := by
    refine ⟨algebraMap P.rootSubalgebra (FractionRing P.rootSubalgebra) P.rootElem, ?_⟩
    rw [IsFractionRing.lift_algebraMap]
    apply (algebraMap ℂ (FunctionField3 g)).injective
    rw [hψ, quotientLiftAlg_rootElem]
  intro c hc
  exact IntermediateField.adjoin_simple_le_iff.2 hζ hc

end NormalThetaPresentation

theorem NormalThetaPresentation.isDomain_complex_tensorProduct (hModuleInput : thetaJacobianIndependenceTransfer g M) (P : NormalThetaPresentation g M)
    (φ : P.rootSubalgebra →+* ℂ) : letI := φ.toAlgebra; IsDomain (ℂ ⊗[P.rootSubalgebra] P.differenceQuotient) := by
  obtain ⟨ψ, hψ⟩ := P.exists_canonical_rootSubalgebra_hom
  have hP := P.isDomain_tensorProduct_canonical hModuleInput ψ hψ
  have : Countable P.differenceQuotient := Ideal.Quotient.mk_surjective.countable
  have hc : Cardinal.aleph0 < Cardinal.mk ℂ := by
    rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  obtain ⟨e⟩ := nonempty_algEquiv_of_card_eq (A := P.rootSubalgebra) (L := ℂ) (L' := ℂ)
    (iL := φ.toAlgebra) (iM2 := ψ.toAlgebra)
    (fL := by let := φ.toAlgebra; exact (faithfulSMul_iff_algebraMap_injective _ _).2 (P.rootSubalgebra_hom_injective φ))
    (fL' := by let := ψ.toAlgebra; exact (faithfulSMul_iff_algebraMap_injective _ _).2 (P.rootSubalgebra_hom_injective ψ))
    hc rfl
  exact isDomain_tensorProduct_of_algEquiv (iC := φ.toAlgebra) (hThird := ψ.toAlgebra) e

end ArithmeticCore.AbelianHeights2
