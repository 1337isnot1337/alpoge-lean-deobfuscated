/- Reading edition
Uses formal smoothness and Kähler differentials to characterize polynomial relations
modulo the squared kernel and realize differential relations by polynomial gradients.
-/

import P.GeometricBounds.L.LogFormReductionAssembly

noncomputable section

open MvPolynomial KaehlerDifferential

namespace ArithmeticCore.MilnorWood2.ArithmeticModel

section Basis2

variable {k S ι : Type} [Field k] [CommRing S] [Algebra k S]
  [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]

private theorem mem_ker_sq_of_pderiv_zero [Fintype ι] [Algebra.FormallySmooth k S]
    (hs : Function.Surjective (algebraMap (MvPolynomial ι k) S)) {h : MvPolynomial ι k}
    (hh : h ∈ RingHom.ker (algebraMap (MvPolynomial ι k) S))
    (hd : ∀ v, algebraMap (MvPolynomial ι k) S (pderiv v h) = 0) :
    h ∈ RingHom.ker (algebraMap (MvPolynomial ι k) S) ^ 2 := by
  classical
  have hinj := (Algebra.FormallySmooth.kerCotangentToTensor_injective_iff (R := k) hs).mpr
    inferInstance
  have key : kerCotangentToTensor k (MvPolynomial ι k) S (Ideal.toCotangent _ ⟨h, hh⟩) = 0 := by
    rw [kerCotangentToTensor_toCotangent]
    have hD : D k (MvPolynomial ι k) h = ∑ v, pderiv v h • D k (MvPolynomial ι k) (X v) := by
      conv_lhs => rw [← (mvPolynomialBasis k ι).sum_repr (D k (MvPolynomial ι k) h)]
      simp only [mvPolynomialBasis_repr_apply, mvPolynomialBasis_apply]
    rw [hD, TensorProduct.tmul_sum]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, hd v, zero_mul, TensorProduct.zero_tmul]
  exact (Ideal.toCotangent_eq_zero _ _).mp (hinj (key.trans (map_zero _).symm))

private theorem exists_relation_with_given_gradient [Fintype ι]
    (hs : Function.Surjective (algebraMap (MvPolynomial ι k) S)) (c : ι → S)
    (hc : ∑ v, c v • D k S (algebraMap (MvPolynomial ι k) S (X v)) = 0) :
    ∃ f ∈ RingHom.ker (algebraMap (MvPolynomial ι k) S),
      ∀ v, algebraMap (MvPolynomial ι k) S (pderiv v f) = c v := by
  classical
  let ω : TensorProduct (MvPolynomial ι k) S (KaehlerDifferential k (MvPolynomial ι k)) := ∑ v, c v ⊗ₜ D k _ (X v)
  have h0 : mapBaseChange k (MvPolynomial ι k) S ω = 0 := by
    simpa only [ω, map_sum, mapBaseChange_tmul, map_D] using hc
  obtain ⟨y, hy⟩ := (exact_kerCotangentToTensor_mapBaseChange k (MvPolynomial ι k) S hs ω).mp h0
  obtain ⟨⟨f, hf⟩, rfl⟩ := Ideal.toCotangent_surjective _ y
  refine ⟨f, hf, fun v => ?_⟩
  let ev : TensorProduct (MvPolynomial ι k) S (KaehlerDifferential k (MvPolynomial ι k)) →ₗ[MvPolynomial ι k] S :=
    (TensorProduct.rid (MvPolynomial ι k) S).toLinearMap ∘ₗ
      LinearMap.lTensor S (Finsupp.lapply v ∘ₗ (mvPolynomialBasis k ι).repr.toLinearMap)
  have := congrArg ev hy
  rw [kerCotangentToTensor_toCotangent] at this
  simp only [ev, ω, map_sum, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.lTensor_tmul, Finsupp.lapply_apply, mvPolynomialBasis_repr_apply,
    mvPolynomialBasis_repr_D_X, TensorProduct.rid_tmul, Finsupp.single_apply] at this
  rw [Algebra.smul_def, mul_one] at this
  simpa [ite_smul, Finset.sum_ite_eq] using this

end Basis2

private theorem injective_kaehler_map_fraction_ring {k K : Type} [Field k] [Field K] [Algebra k K]
    (A : Subalgebra k K) [IsFractionRing A K] [Module.Projective A Ω[A⁄k]] :
    Function.Injective (KaehlerDifferential.map k k A K) := by
  intro a b hab
  rw [← sub_eq_zero, ← map_sub] at hab
  rw [← sub_eq_zero]
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors A)
    (KaehlerDifferential.map k k A K)).1 hab
  have hreg : IsSMulRegular Ω[A⁄k] (s : A) :=
    Module.Flat.isSMulRegular_of_isRegular (isRegular_iff_mem_nonZeroDivisors.2 s.2)
  exact hreg (show (s : A) • (a - b) = (s : A) • 0 by rw [smul_zero]; exact hs)

private theorem derivation_aeval_eq_sum_pderiv37 {k K ι : Type} [Field k] [Field K] [Algebra k K] [Fintype ι]
    (δ : Derivation k K K) (u : ι → K) (p : MvPolynomial ι k) :
    δ (aeval u p) = ∑ v, aeval u (pderiv v p) * δ (u v) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp]
    simp only [Derivation.leibniz, map_mul, map_add, aeval_X, smul_eq_mul, add_mul,
      Finset.sum_add_distrib]
    simp [pderiv_X, Pi.single_apply, Finset.mul_sum, mul_comm, mul_left_comm]

theorem cotangent_realization_of_derivations : SmoothPresentationOfDerivationBasisFacts := by
  intro hDL k K _ _ _ _ n M A _ z x hgen hXProp hz hdx
  classical
  set u : Fin n ⊕ Fin M → K := Sum.elim z x with huDef
  have hmem : ∀ v, u v ∈ A := fun v => hgen ▸ Algebra.subset_adjoin ⟨v, rfl⟩
  let φ : MvPolynomial (Fin n ⊕ Fin M) k →ₐ[k] A := aeval fun v => ⟨u v, hmem v⟩
  have hφ : ∀ p, (φ p : K) = aeval u p := fun p => by
    rw [← A.val_apply, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  let _ : Algebra (MvPolynomial (Fin n ⊕ Fin M) k) A := φ.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin n ⊕ Fin M) k) A :=
    IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  have halg : ∀ p, algebraMap (MvPolynomial (Fin n ⊕ Fin M) k) A p = φ p := fun _ => rfl
  have hs : Function.Surjective (algebraMap (MvPolynomial (Fin n ⊕ Fin M) k) A) := by
    intro a
    have ha : (a : K) ∈ Algebra.adjoin k (Set.range u) := hgen ▸ a.2
    rw [Algebra.adjoin_range_eq_range_aeval] at ha
    obtain ⟨p, hp⟩ := ha
    exact ⟨p, Subtype.ext ((hφ p).trans hp)⟩
  have hKerIff : ∀ p, p ∈ RingHom.ker (algebraMap (MvPolynomial (Fin n ⊕ Fin M) k) A) ↔
      aeval u p = 0 := by
    intro p
    rw [RingHom.mem_ker, halg, ← hφ]
    exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩
  obtain ⟨extDeriv, hDz⟩ := (hDL k K n).1 z hz
  choose c hIntegral90 hc using hdx
  have hCoeffEq : ∀ j l, extDeriv l (x j) = c j l := by
    intro j l
    have h := congrArg (extDeriv l).liftKaehlerDifferential (hc j)
    simpa [map_sum, hDz, Finset.sum_ite_eq'] using h
  have hrel : ∀ j, ∃ f ∈ RingHom.ker (algebraMap (MvPolynomial (Fin n ⊕ Fin M) k) A),
      ∀ v, algebraMap (MvPolynomial (Fin n ⊕ Fin M) k) A (pderiv v f) =
        Sum.elim (fun i => -⟨c j i, hIntegral90 j i⟩) (fun l => if l = j then 1 else 0) v := by
    intro j
    apply exists_relation_with_given_gradient hs
    apply injective_kaehler_map_fraction_ring A
    have hMapD : ∀ (a : A) v, KaehlerDifferential.map k k A K (a • D k A (φ (X v))) =
        (a : K) • D k K (u v) := by
      intro a v
      rw [map_smul, map_D, ← algebraMap_smul K a]
      simp only [φ, aeval_X]
      rfl
    rw [map_zero, map_sum]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, halg, hMapD, huDef,
      NegMemClass.coe_neg, neg_smul, Finset.sum_neg_distrib, ← hc j]
    simp [apply_ite (fun a : A => (a : K)), ite_smul, Finset.sum_ite_eq']
  choose f hKerLe hfd using hrel
  set I := RingHom.ker (algebraMap (MvPolynomial (Fin n ⊕ Fin M) k) A)
  have hPderivEval : ∀ j v, aeval u (pderiv v (f j)) =
      Sum.elim (fun i => -c j i) (fun l => if l = j then 1 else 0) v := by
    intro j v
    rw [← hφ, ← halg, hfd j v]
    cases v <;> simp [apply_ite (fun a : A => (a : K))]
  have hsq : ∀ h ∈ I, h - ∑ j, pderiv (Sum.inr j) h * f j ∈ I ^ 2 := by
    intro h hh
    have : Algebra.FormallySmooth k A := hXProp
    apply mem_ker_sq_of_pderiv_zero hs
    · rw [hKerIff] at hh ⊢
      simp [hh, (hKerIff _).1 (hKerLe _)]
    · intro v
      rw [halg, ← ZeroMemClass.coe_eq_zero, hφ]
      simp only [map_sub, map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul,
        (hKerIff _).1 (hKerLe _), hPderivEval]
      cases v with
      | inl i =>
        have h0 := derivation_aeval_eq_sum_pderiv37 (extDeriv i) u h
        rw [(hKerIff h).1 hh, map_zero, Fintype.sum_sum_type] at h0
        simp only [huDef, Sum.elim_inl, Sum.elim_inr, hDz, hCoeffEq] at h0
        simp only [Sum.elim_inl, mul_neg]
        simpa [Finset.sum_ite_eq', mul_comm] using h0.symm
      | inr l =>
        simp
  have hle : I ≤ Submodule.span _ (Set.range f) ⊔ I • I := by
    intro h hh
    rw [Submodule.mem_sup]
    refine ⟨∑ j, pderiv (Sum.inr j) h * f j, ?_, h - ∑ j, pderiv (Sum.inr j) h * f j, ?_, by ring⟩
    · exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Ideal.smul_eq_mul, ← pow_two]
      exact hsq h hh
  obtain ⟨r, hr1, hr⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (IsNoetherian.noetherian I) le_rfl hle
  refine ⟨f, r, fun i => ⟨(hKerIff _).1 (hKerLe i), fun j => ?_⟩, ?_, fun h hh => ?_⟩
  · simp [hPderivEval, eq_comm]
  · have := (hKerIff _).1 hr1
    rwa [map_sub, map_one, sub_eq_zero] at this
  · exact hr (Submodule.smul_mem_pointwise_smul h r I ((hKerIff h).2 hh))

end ArithmeticCore.MilnorWood2.ArithmeticModel
