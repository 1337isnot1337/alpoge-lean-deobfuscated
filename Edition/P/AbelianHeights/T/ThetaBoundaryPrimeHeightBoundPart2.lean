/- Reading edition
Relates Krull dimension to transcendence degree, analyzes scale-weighted homogeneity and
genus-lowering boundary specializations, and proves that primes containing level-two theta
products in normal theta presentations have height at least two.
-/

module
public import P.AbelianHeights.B.BoundaryVanishingRadicalPart2
public import P.AbelianHeights.T.ThetaPresentationTranscendenceBoundPart2
public import P.AbelianHeights.K.KrullDimensionStatements
public import P.AbelianHeights.T.ThetaLowerBoundOnSiegelDomain
public import P.AdditionalResults.P.PartialDerivativeStableIdeals
public import P.AbelianHeights.U.UniformThetaReductionLevels

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

section Dimension

private theorem ring_krull_dim_le_of_is_integral (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.IsIntegral R A] : ringKrullDim A ≤ ringKrullDim R :=
  Order.krullDim_le_of_strictMono (fun P : PrimeSpectrum A => (⟨P.asIdeal.under R, inferInstance⟩ : PrimeSpectrum R))
    fun _ _ hPQ => Ideal.IsIntegral.under_lt_under (R := R) hPQ

private theorem le_krullDim_of_injective_integral (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.IsIntegral R A] (h : Function.Injective (algebraMap R A)) :
    ringKrullDim R ≤ ringKrullDim A := by
  refine iSup_le fun l => ?_
  obtain ⟨Q, -, hQ, hQl⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := A) l.head.asIdeal ⊥
    (Ideal.comap_bot_le_of_injective _ h)
  have : Q.LiesOver l.head.asIdeal := ⟨hQl.symm⟩
  obtain ⟨L, hlen, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l Q
  rw [← hlen]
  exact Order.LTSeries.length_le_krullDim L

private theorem ring_krull_dim_le_of_trdeg_le3 (k A : Type) [Field k] [CommRing A] [Nontrivial A] [Algebra k A]
    [Algebra.FiniteType k A] {m : ℕ} (h : Algebra.trdeg k A ≤ m) : ringKrullDim A ≤ m := by
  obtain ⟨s, φ, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin s) k) A := φ.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hint⟩
  have hs : s ≤ m := by
    have hx := (MvPolynomial.algebraicIndependent_X (Fin s) k).map' hinj
    have := hx.cardinalMk_le_trdeg.trans h
    simpa using this
  calc ringKrullDim A ≤ ringKrullDim (MvPolynomial (Fin s) k) := ring_krull_dim_le_of_is_integral _ _
    _ = s := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
      simp
    _ ≤ m := by exact_mod_cast hs

private theorem le_krullDim_of_le_trdeg (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] {m : ℕ} (h : (m : Cardinal) ≤ Algebra.trdeg k A) :
    (m : WithBot ℕ∞) ≤ ringKrullDim A := by
  obtain ⟨s, φ, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin s) k) A := φ.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hint⟩
  have : IsScalarTower k (MvPolynomial (Fin s) k) A :=
    IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  have : FaithfulSMul (MvPolynomial (Fin s) k) A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have hTraceEq12 := trdeg_add_eq (R := k) (S := MvPolynomial (Fin s) k) (A := A)
  rw [trdeg_eq_zero (R := MvPolynomial (Fin s) k) (A := A), add_zero, MvPolynomial.trdeg_of_isDomain] at hTraceEq12
  have hs : m ≤ s := by
    have := h.trans hTraceEq12.ge
    simpa using this
  calc (m : WithBot ℕ∞) ≤ s := by exact_mod_cast hs
    _ = ringKrullDim (MvPolynomial (Fin s) k) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
      simp
    _ ≤ ringKrullDim A := le_krullDim_of_injective_integral  _ _ hinj

end Dimension

section Jacobian

variable {k L H ι : Type*} [Field k] [CommRing L] [CommRing H] [Algebra k L] [Algebra L H]
  [Algebra k H] [IsScalarTower k L H]

private theorem derivation_aeval_eq_sum_pderiv_mul6 [Fintype ι] (D : Derivation L H H) (x : ι → H) (p : MvPolynomial ι k) :
    D (aeval x p) = ∑ i, aeval x (pderiv i p) * D (x i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, IsScalarTower.algebraMap_apply k L H, Derivation.map_algebraMap]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, hp, aeval_X]
    simp only [Derivation.leibniz, map_mul, map_add, pderiv_X, aeval_X, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.mul_sum]
    simp only [apply_ite (aeval x), map_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring_nf

private theorem algebraic_independent_of_deriv_det_ne_zero [CharZero k] [IsDomain H] [Fintype ι] [DecidableEq ι]
    (x : ι → H) (d : ι → Derivation L H H) (hDetOne5 : (Matrix.of fun s t => d t (x s)).det ≠ 0) :
    AlgebraicIndependent k x := by
  rw [algebraicIndependent_iff_injective_aeval]
  refine (RingHom.injective_iff_ker_eq_bot (aeval (R := k) x).toRingHom).mpr ?_
  by_contra hNonzero
  have hstab : ∀ i, ∀ p ∈ RingHom.ker (aeval (R := k) x).toRingHom,
      pderiv i p ∈ RingHom.ker (aeval (R := k) x).toRingHom := by
    intro i p hp
    rw [RingHom.mem_ker] at hp ⊢
    change aeval x p = 0 at hp
    change aeval x (pderiv i p) = 0
    set J : Matrix ι ι H := Matrix.of fun s t => d t (x s) with hIndexJ
    set v : ι → H := fun s => aeval x (pderiv s p) with hWitness
    have hVecMulZero : Matrix.vecMul v J = 0 := by
      funext t
      have h := derivation_aeval_eq_sum_pderiv_mul6 (d t) x p
      rw [hp, map_zero] at h
      simp only [Matrix.vecMul, dotProduct, hIndexJ, Matrix.of_apply, Pi.zero_apply, hWitness]
      exact h.symm
    have h2 : J.det • v = 0 := by
      have h3 := congrArg (fun w => Matrix.vecMul w J.adjugate) hVecMulZero
      simp only [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.zero_vecMul] at h3
      rwa [Matrix.vecMul_smul, Matrix.vecMul_one] at h3
    have h4 := congrFun h2 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at h4
    exact h4.resolve_left hDetOne5
  have h1 := (Ideal.eq_top_iff_one _).mp (CotangentLifting.ideal_stable_pderiv_eq_top _ hstab hNonzero)
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

end Jacobian

section Approximation3

variable {g : ℕ}

private theorem isHomogeneousInScale_zero (d : ℕ) : isHomogeneousInScale d (0 : SiegelChartAlgebra g) :=
  ⟨0, fun x => by simp⟩

private theorem isHomogeneousInScale_one : isHomogeneousInScale 0 (1 : SiegelChartAlgebra g) := by
  simpa using is_homogeneous_in_scale_const (g := g) 1

private theorem isHomogeneousInScale_pow {d : ℕ} {F : SiegelChartAlgebra g} (hF : isHomogeneousInScale d F) (n : ℕ) :
    isHomogeneousInScale (n * d) (F ^ n) := by
  induction n with
  | zero => simpa using isHomogeneousInScale_one (g := g)
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hF

private theorem isHomogeneousInScale_aeval_monomial {σ : Type*} {w : σ → ℕ} {v : σ → SiegelChartAlgebra g}
    (hWitness : ∀ s, isHomogeneousInScale (w s) (v s)) (u : σ →₀ ℕ) (c : ℚ) :
    isHomogeneousInScale (Finsupp.weight w u) (aeval v (monomial u c)) := by
  classical
  rw [aeval_monomial, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum]
  have h : isHomogeneousInScale (∑ i ∈ u.support, u i • w i) (∏ i ∈ u.support, v i ^ u i) := by
    induction u.support using Finset.induction_on with
    | empty => simpa using isHomogeneousInScale_one (g := g)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      exact (isHomogeneousInScale_pow (hWitness a) (u a)).mul ih
  have hc : isHomogeneousInScale 0 (algebraMap ℚ (SiegelChartAlgebra g) c) := by
    rw [IsScalarTower.algebraMap_apply ℚ ℂ (SiegelChartAlgebra g)]
    exact is_homogeneous_in_scale_const _
  simpa using hc.mul h

private theorem isHomogeneousInScale_aeval_weighted {σ : Type*} {w : σ → ℕ} {v : σ → SiegelChartAlgebra g}
    (hWitness : ∀ s, isHomogeneousInScale (w s) (v s)) {p : MvPolynomial σ ℚ} {m : ℕ}
    (hp : p.IsWeightedHomogeneous w m) : isHomogeneousInScale m (aeval v p) := by
  classical
  rw [p.as_sum, map_sum]
  refine Finset.sum_induction _ (isHomogeneousInScale m) (fun _ _ h₁ h₂ => h₁.add h₂)
    (isHomogeneousInScale_zero m) ?_
  intro u hu
  rw [← hp (mem_support_iff.mp hu)]
  exact isHomogeneousInScale_aeval_monomial hWitness u _

private theorem sum_weighted_homogeneous_components {σ : Type*} (w : σ → ℕ) (p : MvPolynomial σ ℚ) :
    ∑ m ∈ p.support.image (Finsupp.weight w), weightedHomogeneousComponent w m p = p := by
  classical
  have hsub : (Function.support fun m => weightedHomogeneousComponent w m p) ⊆
      ((p.support.image (Finsupp.weight w) : Finset ℕ) : Set ℕ) := by
    intro m hm
    by_contra hmt
    exact hm (weightedHomogeneousComponent_eq_zero' m p fun d hd hdm =>
      hmt (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, hd, hdm⟩)))
  rw [← finsum_eq_sum_of_support_subset _ hsub, finsum_weightedHomogeneousComponent]

private theorem aeval_weightedComponent_eq_zero {σ : Type*} {w : σ → ℕ}
    {v : σ → SiegelChartAlgebra g} (hWitness : ∀ s, isHomogeneousInScale (w s) (v s)) {p : MvPolynomial σ ℚ}
    (hp : aeval v p = 0) (m : ℕ) : aeval v (weightedHomogeneousComponent w m p) = 0 := by
  classical
  set s := p.support.image (Finsupp.weight w)
  by_cases hm : m ∈ s
  · have h0 : ∑ k ∈ s, aeval v (weightedHomogeneousComponent w k p) = 0 := by
      rw [← map_sum, sum_weighted_homogeneous_components, hp]
    exact isHomogeneousInScale.eq_zero_of_sum_eq_zero
      (fun k _ => isHomogeneousInScale_aeval_weighted hWitness (weightedHomogeneousComponent_isWeightedHomogeneous k p))
      h0 m hm
  · rw [weightedHomogeneousComponent_eq_zero' m p fun d hd hdm =>
      hm (Finset.mem_image.mpr ⟨d, hd, hdm⟩), map_zero]

end Approximation3

section Degenerate

variable {g' M : ℕ}

private theorem isHomogeneousInScale_boundary_perm_X (s : PhasePermAction (g' + 1) M) (j : Fin (g' + 1))
    (o : Option (ThetaCharacteristic (g' + 1) M)) :
    isHomogeneousInScale (thetaPolyWeight (g' + 1) M o) (boundaryEval M j (phasePermEndo s (X o))) := by
  cases o with
  | none =>
    simpa [phasePermEndo, boundaryEval, thetaPolyWeight] using is_homogeneous_in_scale_const (g := g') (thetaRootOfUnity M)
  | some a =>
    have h1 : isHomogeneousInScale 0 (algebraMap ℂ (SiegelChartAlgebra g') (thetaRootOfUnity M) ^ (s.2 a : ℕ)) := by
      rw [← map_pow]
      exact is_homogeneous_in_scale_const _
    have h2 : isHomogeneousInScale 1 (if ((s.1 a).1 j : ℕ) = 0 then thetaGenerator M ((s.1 a).erase j) else 0) := by
      split_ifs
      · exact scaled_theta_constant_homogeneous M _
      · exact isHomogeneousInScale_zero 1
    simpa [phasePermEndo, boundaryEval, thetaPolyWeight] using h1.mul h2

private theorem boundary_perm_component_eq_zero (s : PhasePermAction (g' + 1) M) (j : Fin (g' + 1))
    {r : HomogenizedThetaPolynomial (g' + 1) M} (hr : boundaryEval M j (phasePermEndo s r) = 0) (m : ℕ) :
    boundaryEval M j (phasePermEndo s (weightedHomogeneousComponent (thetaPolyWeight (g' + 1) M) m r)) = 0 := by
  have hφ := MvPolynomial.aeval_unique ((boundaryEval M j).comp (phasePermEndo s))
  have hr' : ((boundaryEval M j).comp (phasePermEndo s)) r = 0 := hr
  rw [hφ] at hr'
  have := aeval_weightedComponent_eq_zero
    (fun o => isHomogeneousInScale_boundary_perm_X s j o) hr' m
  change ((boundaryEval M j).comp (phasePermEndo s)) _ = 0
  rw [hφ]
  exact this

private theorem boundaryEval_eq_comp_specialize (j : Fin (g' + 1)) :
    boundaryEval M j = (evalChartAlgebra g' M).comp (aeval fun o : Option (ThetaCharacteristic (g' + 1) M) =>
      o.elim (X none) fun a => if (a.1 j : ℕ) = 0 then X (some (a.erase j)) else 0) := by
  refine MvPolynomial.algHom_ext fun o => ?_
  cases o with
  | none => simp [boundaryEval, evalChartAlgebra]
  | some a =>
    by_cases h : (a.1 j : ℕ) = 0 <;> simp [boundaryEval, evalChartAlgebra, h]

private theorem boundaryEval_mem_subalgebra (j : Fin (g' + 1)) (r : HomogenizedThetaPolynomial (g' + 1) M) :
    boundaryEval M j r ∈ thetaJacobianAlgebra g' M := by
  rw [boundaryEval_eq_comp_specialize]
  exact eval_chart_algebra_mem M _

end Degenerate

private theorem card_symmetricIndex3 (g : ℕ) : Fintype.card (SymmetricIndex g) = g * (g + 1) / 2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

private theorem card_reducedChartIndex_succ (g' : ℕ) :
    Fintype.card (ExtendedSymmetricIndex (g' + 1)) = Fintype.card (ExtendedSymmetricIndex g') + (g' + 1) := by
  simp only [Fintype.card_option, card_symmetricIndex3]
  have h : (g' + 1) * (g' + 1 + 1) = g' * (g' + 1) + (g' + 1) * 2 := by ring
  rw [h, Nat.add_mul_div_right _ _ two_pos]
  ring

private theorem exists_frame_ne_zero {g M : ℕ} {c : ℝ} (hL : IsAdmissibleThetaLevel g c M) :
    ∃ f : Frame g M, frameJacobianForm M f ≠ 0 := by
  obtain ⟨K, -, hIndexJ⟩ := theta_lower_bound_exp g hL.pos3
  obtain ⟨C, hC, hCSpec⟩ := hIndexJ M hL.scaled_adjoint_product_nonneg hL.theta_estimates
  obtain ⟨t, ht⟩ := siegel_coords_nonempty (g := g)
  obtain ⟨Γ, hΓ⟩ := hL.reduction_of_genus_le le_rfl (symmetricMatrixOfCoords t) ht
  have hpos := (mul_pos hC (Real.exp_pos _)).trans_le (hCSpec _ hΓ)
  obtain ⟨f, hf⟩ : ∃ f, thetaFrameDeterminant M (Γ.act (symmetricMatrixOfCoords t)) f ≠ 0 := by
    by_contra! h0
    have hActZero : thetaFrameDeterminant M (Γ.act (symmetricMatrixOfCoords t)) = 0 := funext h0
    rw [hActZero, norm_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨x, hx, hx1⟩ := exists_siegelChart_point hΓ.1 1
  refine ⟨f, fun h0 => hf ?_⟩
  have h := frameJacobianForm_apply M f x
  rw [h0, hx, hx1, one_pow, one_mul] at h
  exact h.symm

private theorem algIndep_theta_of_jacobian_ne_zero {g M : ℕ} (f : Frame g M) (hf : frameJacobianForm M f ≠ 0) :
    AlgebraicIndependent ℚ fun t => thetaGenerator M (f t) := by
  classical
  refine algebraic_independent_of_deriv_det_ne_zero (L := ℂ) _
    (fun t => HeightUnderFieldExtension.holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single t 1)) fun h0 => hf ?_
  have h1 : HeightUnderFieldExtension.holomorphicAlgebra.jacobianDet6 (fun t => thetaGenerator M (f t)) = 0 := by
    rw [HeightUnderFieldExtension.holomorphicAlgebra.jacobianDet6]
    convert h0
  simp [frameJacobianForm, normalizedJacobian, h1]

private theorem height_ge_two_of_boundary_prime_step (hB : Growth4.IntegralExtensionHeightTwo) {g' M : ℕ} (hg' : 1 ≤ g')
    (hFiniteGen : ∀ r : PhasePermAction (g' + 1) M → Fin (g' + 1) → HomogenizedThetaPolynomial (g' + 1) M,
        (∀ s j, ∃ d, (r s j).IsWeightedHomogeneous (thetaPolyWeight (g' + 1) M) d) →
        (∀ s j, boundaryEval M j (phasePermEndo s (r s j)) = 0) →
        (⟨evalChartAlgebra (g' + 1) M (∏ s, ∏ j, r s j), eval_chart_algebra_mem M _⟩ : thetaJacobianAlgebra (g' + 1) M) ∈
          (Ideal.span (Set.range fun σ : {σ : ThetaCharacteristic (g' + 1) 2 → ThetaCharacteristic (g' + 1) M //
            IsParityLift σ} => selectedThetaProduct M σ.1)).radical)
    (hTraceEq12 : thetaJacobianTrdegBound (g' + 1) M) (ihPrev : thetaJacobianTrdegBound g' M)
    (f : Frame (g' + 1) M) (hf : frameJacobianForm M f ≠ 0) (P : NormalThetaPresentation (g' + 1) M)
    (Q : Ideal P.ring) (hQ : Q.IsPrime)
    (hQEvalNeZero2 : ∀ σ, IsParityLift σ → ∀ x : P.ring,
      (x : FunctionField3 (g' + 1)) = algebraMap (SiegelChartAlgebra (g' + 1)) (FunctionField3 (g' + 1)) (selectedThetaProduct M σ).1 →
        x ∈ Q) :
    2 ≤ Q.height := by
  classical
  set ι := IsScalarTower.toAlgHom ℚ (SiegelChartAlgebra (g' + 1)) (FunctionField3 (g' + 1)) with hι
  have hRingMem2 : ∀ F ∈ thetaJacobianAlgebra (g' + 1) M, ι F ∈ P.ring := fun F hF =>
    P.containsSubalgebra (Subalgebra.mem_map.mpr ⟨F, hF, rfl⟩)
  let Θ : HomogenizedThetaPolynomial (g' + 1) M →ₐ[ℚ] P.ring :=
    (ι.comp (evalChartAlgebra (g' + 1) M)).codRestrict P.ring fun r => hRingMem2 _ (eval_chart_algebra_mem M r)
  let S : Subalgebra ℚ P.ring := Θ.range
  let SpecTuple : HomogenizedThetaPolynomial (g' + 1) M →ₐ[ℚ] S := Θ.rangeRestrict
  have hSurj : Function.Surjective SpecTuple := Θ.rangeRestrict_surjective
  have hFrameMem : ∀ a : ThetaCharacteristic (g' + 1) M, thetaFraction M a ∈ P.ring := fun a =>
    Algebra.subset_adjoin ⟨Sum.inl a, rfl⟩
  let θ' : ThetaCharacteristic (g' + 1) M → P.ring := fun a => ⟨thetaFraction M a, hFrameMem a⟩
  have hThetaMem : ∀ a, θ' a ∈ S := fun a =>
    ⟨X (some a), Subtype.ext (by simp [Θ, θ', evalChartAlgebra, thetaFraction, ι])⟩
  have : Algebra.FiniteType ℚ P.ring := Algebra.FiniteType.adjoin_of_finite (Set.finite_range P.generator4)
  have : Algebra.FiniteType ℚ S := Algebra.FiniteType.of_surjective SpecTuple hSurj
  have hPolyMap4 : ∀ p : MvPolynomial (ThetaCharacteristic (g' + 1) M) ℤ,
      eval₂Hom (Int.castRingHom P.ring) θ' p ∈ S := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C n => simp
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p a hp => simpa using mul_mem hp (hThetaMem a)
  let φ : MvPolynomial (ThetaCharacteristic (g' + 1) M) ℤ →+* S :=
    (eval₂Hom (Int.castRingHom P.ring) θ').codRestrict S hPolyMap4
  have hφ : P.ring.val.toRingHom.comp ((algebraMap S P.ring).comp φ) =
      eval₂Hom (Int.castRingHom (FunctionField3 (g' + 1))) (thetaFraction M) :=
    MvPolynomial.ringHom_ext (fun n => by simp [φ]) (fun a => by simp [φ, θ'])
  have : Algebra.IsIntegral S P.ring := by
    refine ⟨fun x => ?_⟩
    obtain ⟨y, hy⟩ := x
    change y ∈ Algebra.adjoin ℚ (Set.range P.generator4) at hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      cases i with
      | inl a => exact isIntegral_algebraMap (x := (⟨θ' a, hThetaMem a⟩ : S))
      | inr e =>
        obtain ⟨q, hq, hRoot⟩ := P.integral e
        refine ⟨q.map φ, hq.map φ, ?_⟩
        rw [Polynomial.eval₂_map]
        apply Subtype.val_injective
        have h := Polynomial.hom_eval₂ q ((algebraMap S P.ring).comp φ) P.ring.val.toRingHom
          ⟨P.generator4 (Sum.inr e), Algebra.subset_adjoin ⟨Sum.inr e, rfl⟩⟩
        rw [hφ] at h
        exact h.trans hRoot
    | algebraMap q => exact isIntegral_algebraMap (x := algebraMap ℚ S q)
    | add a b ha hb iha ihb => exact iha.add ihb
    | mul a b ha hb iha ihb => exact iha.mul ihb
  have hind : AlgebraicIndependent ℚ fun t => SpecTuple (X (some (f t))) := by
    have h := (algIndep_theta_of_jacobian_ne_zero f hf).map' (f := ι) (IsFractionRing.injective _ _)
    refine AlgebraicIndependent.of_comp (P.ring.val.comp S.val) ?_
    convert h using 1
    funext t
    change ι (evalChartAlgebra (g' + 1) M (X (some (f t)))) = ι (thetaGenerator M (f t))
    simp [evalChartAlgebra]
  have hDimGe : (Fintype.card (ExtendedSymmetricIndex (g' + 1)) : WithBot ℕ∞) ≤ ringKrullDim S := by
    refine le_krullDim_of_le_trdeg ℚ S ?_
    simpa using hind.cardinalMk_le_trdeg
  have hDimLe : ringKrullDim S ≤ Fintype.card (ExtendedSymmetricIndex (g' + 1)) :=
    ring_krull_dim_le_of_trdeg_le3 ℚ S
      ((trdeg_le_of_injective S.val Subtype.val_injective).trans (P.trdeg_ring_le hTraceEq12))
  have := hQ
  have key : ∃ (s : PhasePermAction (g' + 1) M) (j : Fin (g' + 1)),
      ∀ r, boundaryEval M j (phasePermEndo s r) = 0 → Θ r ∈ Q := by
    by_contra hcon
    push Not at hcon
    have hhom : ∀ s j, ∃ r : HomogenizedThetaPolynomial (g' + 1) M, (∃ d, r.IsWeightedHomogeneous (thetaPolyWeight (g' + 1) M) d) ∧
        boundaryEval M j (phasePermEndo s r) = 0 ∧ Θ r ∉ Q := by
      intro s j
      obtain ⟨r, hr0, hR⟩ := hcon s j
      by_contra! imported_bound_spec
      apply hR
      rw [← sum_weighted_homogeneous_components (thetaPolyWeight (g' + 1) M) r, map_sum]
      exact Ideal.sum_mem _ fun m _ =>
        imported_bound_spec _ ⟨m, weightedHomogeneousComponent_isWeightedHomogeneous m r⟩
          (boundary_perm_component_eq_zero s j hr0 m)
    choose r hrHomog hr0 hR using hhom
    obtain ⟨n, hn⟩ := hFiniteGen r hrHomog hr0
    let ψ : thetaJacobianAlgebra (g' + 1) M →ₐ[ℚ] P.ring :=
      (ι.comp (thetaJacobianAlgebra (g' + 1) M).val).codRestrict P.ring fun F => hRingMem2 _ F.2
    have hSpanEq : Ideal.span (Set.range fun σ : {σ : ThetaCharacteristic (g' + 1) 2 → ThetaCharacteristic (g' + 1) M //
        IsParityLift σ} => selectedThetaProduct M σ.1) ≤ Q.comap ψ := by
      rw [Ideal.span_le]
      rintro _ ⟨σ, rfl⟩
      exact hQEvalNeZero2 σ.1 σ.2 _ rfl
    have hPowMem := hSpanEq hn
    rw [Ideal.mem_comap, map_pow] at hPowMem
    have hMem := hQ.mem_of_pow_mem n hPowMem
    have heq : ψ ⟨evalChartAlgebra (g' + 1) M (∏ s, ∏ j, r s j), eval_chart_algebra_mem M _⟩ =
        ∏ s, ∏ j, Θ (r s j) := by
      change Θ (∏ s, ∏ j, r s j) = _
      simp only [map_prod]
    rw [heq] at hMem
    obtain ⟨s, -, hs⟩ := Ideal.IsPrime.prod_mem_iff.mp hMem
    obtain ⟨j, -, hj⟩ := Ideal.IsPrime.prod_mem_iff.mp hs
    exact hR s j hj
  obtain ⟨s, j, hsj⟩ := key
  let Ψ := (boundaryEval M j).comp (phasePermEndo s)
  let I : Ideal S := (RingHom.ker Ψ).map SpecTuple
  have hIQ : I.map (algebraMap S P.ring) ≤ Q := by
    change ((RingHom.ker Ψ).map SpecTuple).map (algebraMap S P.ring) ≤ Q
    rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    intro r hr
    exact hsj r hr
  have hquot : ringKrullDim (S ⧸ I) ≤ ringKrullDim (HomogenizedThetaPolynomial (g' + 1) M ⧸ RingHom.ker Ψ) :=
    ringKrullDim_le_of_surjective
      (Ideal.Quotient.lift (RingHom.ker Ψ) ((Ideal.Quotient.mk I).comp SpecTuple.toRingHom)
        fun r hr => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr))
      (Ideal.Quotient.lift_surjective_of_surjective (I := RingHom.ker Ψ) _
        (Ideal.Quotient.mk_surjective.comp hSurj))
  have hKerLiftMem : ∀ q : HomogenizedThetaPolynomial (g' + 1) M ⧸ RingHom.ker Ψ, Ideal.kerLiftAlg Ψ q ∈ thetaJacobianAlgebra g' M := by
    intro q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact boundaryEval_mem_subalgebra j _
  let kerLiftRestrict := (Ideal.kerLiftAlg Ψ).codRestrict (thetaJacobianAlgebra g' M) hKerLiftMem
  have hInjective : Function.Injective kerLiftRestrict := fun a b h =>
    Ideal.kerLiftAlg_injective Ψ (congrArg Subtype.val h)
  have : Nontrivial (HomogenizedThetaPolynomial (g' + 1) M ⧸ RingHom.ker Ψ) := RingHom.domain_nontrivial kerLiftRestrict.toRingHom
  have hDimLe2 : ringKrullDim (HomogenizedThetaPolynomial (g' + 1) M ⧸ RingHom.ker Ψ) ≤ Fintype.card (ExtendedSymmetricIndex g') :=
    ring_krull_dim_le_of_trdeg_le3 ℚ _ ((trdeg_le_of_injective kerLiftRestrict hInjective).trans ihPrev)
  have hcard := card_reducedChartIndex_succ g'
  have hdim : ringKrullDim (S ⧸ I) + 2 ≤ ringKrullDim S := by
    calc ringKrullDim (S ⧸ I) + 2 ≤ (Fintype.card (ExtendedSymmetricIndex g') : WithBot ℕ∞) + 2 := by
          gcongr
          exact hquot.trans hDimLe2
      _ ≤ Fintype.card (ExtendedSymmetricIndex (g' + 1)) := by
          rw [hcard]
          norm_cast
          omega
      _ ≤ ringKrullDim S := hDimGe
  have hI : I ≠ ⊥ := by
    intro hI0
    have h1 : ringKrullDim (S ⧸ I) = ringKrullDim S := by
      rw [hI0]
      exact ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot S)
    have h2 : ringKrullDim S = Fintype.card (ExtendedSymmetricIndex (g' + 1)) := le_antisymm hDimLe hDimGe
    rw [h1, h2] at hdim
    norm_cast at hdim
    omega
  exact hB ℚ S P.ring I Subtype.val_injective hI hdim Q hQ hIQ

theorem NormalThetaPresentation.prime_height_ge_two_of_admissible (hB : Growth4.IntegralExtensionHeightTwo) {g M : ℕ} {c : ℝ}
    (hg : 2 ≤ g) (hL : IsAdmissibleThetaLevel g c M) (hF : ∀ g' ≤ g, thetaJacobianProperties g' M) :
    ∀ (P : NormalThetaPresentation g M) (Q : Ideal P.ring), Q.IsPrime →
      (∀ σ, IsParityLift σ → ∀ x : P.ring,
        (x : FunctionField3 g) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (selectedThetaProduct M σ).1 → x ∈ Q) →
      2 ≤ Q.height := by
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  intro P Q hQ hQEvalNeZero2
  obtain ⟨f, hF2⟩ := exists_frame_ne_zero hL
  exact height_ge_two_of_boundary_prime_step hB (by omega) (boundary_vanishing_product_in_radical (by omega) hL hF)
    (hF (g' + 1) le_rfl).2.1 (hF g' (by omega)).2.1 f hF2 P Q hQ hQEvalNeZero2

theorem NormalThetaPresentation.prime_height_ge_two_eventually (hB : Growth4.IntegralExtensionHeightTwo) (hr : UniformThetaChartReduction) (hf : eventualThetaJacobianProperties)
    {g : ℕ} (hg : 2 ≤ g) : ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → ∀ (P : NormalThetaPresentation g M)
      (Q : Ideal P.ring), Q.IsPrime →
        (∀ σ, IsParityLift σ → ∀ x : P.ring,
          (x : FunctionField3 g) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (selectedThetaProduct M σ).1 → x ∈ Q) →
        2 ≤ Q.height := by
  obtain ⟨c, M₁, hM₁⟩ := exists_eventually_admissible_level hr g
  choose N hN using hf
  refine ⟨max M₁ ((Finset.range (g + 1)).sup N), fun M hM hM2 h4 => ?_⟩
  refine NormalThetaPresentation.prime_height_ge_two_of_admissible hB hg (hM₁ M (le_of_max_le_left hM2) hM h4)
    fun g' hg' => hN g' M hM ?_ h4
  exact (Finset.le_sup (Finset.mem_range.mpr (by omega))).trans (le_of_max_le_right hM2)

end ArithmeticCore.AbelianHeights2
