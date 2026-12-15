/- Reading edition
Shows transcendence degree is invariant under transport along ring isomorphisms, computes
the quadratic differential space dimension 3g−3 for genus g ≥ 2, and builds base
embeddings of transcendence degree 3g−3 without flat derivations.
-/

import P.Arithmetic.S.ScalarExtensionModuliFramework
import P.Arithmetic.P.PlaceOrderAndDivisorDegreeBasics

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.curve2

namespace GenericCurveConstruction

open Module IntermediateField Cardinal

theorem trdeg_comp_ringEquiv {R S A : Type} [Field R] [Field S] [Field A] [Algebra S A]
    (e : R ≃+* S) :
    @Algebra.trdeg R A _ _ ((algebraMap S A).comp e.toRingHom).toAlgebra = Algebra.trdeg S A := by
  let _ : Algebra R A := ((algebraMap S A).comp e.toRingHom).toAlgebra
  have key : ∀ s : Set A,
      AlgebraicIndependent R ((↑) : s → A) ↔ AlgebraicIndependent S ((↑) : s → A) :=
    fun s =>
    (algebraicIndependent_ringHom_iff_of_comp_eq (x := ((↑) : s → A)) e (RingHom.id A)
      Function.injective_id rfl).symm
  apply le_antisymm
  · exact ciSup_le' fun s => ((key s.1).1 s.2).cardinalMk_le_trdeg
  · exact ciSup_le' fun s => ((key s.1).2 s.2).cardinalMk_le_trdeg

theorem exists_embedding_trdeg_eq_card_subset {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra ℂ Ω] {ι : Type}
    [Finite ι] {b : ι → Ω} (hb : IsTranscendenceBasis ℂ b) (J : Set ι) :
    ∃ ψ : ℂ →+* Ω, (∀ c, algebraMap ℂ Ω c ∈ Set.range ψ) ∧
      (∀ i ∉ J, b i ∈ Set.range ψ) ∧
      @Algebra.trdeg ℂ Ω _ _ ψ.toAlgebra = #J := by
  classical
  let L : IntermediateField ℂ Ω := IntermediateField.adjoin ℂ (b '' Jᶜ)
  let K : IntermediateField L Ω := algebraicClosure L Ω
  have hLSubK : ∀ x ∈ L, x ∈ K := fun x hx => K.algebraMap_mem (⟨x, hx⟩ : L)
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed L
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℂ Ω).injective
  have : CharZero K := RingHom.charZero (algebraMap K Ω)
  have hcont : ℵ₀ < #ℂ := by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  have hCardOmegaLe : #Ω ≤ #ℂ := by
    have h1 := IsAlgClosed.cardinal_le_max_transcendence_basis' b hb
    have h2 : #ι ≤ #ℂ := (Cardinal.lt_aleph0_of_finite ι).le.trans hcont.le
    calc #Ω ≤ max (max #ℂ #ι) ℵ₀ := h1
      _ = #ℂ := by rw [max_eq_left h2, max_eq_left hcont.le]
  have hCardKLe : #K ≤ #Ω := Cardinal.mk_le_of_injective Subtype.val_injective
  have hCardComplexLe : #ℂ ≤ #K :=
    Cardinal.mk_le_of_injective
      (f := fun c : ℂ => (⟨algebraMap ℂ Ω c, hLSubK _ (L.algebraMap_mem c)⟩ : K))
      fun c c' h => (algebraMap ℂ Ω).injective (congrArg Subtype.val h)
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := ℂ) (L := K) hcont
    (Cardinal.eq.mp (le_antisymm hCardComplexLe (hCardKLe.trans hCardOmegaLe)))
  have hrange : ∀ x ∈ K, x ∈ Set.range ((algebraMap K Ω).comp e.toRingHom) := fun x hx =>
    ⟨e.symm ⟨x, hx⟩, by simp⟩
  refine ⟨(algebraMap K Ω).comp e.toRingHom, fun c => hrange _ (hLSubK _ (L.algebraMap_mem c)),
    fun i hi => hrange _ (hLSubK _ (IntermediateField.subset_adjoin ℂ _ ⟨i, hi, rfl⟩)), ?_⟩
  rw [trdeg_comp_ringEquiv]
  have hKL : Algebra.trdeg K Ω = Algebra.trdeg L Ω := by
    have : FaithfulSMul L K :=
      (faithfulSMul_iff_algebraMap_injective L K).mpr (algebraMap L K).injective
    have : FaithfulSMul K Ω :=
      (faithfulSMul_iff_algebraMap_injective K Ω).mpr (algebraMap K Ω).injective
    have h := trdeg_add_eq L K (A := Ω)
    rwa [trdeg_eq_zero, zero_add] at h
  have hTrdegSum : Algebra.trdeg ℂ L + Algebra.trdeg L Ω = #J + #(Jᶜ : Set ι) := by
    have : FaithfulSMul ℂ L :=
      (faithfulSMul_iff_algebraMap_injective ℂ L).mpr (algebraMap ℂ L).injective
    have : FaithfulSMul L Ω :=
      (faithfulSMul_iff_algebraMap_injective L Ω).mpr (algebraMap L Ω).injective
    rw [trdeg_add_eq ℂ L (A := Ω), ← hb.cardinalMk_eq_trdeg, Cardinal.mk_sum_compl]
  have hComplLeTrdeg : #(Jᶜ : Set ι) ≤ Algebra.trdeg ℂ L := by
    have hi : AlgebraicIndependent ℂ
        (fun i : (Jᶜ : Set ι) =>
          (⟨b i, IntermediateField.subset_adjoin ℂ _ ⟨i, i.2, rfl⟩⟩ : L)) :=
      AlgebraicIndependent.of_comp L.val (hb.1.comp _ Subtype.val_injective)
    exact hi.cardinalMk_le_trdeg
  have hJLeTrdeg : #J ≤ Algebra.trdeg L Ω := by
    have h := ((AlgebraicIndependent.iff_adjoin_image_compl J).mp hb.1).2
    have h' : AlgebraicIndependent L (fun j : J => b j) := by
      open scoped algebraAdjoinAdjoin in
      exact IntermediateField.algebraicIndependent_adjoin_iff.mpr h
    exact h'.cardinalMk_le_trdeg
  have hfin : #J + #(Jᶜ : Set ι) < ℵ₀ := by
    rw [Cardinal.mk_sum_compl]; exact Cardinal.lt_aleph0_of_finite ι
  obtain ⟨n1, h1⟩ := Cardinal.lt_aleph0.mp ((self_le_add_right _ _).trans_lt (hTrdegSum ▸ hfin))
  obtain ⟨trdegNat, h2⟩ := Cardinal.lt_aleph0.mp ((self_le_add_left _ _).trans_lt (hTrdegSum ▸ hfin))
  obtain ⟨cardJ, h3⟩ := Cardinal.lt_aleph0.mp (Cardinal.lt_aleph0_of_finite J)
  obtain ⟨cardJCompl, h4⟩ := Cardinal.lt_aleph0.mp (Cardinal.lt_aleph0_of_finite (Jᶜ : Set ι))
  rw [hKL, h2, h3]
  rw [h1, h2, h3, h4] at hTrdegSum
  rw [h1, h4] at hComplLeTrdeg
  rw [h2, h3] at hJLeTrdeg
  norm_cast at hTrdegSum hComplLeTrdeg hJLeTrdeg ⊢
  omega

theorem exists_derivation_expansion2 (hD : ChartDerivationReduction) {Ω : Type} [Field Ω] [Algebra ℂ Ω] {ι : Type}
    [Fintype ι] [DecidableEq ι] {b : ι → Ω} (hb : IsTranscendenceBasis ℂ b) :
    ∃ p : ι → Derivation ℤ Ω Ω,
      ∀ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap ℂ Ω c) = 0) →
        d = ∑ i, d (b i) • p i := by
  have hU := (hD ℂ Ω).1 ι b hb 0
  choose p hp using fun i => (hU (fun j => if j = i then 1 else 0)).exists
  refine ⟨p, fun d hd => ?_⟩
  have hSumApply : ∀ x, (∑ i, d (b i) • p i) x = ∑ i, d (b i) * p i x := fun x => by
    change Derivation.coeFnAddMonoidHom (∑ i, d (b i) • p i) x = _
    rw [map_sum, Finset.sum_apply]
    rfl
  apply (hU fun j => d (b j)).unique
  · exact ⟨fun c => by simpa using hd c, fun j => rfl⟩
  · refine ⟨fun c => ?_, fun j => ?_⟩
    · rw [hSumApply]
      simp [(hp _).1 c]
    · rw [hSumApply]
      simp [(hp _).2 j]

theorem finrank_quadratic_differentials (hL : FunctionFieldInputs) {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]
    [IsCurveFunctionField Ω F] (X : Frame Ω F) (hg : 2 ≤ genus2 Ω F) :
    finrank Ω (X.R 2 0) = 3 * genus2 Ω F - 3 := by
  have hCanonDeg : ((2 : ℤ) • X.K + 0 : Divisor2 Ω F).indexWeight = 2 * (2 * (genus2 Ω F : ℤ) - 2) := by
    rw [add_zero, Divisor2.degree_zsmul, hL.degreeAdd Ω F X]
  have h := hL.weightData Ω F ((2 : ℤ) • X.K + 0) (by rw [hCanonDeg]; omega)
  rw [hCanonDeg] at h
  have h' : (finrank Ω (X.R 2 0) : ℤ) = 3 * genus2 Ω F - 3 := by
    unfold Frame.R
    rw [h]
    ring
  omega

theorem exists_embedding_with_trivial_flat_kernel (hL : FunctionFieldInputs) (hP : DerivationLiftProperty) (hD : ChartDerivationReduction) {Ω F : Type} [Field Ω]
    [Field F] [Algebra ℂ Ω] [Algebra Ω F] [hc : IsCurveFunctionField Ω F] (X : Frame Ω F)
    (hg : 2 ≤ genus2 Ω F) (s : ℕ) (hs : Algebra.trdeg ℂ Ω = s)
    (hWitness : ∀ q ∈ X.R 2 0,
      (∀ (d : Derivation ℤ Ω Ω) a, VanishesOnComplex d → ExtendsDerivation d a → derivationResidueSum X a q = 0) → q = 0) :
    ∃ ψ : ℂ →+* Ω, @Algebra.trdeg ℂ Ω _ _ ψ.toAlgebra = (3 * genus2 Ω F - 3 : ℕ) ∧
      ∀ d : Derivation ℤ Ω Ω, (∀ c, d (ψ c) = 0) → Flat F d → d = 0 := by
  classical
  have : IsAlgClosed Ω := hc.isAlgClosed2
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis ℂ Ω
  have : Finite B := by
    have h := hB.cardinalMk_eq_trdeg
    rw [hs] at h
    exact Cardinal.lt_aleph0_iff_finite.mp (h ▸ Cardinal.natCast_lt_aleph0)
  have : Fintype B := Fintype.ofFinite B
  let b : B → Ω := (↑)
  obtain ⟨p, hpSpec⟩ := exists_derivation_expansion2 hD hB
  obtain ⟨-, θ, hThetaSpec, hThetaZeroIff, -⟩ := hP Ω F X
  let dualFamily : B → Module.Dual Ω (X.R 2 0) := fun i => θ (p i)
  have hDerivVanish : ∀ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap ℂ Ω c) = 0) →
      θ d = ∑ i, d (b i) • dualFamily i := by
    intro d hd
    conv_lhs => rw [hpSpec d hd]
    rw [map_sum]
    simp only [map_smul]
    rfl
  let W : Submodule Ω (Module.Dual Ω (X.R 2 0)) := Submodule.span Ω (Set.range dualFamily)
  have hCoannihBot : W.dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro q hq
    rw [Submodule.mem_dualCoannihilator] at hq
    have hq' : ∀ i, dualFamily i q = 0 := fun i => hq _ (Submodule.subset_span ⟨i, rfl⟩)
    have h0 := hWitness q.1 q.2 fun d a hd ha => by
      rw [hThetaSpec d a ha q, hDerivVanish d hd]
      simp [hq']
    exact (Submodule.mem_bot Ω).mpr (Subtype.ext h0)
  have : FiniteDimensional Ω (X.R 2 0) := hL.finiteDim Ω F _
  have hW : finrank Ω W = 3 * genus2 Ω F - 3 := by
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq W
    rw [hCoannihBot, finrank_bot, add_zero, finrank_quadratic_differentials hL X hg] at h
    exact h
  obtain ⟨κ, a, ha, hSpanEq, hli⟩ := exists_linearIndependent' Ω dualFamily
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = 3 * genus2 Ω F - 3 := by
    rw [← hW, ← finrank_span_eq_card hli, hSpanEq]
  obtain ⟨ψ, hPsiConstants, hPsiSpec, hPsiSpec18⟩ := exists_embedding_trdeg_eq_card_subset hB (Set.range a)
  refine ⟨ψ, ?_, fun d hd hfl => ?_⟩
  · rw [hPsiSpec18, Cardinal.mk_range_eq a ha, Cardinal.mk_fintype, hcard]
  have hdψ : ∀ x ∈ Set.range ψ, d x = 0 := by
    rintro _ ⟨c, rfl⟩
    exact hd c
  have hDConstants : ∀ c, d (algebraMap ℂ Ω c) = 0 := fun c => hdψ _ (hPsiConstants c)
  have hout : ∀ i ∉ Set.range a, d (b i) = 0 := fun i hi => hdψ _ (hPsiSpec i hi)
  have hThetaD : θ d = 0 := (hThetaZeroIff d).2 hfl
  have hsum : ∑ k, d (b (a k)) • (dualFamily ∘ a) k = 0 := by
    rw [← hThetaD, hDerivVanish d hDConstants]
    exact Fintype.sum_of_injective a ha _ _ (fun i hi => by simp [hout i hi]) fun k => rfl
  have hDerivZero : ∀ i, d (b i) = 0 := by
    intro i
    by_cases hi : i ∈ Set.range a
    · obtain ⟨k, rfl⟩ := hi
      exact Fintype.linearIndependent_iff.mp hli _ hsum k
    · exact hout i hi
  calc d = ∑ i, d (b i) • p i := hpSpec d hDConstants
    _ = 0 := by simp only [hDerivZero, zero_smul, Finset.sum_const_zero]

end GenericCurveConstruction

open GenericCurveConstruction in
theorem rigid_model_existence_holds : RigidCurvesStep := by
  intro hL hP hD _ hV g hg
  obtain ⟨Ω, F, _, _, _, _, _, X, s, hgen, hs, hWitness⟩ := hV g hg
  subst hgen
  obtain ⟨ψ, hPsiSpec18, hfl⟩ := exists_embedding_with_trivial_flat_kernel hL hP hD X hg s hs hWitness
  exact ⟨Ω, F, _, _, ψ.toAlgebra, _, inferInstance, rfl, hPsiSpec18, hfl⟩

end ArithmeticCore.ValuedFunctionFields.curve2
