/- Reading edition
Bounds the transcendence degree of the field of embedding-invariant constants by 3g − 3
for genus at least two. It uses dual derivations and a Riemann–Roch count of quadratic
differentials.
-/

import P.Arithmetic.S.ScalarExtensionModuliFramework
import P.Arithmetic.P.PlaceOrderAndDivisorDegreeBasics

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.curve2.ModuliFieldBound2

open ArithmeticCore.ValuedFunctionFields IntermediateField Module Cardinal

variable {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]

omit [Algebra ℂ Ω] in
theorem exists_transcendental3 : ∃ x : F, Transcendental Ω x := by
  obtain ⟨x, hx, -⟩ := IsCurveFunctionField.exists_transcendental5 (k := Ω) (F := F)
  exact ⟨x, hx⟩

omit [Algebra ℂ Ω] in
theorem automorphism_isBaseExtension (i : Ω →+* Ω) (j : F ≃+* F)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (i c)) : IsFunctionFieldBaseChange i j.toRingHom := by
  obtain ⟨x, hx⟩ := exists_transcendental3 (Ω := Ω) (F := F)
  refine ⟨hj, ?_, ⟨j.symm x, by simpa using hx⟩⟩
  exact eq_top_iff.2 fun y _ => subset_adjoin _ _ ⟨j.symm y, by simp⟩

theorem invariant_fixed_by_automorphism {μ : Ω} (hμ : μ ∈ fieldOfModuli Ω F) (σ : Ω ≃ₐ[ℂ] Ω) (hσ : LiftsToFunctionField F (σ : Ω → Ω)) :
    σ μ = μ := by
  have := IsCurveFunctionField.isAlgClosed2 (k := Ω) (F := F)
  obtain ⟨j, hj⟩ := hσ
  exact (hμ Ω F (AlgHom.id ℂ Ω) σ.toAlgHom (RingEquiv.refl F).toRingHom j.toRingHom
    (automorphism_isBaseExtension _ (RingEquiv.refl F) fun _ => rfl) (automorphism_isBaseExtension _ j hj)).symm

theorem exists_finset_adjoin_ge_moduli_field (hFiniteGen3 : FiniteSupportForElementLifts) (hS : IntermediateFieldFGAndFixed) :
    ∃ s : Finset Ω, fieldOfModuli Ω F ≤ adjoin ℂ (s : Set Ω) := by
  have := IsCurveFunctionField.isAlgClosed2 (k := Ω) (F := F)
  obtain ⟨s, hs⟩ := hFiniteGen3 Ω F 0
  refine ⟨s, fun μ hμ => (hS ℂ Ω (fieldOfModuli Ω F) (adjoin ℂ (s : Set Ω))).2 inferInstance μ fun σ => ?_⟩
  obtain ⟨j, hj, -⟩ := hs σ.toRingEquiv fun c hc => σ.commutes ⟨c, subset_adjoin _ _ hc⟩
  exact invariant_fixed_by_automorphism hμ (σ.restrictScalars ℂ) ⟨j, hj⟩

omit [Algebra ℂ Ω] in
theorem nonempty_frame7 (hL : FunctionFieldInputs) : Nonempty (Frame Ω F) := by
  obtain ⟨x, hx⟩ := exists_transcendental3 (Ω := Ω) (F := F)
  obtain ⟨D, hD⟩ := hL.valMul2 Ω F x fun c hc => hx (hc ▸ isAlgebraic_algebraMap c)
  exact ⟨⟨x, D, hD⟩⟩

omit [Algebra ℂ Ω] in
theorem finite_dimensional_and_finrank_quadratics (hL : FunctionFieldInputs) (X : Frame Ω F) (hg : 2 ≤ genus2 Ω F) :
    FiniteDimensional Ω (X.R 2 0) ∧ finrank Ω (X.R 2 0) = 3 * genus2 Ω F - 3 := by
  have hCanonDeg : ((2 : ℤ) • X.K + 0 : Divisor2 Ω F).indexWeight = 2 * (2 * (genus2 Ω F : ℤ) - 2) := by
    rw [add_zero, Divisor2.degree_zsmul, hL.degreeAdd Ω F X]
  refine ⟨hL.finiteDim Ω F _, ?_⟩
  have h := hL.weightData Ω F ((2 : ℤ) • X.K + 0) (by rw [hCanonDeg]; omega)
  rw [hCanonDeg] at h
  change finrank Ω (riemannRochSpace2 Ω ((2 : ℤ) • X.K + 0)) = _
  omega

theorem exists_dual_derivations (hD : ChartDerivationReduction) {n : ℕ} (μ : Fin n → Ω) (hμ : AlgebraicIndependent ℂ μ) :
    ∃ d : Fin n → Derivation ℤ Ω Ω, (∀ i, VanishesOnComplex (d i)) ∧
      ∀ i j, d i (μ j) = if j = i then 1 else 0 := by
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset (R := ℂ) hμ.to_subtype_range
  classical
  have key : ∀ i, ∃ d' : Derivation ℤ Ω Ω, VanishesOnComplex d' ∧ ∀ j, d' (μ j) = if j = i then 1 else 0 := by
    intro i
    obtain ⟨d', ⟨h0, h1⟩, -⟩ := (hD ℂ Ω).1 t (↑) ht 0 fun b => if (b : Ω) = μ i then 1 else 0
    refine ⟨d', fun c => by simpa using h0 c, fun j => ?_⟩
    rw [show μ j = ((⟨μ j, hst ⟨j, rfl⟩⟩ : t) : Ω) from rfl, h1]
    simp [hμ.injective.eq_iff, eq_comm]
  choose d hd using key
  exact ⟨d, fun i => (hd i).1, fun i j => (hd i).2 j⟩

theorem independent_moduli_card_le (hL : FunctionFieldInputs) (hP : DerivationLiftProperty) (hD : ChartDerivationReduction) (labelSymm : IsPullbackBy) (hg : 2 ≤ genus2 Ω F)
    {n : ℕ} (μ : Fin n → Ω) (hμ : AlgebraicIndependent ℂ μ) (hM : ∀ i, μ i ∈ fieldOfModuli Ω F) :
    n ≤ 3 * genus2 Ω F - 3 := by
  obtain ⟨X⟩ := nonempty_frame7 (Ω := Ω) (F := F) hL
  obtain ⟨hfin, hrank⟩ := finite_dimensional_and_finrank_quadratics hL X hg
  obtain ⟨-, θ, -, hθ, -, -⟩ := hP Ω F X
  obtain ⟨d, blockDefect, hDerivSpec⟩ := exists_dual_derivations hD μ hμ
  by_contra hn
  have hli : ¬ LinearIndependent Ω (fun i => θ (d i)) := by
    intro h
    have := h.fintype_card_le_finrank
    rw [Module.finrank_linearMap, hrank, finrank_self] at this
    simp at this
    omega
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hli
  have hFlatComb : Flat F (∑ j, c j • d j) := (hθ _).1 (by simpa [map_sum, map_smul] using hc)
  have hCombProp : VanishesOnComplex (∑ j, c j • d j) := fun z => by
    simp [blockDefect _ z]
  have := labelSymm Ω F hg _ hCombProp hFlatComb (μ i) (hM i)
  simp [hDerivSpec] at this
  exact hi this

theorem trdeg_moduli_field_le (hL : FunctionFieldInputs) (hP : DerivationLiftProperty) (hD : ChartDerivationReduction) (labelSymm : IsPullbackBy) (hg : 2 ≤ genus2 Ω F) :
    Algebra.trdeg ℂ (fieldOfModuli Ω F) ≤ (3 * genus2 Ω F - 3 : ℕ) := by
  have : FaithfulSMul ℂ (fieldOfModuli Ω F) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap ℂ _).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℂ (fieldOfModuli Ω F)
  rw [← hs.cardinalMk_eq_trdeg]
  by_contra h
  have h' : #(Fin (3 * genus2 Ω F - 3 + 1)) ≤ #s := by
    rw [mk_fin, Nat.cast_succ, ← succ_natCast]
    exact Order.succ_le_of_lt (not_le.1 h)
  obtain ⟨e⟩ := (le_def _ _).1 h'
  have hind := (hs.1.comp e e.injective).map' (f := (fieldOfModuli Ω F).val) Subtype.val_injective
  have := independent_moduli_card_le hL hP hD labelSymm hg _ hind fun i => (e i : fieldOfModuli Ω F).2
  omega

end ModuliFieldBound2

theorem moduli_trdeg_bound : ModuliFieldBoundStep := by
  intro hL hP hD hFiniteGen3 _ labelSymm hS Ω F _ _ _ _ _ hg
  obtain ⟨s, hs⟩ := ModuliFieldBound2.exists_finset_adjoin_ge_moduli_field (Ω := Ω) (F := F) hFiniteGen3 hS
  exact ⟨(hS ℂ Ω _ _).1 hs ⟨s, rfl⟩, ModuliFieldBound2.trdeg_moduli_field_le hL hP hD labelSymm hg⟩

end ArithmeticCore.ValuedFunctionFields.curve2
