/- Reading edition
Establishes chain rules for derivations and holomorphic derivatives of polynomial
expressions, extends algebraic relations analytically, differentiates the Eisenstein
vector, and expresses j as 1728E4³ divided by E4³ minus E6².
-/

import Mathlib
import P.AdditionalResults.E.EffectiveModularRelationAssembly
import P.AdditionalResults.A.AnalyticCurvesThroughAlgebraicPoints

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveModularRelations.A

open Filter Topology MvPolynomial ModularUnlikelyIntersections.P ModularFiniteness.Z.GenericPoints

theorem exists_analytic_parametrization {K σ : Type} [Field K] [Algebra K ℂ] [Fintype σ] (P : σ → ℂ) (I : Finset σ)
    (hind : AlgebraicIndependent K fun i : I => P i)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin K (Set.range fun i : I => P i)) (P i))
    (Y : I → ℂ → ℂ) (hY : ∀ i, AnalyticAt ℂ (Y i) 0 ∧ Y i 0 = P i) :
    ∃ g : σ → ℂ → ℂ, (∀ i, AnalyticAt ℂ (g i) 0 ∧ g i 0 = P i) ∧ (∀ i : I, g i =ᶠ[𝓝 0] Y i) ∧
      ∀ F : MvPolynomial σ K, aeval P F = 0 → ∀ᶠ u in 𝓝 0, aeval (fun k => g k u) F = 0 := by
  let e := (Fintype.equivFin I).symm
  obtain ⟨φ, h1, h2, h3⟩ := exists_field_embedding_lift K (fun j => P (e j)) Finset.univ
    (hind.comp (fun j : (Finset.univ : Finset (Fin (Fintype.card I))) => e j) (e.injective.comp Subtype.val_injective))
    (fun j => GermReparam.germOf (Y (e j)) (hY _).1) fun j => (hY _).2
  have hs : (fun j => P (e j)) '' (Finset.univ : Finset (Fin (Fintype.card I))) = Set.range fun i : I => P i := by
    rw [Finset.coe_univ, Set.image_univ]
    exact e.surjective.range_comp fun i : I => P i
  rw [← hs] at halg
  have := IntermediateField.finiteDimensional_adjoin (S := Set.range P) fun z ⟨i, hi⟩ => hi ▸ (halg i).isIntegral
  obtain ⟨η, hEtaAdjoin, hEtaSpec⟩ := exists_finite_extension_lift (IntermediateField.adjoin _ (Set.range P)) φ h1
  have hle : IntermediateField.adjoin K (Set.range P) ≤ (IntermediateField.adjoin (IntermediateField.adjoin K
      ((fun j => P (e j)) '' (Finset.univ : Finset (Fin (Fintype.card I))))) (Set.range P)).restrictScalars K :=
    IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin _ _)
  let θ : IntermediateField.adjoin K (Set.range P) →+* CoordPolynomial := η.comp (IntermediateField.inclusion hle).toRingHom
  choose g g1 g2 using fun f => (θ f).2
  let v : σ → IntermediateField.adjoin K (Set.range P) := fun k => ⟨P k, IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩⟩
  refine ⟨fun k => g (v k), fun k => ⟨g1 _, (congrArg Germ.value (g2 _)).trans (hEtaAdjoin _)⟩, fun i => ?_, fun F hF => ?_⟩
  · obtain ⟨j, rfl⟩ := e.surjective i
    have h4 : θ (v (e j)) = _ := ((congrArg η (Subtype.ext rfl)).trans (hEtaSpec _)).trans (h2 ⟨j, Finset.mem_univ j⟩)
    exact Germ.coe_eq.1 ((g2 _).trans (congrArg Subtype.val h4))
  · have h4 : eval₂ (algebraMap K _) v F = 0 := Subtype.ext ((comp_aeval_apply v (IntermediateField.val _) F).trans hF)
    have h5 := eval₂_comp_left (CoordPolynomial.subtype.comp θ) (algebraMap K _) v F
    rw [h4, map_zero] at h5
    refine Germ.coe_eq.1 ((coe_aeval_eq_eval_germ _ F).trans (Eq.trans ?_ h5.symm))
    congr 1
    · exact RingHom.ext fun c => congrArg Subtype.val ((hEtaSpec _).trans (h3 c)).symm
    · exact funext fun k => g2 _

theorem chain_of_normal {K κ : Type} [Field K] [Algebra K ℂ] [Fintype κ] (H : κ → ℂ → ℂ) (H' : κ → ℂ) (s : ℂ)
    (h : ∀ k, HasDerivAt (H k) (H' k) s) (F : MvPolynomial κ K) :
    HasDerivAt (fun u => aeval (fun k => H k u) F) (∑ k, aeval (fun k => H k s) (pderiv k F) * H' k) s := by
  classical
  induction F using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const s (algebraMap K ℂ c)
  | add p q hp hq => simpa [add_mul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    refine (hp.fun_mul (h i)).congr_deriv ?_
    simp only [pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · rw [Finset.sum_eq_single i (fun k _ hk => by simp [pderiv_X_of_ne hk.symm]) (by simp)]
      simp

theorem sum_pderiv_mul_deriv_eq_zero {K κ : Type} [Field K] [Algebra K ℂ] [Fintype κ] {H : κ → ℂ → ℂ} {H' : κ → ℂ} {s : ℂ}
    (h : ∀ k, HasDerivAt (H k) (H' k) s) {F : MvPolynomial κ K} (hF : ∀ᶠ u in 𝓝 s, aeval (fun k => H k u) F = 0) :
    ∑ k, aeval (fun k => H k s) (pderiv k F) * H' k = 0 :=
  (chain_of_normal H H' s h F).unique ((hasDerivAt_const s 0).congr_of_eventuallyEq hF)

theorem derivation_aeval_chain3 {K κ : Type} [Field K] [Algebra K ℂ] [Fintype κ] (D : Derivation K ℂ ℂ) (y : κ → ℂ)
    (F : MvPolynomial κ K) : D (aeval y F) = ∑ k, aeval y (pderiv k F) * D (y k) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [add_mul, Finset.sum_add_distrib, hp, hq]
  | mul_X p i hp =>
    simp only [pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib, D.leibniz, hp, smul_eq_mul,
      Finset.mul_sum]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · rw [Finset.sum_eq_single i (fun k _ hk => by simp [pderiv_X_of_ne hk.symm]) (by simp)]
      simp

theorem algebraicIndependent_of_pderiv_vanishing {K κ ι : Type} [Field K] [CharZero K] [Algebra K ℂ] (v : κ → ℂ) (e : ι → κ) (he : e.Injective)
    (ht : AlgebraicIndependent K (v ∘ e))
    (hc : ∀ F : MvPolynomial κ K, aeval v F = 0 → ∀ i, i ∉ Set.range e → aeval v (pderiv i F) = 0) :
    AlgebraicIndependent K v := by
  classical
  rw [algebraicIndependent_iff]
  intro F
  induction h : F.totalDegree using Nat.strong_induction_on generalizing F with
  | _ n ih =>
    intro hF
    have h1 : ∀ i, i ∉ Set.range e → pderiv i F = 0 := fun i hi => by
      by_contra h0
      refine h0 (ih _ ?_ _ rfl (hc F hF i hi))
      obtain ⟨m, hm, h2⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 h0) fun s => s.sum fun _ e => e
      rw [mem_support_iff, coeff_pderiv] at hm
      have h3 := le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul hm))
      rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl] at h3
      rw [totalDegree, h2]
      omega
    obtain ⟨G, rfl⟩ := exists_rename_eq_of_vars_subset_range F e he (fun i hi => by
      by_contra hi'
      obtain ⟨m, hm, h2⟩ := (mem_vars_iff_mem_support _).1 hi
      have h3 := coeff_pderiv (i := i) F (m - Finsupp.single i 1)
      rw [h1 i hi', tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2
        (Finsupp.mem_support_iff.1 h2)))] at h3
      exact absurd h3.symm (mul_ne_zero (mem_support_iff.1 hm) (Nat.cast_add_one_ne_zero _)))
    rw [aeval_rename] at hF
    rw [algebraicIndependent_iff.1 ht G hF, map_zero]

theorem hasDerivAt_eisensteinVector2 {z : ℂ} (hz : 0 < z.im) (e : Fin 4) :
    HasDerivAt (fun u => conicParam u e) (2 * Real.pi * Complex.I / 12 * ramanujanVectorField (conicParam z) e) z := by
  obtain ⟨r1, r2, hUpperHalfPlaneRel⟩ := ModularFiniteness.Z.ramanujan_identities_hold ⟨z, hz⟩
  have hπ : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp
  rw [Derivative.normalizedDerivOfComplex, inv_mul_eq_iff_eq_mul₀ hπ] at r1 r2 hUpperHalfPlaneRel
  have d2 := (UpperHalfPlane.mdifferentiableAt_iff.1 (E2_mdifferentiable ⟨z, hz⟩)).hasDerivAt
  have hEfourDeriv := (UpperHalfPlane.mdifferentiableAt_iff.1 (ModularFormClass.holo ModularForm.E₄ ⟨z, hz⟩)).hasDerivAt
  have hEsixDeriv := (UpperHalfPlane.mdifferentiableAt_iff.1 (ModularFormClass.holo ModularForm.E₆ ⟨z, hz⟩)).hasDerivAt
  rw [r1] at d2
  rw [r2] at hEfourDeriv
  rw [hUpperHalfPlaneRel] at hEsixDeriv
  fin_cases e
  · simpa [conicParam, ramanujanVectorField] using ((hasDerivAt_id' z).const_mul (2 * Real.pi * Complex.I)).div_const 12
  · refine d2.congr_deriv ?_
    simp [conicParam, ramanujanVectorField, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
    ring
  · refine hEfourDeriv.congr_deriv ?_
    simp [conicParam, ramanujanVectorField, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
    ring
  · refine hEsixDeriv.congr_deriv ?_
    simp [conicParam, ramanujanVectorField, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
    ring

theorem jInvariant_eq_eisenstein_ratio {z : ℂ} (hz : 0 < z.im) :
    conicParam z 2 ^ 3 - conicParam z 3 ^ 2 ≠ 0 ∧ ModularFiniteness.jComplex z = 1728 * conicParam z 2 ^ 3 / (conicParam z 2 ^ 3 - conicParam z 3 ^ 2) := by
  have h1 := ModularFiniteness.Z.RamanujanArcInputs.e4_cube_sub_e6_sq_ne_zero3 ⟨z, hz⟩
  have h2 := ModularFiniteness.Z.RamanujanArcInputs.jScaled_eq_E4_E6 ⟨z, hz⟩
  rw [ModularFiniteness.jComplex, dif_pos hz, h2]
  rw [← UpperHalfPlane.ofComplex_apply_of_im_pos hz] at h1 ⊢
  exact ⟨h1, rfl⟩

end EffectiveModularRelations.A
