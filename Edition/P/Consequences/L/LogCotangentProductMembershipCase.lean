/- Reading edition
Combines hypotheses on ideals and product membership to establish the parameter-one case
of a logarithmic cotangent statement for group points.
-/

module
public import P.Consequences.M.MultiplicationFormulasAndStabilizers
public import P.Consequences.D.DivisibleStabilizerFixedField
public import P.Consequences.E.ExtendingSpecializationsWithFixedData
public import P.Consequences.D.DenseSubgroupCriterionViaIntegrality

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial

open ExactFormsToStableDerivations DeriveBaseSpanFromDescent IntegralPointReductionStatement IntegralSelfStepsReduction in
theorem log_cotangent_product_case_one : IntegralSelfStepsReduction := by
  intro hCK hIdealLe3 hSI hND _ S K _ _ _ _ P hP S₀ hSZero hDivEq2 F hF T A hA hx
  classical
  obtain ⟨o, ξ, h, hHas, hξ⟩ := id hP
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  have hLogDerivativeEq : ∀ (D : Derivation S.E K K) a, S.logDerivative D P a = S.ω.value2 a o ξ D := fun D a =>
    S.G.sum_term_eq_triple_form S.homogeneous a (D.restrictScalars S.k) hHas h
  obtain ⟨⟨m, e, he⟩, C, hN, hCSpec9⟩ := hCK S.k S.r S.ι S.ρ S.homogeneous S.ω S.spanning S.closed S.E K o ξ h hξ
  have hN' : ∀ D : Derivation S.E K K, PreservesFormImage (logFormLinearMap (E := S.E) S.ω o ξ) D ↔ ∀ f ∈ C, D f = 0 := hN
  have heBound2 : ∀ t, (∃ D, PreservesFormImage (logFormLinearMap (E := S.E) S.ω o ξ) D ∧ logFormLinearMap S.ω o ξ D = t) ↔
      t ∈ Submodule.span K (Set.range fun j a => algebraMap S.E K (e j a)) := he
  intro lam hLamBound D
  have hBasisMem2 : ∀ j, ∑ a, lam a * e j a = 0 := fun j => by
    obtain ⟨D₀, -, hDAux⟩ := (heBound2 _).2 (Submodule.subset_span ⟨j, rfl⟩)
    exact hLamBound (e j) ⟨D₀, funext fun a => (hLogDerivativeEq D₀ a).trans (congrFun hDAux a)⟩
  have hSpan : ∀ t ∈ Submodule.span K (Set.range fun j a => algebraMap S.E K (e j a)),
      ∑ a, lam a • t a = 0 := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨j, rfl⟩ := ht
      have h1 := congrArg (algebraMap S.E K) (hBasisMem2 j)
      simpa only [map_sum, map_mul, map_zero, Algebra.smul_def] using h1
    | zero => simp
    | add t t' _ _ ht ht' => simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, ht, ht', add_zero]
    | smul c t _ ht =>
      have h1 : ∑ a, lam a • (c • t) a = c * ∑ a, lam a • t a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
        ring
      rw [h1, ht, mul_zero]
  suffices hst : PreservesFormImage (logFormLinearMap (E := S.E) S.ω o ξ) D by
    have h1 := hSpan _ ((heBound2 _).1 ⟨D, hst, rfl⟩)
    simpa only [log_form_linear_map_apply, hLogDerivativeEq] using h1
  by_contra hCriterion
  have imported_bound_spec : ∃ D' : Derivation S.E C C, D' ≠ 0 := by
    by_contra imported_bound_spec
    push_neg at imported_bound_spec
    refine hCriterion ((hN' D).2 fun f hf => ?_)
    obtain ⟨c, hc⟩ := exists_algebra_map_eq_of_is_algebraic (C := C)
      (FieldDerivations.isAlgebraic_of_derivations_zero (K := C) (x := ⟨f, hf⟩) fun D' => by rw [imported_bound_spec D']; rfl)
    have hfc : f = algebraMap S.E K c := by
      rw [IsScalarTower.algebraMap_apply S.E C K, hc]
      rfl
    rw [hfc, D.map_algebraMap]
  obtain ⟨D', hD'⟩ := imported_bound_spec
  have hmax : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range := by
    intro f hf
    refine ⟨⟨f, hCSpec9 f fun D hD => ?_⟩, rfl⟩
    obtain ⟨v, hWitness⟩ := FieldDerivations.exists_derivation_over_of_vanishes (C := C) D fun c => (hN' D).1 hD _ c.2
    rw [← hWitness]
    exact hf v
  obtain ⟨hNormLeR, relMatrix2, hLogDerivEq3⟩ := exists_equations_for_span_baseChange e
  have hLamBound4 : ∀ t : Fin S.ω.g → K, (∀ i, ∑ a, relMatrix2 i a • t a = 0) →
      ∃ D, PreservesFormImage (logFormLinearMap (E := S.E) S.ω o ξ) D ∧ logFormLinearMap S.ω o ξ D = t :=
    fun t ht => (heBound2 t).2 ((hLogDerivEq3 K t).1 ht)
  have hSumZero2 : ∀ (v : Derivation C K K) i, ∑ a, relMatrix2 i a • S.ω.value2 a o ξ v = 0 := by
    intro v i
    have hV5 : PreservesFormImage (logFormLinearMap (E := S.E) S.ω o ξ) (v.restrictScalars S.E) :=
      (hN' _).2 fun f hf => v.map_algebraMap ⟨f, hf⟩
    exact (hLogDerivEq3 K _).2 ((heBound2 _).1 ⟨_, hV5, rfl⟩) i
  have hLambdaAux4 : ∀ t : Fin S.ω.g → S.E, (∀ i, ∑ a, relMatrix2 i a * t a = 0) → t ∈ Submodule.span S.E (Set.range e) := by
    intro t ht
    have h1 := (hLogDerivEq3 S.E t).1 fun i => by simpa [smul_eq_mul] using ht i
    simpa using h1
  have hRealization : ∀ j, ∃ v : Derivation C K K, ∀ a, S.ω.value2 a o ξ v = algebraMap S.E K (e j a) := by
    intro j
    obtain ⟨D, hD, hScoreEq⟩ := (heBound2 _).2 (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨v, hWitness⟩ := FieldDerivations.exists_derivation_over_of_vanishes (C := C) D fun c => (hN' D).1 hD _ c.2
    refine ⟨v, fun a => ?_⟩
    rw [show (⇑v : K → K) = ⇑D from funext hWitness]
    exact (log_form_linear_map_apply S.ω o ξ D a).symm.trans (congrFun hScoreEq a)
  obtain ⟨N, n, o', y, hy, hcov⟩ := hIdealLe3 S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.spanning S.closed S.E C K o ξ h hξ
    hmax m hNormLeR e relMatrix2 hLambdaAux4 hSumZero2 hRealization
  obtain ⟨j₀, -⟩ := hcov ⊤ (fun _ => ValuationSubring.mem_top _)
    ⟨o, h.1, by rw [h.2.1]; exact one_ne_zero, fun _ => ValuationSubring.mem_top _⟩
  set w : Derivation S.E C C → Fin hNormLeR → C :=
    fun D i => (n j₀ : C)⁻¹ * ∑ a, relMatrix2 i a • S.ω.value2 a (o' j₀) (y j₀) D
  have hrel : ∀ (D : Derivation S.E K K) (D' : Derivation S.E C C),
      (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
      ∀ i, algebraMap C K (w D' i) = 1 • ∑ a, relMatrix2 i a • S.ω.value2 a o ξ D := by
    intro D D' hD i
    have h1 := (hy j₀).2.2 D D' hD i
    have hnNonneg : (n j₀ : K) ≠ 0 := Nat.cast_ne_zero.2 (hy j₀).1.ne'
    show algebraMap C K ((n j₀ : C)⁻¹ * ∑ a, relMatrix2 i a • S.ω.value2 a (o' j₀) (y j₀) D') = _
    rw [map_mul, map_inv₀, map_natCast, h1, one_smul, nsmul_eq_mul, inv_mul_cancel_left₀ hnNonneg]
  have hFormRelation : ∀ j (D' : Derivation S.E C C) i,
      ∑ a, relMatrix2 i a • S.ω.value2 a (o' j) (y j) D' = n j • w D' i := by
    intro j D' i
    apply (algebraMap C K).injective
    obtain ⟨D, hD⟩ := FieldDerivations.exists_derivation_extension (K := K) D'
    rw [(hy j).2.2 D D' hD i, map_nsmul, hrel D D' hD i, one_smul]
  have hY : ∀ s ∈ S₀, ∃ τ : K →ₐ[S.E] K, S.G.map S.homogeneous (τ.restrictScalars S.k) P = P + S.const K s ∧
      ∀ j l, τ (algebraMap C K (y j l)) = algebraMap C K (y j l) := by
    intro s hs
    obtain ⟨τ, hτ⟩ := ProductCompatibility.Generates2.exists_stabilizer_galois_action S hP
    exact ⟨(τ (.ofAdd ⟨s, hSZero hs⟩) : K →ₐ[S.E] K), hτ _, fun j l =>
      translation_fixes_intermediate_field S hP hSZero hDivEq2 h hHas C hN hs _ (hτ _) _ (y j l).2⟩
  obtain ⟨F', hFPrime4, hBaseCase5⟩ :=
    exists_specialization_with_fixed_data S hHas h.2.1 hξ (fun j l => algebraMap C K (y j l)) hY F hF
  obtain ⟨T₂, hT₂⟩ := hSI S.r N S.ω.Λ S.E K (combinedPointCoords ξ fun j l => algebraMap C K (y j l)) fun O hO hint =>
    hcov O hO hint
  obtain ⟨q, hq, hzEq2⟩ := hND S.k S.r S.ι S.ρ S.homogeneous S.ω S.E C N hNormLeR n o' (fun i => y i.1 i.2) relMatrix2 w
    (fun j => ⟨(hy j).1, (hy j).2.1, hFormRelation j⟩) ⟨D', hD'⟩
    (fun _ h0 => derivation_eq_zero_of_eval_zero (w' := w) hN' hLamBound4 one_pos hrel S.spanning h hξ h0)
    (fun _ hs => derivation_eq_zero_of_stability (w' := w) hN' hLamBound4 one_pos hrel S.spanning S.closed h hξ hs) F' hFPrime4
    (T ∪ T₂)
  have hRename : ∀ q₁ : MvPolynomial (Fin N × Fin (S.r + 1)) S.E,
      aeval (combinedPointCoords ξ fun j l => algebraMap C K (y j l)) (rename (fun i => (some i.1, i.2)) q₁) =
        algebraMap C K (aeval (fun i => y i.1 i.2) q₁) := by
    intro q₁
    rw [aeval_rename, ← aeval_algebraMap_apply]
    rfl
  obtain ⟨q₀, hq₀, hx₀⟩ := hBaseCase5 (rename (fun i => (some i.1, i.2)) q) (by
    rw [hRename]
    exact (map_ne_zero _).2 hq)
  obtain ⟨p, hpAux2, x, hpx, hxo, hxq⟩ : ∃ p ∈ A, ∃ x, p.Has2 x ∧ x o = 1 ∧ eval x q₀ ≠ 0 := by
    by_contra hno
    push_neg at hno
    exact hq₀ (SelfStepsFromUnitMultiplier.aeval_eq_zero_of_zariskiClosure S hA.2 hHas h.2.1 q₀ fun p hp x hx hxo => by
      exact hno p hp x hx hxo)
  have hAevalZero4 : ∀ q' : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q' = 0 → eval x q' = 0 := fun q' hq' => by
    have h1 := (importedLogForms.RationalPoint2.specialises_iff_normalized_aeval hHas hpx h.2.1 hxo).1 (hA.1 hpAux2) q' hq'
    exact h1
  obtain ⟨x', hXPrimeMem4, hXPrimeSpec, hEvalVanish2, hXPrimeAux2, hMapScale⟩ := hx₀ p x hpx hxo hAevalZero4
    (fun σ hσ => by simpa only [one_smul] using (hx p hpAux2).1 σ hσ) hxq
  obtain ⟨O, hTerm, hnot⟩ := hzEq2 (fun i => x' (some i.1, i.2)) (fun i => hXPrimeSpec _ _)
    (fun q₁ hq₁ => by
      have h1 := hEvalVanish2 (rename (fun i => (some i.1, i.2)) q₁) (by rw [hRename, hq₁, map_zero])
      rw [aeval_rename] at h1
      exact h1)
    (by
      rw [aeval_rename] at hMapScale
      exact hMapScale)
  have hint : HasIntegralChartWithEmptyBoundary S.ω.Λ O x := (S.integral_iff_integralAt O hpx).1 (by
    simpa only [one_smul] using (hx p hpAux2).2 O fun t ht => hTerm t (Finset.mem_union_left _ ht))
  have hint' : HasIntegralChartWithEmptyBoundary S.ω.Λ O fun l => x' (none, l) := by
    have h1 : (fun l => x' (none, l)) = x := funext hXPrimeMem4
    rw [h1]
    exact hint
  obtain ⟨j, hj⟩ := hT₂ x' hEvalVanish2 hXPrimeAux2 O (fun t ht => hTerm t (Finset.mem_union_right _ ht)) hint'
  exact hnot j hj

end ArithmeticResults.LogCotangent2
