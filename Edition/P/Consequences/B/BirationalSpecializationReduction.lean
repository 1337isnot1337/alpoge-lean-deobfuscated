/- Reading edition
Establishes a conditional reduction for birational specialization by expressing curve
coordinates as rational functions in another pair of generators.
-/

module
public import P.Consequences.C.CurveModelSpecializationAndEmbeddings

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open Polynomial IntermediateField ArithmeticCore.V

open CurveModel in
theorem birational_specialization_reduction : BirationalSpecializationReduction := by
  intro stepProp k _ _ G G' ⟨E, _, _, t, y, s, w, hG, hG'⟩
  classical
  obtain ⟨P₁, Q₁, hQ₁, ht⟩ := exists_divisor (show t ∈ k⟮s, w⟯ by rw [hG'.adjoin_eq]; exact mem_top)
  obtain ⟨P₂, Q₂, hQ₂, hy⟩ := exists_divisor (show y ∈ k⟮s, w⟯ by rw [hG'.adjoin_eq]; exact mem_top)
  obtain ⟨P₃, Q₃, hQ3Ne, hs⟩ := exists_divisor (show s ∈ k⟮t, y⟯ by rw [hG.adjoin_eq]; exact mem_top)
  obtain ⟨P₄, Q₄, hQ4Ne, hw⟩ := exists_divisor (show w ∈ k⟮t, y⟯ by rw [hG.adjoin_eq]; exact mem_top)
  have hl : aeval t G.leadingCoeff ≠ 0 := aeval_ne_zero_of_transcendental hG.transcendental
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hG.natDegree_pos))
  have hl' : aeval s G'.leadingCoeff ≠ 0 := aeval_ne_zero_of_transcendental hG'.transcendental
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hG'.natDegree_pos))
  have hd := eval_derivative_ne_zero_of_model hG'
  obtain ⟨Γ₂, B₂, hB₂, -, exists_specialization⟩ := stepProp k E G' s w 0 hG'
    {t, y, s, w, (Q₃.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹,
      (Q₄.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹, (aeval t G.leadingCoeff)⁻¹,
      ((derivative G').eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹}
  obtain ⟨Γ₁, B₁, hB₁, -, hStepSpec9⟩ := stepProp k E G t y 0 hG
    {t, y, s, w, (Q₁.eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹,
      (Q₂.eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹, (Q₃.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹,
      (Q₄.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹, (aeval s G'.leadingCoeff)⁻¹}
  refine ⟨Γ₁ ∪ Γ₂ ∪ (bivariateCoeffs2 G ∪ bivariateCoeffs2 G' ∪ bivariateCoeffs2 (derivative G') ∪ bivariateCoeffs2 (C G.leadingCoeff) ∪
    bivariateCoeffs2 (C G'.leadingCoeff) ∪ bivariateCoeffs2 P₁ ∪ bivariateCoeffs2 Q₁ ∪ bivariateCoeffs2 P₂ ∪ bivariateCoeffs2 Q₂ ∪ bivariateCoeffs2 P₃ ∪ bivariateCoeffs2 Q₃ ∪
    bivariateCoeffs2 P₄ ∪ bivariateCoeffs2 Q₄), ?_⟩
  intro F _ specDatum hCoeffsMem K _ _ t₁ y₁ hGen
  have hc : ∀ P : k[X][X], (∀ c ∈ bivariateCoeffs2 P, c ∈ Γ₁ ∪ Γ₂ ∪ (bivariateCoeffs2 G ∪ bivariateCoeffs2 G' ∪ bivariateCoeffs2 (derivative G') ∪
      bivariateCoeffs2 (C G.leadingCoeff) ∪ bivariateCoeffs2 (C G'.leadingCoeff) ∪ bivariateCoeffs2 P₁ ∪ bivariateCoeffs2 Q₁ ∪ bivariateCoeffs2 P₂ ∪ bivariateCoeffs2 Q₂ ∪
      bivariateCoeffs2 P₃ ∪ bivariateCoeffs2 Q₃ ∪ bivariateCoeffs2 P₄ ∪ bivariateCoeffs2 Q₄)) → ∀ i j, (P.coeff i).coeff j ∈ specDatum.A :=
    fun P hP => coeff_mem_of_bivariate_coeffs_subset P fun c hc => hCoeffsMem.1 c (hP c hc)
  have cG := hc G (by intro c hc; simp [hc])
  have hGPrimeMem := hc G' (by intro c hc; simp [hc])
  have hDerivMem := hc (derivative G') (by intro c hc; simp [hc])
  have cl : ∀ j, G.leadingCoeff.coeff j ∈ specDatum.A := fun j => by
    simpa using hc (C G.leadingCoeff) (by intro c hc; simp [hc]) 0 j
  have hLeadCoeffMem : ∀ j, G'.leadingCoeff.coeff j ∈ specDatum.A := fun j => by
    simpa using hc (C G'.leadingCoeff) (by intro c hc; simp [hc]) 0 j
  have c₁ := hc P₁ (by intro c hc; simp [hc])
  have d₁ := hc Q₁ (by intro c hc; simp [hc])
  have c₂ := hc P₂ (by intro c hc; simp [hc])
  have d₂ := hc Q₂ (by intro c hc; simp [hc])
  have c₃ := hc P₃ (by intro c hc; simp [hc])
  have d₃ := hc Q₃ (by intro c hc; simp [hc])
  have c₄ := hc P₄ (by intro c hc; simp [hc])
  have hQ4Mem := hc Q₄ (by intro c hc; simp [hc])
  obtain ⟨z, hZSpec, hEvalMem, hzt, hzy, -⟩ := hStepSpec9 K (push K specDatum) ⟨fun g hg => hCoeffsMem.1 g (by simp [hg]), hCoeffsMem.2⟩ t₁ y₁
    (by rw [spec_push, eval_eval_map_eq_eval_two2]; exact hGen.root)
    (by rw [specialize_push, eval_map, ← aeval_def]; exact aeval_ne_zero_of_transcendental hGen.transcendental (specialize_ne_zero_of_monic specDatum hB₁))
  have hGensInA : ∀ x ∈ ({t, y, s, w, (Q₁.eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹,
      (Q₂.eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹, (Q₃.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹,
      (Q₄.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹, (aeval s G'.leadingCoeff)⁻¹} : Finset E), x ∈ z.A :=
    hZSpec.1
  set s₁ := z.val s with hs₁
  set w₁ := z.val w with hw₁
  have ev : ∀ P : k[X][X], (∀ i j, (P.coeff i).coeff j ∈ specDatum.A) → ∀ a b : E, a ∈ z.A → b ∈ z.A →
      _ := fun P hP a b ha hb => eval2_aeval_over_push hEvalMem P hP ha hb
  have ht₁ : t₁ = (spec specDatum P₁).eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ /
      (spec specDatum Q₁).eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ := by
    have hQ := ev Q₁ d₁ s w (hGensInA s (by simp)) (hGensInA w (by simp))
    rw [← hzt, val_eq_div_of_eq_div z (hGensInA t (by simp)) hQ.1 (hGensInA _ (by simp)) hQ₁ ht,
      (ev P₁ c₁ s w (hGensInA s (by simp)) (hGensInA w (by simp))).2, hQ.2]
  have hy₁ : y₁ = (spec specDatum P₂).eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ /
      (spec specDatum Q₂).eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ := by
    have hQ := ev Q₂ d₂ s w (hGensInA s (by simp)) (hGensInA w (by simp))
    rw [← hzy, val_eq_div_of_eq_div z (hGensInA y (by simp)) hQ.1 (hGensInA _ (by simp)) hQ₂ hy,
      (ev P₂ c₂ s w (hGensInA s (by simp)) (hGensInA w (by simp))).2, hQ.2]
  have hS1Eq : s₁ = (spec specDatum P₃).eval₂ (aeval t₁ : F[X] →ₐ[F] K).toRingHom y₁ /
      (spec specDatum Q₃).eval₂ (aeval t₁ : F[X] →ₐ[F] K).toRingHom y₁ := by
    have hQ := ev Q₃ d₃ t y (hGensInA t (by simp)) (hGensInA y (by simp))
    rw [hs₁, val_eq_div_of_eq_div z (hGensInA s (by simp)) hQ.1 (hGensInA _ (by simp)) hQ3Ne hs,
      (ev P₃ c₃ t y (hGensInA t (by simp)) (hGensInA y (by simp))).2, hQ.2, hzt, hzy]
  have hWOneEval : w₁ = (spec specDatum P₄).eval₂ (aeval t₁ : F[X] →ₐ[F] K).toRingHom y₁ /
      (spec specDatum Q₄).eval₂ (aeval t₁ : F[X] →ₐ[F] K).toRingHom y₁ := by
    have hQ := ev Q₄ hQ4Mem t y (hGensInA t (by simp)) (hGensInA y (by simp))
    rw [hw₁, val_eq_div_of_eq_div z (hGensInA w (by simp)) hQ.1 (hGensInA _ (by simp)) hQ4Ne hw,
      (ev P₄ c₄ t y (hGensInA t (by simp)) (hGensInA y (by simp))).2, hQ.2, hzt, hzy]
  have hGSpecEval : (spec specDatum G').eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ = 0 := by
    rw [← (ev G' hGPrimeMem s w (hGensInA s (by simp)) (hGensInA w (by simp))).2, hG'.root, val_zero2]
  have hlc : aeval s₁ (specializePolynomial specDatum G'.leadingCoeff) ≠ 0 := by
    have h := mem_and_val_aeval_over_push hEvalMem _ hLeadCoeffMem (hGensInA s (by simp))
    rw [← h.2]
    exact val_ne_zero_of_inv_mem z h.1 (hGensInA _ (by simp)) hl'
  have hNatDegSpec : (spec specDatum G').natDegree = G'.natDegree :=
    natDegree_spec_of_leading_ne_zero specDatum fun h => hlc (by rw [h, map_zero])
  have hMapNe : (spec specDatum G').map (aeval s₁ : F[X] →ₐ[F] K).toRingHom ≠ 0 := map_spec_ne_zero_of_leading_ne_zero specDatum _ hlc
  have hMapEvalNe : (spec specDatum G').map (evalAdjoinGen s₁) ≠ 0 :=
    map_spec_ne_zero_of_leading_ne_zero specDatum _ fun h => hlc (by rw [← coe_eval_adjoin_gen, h]; rfl)
  have hS1Transc : Transcendental F s₁ :=
    transcendental_of_eval2_div (spec specDatum G') (spec specDatum P₁) (spec specDatum Q₁) hMapNe hGSpecEval (ht₁ ▸ hGen.transcendental)
  have hmem : ∀ x ∈ ({s₁, w₁} : Set K), x ∈ F⟮s₁, w₁⟯ := fun x hx => subset_adjoin F _ hx
  have hadj : F⟮s₁, w₁⟯ = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← hGen.adjoin_eq, adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    have h1 := hmem s₁ (by simp)
    have h2 := hmem w₁ (by simp)
    exact ⟨ht₁ ▸ div_mem (eval₂_mem h1 h2 _) (eval₂_mem h1 h2 _),
      hy₁ ▸ div_mem (eval₂_mem h1 h2 _) (eval₂_mem h1 h2 _)⟩
  have hint := is_integral_adjoin_of_eval_eq_zero hMapEvalNe hGSpecEval
  refine ⟨s₁, w₁, hS1Transc, hadj, hGSpecEval, hNatDegSpec ▸ hG'.natDegree_pos, ?_⟩
  rw [finrank_eq_minpoly_natDegree hadj hint]
  refine le_antisymm ?_ (minpoly_natDegree_le hMapEvalNe hGSpecEval)
  let ι := algebraMap K (AlgebraicClosure K)
  have hIotaAlg : ∀ c : F, ι (algebraMap F K c) = algebraMap F (AlgebraicClosure K) c :=
    fun c => (IsScalarTower.algebraMap_apply F K (AlgebraicClosure K) c).symm
  have hIotaS1Transc : Transcendental F (ι s₁) := fun ⟨p, hp, h0⟩ =>
    hS1Transc ⟨p, hp, ι.injective (by rw [map_aeval_of_map_algebra_map2 ι hIotaAlg, h0, map_zero])⟩
  have hLeadingCoeffNe3 : (aeval (ι s₁) : F[X] →ₐ[F] AlgebraicClosure K).toRingHom (specializePolynomial specDatum G'.leadingCoeff) ≠ 0 := by
    change aeval (ι s₁) _ ≠ 0
    rw [← map_aeval_of_map_algebra_map2 ι hIotaAlg]
    exact (_root_.map_ne_zero ι).mpr hlc
  have hNatDegMap := natDegree_map_of_leadingCoeff_ne_zero (aeval (ι s₁) : F[X] →ₐ[F] AlgebraicClosure K).toRingHom
    (show _ ≠ 0 by rw [leadingCoeff, hNatDegSpec, coeff_spec]; exact hLeadingCoeffNe3)
  rw [← hNatDegMap]
  refine (natDegree_le_of_simple_roots_subset (map_spec_ne_zero_of_leading_ne_zero specDatum _ hLeadingCoeffNe3)
    (Polynomial.map_ne_zero (f := ι.comp (algebraMap F⟮s₁⟯ K)) (minpoly.ne_zero hint)) fun w' hw' => ?_).trans (natDegree_map_le)
  have hw'' : (spec specDatum G').eval₂ (aeval (ι s₁) : F[X] →ₐ[F] AlgebraicClosure K).toRingHom w' = 0 := by
    rwa [IsRoot, eval_map] at hw'
  obtain ⟨z', hzPrime5, hEvalMemPrime, hztPrime, hzPrimeAux, -⟩ := exists_specialization (AlgebraicClosure K) (push _ specDatum)
    ⟨fun g hg => hCoeffsMem.1 g (by simp [hg]), hCoeffsMem.2⟩ (ι s₁) w' (by rw [spec_push, eval_eval_map_eq_eval_two2]; exact hw'')
    (by rw [specialize_push, eval_map, ← aeval_def]; exact aeval_ne_zero_of_transcendental hIotaS1Transc (specialize_ne_zero_of_monic specDatum hB₂))
  have hGensMem : ∀ x ∈ ({t, y, s, w, (Q₃.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹,
      (Q₄.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹, (aeval t G.leadingCoeff)⁻¹,
      ((derivative G').eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹} : Finset E), x ∈ z'.A := hzPrime5.1
  have hPolyEvalMem : ∀ P : k[X][X], (∀ i j, (P.coeff i).coeff j ∈ specDatum.A) → ∀ a b : E, a ∈ z'.A → b ∈ z'.A →
      _ := fun P hP a b ha hb => eval2_aeval_over_push hEvalMemPrime P hP ha hb
  set t' := z'.val t
  set y'' := z'.val y
  have hGEvalZero : (spec specDatum G).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' = 0 := by
    rw [← (hPolyEvalMem G cG t y (hGensMem t (by simp)) (hGensMem y (by simp))).2, hG.root, val_zero2]
  have hlt : aeval t' (specializePolynomial specDatum G.leadingCoeff) ≠ 0 := by
    have h := mem_and_val_aeval_over_push hEvalMemPrime _ cl (hGensMem t (by simp))
    rw [← h.2]
    exact val_ne_zero_of_inv_mem z' h.1 (hGensMem _ (by simp)) hl
  have hIotaS1Eq : ι s₁ = (spec specDatum P₃).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' /
      (spec specDatum Q₃).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' := by
    have hQ := hPolyEvalMem Q₃ d₃ t y (hGensMem t (by simp)) (hGensMem y (by simp))
    rw [← hztPrime, val_eq_div_of_eq_div z' (hGensMem s (by simp)) hQ.1 (hGensMem _ (by simp)) hQ3Ne hs,
      (hPolyEvalMem P₃ c₃ t y (hGensMem t (by simp)) (hGensMem y (by simp))).2, hQ.2]
  have hwv : w' = (spec specDatum P₄).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' /
      (spec specDatum Q₄).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' := by
    have hQ := hPolyEvalMem Q₄ hQ4Mem t y (hGensMem t (by simp)) (hGensMem y (by simp))
    rw [← hzPrimeAux, val_eq_div_of_eq_div z' (hGensMem w (by simp)) hQ.1 (hGensMem _ (by simp)) hQ4Ne hw,
      (hPolyEvalMem P₄ c₄ t y (hGensMem t (by simp)) (hGensMem y (by simp))).2, hQ.2]
  have ht' : Transcendental F t' :=
    transcendental_of_eval2_div (spec specDatum G) (spec specDatum P₃) (spec specDatum Q₃) (map_spec_ne_zero_of_leading_ne_zero specDatum _ hlt) hGEvalZero (hIotaS1Eq ▸ hIotaS1Transc)
  let φ₀ : F⟮t₁⟯ →+* AlgebraicClosure K :=
    (algebraMap F⟮t'⟯ (AlgebraicClosure K)).comp (transcendentalAdjoinEquiv hGen.transcendental ht' : F⟮t₁⟯ →+* F⟮t'⟯)
  have hφ₀ : φ₀.comp (evalAdjoinGen t₁) = (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom :=
    RingHom.ext fun p => by
      simp only [RingHom.comp_apply, φ₀, RingHom.coe_coe, adjoin_equiv_eval_adjoin_gen]
      exact coe_eval_adjoin_gen t' p
  have hz₀ : (minpoly F⟮t₁⟯ y₁).eval₂ φ₀ y'' = 0 := minpoly_root_of_model_root hGen φ₀ y'' (by rw [eval₂_map, hφ₀]; exact hGEvalZero)
  set σ := extend2 hGen φ₀ y'' hz₀
  have hSigmaAlg : ∀ c : F, σ (algebraMap F K c) = algebraMap F (AlgebraicClosure K) c := fun c => by
    rw [IsScalarTower.algebraMap_apply F F⟮t₁⟯ K, extend_algebraMap]
    simp [φ₀]
  have hSigmaT : σ t₁ = t' := by
    have h1 : t₁ = algebraMap F⟮t₁⟯ K (evalAdjoinGen t₁ X) := by simp [evalAdjoinGen]
    rw [h1, extend_algebraMap, ← RingHom.comp_apply, hφ₀]
    simp
  have hSigmaY : σ y₁ = y'' := extend_generator hGen φ₀ y'' hz₀
  have hSigmaS : σ s₁ = ι s₁ := by
    rw [hIotaS1Eq, hS1Eq, map_div₀, map_eval₂ σ hSigmaAlg, map_eval₂ σ hSigmaAlg, hSigmaT, hSigmaY]
  have hSigmaW : σ w₁ = w' := by
    rw [hwv, hWOneEval, map_div₀, map_eval₂ σ hSigmaAlg, map_eval₂ σ hSigmaAlg, hSigmaT, hSigmaY]
  refine ⟨?_, ?_⟩
  · rw [Polynomial.derivative_map, eval_map, ← spec_derivative specDatum G' hGPrimeMem, ← hztPrime, ← hzPrimeAux,
      ← (hPolyEvalMem (derivative G') hDerivMem s w (hGensMem s (by simp)) (hGensMem w (by simp))).2]
    have h := hPolyEvalMem (derivative G') hDerivMem s w (hGensMem s (by simp)) (hGensMem w (by simp))
    exact val_ne_zero_of_inv_mem z' h.1 (hGensMem _ (by simp)) hd
  · have hcomp : ι.comp (algebraMap F⟮s₁⟯ K) = σ.comp (algebraMap F⟮s₁⟯ K) :=
      RingHom.ext fun c => (eq_on_adjoin_simple_of_eq_gen σ ι hSigmaAlg hIotaAlg hSigmaS c.2).symm
    rw [IsRoot, eval_map, hcomp, ← hSigmaW, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]

end ArithmeticResults.Curves2
