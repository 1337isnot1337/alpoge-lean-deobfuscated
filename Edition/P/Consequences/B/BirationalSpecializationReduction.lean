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
  intro hStep17 k _ _ G G' ⟨E, _, _, t, y, s, w, hG, hG'⟩
  classical
  obtain ⟨P₁, Q₁, hQ₁, ht⟩ := exists_divisor (show t ∈ k⟮s, w⟯ by rw [hG'.adjoin_eq]; exact mem_top)
  obtain ⟨P₂, Q₂, hQ₂, hy⟩ := exists_divisor (show y ∈ k⟮s, w⟯ by rw [hG'.adjoin_eq]; exact mem_top)
  obtain ⟨P₃, Q₃, hQThird, hs⟩ := exists_divisor (show s ∈ k⟮t, y⟯ by rw [hG.adjoin_eq]; exact mem_top)
  obtain ⟨P₄, Q₄, hQFour, hw⟩ := exists_divisor (show w ∈ k⟮t, y⟯ by rw [hG.adjoin_eq]; exact mem_top)
  have hl : aeval t G.leadingCoeff ≠ 0 := aeval_ne_zero_of_transcendental hG.transcendental
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hG.natDegree_pos))
  have hl' : aeval s G'.leadingCoeff ≠ 0 := aeval_ne_zero_of_transcendental hG'.transcendental
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hG'.natDegree_pos))
  have hd := eval_derivative_ne_zero_of_model hG'
  obtain ⟨Γ₂, B₂, hB₂, -, exists_specialization⟩ := hStep17 k E G' s w 0 hG'
    {t, y, s, w, (Q₃.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹,
      (Q₄.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹, (aeval t G.leadingCoeff)⁻¹,
      ((derivative G').eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹}
  obtain ⟨Γ₁, B₁, hB₁, -, hStepSpec9⟩ := hStep17 k E G t y 0 hG
    {t, y, s, w, (Q₁.eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹,
      (Q₂.eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹, (Q₃.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹,
      (Q₄.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹, (aeval s G'.leadingCoeff)⁻¹}
  refine ⟨Γ₁ ∪ Γ₂ ∪ (bivariateCoeffs2 G ∪ bivariateCoeffs2 G' ∪ bivariateCoeffs2 (derivative G') ∪ bivariateCoeffs2 (C G.leadingCoeff) ∪
    bivariateCoeffs2 (C G'.leadingCoeff) ∪ bivariateCoeffs2 P₁ ∪ bivariateCoeffs2 Q₁ ∪ bivariateCoeffs2 P₂ ∪ bivariateCoeffs2 Q₂ ∪ bivariateCoeffs2 P₃ ∪ bivariateCoeffs2 Q₃ ∪
    bivariateCoeffs2 P₄ ∪ bivariateCoeffs2 Q₄), ?_⟩
  intro F _ finiteBlockFiltration hExpansion K _ _ t₁ y₁ hCongr3
  have hc : ∀ P : k[X][X], (∀ c ∈ bivariateCoeffs2 P, c ∈ Γ₁ ∪ Γ₂ ∪ (bivariateCoeffs2 G ∪ bivariateCoeffs2 G' ∪ bivariateCoeffs2 (derivative G') ∪
      bivariateCoeffs2 (C G.leadingCoeff) ∪ bivariateCoeffs2 (C G'.leadingCoeff) ∪ bivariateCoeffs2 P₁ ∪ bivariateCoeffs2 Q₁ ∪ bivariateCoeffs2 P₂ ∪ bivariateCoeffs2 Q₂ ∪
      bivariateCoeffs2 P₃ ∪ bivariateCoeffs2 Q₃ ∪ bivariateCoeffs2 P₄ ∪ bivariateCoeffs2 Q₄)) → ∀ i j, (P.coeff i).coeff j ∈ finiteBlockFiltration.A :=
    fun P hP => coeff_mem_of_bivariate_coeffs_subset P fun c hc => hExpansion.1 c (hP c hc)
  have cG := hc G (by intro c hc; simp [hc])
  have hGPrimeCoeff := hc G' (by intro c hc; simp [hc])
  have hCompatR2 := hc (derivative G') (by intro c hc; simp [hc])
  have cl : ∀ j, G.leadingCoeff.coeff j ∈ finiteBlockFiltration.A := fun j => by
    simpa using hc (C G.leadingCoeff) (by intro c hc; simp [hc]) 0 j
  have hClosure2 : ∀ j, G'.leadingCoeff.coeff j ∈ finiteBlockFiltration.A := fun j => by
    simpa using hc (C G'.leadingCoeff) (by intro c hc; simp [hc]) 0 j
  have c₁ := hc P₁ (by intro c hc; simp [hc])
  have d₁ := hc Q₁ (by intro c hc; simp [hc])
  have c₂ := hc P₂ (by intro c hc; simp [hc])
  have d₂ := hc Q₂ (by intro c hc; simp [hc])
  have c₃ := hc P₃ (by intro c hc; simp [hc])
  have d₃ := hc Q₃ (by intro c hc; simp [hc])
  have c₄ := hc P₄ (by intro c hc; simp [hc])
  have hTri := hc Q₄ (by intro c hc; simp [hc])
  obtain ⟨z, hZSpec13, hEvalMem3, hzt, hzy, -⟩ := hStepSpec9 K (push K finiteBlockFiltration) ⟨fun g hg => hExpansion.1 g (by simp [hg]), hExpansion.2⟩ t₁ y₁
    (by rw [spec_push, eval_eval_map_eq_eval_two2]; exact hCongr3.root)
    (by rw [specialize_push, eval_map, ← aeval_def]; exact aeval_ne_zero_of_transcendental hCongr3.transcendental (specialize_ne_zero_of_monic finiteBlockFiltration hB₁))
  have weightedProjectiveTriple : ∀ x ∈ ({t, y, s, w, (Q₁.eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹,
      (Q₂.eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹, (Q₃.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹,
      (Q₄.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹, (aeval s G'.leadingCoeff)⁻¹} : Finset E), x ∈ z.A :=
    hZSpec13.1
  set s₁ := z.val s with hs₁
  set w₁ := z.val w with hw₁
  have ev : ∀ P : k[X][X], (∀ i j, (P.coeff i).coeff j ∈ finiteBlockFiltration.A) → ∀ a b : E, a ∈ z.A → b ∈ z.A →
      _ := fun P hP a b ha hb => eval2_aeval_over_push hEvalMem3 P hP ha hb
  have ht₁ : t₁ = (spec finiteBlockFiltration P₁).eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ /
      (spec finiteBlockFiltration Q₁).eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ := by
    have hQ := ev Q₁ d₁ s w (weightedProjectiveTriple s (by simp)) (weightedProjectiveTriple w (by simp))
    rw [← hzt, val_eq_div_of_eq_div z (weightedProjectiveTriple t (by simp)) hQ.1 (weightedProjectiveTriple _ (by simp)) hQ₁ ht,
      (ev P₁ c₁ s w (weightedProjectiveTriple s (by simp)) (weightedProjectiveTriple w (by simp))).2, hQ.2]
  have hy₁ : y₁ = (spec finiteBlockFiltration P₂).eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ /
      (spec finiteBlockFiltration Q₂).eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ := by
    have hQ := ev Q₂ d₂ s w (weightedProjectiveTriple s (by simp)) (weightedProjectiveTriple w (by simp))
    rw [← hzy, val_eq_div_of_eq_div z (weightedProjectiveTriple y (by simp)) hQ.1 (weightedProjectiveTriple _ (by simp)) hQ₂ hy,
      (ev P₂ c₂ s w (weightedProjectiveTriple s (by simp)) (weightedProjectiveTriple w (by simp))).2, hQ.2]
  have hSizeSpec5 : s₁ = (spec finiteBlockFiltration P₃).eval₂ (aeval t₁ : F[X] →ₐ[F] K).toRingHom y₁ /
      (spec finiteBlockFiltration Q₃).eval₂ (aeval t₁ : F[X] →ₐ[F] K).toRingHom y₁ := by
    have hQ := ev Q₃ d₃ t y (weightedProjectiveTriple t (by simp)) (weightedProjectiveTriple y (by simp))
    rw [hs₁, val_eq_div_of_eq_div z (weightedProjectiveTriple s (by simp)) hQ.1 (weightedProjectiveTriple _ (by simp)) hQThird hs,
      (ev P₃ c₃ t y (weightedProjectiveTriple t (by simp)) (weightedProjectiveTriple y (by simp))).2, hQ.2, hzt, hzy]
  have hWOneEval : w₁ = (spec finiteBlockFiltration P₄).eval₂ (aeval t₁ : F[X] →ₐ[F] K).toRingHom y₁ /
      (spec finiteBlockFiltration Q₄).eval₂ (aeval t₁ : F[X] →ₐ[F] K).toRingHom y₁ := by
    have hQ := ev Q₄ hTri t y (weightedProjectiveTriple t (by simp)) (weightedProjectiveTriple y (by simp))
    rw [hw₁, val_eq_div_of_eq_div z (weightedProjectiveTriple w (by simp)) hQ.1 (weightedProjectiveTriple _ (by simp)) hQFour hw,
      (ev P₄ c₄ t y (weightedProjectiveTriple t (by simp)) (weightedProjectiveTriple y (by simp))).2, hQ.2, hzt, hzy]
  have hRoot5 : (spec finiteBlockFiltration G').eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ = 0 := by
    rw [← (ev G' hGPrimeCoeff s w (weightedProjectiveTriple s (by simp)) (weightedProjectiveTriple w (by simp))).2, hG'.root, val_zero2]
  have hlc : aeval s₁ (specializePolynomial finiteBlockFiltration G'.leadingCoeff) ≠ 0 := by
    have h := mem_and_val_aeval_over_push hEvalMem3 _ hClosure2 (weightedProjectiveTriple s (by simp))
    rw [← h.2]
    exact val_ne_zero_of_inv_mem z h.1 (weightedProjectiveTriple _ (by simp)) hl'
  have hEstimate20 : (spec finiteBlockFiltration G').natDegree = G'.natDegree :=
    natDegree_spec_of_leading_ne_zero finiteBlockFiltration fun h => hlc (by rw [h, map_zero])
  have hMapAux3 : (spec finiteBlockFiltration G').map (aeval s₁ : F[X] →ₐ[F] K).toRingHom ≠ 0 := map_spec_ne_zero_of_leading_ne_zero finiteBlockFiltration _ hlc
  have hImageAux3 : (spec finiteBlockFiltration G').map (evalAdjoinGen s₁) ≠ 0 :=
    map_spec_ne_zero_of_leading_ne_zero finiteBlockFiltration _ fun h => hlc (by rw [← coe_eval_adjoin_gen, h]; rfl)
  have hStepError : Transcendental F s₁ :=
    transcendental_of_eval2_div (spec finiteBlockFiltration G') (spec finiteBlockFiltration P₁) (spec finiteBlockFiltration Q₁) hMapAux3 hRoot5 (ht₁ ▸ hCongr3.transcendental)
  have hmem : ∀ x ∈ ({s₁, w₁} : Set K), x ∈ F⟮s₁, w₁⟯ := fun x hx => subset_adjoin F _ hx
  have hadj : F⟮s₁, w₁⟯ = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← hCongr3.adjoin_eq, adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    have h1 := hmem s₁ (by simp)
    have h2 := hmem w₁ (by simp)
    exact ⟨ht₁ ▸ div_mem (eval₂_mem h1 h2 _) (eval₂_mem h1 h2 _),
      hy₁ ▸ div_mem (eval₂_mem h1 h2 _) (eval₂_mem h1 h2 _)⟩
  have hint := is_integral_adjoin_of_eval_eq_zero hImageAux3 hRoot5
  refine ⟨s₁, w₁, hStepError, hadj, hRoot5, hEstimate20 ▸ hG'.natDegree_pos, ?_⟩
  rw [finrank_eq_minpoly_natDegree hadj hint]
  refine le_antisymm ?_ (minpoly_natDegree_le hImageAux3 hRoot5)
  let ι := algebraMap K (AlgebraicClosure K)
  have hBaseMap3 : ∀ c : F, ι (algebraMap F K c) = algebraMap F (AlgebraicClosure K) c :=
    fun c => (IsScalarTower.algebraMap_apply F K (AlgebraicClosure K) c).symm
  have hIotaSmul : Transcendental F (ι s₁) := fun ⟨p, hp, h0⟩ =>
    hStepError ⟨p, hp, ι.injective (by rw [map_aeval_of_map_algebra_map2 ι hBaseMap3, h0, map_zero])⟩
  have hLeadingCoeffNe3 : (aeval (ι s₁) : F[X] →ₐ[F] AlgebraicClosure K).toRingHom (specializePolynomial finiteBlockFiltration G'.leadingCoeff) ≠ 0 := by
    change aeval (ι s₁) _ ≠ 0
    rw [← map_aeval_of_map_algebra_map2 ι hBaseMap3]
    exact (_root_.map_ne_zero ι).mpr hlc
  have hgDegree := natDegree_map_of_leadingCoeff_ne_zero (aeval (ι s₁) : F[X] →ₐ[F] AlgebraicClosure K).toRingHom
    (show _ ≠ 0 by rw [leadingCoeff, hEstimate20, coeff_spec]; exact hLeadingCoeffNe3)
  rw [← hgDegree]
  refine (natDegree_le_of_simple_roots_subset (map_spec_ne_zero_of_leading_ne_zero finiteBlockFiltration _ hLeadingCoeffNe3)
    (Polynomial.map_ne_zero (f := ι.comp (algebraMap F⟮s₁⟯ K)) (minpoly.ne_zero hint)) fun w' hw' => ?_).trans (natDegree_map_le)
  have hw'' : (spec finiteBlockFiltration G').eval₂ (aeval (ι s₁) : F[X] →ₐ[F] AlgebraicClosure K).toRingHom w' = 0 := by
    rwa [IsRoot, eval_map] at hw'
  obtain ⟨z', hzPrime5, hzMem7, hzPrimeSpec, hzPrimeAux, -⟩ := exists_specialization (AlgebraicClosure K) (push _ finiteBlockFiltration)
    ⟨fun g hg => hExpansion.1 g (by simp [hg]), hExpansion.2⟩ (ι s₁) w' (by rw [spec_push, eval_eval_map_eq_eval_two2]; exact hw'')
    (by rw [specialize_push, eval_map, ← aeval_def]; exact aeval_ne_zero_of_transcendental hIotaSmul (specialize_ne_zero_of_monic finiteBlockFiltration hB₂))
  have hSpanMem3 : ∀ x ∈ ({t, y, s, w, (Q₃.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹,
      (Q₄.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹, (aeval t G.leadingCoeff)⁻¹,
      ((derivative G').eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹} : Finset E), x ∈ z'.A := hzPrime5.1
  have hEvalEq7 : ∀ P : k[X][X], (∀ i j, (P.coeff i).coeff j ∈ finiteBlockFiltration.A) → ∀ a b : E, a ∈ z'.A → b ∈ z'.A →
      _ := fun P hP a b ha hb => eval2_aeval_over_push hzMem7 P hP ha hb
  set t' := z'.val t
  set y'' := z'.val y
  have hGBound3 : (spec finiteBlockFiltration G).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' = 0 := by
    rw [← (hEvalEq7 G cG t y (hSpanMem3 t (by simp)) (hSpanMem3 y (by simp))).2, hG.root, val_zero2]
  have hlt : aeval t' (specializePolynomial finiteBlockFiltration G.leadingCoeff) ≠ 0 := by
    have h := mem_and_val_aeval_over_push hzMem7 _ cl (hSpanMem3 t (by simp))
    rw [← h.2]
    exact val_ne_zero_of_inv_mem z' h.1 (hSpanMem3 _ (by simp)) hl
  have hSqrtPos : ι s₁ = (spec finiteBlockFiltration P₃).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' /
      (spec finiteBlockFiltration Q₃).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' := by
    have hQ := hEvalEq7 Q₃ d₃ t y (hSpanMem3 t (by simp)) (hSpanMem3 y (by simp))
    rw [← hzPrimeSpec, val_eq_div_of_eq_div z' (hSpanMem3 s (by simp)) hQ.1 (hSpanMem3 _ (by simp)) hQThird hs,
      (hEvalEq7 P₃ c₃ t y (hSpanMem3 t (by simp)) (hSpanMem3 y (by simp))).2, hQ.2]
  have hwv : w' = (spec finiteBlockFiltration P₄).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' /
      (spec finiteBlockFiltration Q₄).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' := by
    have hQ := hEvalEq7 Q₄ hTri t y (hSpanMem3 t (by simp)) (hSpanMem3 y (by simp))
    rw [← hzPrimeAux, val_eq_div_of_eq_div z' (hSpanMem3 w (by simp)) hQ.1 (hSpanMem3 _ (by simp)) hQFour hw,
      (hEvalEq7 P₄ c₄ t y (hSpanMem3 t (by simp)) (hSpanMem3 y (by simp))).2, hQ.2]
  have ht' : Transcendental F t' :=
    transcendental_of_eval2_div (spec finiteBlockFiltration G) (spec finiteBlockFiltration P₃) (spec finiteBlockFiltration Q₃) (map_spec_ne_zero_of_leading_ne_zero finiteBlockFiltration _ hlt) hGBound3 (hSqrtPos ▸ hIotaSmul)
  let φ₀ : F⟮t₁⟯ →+* AlgebraicClosure K :=
    (algebraMap F⟮t'⟯ (AlgebraicClosure K)).comp (transcendentalAdjoinEquiv hCongr3.transcendental ht' : F⟮t₁⟯ →+* F⟮t'⟯)
  have hφ₀ : φ₀.comp (evalAdjoinGen t₁) = (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom :=
    RingHom.ext fun p => by
      simp only [RingHom.comp_apply, φ₀, RingHom.coe_coe, adjoin_equiv_eval_adjoin_gen]
      exact coe_eval_adjoin_gen t' p
  have hz₀ : (minpoly F⟮t₁⟯ y₁).eval₂ φ₀ y'' = 0 := minpoly_root_of_model_root hCongr3 φ₀ y'' (by rw [eval₂_map, hφ₀]; exact hGBound3)
  set σ := extend2 hCongr3 φ₀ y'' hz₀
  have hSigmaF : ∀ c : F, σ (algebraMap F K c) = algebraMap F (AlgebraicClosure K) c := fun c => by
    rw [IsScalarTower.algebraMap_apply F F⟮t₁⟯ K, extend_algebraMap]
    simp [φ₀]
  have hSigmaAux2 : σ t₁ = t' := by
    have h1 : t₁ = algebraMap F⟮t₁⟯ K (evalAdjoinGen t₁ X) := by simp [evalAdjoinGen]
    rw [h1, extend_algebraMap, ← RingHom.comp_apply, hφ₀]
    simp
  have hSigmaY : σ y₁ = y'' := extend_generator hCongr3 φ₀ y'' hz₀
  have hSigmaAux5 : σ s₁ = ι s₁ := by
    rw [hSqrtPos, hSizeSpec5, map_div₀, map_eval₂ σ hSigmaF, map_eval₂ σ hSigmaF, hSigmaAux2, hSigmaY]
  have hSigmaW : σ w₁ = w' := by
    rw [hwv, hWOneEval, map_div₀, map_eval₂ σ hSigmaF, map_eval₂ σ hSigmaF, hSigmaAux2, hSigmaY]
  refine ⟨?_, ?_⟩
  · rw [Polynomial.derivative_map, eval_map, ← spec_derivative finiteBlockFiltration G' hGPrimeCoeff, ← hzPrimeSpec, ← hzPrimeAux,
      ← (hEvalEq7 (derivative G') hCompatR2 s w (hSpanMem3 s (by simp)) (hSpanMem3 w (by simp))).2]
    have h := hEvalEq7 (derivative G') hCompatR2 s w (hSpanMem3 s (by simp)) (hSpanMem3 w (by simp))
    exact val_ne_zero_of_inv_mem z' h.1 (hSpanMem3 _ (by simp)) hd
  · have hcomp : ι.comp (algebraMap F⟮s₁⟯ K) = σ.comp (algebraMap F⟮s₁⟯ K) :=
      RingHom.ext fun c => (eq_on_adjoin_simple_of_eq_gen σ ι hSigmaF hBaseMap3 hSigmaAux5 c.2).symm
    rw [IsRoot, eval_map, hcomp, ← hSigmaW, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]

end ArithmeticResults.Curves2
