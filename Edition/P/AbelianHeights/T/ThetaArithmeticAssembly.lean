/- Reading edition
Combines the relation height bound and the gradient kernel result to establish the main
arithmetic theta statement with growth-controlled constants.
-/

module
public import P.AbelianHeights.T.ThetaAuxiliaryLemmas
public import P.AbelianHeights.H.HeightBoundForRelationValues
public import P.AbelianHeights.R.RelationGradientKernelProof

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.LeftBaseConditionReduction
open MvPolynomial ArithmeticCore.V.Vojta NumberField Height Module Matrix CyclotomicSpecialization

theorem theta_statement_of_height_and_kernel (hC : RelationHeightBound) (hK : ThetaTangentNondegeneracy) : LeftBaseConditionReduction := by
  intro hCP M₁ M₂ M₃ G G' hL hFApplied hGBound hPos
  unfold ScaledThetaLiftExistence ForAdmissibleConeData
  intro g M s T R U hInput hTransfer hR hU N hdvd τ hτ L _ _ i y a₀ hy hy1
  have hg2 : 2 ≤ g := hInput.1
  have hM : 0 < M := hInput.2.1
  have hd₁ : M₁ g N ∣ M := (dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans hdvd)
  have hd₂ : M₂ g N ∣ M := (dvd_mul_left _ _).trans ((dvd_mul_right _ _).trans hdvd)
  have hd₃ : M₃ g N ∣ M := (dvd_mul_left _ _).trans hdvd
  have hBoundApp := (hGBound g N hg2).2 M hM hd₂ τ hτ L i y hy
  dsimp only at hBoundApp
  obtain ⟨E₀, hE0Ne⟩ := Function.ne_iff.mp hBoundApp.1
  simp only [Pi.zero_apply] at hE0Ne
  obtain ⟨kappa, hKappaSpec⟩ := hy
  obtain ⟨-, -, ⟨f₀, hf₀⟩, hProgression⟩ := T.vanishing3 τ hτ
  have hDetNeZero : thetaFrameDeterminant M τ (T.frameEquiv f₀) ≠ 0 := by
    intro h; apply hf₀; rw [hProgression, h, mul_zero]
  have hθ : thetaConstant M τ ≠ 0 := by
    intro h0
    apply hDetNeZero
    refine Matrix.det_eq_zero_of_column_eq_zero none fun s => ?_
    simp [h0]
  have hKappaNeZero : kappa ≠ 0 := by
    rintro rfl
    exact hθ (by rw [hKappaSpec, zero_smul])
  have hThetaScaled : ∀ b, kappa⁻¹ * thetaConstant M τ b = i (y b) := by
    intro b
    rw [hKappaSpec, Pi.smul_apply, smul_eq_mul, Function.comp_apply, inv_mul_cancel_left₀ hKappaNeZero]
  obtain ⟨embPoint, hxI, hxProp2, hRootEval, hxW, hxD, ⟨α, hα⟩, hxScale⟩ :=
    hCP g M T τ kappa⁻¹ hτ (inv_ne_zero hKappaNeZero) ⟨_, hE0Ne⟩
  have hInlComp : embPoint ∘ Sum.inl = i ∘ (y ∘ T.thetaEquiv) := by
    funext a
    simp only [Function.comp_apply, hxProp2, hThetaScaled]
  obtain ⟨f, hf, -, hq, hqSpan⟩ := hTransfer.toChartAtlas
  have hSpanIdeal : Ideal.span (Set.range f) ≤ T.cone.I :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (hf j).1)
  choose q hqm hBounded26 hqRoot2 using hq
  have hqMem : ∀ j, (q j).eval₂ (rename Sum.inl).toRingHom (X (.inr j)) ∈ T.cone.I := fun j => hSpanIdeal (hqRoot2 j)
  have hCardLe : Fintype.card T.cone.η ≤ s := by
    obtain ⟨τ', _, coordFunction, hYY, -, hι, -⟩ := hTransfer.sized
    rw [Fintype.card_sum, Fintype.card_sum] at hι
    omega
  let _ : Algebra L ℂ := i.toAlgebra
  have hCompEq : (aeval (R := ℤ) embPoint).toRingHom.comp (rename Sum.inl).toRingHom =
      i.comp (aeval (R := ℤ) (y ∘ T.thetaEquiv)).toRingHom := by
    refine RingHom.ext fun P => ?_
    change aeval embPoint (rename Sum.inl P) = i (aeval (y ∘ T.thetaEquiv) P)
    rw [aeval_rename, map_aeval_int, hInlComp]
  have hRootsVanish : ∀ j, Polynomial.aeval (embPoint (Sum.inr j))
      ((q j).map (aeval (R := ℤ) (y ∘ T.thetaEquiv)).toRingHom) = 0 := by
    intro j
    have h1 : (aeval (R := ℤ) embPoint).toRingHom
        ((q j).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr j))) = 0 := hxI _ (hqMem j)
    rw [Polynomial.hom_eval₂, hCompEq] at h1
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X] at h1
    exact h1
  let L' := IntermediateField.adjoin L (Set.range fun j => embPoint (Sum.inr j))
  have : FiniteDimensional L L' := IntermediateField.finiteDimensional_adjoin
    (by rintro _ ⟨j, rfl⟩; exact ⟨_, (hqm j).map _, by rw [← Polynomial.aeval_def]; exact hRootsVanish j⟩)
  have : NumberField L' := NumberField.of_module_finite L L'
  let i' : L' →+* ℂ := L'.val.toRingHom
  let y' : T.cone.η → L' := fun j => ⟨embPoint (Sum.inr j), IntermediateField.subset_adjoin L _ ⟨j, rfl⟩⟩
  let x : T.cone.θ ⊕ T.cone.η → L' := T.cone.combineConeCoordinates (y ∘ T.thetaEquiv) y'
  have hiComp : i' ∘ x = embPoint := by
    funext u
    rcases u with a | j
    · exact (congrFun hInlComp a).symm
    · rfl
  have hiAeval : ∀ P : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ, i' (aeval x P) = aeval embPoint P := fun P => by
    rw [map_aeval_int, hiComp]
  have hii : i'.comp (algebraMap L L') = i := rfl
  have hFinrankLe : finrank L L' ≤ (s + 1) ^ s := by
    have hL := finrank_adjoin_image_le_prod_degree (K := L) (fun j => embPoint (Sum.inr j))
      (fun j => (q j).natDegree)
      (fun j => ⟨_, (hqm j).map _, Polynomial.natDegree_map_le, hRootsVanish j⟩) Finset.univ
    rw [Finset.coe_univ, Set.image_univ] at hL
    refine hL.trans ((Finset.prod_le_pow_card _ _ (s + 1)
      fun j _ => (hBounded26 j).1.trans s.le_succ).trans ?_)
    rw [Finset.card_univ]
    exact Nat.pow_le_pow_right s.succ_pos hCardLe
  have hfin : finrank ℚ L' = finrank ℚ L * finrank L L' := (Module.finrank_mul_finrank ℚ L L').symm
  set d := finrank ℚ L with hd
  set S := G' (s + N + d) with hS4
  have hDPos : 1 ≤ d := Module.finrank_pos
  obtain ⟨hS1, hS2, hTowerBound⟩ := size_bounds_of_lift hL s N d hDPos
  have hgMLe : g + M ≤ s := by have := hTransfer.level; omega
  have hGLe : G (g + N + M) ≤ S := (hL.1.1 (by omega : g + N + M ≤ s + N)).trans hS1
  have hr0 : (0 : ℝ) < finrank L L' := by exact_mod_cast Module.finrank_pos
  have hcNeZero : (T.c : ℂ) ≠ 0 := by exact_mod_cast T.hCPos9.ne'
  have hy₁ : isScaledEmbedding i' (thetaConstant M τ) (algebraMap L L' ∘ y) := ⟨kappa, hKappaSpec⟩
  have hxh : logHeight (x ∘ Sum.inl) = logHeight (algebraMap L L' ∘ y) :=
    logHeight_comp_equiv T.thetaEquiv (algebraMap L L' ∘ y)
  have hyh : logHeight (algebraMap L L' ∘ y) = finrank L L' * logHeight y := ArithmeticCore.HeightUnderFieldExtension.log_height_algebra_map y
  have hS : (G (g + N + M) : ℝ) ≤ S := by exact_mod_cast hGLe
  refine ⟨L', inferInstance, inferInstance, inferInstance, x, E₀, ?_⟩
  refine ⟨?_, fun a => rfl, hy1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfin]
    calc d * finrank L L' ≤ d * (s + 1) ^ s := Nat.mul_le_mul_left _ hFinrankLe
      _ = (s + 1) ^ s * d := Nat.mul_comm _ _
      _ ≤ S := hS2
  · obtain ⟨n, a, -, hΔ⟩ := (hU α).2
    refine ⟨fun P hP => i'.injective (by rw [hiAeval, map_zero]; exact hxI P hP), α, Ne.isUnit ?_⟩
    show aeval x (U α) ≠ 0
    intro h
    apply hα
    rw [hΔ, map_nsmul, ← hiAeval, h, map_zero, smul_zero]
  · refine ⟨fun h => ?_, f₀, fun h => ?_⟩
    · have h' := congrArg i' h
      rw [map_zero] at h'
      change i' (aeval x (T.D (Subtype.val ∘ E₀))) = 0 at h'
      rw [hiAeval, hxD] at h'
      exact mul_ne_zero (mul_ne_zero hcNeZero (pow_ne_zero _ (inv_ne_zero hKappaNeZero))) hE0Ne h'
    · have h' := congrArg i' h
      rw [map_zero, hiAeval, hxW] at h'
      exact mul_ne_zero (mul_ne_zero hcNeZero (pow_ne_zero _ (inv_ne_zero hKappaNeZero))) hDetNeZero h'
  · intro v hv hVProp hNondeg
    have hvc : ConePolynomialData.IsConeTangent T.cone embPoint (i' ∘ v) := by
      intro P hP
      have h := congrArg i' (hv P hP)
      rw [map_zero, map_sum] at h
      simpa [map_mul, hiAeval] using h
    obtain ⟨μ, B, hB, hMuSpec⟩ := hxScale (i' ∘ v) hvc
    have hKappaInvTheta : kappa⁻¹ * thetaConstant M τ (T.thetaEquiv a₀) = 1 := by
      rw [hThetaScaled, hy1, map_one]
    have hB0 : B = 0 := by
      refine hK g M s R hR τ hτ E₀ hE0Ne (T.thetaEquiv a₀) kappa⁻¹ μ B (by rw [hKappaInvTheta]; exact one_ne_zero) hB fun e e' => ?_
      have h := congrArg i' (hNondeg e e')
      rw [map_zero] at h
      unfold ConePolynomialData.relationPairing at h
      rw [map_sum] at h
      rw [← h]
      refine (Fintype.sum_equiv T.thetaEquiv _ _ fun c => ?_).symm
      have hBc2 := hMuSpec c
      simp only [Function.comp_apply] at hBc2
      rw [map_mul, hiAeval, hBc2, hxProp2]
      congr 1
      change aeval embPoint (aeval _ _) = _
      rw [aeval_aeval_int]
      refine congrArg (fun F => aeval F _) (funext fun o => ?_)
      cases o with
      | none => exact hRootEval
      | some b => simp [hxProp2]
    intro c
    apply i'.injective
    have h0 := hMuSpec a₀
    have h1 := hMuSpec c
    simp only [Function.comp_apply, hVProp, map_zero, hB0, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero, hxProp2, hKappaInvTheta, mul_one] at h0 h1
    have hμ : μ = 0 := by first | exact h0 | exact h0.symm | linear_combination -h0
    rw [h1, hμ, zero_mul, map_zero]
  · have hFG := (hFApplied g hg2 N).2 M hM hd₁ τ hτ L L' i' y (fun fr => aeval x (T.cone.W (T.frameEquiv.symm fr))) hy₁ ⟨(T.c * kappa⁻¹ ^ thetaFrameExponent g)⁻¹, by
      funext fr
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, hiAeval, hxW, Equiv.apply_symm_apply]
      field_simp⟩
    have hw : logHeight (fun fr => aeval x (T.cone.W (T.frameEquiv.symm fr))) = logHeight (fun f => aeval x (T.cone.W f)) :=
      logHeight_comp_equiv T.frameEquiv.symm (fun f => aeval x (T.cone.W f))
    unfold relativeLogHeight3 at hFG
    rw [hw] at hFG
    rw [T.k₁_eq, hxh, hyh]
    push_cast at hFG ⊢
    have hHeightNonneg := logHeight_nonneg (fun f => aeval x (T.cone.W f))
    have key : finrank L L' * (((thetaFrameExponent g : ℝ) - 1 / (N + 1)) * logHeight y) ≤
        logHeight (fun f => aeval x (T.cone.W f)) + finrank L L' * ((G (g + N + M) : ℝ) * d) := by
      have := mul_le_mul_of_nonneg_left hFG hr0.le
      rwa [mul_add, mul_div_cancel₀ _ hr0.ne'] at this
    have hdr : (finrank ℚ L' : ℝ) = d * finrank L L' := by rw [hfin]; push_cast; ring
    rw [hdr]
    nlinarith [mul_le_mul_of_nonneg_right hS (by positivity : (0 : ℝ) ≤ d * finrank L L')]
  · have hBoundExt := (hGBound g N hg2).2 M hM hd₂ τ hτ L' i' (algebraMap L L' ∘ y) hy₁
    dsimp only at hBoundExt
    have h2 := hBoundExt.2 (fun E => aeval x (T.D (Subtype.val ∘ E))) ⟨(T.c * kappa⁻¹ ^ (g + 2))⁻¹, by
      funext E
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, hiAeval, hxD]
      field_simp⟩
    rw [hxh]
    have hRankNonneg : (0 : ℝ) ≤ finrank ℚ L' := by positivity
    change _ ≤ logHeight (fun E => aeval x (T.D (Subtype.val ∘ E))) + _
    nlinarith [mul_le_mul_of_nonneg_right hS hRankNonneg]
  · intro D hD
    obtain ⟨Λ, hΛ⟩ := exists_matrix_theta_gradient_via_minors τ (Subtype.val ∘ E₀) hE0Ne (T.c * kappa⁻¹ ^ (g + 2))
      (mul_ne_zero hcNeZero (pow_ne_zero _ (inv_ne_zero hKappaNeZero)))
    have hH : ∀ e : EvenChar g M, thetaGradient2 τ e =
        (i' ∘ (thetaConeData T R U).coordinate8 x E₀ e) ᵥ* Λ := by
      intro e
      show (fun j => weightedThetaSeries2 {j} M τ 0 e.1) = _
      rw [hΛ e.1]
      congr 1
      funext j
      simp only [Function.comp_apply]
      change _ = i' (aeval x (T.D (Subtype.val ∘ Function.update E₀ j e)))
      rw [hiAeval, hxD, Function.comp_update]
    have hP := (hPos g N hg2).2 M hM hd₃ τ hτ L' i' (algebraMap L L' ∘ y) hy₁ _ Λ hH D hD
    refine energy_condition_mono hP ?_
    rw [hxh]
    have hRankNonneg : (0 : ℝ) ≤ finrank ℚ L' := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hS hRankNonneg]
  · set ζ := aeval x T.root with hζ
    have hiZeta : i' ζ = thetaRootOfUnity M := by rw [hζ, hiAeval, hRootEval]
    have hζ1 : ζ ^ (8 * M ^ 2) = 1 := i'.injective (by rw [map_pow, hiZeta, discriminant_twist_root_pow_eq_one hM, map_one])
    have hb := hC L' (ThetaCharacteristic g M) (T.cone.θ × (thetaConeData T R U).E × (thetaConeData T R U).E × T.cone.θ)
      s (8 * M ^ 2) ζ (algebraMap L L' ∘ y) (fun q => R (T.thetaEquiv q.1) q.2.1 q.2.2.1 (T.thetaEquiv q.2.2.2)) (by positivity)
      hζ1 (fun q => (hR _ _ _).1 _)
    have heq : (fun q : T.cone.θ × (thetaConeData T R U).E × (thetaConeData T R U).E × T.cone.θ =>
        aeval x ((thetaConeData T R U).R q.1 q.2.1 q.2.2.1 q.2.2.2)) =
        fun q => aeval (fun o : Option (ThetaCharacteristic g M) => o.elim ζ (algebraMap L L' ∘ y))
          (R (T.thetaEquiv q.1) q.2.1 q.2.2.1 (T.thetaEquiv q.2.2.2)) := by
      funext q
      change aeval x (aeval _ _) = _
      rw [aeval_aeval_int]
      refine congrArg (fun F => aeval F _) (funext fun o => ?_)
      cases o with
      | none => rfl
      | some b => simp [x, Cone.combineConeCoordinates]
    rw [heq, hxh]
    have hsS : (s : ℝ) ≤ S := by
      have : s ≤ S := le_trans (by omega : s ≤ s + N) ((hL.1.lowerTail (s + N)).le.trans hS1)
      exact_mod_cast this
    have hRankNonneg : (0 : ℝ) ≤ finrank ℚ L' := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hsS hRankNonneg]
  · have hEqnMem : ∀ α i, T.cone.eqn α i ∈ Set.range f := fun α => (hqSpan α).1
    choose n Δ' hn hDeltaFactor hDeltaBounded2 hDetDvd3 hSpanTop7 using fun α => (hqSpan α).2
    have hΔ : ∀ α, ∃ n : ℕ, n ≠ 0 ∧ T.cone.Δ α = n • Δ' α := fun α => ⟨n α, by
      obtain ⟨a, ha⟩ := hn α
      intro h0
      rw [h0] at ha
      exact (pow_ne_zero a (Nat.factorial_ne_zero s)) (Nat.eq_zero_of_zero_dvd ha), hDeltaFactor α⟩
    have hfh : ∀ j, ∃ d, (f j).IsWeightedHomogeneous T.cone.lossWeight d := fun j => (hf j).2.2
    have hqs : ∀ j, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧
        q.eval₂ (rename Sum.inl).toRingHom (X (.inr j)) ∈ Ideal.span (Set.range f) :=
      fun j => ⟨q j, hqm j, hqRoot2 j⟩
    have hMain := refinedCone_bounded T f Δ' hfh hqs hEqnMem hΔ hDetDvd3 hSpanTop7 hTransfer (fun j => (hf j).2.1) hDeltaBounded2
      (fun j => ⟨q j, hqm j, hBounded26 j, hqRoot2 j⟩)
    have hk : thetaFrameExponent g ≤ (s + 2) ^ 2 := theta_frame_exponent_le_sq (by omega)
    have hsz' := cone_is_bounded_mono hMain (N' := 2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d)
      ((Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.le_add_right _ _))
    have hFinrankQLe : finrank ℚ L' ≤ 2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d := by
      rw [hfin]
      calc d * finrank L L' ≤ d * (s + 1) ^ s := Nat.mul_le_mul_left _ hFinrankLe
        _ = (s + 1) ^ s * d := Nat.mul_comm _ _
        _ ≤ _ := Nat.le_add_left _ _
    have hadj : IntermediateField.adjoin L (Set.range y') = ⊤ := by
      apply IntermediateField.lift_injective
      have h1 : Subtype.val '' Set.range y' = Set.range fun j => embPoint (Sum.inr j) := by
        rw [← Set.range_comp]
        rfl
      rw [IntermediateField.lift_adjoin, h1]
      ext z
      rw [IntermediateField.lift, IntermediateField.mem_map]
      exact ⟨fun hz => ⟨⟨z, hz⟩, IntermediateField.mem_top, rfl⟩, fun ⟨w, _, hw⟩ => hw ▸ w.2⟩
    have hrel : ∀ P ∈ (refinedCone T f Δ' hfh hqs hEqnMem hΔ hDetDvd3 hSpanTop7).I,
        aeval ((refinedCone T f Δ' hfh hqs hEqnMem hΔ hDetDvd3 hSpanTop7).combineConeCoordinates (y ∘ T.thetaEquiv) y') P = 0 := by
      intro P hP
      have h2 : i' (aeval x P) = 0 := (hiAeval P).trans (hxI P (hSpanIdeal hP))
      exact (map_eq_zero_iff i' i'.injective).mp h2
    have hdisc := discriminant_bound_of_cone _ _ _ hsz' hFinrankQLe L L' le_rfl (y ∘ T.thetaEquiv) y' hadj hrel
    have hA := log_abs_discr_nonneg48 L
    have hh := logHeight_nonneg (y ∘ T.thetaEquiv)
    have hFinrankLeS : (finrank L L' : ℝ) ≤ S := by
      have : finrank L L' ≤ S := hFinrankLe.trans ((Nat.le_mul_of_pos_right _ hDPos).trans hS2)
      exact_mod_cast this
    have hProdLeS : (discriminantGrowthBound (2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d) : ℝ) * d ≤ S := by
      exact_mod_cast hTowerBound
    have hF : (discriminantGrowthBound (2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d) : ℝ) ≤ S := by
      have : discriminantGrowthBound (2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d) ≤ S :=
        (Nat.le_mul_of_pos_right _ hDPos).trans hTowerBound
      exact_mod_cast this
    have e1 := mul_le_mul_of_nonneg_right hFinrankLeS hA
    have e2 := mul_le_mul_of_nonneg_right hF hh
    have hProdBound : (discriminantGrowthBound (2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d) : ℝ) *
        (logHeight (y ∘ T.thetaEquiv) + d) ≤ S * logHeight (y ∘ T.thetaEquiv) + S := by
      rw [mul_add]
      exact add_le_add e2 hProdLeS
    calc _ ≤ _ := hdisc
      _ ≤ S * Real.log |(discr L : ℝ)| + (S * logHeight (y ∘ T.thetaEquiv) + S) := add_le_add e1 hProdBound
      _ = _ := by ring

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.LeftBaseConditionReduction

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem

public theorem theta_statement_holds : LeftBaseConditionReduction :=
  LeftBaseConditionReduction.theta_statement_of_height_and_kernel LeftBaseConditionReduction.relation_height_bound_holds LeftBaseConditionReduction.theta_tangent_nondegeneracy

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
