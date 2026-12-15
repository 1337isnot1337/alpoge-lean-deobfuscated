/- Reading edition
Shows the root-of-unity generator has size at most any bound above 8M², and verifies the
bounded growth property using nonvanishing frame determinants.
-/

module
public import P.AbelianHeights.F.FrameThetaAlgebraicIndependence
public import P.AbelianHeights.A.AlgebraicIndependenceOfThetaConstants
public import P.AbelianHeights.T.ThetaRelationsGiveAlgebraicSize
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 ArithmeticCore.VarietyChartAndMorphismExistence Fintype
open scoped Nat

variable {g M : ℕ}
private theorem algOfSize_mono_of_injective {τ τ' K : Type} [CommRing K] {e : τ' → τ} (he : Function.Injective e) {y : τ → K}
    {x : K} {a b : ℕ} (hab : a ≤ b) (h : AlgOfSize2 a (fun i => y (e i)) x) : AlgOfSize2 b y x := by
  classical
  obtain ⟨H, hHNonneg, hHBound, hHSpec⟩ := h
  have hinj : Function.Injective (Option.map e) := Option.map_injective he
  refine ⟨rename (Option.map e) H, ?_, ⟨?_, ?_⟩, ?_⟩
  · exact fun h0 => hHNonneg (rename_injective _ hinj (h0.trans (map_zero _).symm))
  · exact (totalDegree_rename_le _ H).trans (hHBound.1.trans hab)
  · rw [support_rename_of_injective hinj,
      Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hinj h]
    simp only [coeff_rename_mapDomain _ hinj]
    exact hHBound.2.trans (Nat.pow_le_pow_right two_pos hab)
  · rw [aeval_rename]
    have hy : ((fun o : Option τ => o.elim x y) ∘ Option.map e) = fun o => o.elim x fun i => y (e i) := by
      funext o
      cases o <;> rfl
    rw [hy]
    exact hHSpec

private theorem size_root_generator_le {τ : Type} (y : τ → ThetaFiberFractionField g) (hM : 0 < M) {b : ℕ} (hb : 8 * M ^ 2 ≤ b) :
    AlgOfSize2 b y (thetaGeneratorMap g M (.inl none)) := by
  classical
  set k := 8 * M ^ 2 with hk
  have hKNe : k ≠ 0 := by positivity
  have hRootEval7 : thetaRootOfUnity M ^ k = 1 := by
    have h := (Complex.isPrimitiveRoot_exp k hKNe).pow_eq_one
    rw [thetaRootOfUnity]
    push_cast [hk] at h ⊢
    exact h
  have hSingleNe : (Finsupp.single (none : Option τ) k) ≠ 0 := Finsupp.single_ne_zero.2 hKNe
  have hsupp : (X none ^ k - 1 : MvPolynomial (Option τ) ℤ).support = {Finsupp.single none k, 0} := by
    ext m
    simp only [mem_support_iff, coeff_sub, coeff_X_pow, coeff_one, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : Finsupp.single none k = m
    · subst h1
      simp [hSingleNe, hSingleNe.symm]
    · by_cases h2 : (0 : Option τ →₀ ℕ) = m
      · subst h2
        simp [h1]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  refine ⟨X none ^ k - 1, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro h0
    have := congrArg (fun P : MvPolynomial (Option τ) ℤ => P.support) h0
    simp only [hsupp, support_zero] at this
    exact Finset.insert_ne_empty _ _ this
  · refine (totalDegree_sub _ _).trans ?_
    simp only [totalDegree_X_pow, totalDegree_one]
    omega
  · rw [hsupp, Finset.sum_pair hSingleNe]
    calc _ = 2 := by simp [coeff_X_pow, coeff_one, hSingleNe, hSingleNe.symm]
      _ ≤ 2 ^ b := Nat.le_self_pow (by omega) 2
  · simp only [map_sub, map_pow, aeval_X, map_one, Option.elim, thetaGeneratorMap, Sum.elim_inl]
    rw [AlgHom.commutes, ← map_pow, hRootEval7, map_one, sub_self]

theorem exists_nonzero_frame_and_vector (h : ThetaProductRadicalMembership g M) :
    (∃ f : Frame g M, frameJacobianForm M f ≠ 0) ∧ ∃ E : Fin g → ThetaCharacteristic g M, scaledGradientDet M E ≠ 0 := by
  obtain ⟨t, ht⟩ := siegel_coords_nonempty (g := g)
  obtain ⟨x₀, hx0Mem, hx0Spec⟩ := exists_siegelChart_point (g := g) ht 1
  obtain ⟨σ, hσ, hστ⟩ := h.2 _ ht
  let ev : thetaJacobianAlgebra g M →+* ℂ :=
    (ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.value2 x₀).toRingHom.comp (thetaJacobianAlgebra g M).val.toRingHom
  have hEvNe : ev (selectedThetaProduct M σ) ≠ 0 := by
    change ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.value2 x₀ (selectedThetaProduct M σ).1 ≠ 0
    rw [selectedThetaProduct, SubmonoidClass.coe_finsetProd, map_prod]
    rw [selectedThetaConstantProduct] at hστ
    convert hστ using 1
    refine Finset.prod_congr rfl fun s _ => ?_
    change (thetaGenerator M (σ s)).1 x₀ = _
    rw [scaledThetaConstant_apply, hx0Spec, hx0Mem, one_mul]
  have key : ∀ {ι : Type} (v : ι → thetaJacobianAlgebra g M),
      selectedThetaProduct M σ ∈ (Ideal.span (Set.range v)).radical → ∃ i, (v i : SiegelChartAlgebra g) ≠ 0 := by
    intro ι v hx
    by_contra hWitness
    push Not at hWitness
    have hle : Ideal.span (Set.range v) ≤ RingHom.ker ev :=
      Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; simp [ev, hWitness i])
    exact hEvNe ((RingHom.ker_isPrime ev).radical_le_iff.2 hle hx)
  exact ⟨key _ (h.1 σ hσ).1, key _ (h.1 σ hσ).2⟩

theorem bounded_growth_property_holds : UniformBoundLift := by
  intro G G' hL g M s hParams hs hR
  obtain ⟨hg2, hM, -, -, -, -, -, hTR, -⟩ := hParams
  have hG : Good G := hL.1
  obtain ⟨⟨f, hf⟩, ⟨E, hE⟩⟩ := exists_nonzero_frame_and_vector hTR
  obtain ⟨c, hy⟩ := exists_algebraicIndependent_thetas hM hf hE
  have hMs : M ≤ G^[0] s := by simp only [Function.iterate_zero, id]; omega
  have hgs : g ≤ G^[0] s := by simp only [Function.iterate_zero, id]; omega
  have h2s : 2 ≤ G^[0] s := by simp only [Function.iterate_zero, id]; omega
  have h1 : 1 ≤ G^[1] s := hG.up (i := 0) (by simp only [Function.iterate_zero, id]; omega) (by norm_num)
  have hMg : M ^ g ≤ G^[1] s := hG.twice_pow_le hMs hgs
  have hgg : g * g ≤ G^[1] s := hG.val_prod_le_add hgs hgs
  have hCardFrame : Fintype.card (ThetaCharacteristic g M) ≤ G^[2] s := by
    have : Fintype.card (ThetaCharacteristic g M) = M ^ g * M ^ g := by simp [ThetaCharacteristic]
    rw [this]
    exact hG.val_prod_le_add hMg hMg
  have hCardSub : Fintype.card (SymmetricIndex g) ≤ g * g :=
    (Fintype.card_subtype_le _).trans (by simp)
  have hBI : Fintype.card (ExtendedSymmetricIndex g) ≤ G^[2] s := by
    rw [Fintype.card_option]
    exact hG.val_add_le (hCardSub.trans hgg) h1
  have hCardFrameFun : Fintype.card (Frame g M) ≤ G^[3] s := by
    rw [Fintype.card_fun]
    exact hG.twice_pow_le hCardFrame hBI
  have hCardFunLe : Fintype.card (Fin g → ThetaCharacteristic g M) ≤ G^[3] s := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact hG.twice_pow_le hCardFrame (hG.up hgs (by norm_num))
  have hCardIterateBound : Fintype.card (ThetaCharacteristic g M) ≤ G^[3] s := hG.up hCardFrame (by norm_num)
  have hτ : Fintype.card (ExtendedSymmetricIndex g ⊕ Fin (g + 1)) ≤ G^[3] s := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact hG.val_add_le hBI (hG.val_add_le (hG.up hgs (by norm_num)) (hG.up h1 (by norm_num)))
  have hι : Fintype.card (Option (ThetaCharacteristic g M ⊕ Frame g M ⊕ (Fin g → ThetaCharacteristic g M)) ⊕
      ThetaCharacteristic g M) ≤ G^[7] s := by
    simp only [Fintype.card_sum, Fintype.card_option]
    have h4 := hG.val_add_le hCardFrameFun hCardFunLe
    have h5 := hG.val_add_le (hG.up hCardIterateBound (by norm_num)) h4
    have hStep := hG.val_add_le h5 (hG.up h1 (by norm_num))
    exact hG.val_add_le hStep (hG.up hCardIterateBound (by norm_num))
  have hRootEval7 : 8 * M ^ 2 ≤ G^[3] s :=
    hG.val_prod_le_add ((by norm_num : 8 ≤ 1000).trans (hG.thousand_le_iterate s)) (hG.up (hG.twice_pow_le hMs h2s) (by norm_num))
  have hsG : s ≤ G' s := hL.le (i := 0) (by simp) (by norm_num)
  refine ⟨ExtendedSymmetricIndex g ⊕ Fin (g + 1), inferInstance, _, hy, hL.le hτ (by norm_num), hL.le hι (by norm_num), ?_⟩
  rintro ((_ | o) | a)
  · exact size_root_generator_le _ hM (hL.le hRootEval7 (by norm_num))
  · exact algOfSize_mono_of_injective Sum.inl_injective hsG (alg_of_size_generator hR f o)
  · exact algOfSize_mono_of_injective Function.injective_id hsG (alg_of_size_theta_constant hR f c a)

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
