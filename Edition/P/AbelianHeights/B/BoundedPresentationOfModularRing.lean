/- Reading edition
Constructs a presentation datum for the modular function ring with all sizes bounded by
twelve growth iterates, combining integrality over theta coordinates, scaled monic
relations and algebraic size estimates.
-/

module
public import P.AbelianHeights.I.IntegralClosureFiniteSpanning
public import P.AbelianHeights.W.WeightedHomogeneousFunctionField
public import P.AbelianHeights.W.WeightDecompositionSizeBounds
public import P.AbelianHeights.R.RationalRootSizeBounds
public import P.AbelianHeights.T.ThetaRelationsGiveAlgebraicSize
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 ArithmeticCore.VarietyChartAndMorphismExistence Fintype
open scoped Nat

variable {g M : ℕ}

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (h : AlgOfSize2 a y x)
    (hab : a ≤ b) : AlgOfSize2 b y x :=
  h.imp fun _ hH => ⟨hH.1, (polynomial_bound_properties2 _ Unit a b _ 0).1 hab hH.2.1, hH.2.2⟩

private theorem graded_family_mono9 {E : IndependentParameterField} {a b : ℕ} {ι : Type} [Fintype ι] {w : ι → E.K} (h : E.StructuralData a w) (hab : a ≤ b) :
    E.StructuralData b w :=
  ⟨h.1.trans hab, h.2.1.trans hab, fun l => alg_of_size_mono2 (h.2.2 l) hab⟩

private theorem univariateCoefficientBound_mono11 {σ : Type} {a b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : UnivariateCoefficientBound a q)
    (hab : a ≤ b) : UnivariateCoefficientBound b q :=
  ⟨h.1.trans hab, fun k => (polynomial_bound_properties2 _ Unit a b _ 0).1 hab (h.2 k)⟩

private theorem alg_of_size_zero {τ K : Type} [CommRing K] (y : τ → K) {b : ℕ} (hb : 1 ≤ b) : AlgOfSize2 b y 0 := by
  refine ⟨X none, X_ne_zero _, (polynomial_bound_properties2 _ Unit 1 b _ 0).1 hb ((polynomial_bound_properties2 _ Unit 1 1 0 0).2.2.1 none), ?_⟩
  simp

private theorem alg_of_size_nat_mul {G : ℕ → ℕ} (hG : Good G) (hSizeBounds3 : Size2.ArithmeticSizeBounds G) (E : IndependentParameterField) {b n : ℕ} {x : E.K}
    (hx : AlgOfSize2 b E.y x) (hn : n ≤ b) : AlgOfSize2 (G^[2] b) E.y ((n : E.K) * x) := by
  have hn' : AlgOfSize2 (G b) E.y ((n : ℤ) : E.K) :=
    (hSizeBounds3 E b x x hx hx).2.2.2.2.2 n (by simpa using hn.trans Nat.lt_two_pow_self.le)
  rw [Int.cast_natCast] at hn'
  exact (hSizeBounds3 E (G b) _ _ hn' (alg_of_size_mono2 hx (hG.lowerTail b).le)).2.1

private theorem monic_relation_scaled {x : FunctionField3 g} {b c k : ℕ} (hkPos11 : 0 < k) (hk : k ^ b ≤ 2 ^ c)
    {q : Polynomial (MvPolynomial (ThetaCharacteristic g M) ℤ)} (hqm : q.Monic) (hqb : UnivariateCoefficientBound b q)
    (hq : q.eval₂ (eval₂Hom (Int.castRingHom (FunctionField3 g)) (thetaFraction M)) x = 0) :
    ∃ q' : Polynomial (MvPolynomial (ThetaCharacteristic g M) ℤ), q'.Monic ∧ UnivariateCoefficientBound (b + c) q' ∧
      q'.eval₂ (eval₂Hom (Int.castRingHom (FunctionField3 g)) (thetaFraction M)) ((k : FunctionField3 g) * x) = 0 := by
  refine ⟨q.scaleRoots (k : MvPolynomial (ThetaCharacteristic g M) ℤ), (Polynomial.monic_scaleRoots_iff _).mpr hqm,
    ⟨?_, fun i => ?_⟩, ?_⟩
  · rw [Polynomial.natDegree_scaleRoots]
    exact hqb.1.trans (Nat.le_add_right _ _)
  · rw [Polynomial.coeff_scaleRoots, ← map_natCast (C : ℤ →+* MvPolynomial (ThetaCharacteristic g M) ℤ), ← map_pow]
    refine (polynomial_bound_properties2 _ Unit b c _ _).2.2.2.2.2.2.1 (hqb.2 i) ((polynomial_bound_properties2 _ Unit c c 0 0).2.2.2.1 _ ?_)
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    exact (Nat.pow_le_pow_right hkPos11 ((Nat.sub_le _ _).trans hqb.1)).trans hk
  · simpa using Polynomial.scaleRoots_eval₂_eq_zero (eval₂Hom (Int.castRingHom (FunctionField3 g)) (thetaFraction M))
      (s := (k : MvPolynomial (ThetaCharacteristic g M) ℤ)) hq

private theorem sum_range_ite_lt_eq_min {α : Type} [AddCommMonoid α] (f : ℕ → α) (a b : ℕ) :
    ∑ d ∈ Finset.range a, (if d < b then f d else 0) = ∑ d ∈ Finset.range (min a b), f d := by
  rw [← Finset.sum_filter]
  congr 1
  ext d
  simp [lt_min_iff]

private theorem is_integral_trans_of_forall_mem2 {L : Type} [Field L] [Algebra ℚ L] {R S : Subalgebra ℚ L}
    (h : ∀ a ∈ S, IsIntegral R a) {x : L} (hx : IsIntegral S x) : IsIntegral R x := by
  let f : S →+* integralClosure R L := (algebraMap S L).codRestrict (integralClosure R L) fun a => h a a.2
  obtain ⟨p, hMonic19, hp⟩ := hx
  exact isIntegral_trans x ⟨p.map f, hMonic19.map _, by rwa [Polynomial.eval₂_map]⟩

private theorem is_integral_of_mem_subalgebra7 {L : Type} [Field L] [Algebra ℚ L] {R : Subalgebra ℚ L} {x : L} (hx : x ∈ R) :
    IsIntegral R x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : R))

private theorem mem_of_nat_mul_mem {S : Subalgebra ℚ (FunctionField3 g)} {x : FunctionField3 g} {n : ℕ}
    (hn : 0 < n) (h : (n : FunctionField3 g) * x ∈ S) : x ∈ S := by
  have hn' : (n : FunctionField3 g) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ (FunctionField3 g))]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hn.ne')
  have h' := S.smul_mem h ((n : ℚ)⁻¹)
  rwa [Algebra.smul_def, map_inv₀, map_natCast, inv_mul_cancel_left₀ hn'] at h'

private theorem adjoin_theta_constants_le :
    Algebra.adjoin ℚ (Set.range (thetaFraction (g := g) M)) ≤ thetaJacobianAlgebraImage g M :=
  Algebra.adjoin_le (by
    rintro _ ⟨a, rfl⟩
    exact Subalgebra.mem_map.mpr ⟨thetaGenerator M a, theta_constant_mem_jacobian_algebra M a, rfl⟩)

private theorem algebra_map_mem_adjoin_theta_constants {r : SiegelChartAlgebra g}
    (hr : r ∈ Algebra.adjoin ℚ (Set.range (thetaGenerator (g := g) M))) :
    algebraMap (SiegelChartAlgebra g) (FunctionField3 g) r ∈ Algebra.adjoin ℚ (Set.range (thetaFraction (g := g) M)) := by
  set f := IsScalarTower.toAlgHom ℚ (SiegelChartAlgebra g) (FunctionField3 g)
  have h : f r ∈ (Algebra.adjoin ℚ (Set.range (thetaGenerator (g := g) M))).map f :=
    Subalgebra.mem_map.mpr ⟨r, hr, rfl⟩
  rw [AlgHom.map_adjoin] at h
  refine Algebra.adjoin_mono ?_ h
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact ⟨a, rfl⟩

private theorem finite_span_of_theta_constants {s : Finset (SiegelChartAlgebra g)}
    (hs : (thetaJacobianAlgebra g M : Set (SiegelChartAlgebra g)) =
      Submodule.span (Algebra.adjoin ℚ (Set.range (thetaGenerator (g := g) M))) (s : Set (SiegelChartAlgebra g)))
    (N : Submodule (Algebra.adjoin ℚ (Set.range (thetaFraction (g := g) M))) (FunctionField3 g))
    (hN : ∀ F ∈ s, algebraMap (SiegelChartAlgebra g) (FunctionField3 g) F ∈ N) {y : FunctionField3 g}
    (hy : y ∈ thetaJacobianAlgebraImage g M) : y ∈ N := by
  obtain ⟨F, hF, rfl⟩ := Subalgebra.mem_map.mp hy
  have hF' : F ∈ Submodule.span (Algebra.adjoin ℚ (Set.range (thetaGenerator (g := g) M))) (s : Set _) := by
    rw [← SetLike.mem_coe, ← hs]; exact hF
  clear hF hy
  induction hF' using Submodule.span_induction with
  | mem x hx => exact hN x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact N.add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    exact N.smul_mem (⟨_, algebra_map_mem_adjoin_theta_constants a.2⟩ : Algebra.adjoin ℚ _) hx

private theorem is_integral_of_mem_finite_extension (hfin : thetaJacobianModuleFinite g M) {x : FunctionField3 g}
    (hx : x ∈ thetaJacobianAlgebraImage g M) : IsIntegral (Algebra.adjoin ℚ (Set.range (thetaFraction (g := g) M))) x := by
  classical
  obtain ⟨s, hs⟩ := hfin
  set thetaAdjoin := Algebra.adjoin ℚ (Set.range (thetaFraction (g := g) M))
  set f := IsScalarTower.toAlgHom ℚ (SiegelChartAlgebra g) (FunctionField3 g)
  set N : Submodule thetaAdjoin (FunctionField3 g) := Submodule.span thetaAdjoin (f '' (s : Set (SiegelChartAlgebra g)))
  have hsub₁ : ∀ y ∈ thetaJacobianAlgebraImage g M, y ∈ N := fun y hy =>
    finite_span_of_theta_constants hs N (fun F hF => Submodule.subset_span ⟨F, hF, rfl⟩) hy
  have hNSubset : ∀ y ∈ N, y ∈ thetaJacobianAlgebraImage g M := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨F, hFs, rfl⟩ := hx
      exact Subalgebra.mem_map.mpr ⟨F, by rw [← SetLike.mem_coe, hs]; exact Submodule.subset_span hFs, rfl⟩
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul a x _ hx =>
      rw [Subalgebra.smul_def]
      exact mul_mem (adjoin_theta_constants_le a.2) hx
  refine isIntegral_of_smul_mem_submodule N ?_ ⟨s.image f, by rw [Finset.coe_image]⟩ x
    fun n hn => hsub₁ _ (mul_mem hx (hNSubset n hn))
  exact fun h => one_ne_zero ((Submodule.mem_bot _).mp (h ▸ hsub₁ 1 (one_mem _)))

private theorem generator_mem_integralSubalgebra (o : Option (ThetaCharacteristic g M ⊕ Frame g M ⊕ (Fin g → ThetaCharacteristic g M))) :
    thetaGenerator2 g M o ∈ thetaJacobianAlgebraImage g M := by
  rcases o with _ | a | f | E
  · exact Subalgebra.mem_map.mpr ⟨_, twist_root_mem_jacobian_algebra M, rfl⟩
  · exact Subalgebra.mem_map.mpr ⟨_, theta_constant_mem_jacobian_algebra M a, rfl⟩
  · exact Subalgebra.mem_map.mpr ⟨_, frame_jacobian_form_mem_algebra M f, rfl⟩
  · exact Subalgebra.mem_map.mpr ⟨_, scaled_gradient_mem_jacobian_algebra M E, rfl⟩

private theorem aeval_eval_rename_inl (P : NormalThetaPresentation g M) (q : Polynomial (MvPolynomial (ThetaCharacteristic g M) ℤ))
    (y : P.η) : aeval P.generator4 (q.eval₂ (rename Sum.inl).toRingHom (X (.inr y) : MvPolynomial P.PresentationVariable2 ℤ)) =
      q.eval₂ (eval₂Hom (Int.castRingHom (FunctionField3 g)) (thetaFraction M)) (P.gen y) := by
  have hφ : ((aeval P.generator4 : MvPolynomial P.PresentationVariable2 ℤ →ₐ[ℤ] FunctionField3 g) : MvPolynomial P.PresentationVariable2 ℤ →+* FunctionField3 g).comp
      (rename Sum.inl).toRingHom = eval₂Hom (Int.castRingHom (FunctionField3 g)) (thetaFraction M) :=
    MvPolynomial.ringHom_ext (fun c => by simp) (fun a => by simp [NormalThetaPresentation.generator4])
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, hφ, AlgHom.coe_toRingHom, aeval_X]
  rfl

theorem exists_bounded_presentation_of_span {G : ℕ → ℕ} (hG : Good G) (hT : IsAdmissibleGrowth G) (hF : ModularFieldGenerated) (hSetup25 : IsAdmissibleLevel g M)
    {s : ℕ} (hs : g + M ≤ s) (hw : IsSizedOverIndependent s (thetaGeneratorMap g M)) : ∃ P : NormalThetaPresentation g M, BoundedPresentation2 P (G^[12] s) := by
  classical
  obtain ⟨τ, hτ, y, hy, hYSpec, hYRel, hsize⟩ := hw
  let E : IndependentParameterField := IndependentParameterField.mk (ThetaFiberFractionField g) τ y hy
  let ψ : FunctionField3 g →+* E.K := baseFractionToFiberField g
  have hGeneratorSize : ∀ o, AlgOfSize2 s E.y (ψ (thetaGenerator2 g M o)) := fun o => by
    rw [show ψ (thetaGenerator2 g M o) = thetaGeneratorMap g M (.inl o) from fractionMap_generator_eq o]
    exact hsize _
  have hSizeBounds3 : Size2.ArithmeticSizeBounds G := hT.1.1.1
  have hle : ∀ {i j : ℕ}, i ≤ j → G^[i] s ≤ G^[j] s := fun h => hG.iterate_growth_le_tower h le_rfl
  have hsG : ∀ i, s ≤ G^[i] s := fun i => hG.le_growth_iterate i s
  have hfin : thetaJacobianModuleFinite g M := hSetup25.2.2.2.1
  have hCardOption : card (Option (ThetaCharacteristic g M ⊕ Frame g M ⊕ (Fin g → ThetaCharacteristic g M))) ≤ s :=
    (Fintype.card_le_of_injective _ Sum.inl_injective).trans hYRel
  have hCardDeriv : card (ThetaCharacteristic g M) ≤ s :=
    (Fintype.card_le_of_injective (fun a => (some (Sum.inl a) : Option (ThetaCharacteristic g M ⊕ Frame g M ⊕
      (Fin g → ThetaCharacteristic g M)))) fun a b h => by simpa using h).trans hCardOption
  have hCardFrameSum : card (Frame g M ⊕ (Fin g → ThetaCharacteristic g M)) ≤ s :=
    (Fintype.card_le_of_injective (fun o => (some (Sum.inr o) : Option (ThetaCharacteristic g M ⊕ Frame g M ⊕
      (Fin g → ThetaCharacteristic g M)))) fun a b h => by simpa using h).trans hCardOption
  have hw0 : E.StructuralData s fun o => ψ (thetaGenerator2 g M o) := ⟨hYSpec, hCardOption, hGeneratorSize⟩
  have hθ : ∀ b, s ≤ b → E.StructuralData b fun a => ψ (thetaFraction M a) := fun b hb =>
    graded_family_mono9 ⟨hYSpec, hCardDeriv, fun a => hGeneratorSize (some (.inl a))⟩ hb
  have hAdjoinLeGen : Algebra.adjoin ℚ (Set.range (thetaFraction (g := g) M)) ≤ thetaGeneratorAlgebra2 g M :=
    Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact Algebra.subset_adjoin ⟨some (.inl a), rfl⟩)
  have hGenAlgLe : thetaGeneratorAlgebra2 g M ≤ thetaJacobianAlgebraImage g M :=
    Algebra.adjoin_le (Set.range_subset_iff.mpr generator_mem_integralSubalgebra)
  have hIntegralTrans : ∀ x, IsIntegral (thetaGeneratorAlgebra2 g M) x →
      IsIntegral (Algebra.adjoin ℚ (Set.range (thetaFraction (g := g) M))) x := fun x hx =>
    is_integral_trans_of_forall_mem2 (fun a ha => is_integral_of_mem_finite_extension hfin (hGenAlgLe ha)) hx
  obtain ⟨z, hzAux11, hzSpan, hzIntegral⟩ := exists_integral_spanning_family hT.2.2.2.2.2.2.2 E ψ hw0
  choose D xs hxs hsum using fun i => integral_eq_sum_homogeneous (hzSpan i).1 (hzSpan i).2
  have hTerms := fun i => weight_components_bounded_size hT.1 hG E ψ (hs.trans (hG.lowerTail s).le) (graded_family_mono9 hw0 (hG.lowerTail s).le)
    (hzSpan i).1 (hzAux11.2.2 i) (fun d => ⟨(hxs i d).1, (hxs i d).2.1⟩) (hsum i)
  let K := G^[4] (G s)
  have hCoeffZeroHigh : ∀ i, ∀ d < D i, K ≤ d → xs i d = 0 := fun i => (hTerms i).1
  have hCoeffProp : ∀ i, ∀ d < D i, AlgOfSize2 K E.y (ψ (xs i d)) := fun i => (hTerms i).2
  have hK : K ≤ G^[5] s := le_rfl
  have hsK : s ≤ K := hsG 5
  let fr : Fin (G s) → Fin K → FunctionField3 g := fun i d => if (d : ℕ) < D i then xs i d else 0
  have hFrameWeight : ∀ i (d : Fin K), IsHomogeneousFraction d (fr i d) := fun i d => by
    simp only [fr]
    split_ifs
    · exact (hxs i d).1
    · simpa using (hxs i d).1.int_cast_mul2 0
  have hFrameMem : ∀ i d, fr i d ∈ thetaGeneratorField g M := fun i d => by
    simp only [fr]
    split_ifs
    exacts [(hxs i d).2.1, zero_mem _]
  have hFrameIntegral : ∀ i d, IsIntegral (thetaGeneratorAlgebra2 g M) (fr i d) := fun i d => by
    simp only [fr]
    split_ifs
    exacts [(hxs i d).2.2, isIntegral_zero]
  have hFrameSize : ∀ i d, AlgOfSize2 K E.y (ψ (fr i d)) := fun i d => by
    simp only [fr]
    split_ifs with h
    · exact hCoeffProp i d h
    · rw [map_zero]
      exact alg_of_size_zero _ (le_trans (by omega : 1 ≤ s + 2) ((hG.add_two_le_growth s).trans (hG.le_growth_iterate 4 (G s))))
  have hzSum : ∀ i, z i = ∑ d : Fin K, fr i d := fun i => by
    have h1 : ∑ d : Fin K, fr i d = ∑ d ∈ Finset.range K, (if d < D i then xs i d else 0) :=
      Fin.sum_univ_eq_sum_range (fun d => if d < D i then xs i d else 0) K
    rw [h1, sum_range_ite_lt_eq_min, min_comm, ← sum_range_ite_lt_eq_min, hsum i]
    refine Finset.sum_congr rfl fun d hd => ?_
    split_ifs with h
    · rfl
    · exact hCoeffZeroHigh i d (Finset.mem_range.mp hd) (not_lt.mp h)
  choose m hm0 hMaxBound2 q hqm hqb hqNeRoot using fun i d =>
    integral_element_size_bound hT.1 hG E ψ (hθ K hsK) (hFrameSize i d) (hIntegralTrans _ (hFrameIntegral i d))
  let frameGenerator : Frame g M ⊕ (Fin g → ThetaCharacteristic g M) → FunctionField3 g := fun o => thetaGenerator2 g M (some (.inr o))
  choose factor6 hFactorPos8 hFactorBound6 hPointSpec2 hGeneratorMem hGeneratorIntegral hGeneratorSizeAux using fun o =>
    integral_element_size_bound hT.1 hG E ψ (hθ s le_rfl) (hGeneratorSize (some (.inr o)))
      (is_integral_of_mem_finite_extension hfin (generator_mem_integralSubalgebra (some (.inr o))))
  let n := ∏ o, factor6 o
  have hNPos : 0 < n := Finset.prod_pos fun o _ => hFactorPos8 o
  have hnle : n ≤ G^[4] s :=
    (Finset.prod_le_pow_card _ _ _ fun o _ => hFactorBound6 o).trans
      ((Nat.pow_le_pow_right ((hG.lowerTail _).trans_le' (Nat.zero_le _)) (by rw [Finset.card_univ]; exact hCardFrameSum)).trans
        (hG.twice_pow_le (i := 3) (b := s) le_rfl (hsG 3)))
  have hMonicLift : ∀ o, ∃ q' : Polynomial (MvPolynomial (ThetaCharacteristic g M) ℤ), q'.Monic ∧
      UnivariateCoefficientBound (G^[12] s) q' ∧
      q'.eval₂ (eval₂Hom (Int.castRingHom (FunctionField3 g)) (thetaFraction M)) ((n : FunctionField3 g) * frameGenerator o) = 0 := by
    intro o
    obtain ⟨k, hk⟩ : factor6 o ∣ n := Finset.dvd_prod_of_mem factor6 (Finset.mem_univ o)
    have hkPos11 : 0 < k := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hk; omega
    have hkle : k ≤ n := by rw [hk]; exact Nat.le_mul_of_pos_left k (hFactorPos8 o)
    have hKPowLe : k ^ G^[3] s ≤ 2 ^ G^[5] s :=
      (Nat.pow_le_pow_left (hkle.trans hnle) _).trans ((Nat.pow_le_pow_right (by omega) (hle (by norm_num))).trans
        ((hG.twice_pow_le le_rfl le_rfl).trans Nat.lt_two_pow_self.le))
    obtain ⟨q', h1, h2, h3⟩ := monic_relation_scaled hkPos11 hKPowLe (hGeneratorMem o) (hGeneratorIntegral o) (hGeneratorSizeAux o)
    refine ⟨q', h1, univariateCoefficientBound_mono11 h2 ((hG.val_add_le (hle (by norm_num)) le_rfl).trans (hle (by norm_num))), ?_⟩
    rw [show (n : FunctionField3 g) * frameGenerator o = (k : FunctionField3 g) * ((factor6 o : FunctionField3 g) * frameGenerator o) by
      rw [hk]; push_cast; ring]
    exact h3
  have hAlgMapGen : algebraMap ℂ (FunctionField3 g) (thetaRootOfUnity M) = thetaGenerator2 g M none :=
    IsScalarTower.algebraMap_apply ℂ (SiegelChartAlgebra g) (FunctionField3 g) _
  let gen : Unit ⊕ ((Frame g M ⊕ (Fin g → ThetaCharacteristic g M)) ⊕ (Fin (G s) × Fin K)) → FunctionField3 g :=
    Sum.elim (fun _ => algebraMap ℂ (FunctionField3 g) (thetaRootOfUnity M))
      (Sum.elim (fun o => (n : FunctionField3 g) * frameGenerator o) fun p => (m p.1 p.2 : FunctionField3 g) * fr p.1 p.2)
  let wt : Unit ⊕ ((Frame g M ⊕ (Fin g → ThetaCharacteristic g M)) ⊕ (Fin (G s) × Fin K)) → ℕ :=
    Sum.elim (fun _ => 0) (Sum.elim (Sum.elim (fun _ => thetaFrameExponent g) fun _ => g + 2) fun p => (p.2 : ℕ))
  have hMonicRelations : ∀ l, ∃ q : Polynomial (MvPolynomial (ThetaCharacteristic g M) ℤ), q.Monic ∧ UnivariateCoefficientBound (G^[12] s) q ∧
      q.eval₂ (eval₂Hom (Int.castRingHom (FunctionField3 g)) (thetaFraction M)) (gen l) = 0 := by
    rintro (_ | o | ⟨i, d⟩)
    · have hM : 0 < M := hSetup25.2.1
      have hN : 8 * M ^ 2 ≠ 0 := by positivity
      refine ⟨Polynomial.X ^ (8 * M ^ 2) - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hN, ⟨?_, fun k => ?_⟩, ?_⟩
      · rw [Polynomial.natDegree_X_pow_sub_C]
        have hMs : M ≤ G^[1] s := (by omega : M ≤ s).trans (hsG 1)
        have hEightLe : 8 ≤ G^[2] s := (by norm_num : 8 ≤ 1000).trans (hG.thousand_le_iterate s)
        have hMSqLe : M * M ≤ G^[2] s := hG.val_prod_le_add hMs hMs
        rw [sq]
        exact (hG.val_prod_le_add hEightLe hMSqLe).trans (hle (by norm_num))
      · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
        have hC : ∀ c : ℤ, c.natAbs ≤ 1 → Bounded2 (G^[12] s) (C c : MvPolynomial (ThetaCharacteristic g M) ℤ) :=
          fun c hc => (polynomial_bound_properties2 _ Unit (G^[12] s) 0 0 0).2.2.2.1 c (hc.trans Nat.one_le_two_pow)
        split_ifs
        · simpa using hC 0 (by norm_num)
        · simpa using hC 1 (by norm_num)
        · simpa using hC (-1) (by norm_num)
        · simpa using hC 0 (by norm_num)
      · have h := (Complex.isPrimitiveRoot_exp (8 * M ^ 2) hN).pow_eq_one
        push_cast at h
        simp [gen, thetaRootOfUnity, ← map_pow, h]
    · exact hMonicLift o
    · exact ⟨q i d, hqm i d, univariateCoefficientBound_mono11 (hqb i d)
        ((hG.iterate_mono_step 3 hK).trans (hle (by norm_num))), hqNeRoot i d⟩
  have hGenWeight : ∀ l, IsHomogeneousFraction (wt l) (gen l) := by
    rintro (_ | (f | E') | ⟨i, d⟩)
    · change IsHomogeneousFraction 0 (algebraMap ℂ (FunctionField3 g) (thetaRootOfUnity M))
      rw [IsScalarTower.algebraMap_apply ℂ (SiegelChartAlgebra g) (FunctionField3 g)]
      exact homogeneous_fraction_of_algebra_map (is_homogeneous_in_scale_const _)
    · have h := (homogeneous_fraction_of_algebra_map (theta_frame_homogeneous M f)).int_cast_mul2 (n : ℤ)
      rw [Int.cast_natCast] at h
      exact h
    · have h := (homogeneous_fraction_of_algebra_map (scaled_gradient_det_homogeneous M E')).int_cast_mul2 (n : ℤ)
      rw [Int.cast_natCast] at h
      exact h
    · have h := (hFrameWeight i d).int_cast_mul2 (m i d : ℤ)
      rw [Int.cast_natCast] at h
      exact h
  have hGenMem8 : ∀ l, gen l ∈ thetaGeneratorField g M := by
    rintro (_ | o | ⟨i, d⟩)
    · change algebraMap ℂ (FunctionField3 g) (thetaRootOfUnity M) ∈ _
      rw [hAlgMapGen]
      exact Subfield.subset_closure ⟨none, rfl⟩
    · exact mul_mem (natCast_mem _ n) (Subfield.subset_closure ⟨some (.inr o), rfl⟩)
    · exact mul_mem (natCast_mem _ _) (hFrameMem i d)
  have hMemAmbient : ∀ x ∈ thetaGeneratorField g M, x ∈ thetaJacobianField g M := fun x hx =>
    (Subfield.closure_le.mpr (Set.range_subset_iff.mpr fun o =>
      algebra_image_subset_jacobian_field g M (generator_mem_integralSubalgebra o))) hx
  set A := Algebra.adjoin ℚ (Set.range (Sum.elim (thetaFraction M) gen))
  have hGenMem : ∀ o, thetaGenerator2 g M o ∈ A := by
    rintro (_ | a | o)
    · rw [← hAlgMapGen]
      exact Algebra.subset_adjoin ⟨.inr (.inl ()), rfl⟩
    · exact Algebra.subset_adjoin ⟨.inl a, rfl⟩
    · exact mem_of_nat_mul_mem hNPos (Algebra.subset_adjoin ⟨.inr (.inr (.inl o)), rfl⟩)
  have hRA : thetaGeneratorAlgebra2 g M ≤ A := Algebra.adjoin_le (Set.range_subset_iff.mpr hGenMem)
  have hzMem : ∀ i, z i ∈ A := fun i => by
    rw [hzSum i]
    exact Subalgebra.sum_mem _ fun d _ =>
      mem_of_nat_mul_mem (hm0 i d) (Algebra.subset_adjoin ⟨.inr (.inr (.inr (i, d))), rfl⟩)
  have hIntegralMem : ∀ x ∈ thetaGeneratorField g M, IsIntegral (thetaGeneratorAlgebra2 g M) x → x ∈ A := by
    intro x hx hi
    have h := hzIntegral x hx hi
    clear hx hi
    induction h using Submodule.span_induction with
    | mem x hx' =>
      obtain ⟨i, rfl⟩ := hx'
      exact hzMem i
    | zero => exact zero_mem _
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | smul a _ _ h =>
      rw [Subalgebra.smul_def]
      exact mul_mem (hRA a.2) h
  have hSubalgebraLe : thetaJacobianAlgebraImage g M ≤ A := by
    intro x hx
    have h := hF g M hSetup25 x (algebra_image_subset_jacobian_field g M hx)
    have hr : (Set.range fun o => thetaGeneratorMap g M (.inl o)) = (baseFractionToFiberField g) '' Set.range (thetaGenerator2 g M) := by
      ext t
      constructor
      · rintro ⟨o, rfl⟩
        exact ⟨_, ⟨o, rfl⟩, fractionMap_generator_eq o⟩
      · rintro ⟨_, ⟨o, rfl⟩, rfl⟩
        exact ⟨o, (fractionMap_generator_eq o).symm⟩
    rw [hr, ← RingHom.map_field_closure] at h
    obtain ⟨x', hx', hxx⟩ := Subfield.mem_map.mp h
    rw [(baseFractionToFiberField g).injective hxx] at hx'
    exact hIntegralMem x hx' (is_integral_trans_of_forall_mem2 (fun a ha => is_integral_of_mem_subalgebra7 (hAdjoinLeGen ha))
      (is_integral_of_mem_finite_extension hfin hx))
  have hGenIntegral : ∀ l, IsIntegral (thetaGeneratorAlgebra2 g M) (gen l) := by
    rintro (_ | o | ⟨i, d⟩)
    · change IsIntegral _ (algebraMap ℂ (FunctionField3 g) (thetaRootOfUnity M))
      rw [hAlgMapGen]
      exact is_integral_of_mem_subalgebra7 (Algebra.subset_adjoin ⟨none, rfl⟩)
    · exact is_integral_of_mem_subalgebra7 (mul_mem (natCast_mem _ n) (Algebra.subset_adjoin ⟨some (.inr o), rfl⟩))
    · exact (is_integral_of_mem_subalgebra7 (natCast_mem _ _)).mul (hFrameIntegral i d)
  have hAF : ∀ a ∈ A, a ∈ thetaGeneratorField g M := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      rcases l with a | l
      exacts [Subfield.subset_closure ⟨some (.inl a), rfl⟩, hGenMem8 l]
    | algebraMap r =>
      rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem _ r
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2
  have hAI : ∀ a ∈ A, IsIntegral (thetaGeneratorAlgebra2 g M) a := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      rcases l with a | l
      exacts [is_integral_of_mem_subalgebra7 (Algebra.subset_adjoin ⟨some (.inl a), rfl⟩), hGenIntegral l]
    | algebraMap r => exact is_integral_of_mem_subalgebra7 (Subalgebra.algebraMap_mem _ r)
    | add _ _ _ _ h1 h2 => exact h1.add h2
    | mul _ _ _ _ h1 h2 => exact h1.mul h2
  have hnormal : IsIntegrallyClosed A := by
    rw [isIntegrallyClosed_iff (FractionRing A)]
    intro x hx
    let phi : FractionRing A →+* FunctionField3 g :=
      IsFractionRing.lift (g := algebraMap A (FunctionField3 g)) Subtype.val_injective
    have hφ : ∀ a : A, phi (algebraMap A (FractionRing A) a) = a := fun a => IsFractionRing.lift_algebraMap _ _
    have hcomp : phi.comp (algebraMap A (FractionRing A)) = algebraMap A (FunctionField3 g) := RingHom.ext hφ
    have hxA : IsIntegral A (phi x) := by
      obtain ⟨p, hMonic19, hp⟩ := hx
      refine ⟨p, hMonic19, ?_⟩
      have h := congrArg phi hp
      rwa [Polynomial.hom_eval₂, hcomp, map_zero] at h
    have hxF : phi x ∈ thetaGeneratorField g M := by
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) x
      rw [map_div₀, hφ, hφ]
      exact div_mem (hAF _ a.2) (hAF _ b.2)
    refine ⟨⟨phi x, hIntegralMem _ hxF (is_integral_trans_of_forall_mem2 hAI hxA)⟩, phi.injective ?_⟩
    rw [hφ]
  refine ⟨{
    η := Unit ⊕ ((Frame g M ⊕ (Fin g → ThetaCharacteristic g M)) ⊕ (Fin (G s) × Fin K))
    hInstance := inferInstance
    instGrading := inferInstance
    wt := wt
    gen := gen
    root := .inl ()
    genRootEq := rfl
    genEq := rfl
    weightSpec := hGenWeight
    memAmbient := fun l => hMemAmbient _ (hGenMem8 l)
    integral := fun l => (hMonicRelations l).imp fun _ h => ⟨h.1, h.2.2⟩
    containsSubalgebra := hSubalgebraLe
    normal := hnormal }, ?_⟩
  refine ⟨hs.trans (hsG 12), ⟨τ, hτ, y, hy, hYSpec.trans (hsG 12), ?_, ?_⟩, ?_, ?_, ?_⟩
  ·
    have hX : 1000 ≤ G^[6] s := (hG.thousand_le_iterate s).trans (hle (by norm_num))
    have hGK : G s * K ≤ G^[6] s := hG.val_prod_le_add (i := 5) (hle (i := 1) (j := 5) (by norm_num)) hK
    have h5 : s ≤ G^[6] s := hsG 6
    have hMulIterLe : G^[6] s * G^[6] s ≤ G^[12] s := (hG.val_prod_le_add le_rfl le_rfl).trans (hle (by norm_num))
    have hFiveMulLeSq : 5 * G^[6] s ≤ G^[6] s * G^[6] s := Nat.mul_le_mul_right _ (by omega)
    simp only [NormalThetaPresentation.PresentationVariable2, card_sum, card_prod, card_fin, card_unit] at hCardFrameSum hCardDeriv hYRel ⊢
    linarith
  · rintro ((a | (_ | o | ⟨i, d⟩)) | l)
    · exact alg_of_size_mono2 (hGeneratorSize (some (.inl a))) (hsG 12)
    · change AlgOfSize2 _ E.y (ψ (algebraMap ℂ (FunctionField3 g) (thetaRootOfUnity M)))
      rw [hAlgMapGen]
      exact alg_of_size_mono2 (hGeneratorSize none) (hsG 12)
    · change AlgOfSize2 _ E.y (ψ ((n : FunctionField3 g) * frameGenerator o))
      rw [map_mul, map_natCast]
      exact alg_of_size_mono2 (alg_of_size_nat_mul hG hSizeBounds3 E (alg_of_size_mono2 (hGeneratorSize (some (.inr o))) (hsG 4)) hnle)
        ((hG.iterate_mono_step 2 le_rfl).trans (hle (by norm_num)))
    · change AlgOfSize2 _ E.y (ψ ((m i d : FunctionField3 g) * fr i d))
      rw [map_mul, map_natCast]
      exact alg_of_size_mono2 (alg_of_size_nat_mul hG hSizeBounds3 E (alg_of_size_mono2 (hFrameSize i d) (hG.le_growth_iterate 3 K))
        (hMaxBound2 i d)) (((hG.iterate_mono_step 2 (le_refl (G^[3] K))).trans (hG.iterate_mono_step 5 hK)).trans
          (hle (by norm_num)))
    · exact alg_of_size_mono2 (hsize l) (hsG 12)
  · rintro (_ | (f | E') | ⟨i, d⟩)
    · exact Nat.zero_le _
    · change thetaFrameExponent g ≤ _
      have hg : g ≤ s := by omega
      have h1 : thetaFrameExponent g ≤ (s + 2) * (s + 2) := by
        have := Nat.div_le_self (g * (g + 1)) 2
        simp only [thetaFrameExponent]
        nlinarith
      exact h1.trans ((hG.val_prod_le_add (i := 1) (hG.add_two_le_growth s) (hG.add_two_le_growth s)).trans (hle (by norm_num)))
    · change g + 2 ≤ _
      exact (by omega : g + 2 ≤ s + 2).trans ((hG.add_two_le_growth s).trans (hle (by norm_num : 1 ≤ 12)))
    · exact d.2.le.trans (hK.trans (hle (by norm_num)))
  · intro l
    obtain ⟨q', h1, h2, h3⟩ := hMonicRelations l
    refine ⟨q', h1, h2, RingHom.mem_ker.2 ?_⟩
    rw [aeval_eval_rename_inl]
    exact h3
  · exact ⟨n, hNPos, hnle.trans (hle (by norm_num)), fun f => ⟨.inr (.inl (.inl f)), rfl⟩,
      fun E' => ⟨.inr (.inl (.inr E')), rfl⟩⟩

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
