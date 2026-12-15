/- Reading edition
Establishes uniqueness and scaling properties of complex values, constructs local charts
supporting differential evaluations, and combines them with partition and overlap
hypotheses.
-/

import P.Arithmetic.R.ReductionStepInterfaces

noncomputable section

namespace ArithmeticCore.imports

open ArithmeticCore.PluriformRegularity

open ArithmeticCore.V.SchemeSetting2 in
theorem has_complex_value_unique (placeResidue : PointEvaluationViaLocalRing) {K : Type} [Field K] [Algebra ℂ K]
    {X : ImportedModel ℂ K} {P : Fin (X.M + 1) → ℂ} (hP : IsProjectivePoint X P) {r : K} {v v' : ℂ}
    (h : HasValueAt2 X r P v) (h' : HasValueAt2 X r P v') : v = v' := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hP.1
  obtain ⟨q, ev, -, hValueIff⟩ := placeResidue ℂ K X P b hP hb
  obtain ⟨m, rfl⟩ := (hValueIff r v).1 h
  obtain ⟨m', rfl⟩ := (hValueIff r v').1 h'
  rfl

open ArithmeticCore.V.SchemeSetting2 in
theorem false_of_zero_value_and_inverse (placeResidue : PointEvaluationViaLocalRing) {K : Type} [Field K] [Algebra ℂ K]
    {X : ImportedModel ℂ K} {P : Fin (X.M + 1) → ℂ} (hP : IsProjectivePoint X P) {r : K} {v : ℂ} (hr : r ≠ 0)
    (h0 : HasValueAt2 X r P 0) (h1 : HasValueAt2 X r⁻¹ P v) : False := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hP.1
  obtain ⟨q, ev, -, hValueIff⟩ := placeResidue ℂ K X P b hP hb
  obtain ⟨m, hm⟩ := (hValueIff r 0).1 h0
  obtain ⟨m', hm'⟩ := (hValueIff _ v).1 h1
  have e : (⟨r, m⟩ : compare_of_coordinate_dependence q) * ⟨r⁻¹, m'⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hr)
  have := congrArg ev e
  rw [map_mul, map_one, hm, hm', zero_mul] at this
  exact zero_ne_one this

open ArithmeticCore.V.SchemeSetting2 in
theorem has_complex_value_of_inv_smul (scale : InfiniteDepthScaling) {K : Type} [Field K] [Algebra ℂ K] {X : ImportedModel ℂ K}
    {r : K} {P : Fin (X.M + 1) → ℂ} {a v : ℂ} (ha : a ≠ 0) (hWitness : HasValueAt2 X r (a⁻¹ • P) v) :
    HasValueAt2 X r P v := by
  have := (scale ℂ K X _ a ha).2 r v hWitness
  rwa [smul_inv_smul₀ ha] at this

open ArithmeticCore.V.SchemeSetting2 in
theorem linear_map_coord_eq_sum {n : ℕ} (f : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (v : Fin n → ℂ)
    (l : Fin n) : f v l = ∑ a, v a * f (Pi.single a 1) l := by
  have e : v = ∑ a, v a • (Pi.single a 1 : Fin n → ℂ) := by
    ext m
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e]
  simp [map_sum, Finset.sum_apply]

open ArithmeticCore.V.SchemeSetting2 in
theorem is_closed_model_points_insert_zero {K : Type} [Field K] [Algebra ℂ K] (X : ImportedModel ℂ K) :
    IsClosed (insert 0 {P | IsProjectivePoint X P}) := by
  have e : insert 0 {P | IsProjectivePoint X P} = ⋂ (G : MvPolynomial (Fin (X.M + 1)) ℂ) (e : ℕ)
      (_ : G.IsHomogeneous e) (_ : MvPolynomial.aeval X.x G = 0),
        {P | MvPolynomial.eval P G = 0} := by
    ext P
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro (rfl | hP) G e hG hx
      · rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
        by_contra h0
        have he : e = 0 := by simpa [eq_comm] using hG h0
        subst he
        have hC : G = MvPolynomial.C (G.coeff 0) := by
          by_cases hZero45 : G = 0
          · subst hZero45
            simp
          · exact MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (hG.totalDegree hZero45)
        rw [hC, MvPolynomial.aeval_C] at hx
        exact h0 ((algebraMap ℂ K).injective (by simpa using hx))
      · simpa [MvPolynomial.coe_aeval_eq_eval] using hP.2 G e hG hx
    · intro h
      by_cases h0 : P = 0
      · exact Or.inl h0
      · exact Or.inr ⟨h0, fun G e hG hx => by
          simpa [MvPolynomial.coe_aeval_eq_eval] using h G e hG hx⟩
  rw [e]
  exact isClosed_iInter fun G => isClosed_iInter fun e => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_eq (MvPolynomial.continuous_eval G) continuous_const

open ArithmeticCore.V.SchemeSetting2 in
theorem exists_chart_with_wedge_values (placeResidue : PointEvaluationViaLocalRing) (scale : InfiniteDepthScaling) (sharpWitness : ComplexCoordinateChartExistence)
    {K : Type} [Field K] [Algebra ℂ K] {X : ImportedModel ℂ K} {p t : ℕ} {c : Fin t → K}
    {y : Fin t → Fin p → K} (hCriterion7 : HasTrdeg2 ℂ K (p + 1)) (hX : IsSmoothModel X)
    (hB : HasLocalIntegralWedgeEvaluations X c y) {P : Fin (X.M + 1) → ℂ} (hP : IsProjectivePoint X P) :
    ∃ (b : Fin (X.M + 1)) (D : Fin (p + 1) → Derivation ℂ K K) (z : Fin (p + 1) → K)
      (U : Set (Fin (p + 1) → ℂ)) (W : Set (Fin (X.M + 1) → ℂ))
      (ψ : (Fin (p + 1) → ℂ) → Fin (X.M + 1) → ℂ),
      P b ≠ 0 ∧ IsComplexCoordinateChart X b D z U W ψ ∧ (P b)⁻¹ • P ∈ W ∧ ∀ w ∈ U,
        (∃ v, HasValueAt2 X (wedgeDerivativeEvaluation D c y) (ψ w) v) ∧
          ∀ l, ∃ v, HasValueAt2 X (wedgeEvaluation D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i) (ψ w) v := by
  classical
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hP.1
  have hb' : ((P b)⁻¹ • P) b = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hb
  have hP' := (scale ℂ K X P (P b)⁻¹ (inv_ne_zero hb)).1 hP
  obtain ⟨q, ev, hq, hValueIff⟩ := placeResidue ℂ K X _ b hP' (by rw [hb']; exact one_ne_zero)
  have val : ∀ r ∈ X.localRing2 b q, ∃ v, HasValueAt2 X r ((P b)⁻¹ • P) v :=
    fun r hr => ⟨_, (hValueIff r _).2 ⟨hr, rfl⟩⟩
  obtain ⟨z, D, hD, hz, hs, hf⟩ := hB b q hq
  obtain ⟨U, W, ψ, hψ, hW, hT⟩ := sharpWitness K X (p + 1) b _ D z
    (insert (wedgeDerivativeEvaluation D c y)
      (Finset.univ.image fun l => wedgeEvaluation D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i))
    hCriterion7 hX hP' hb' hD (fun i => val _ (hz i).1)
    (fun i l => val _ ((hz i).2 _ (mem_local_ring_of_mem_chart q (coord_ratio_mem_chart X b l))))
    (by
      intro r hr
      rcases Finset.mem_insert.1 hr with rfl | hr
      · exact val _ hs
      · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hr
        exact val _ (hf l))
  exact ⟨b, D, z, U, W, ψ, hb, hψ, hW, fun w hw =>
    ⟨hT _ (Finset.mem_insert_self _ _) w hw, fun l => hT _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ l))) w hw⟩⟩

theorem assemble_chart_evaluation_data : localChartVanishingStep := by
  intro levelReduction partition differentialData placeResidue scale chartAux sharpWitness chartEval transition
    chartCompatibility2 overlap K _ _ X p t c y D hCriterion7 hX hB
  classical
  choose basePoint27 lineCoeffs chartSections chartDomain chartImage chartCoordinates hb hch hW hreg using fun P : {P | IsProjectivePoint X P} =>
    exists_chart_with_wedge_values placeResidue scale sharpWitness hCriterion7 hX hB P.2
  obtain ⟨r, s, χ, hsum, hχ⟩ := partition (X.M + 1) {P | IsProjectivePoint X P} basePoint27 chartImage
    (is_closed_model_points_insert_zero X) (fun P hP a ha => (scale ℂ K X P a ha).1 hP)
    fun P => ⟨hb P, (hch P).isOpen.2, hW P⟩
  choose C hMemCover3 hC hMemPair2 using fun j => (hχ j).2.2
  have hTrans := fun i j => transition K X (p + 1) (basePoint27 (s j)) (basePoint27 (s i)) (lineCoeffs (s j)) (lineCoeffs (s i))
    (chartSections (s j)) (chartSections (s i)) (chartDomain (s j)) (chartDomain (s i)) (chartImage (s j)) (chartImage (s i)) (chartCoordinates (s j)) (chartCoordinates (s i))
    (hch (s j)) (hch (s i))
  choose T hT using fun i j => (hTrans i j).2
  have pt := fun j => (hch (s j)).point
  have inj : ∀ j, ∀ w ∈ chartDomain (s j), ∀ w' ∈ chartDomain (s j), chartCoordinates (s j) w = chartCoordinates (s j) w' → w = w' := by
    intro j w hw w' hw' he
    funext l
    refine has_complex_value_unique placeResidue (pt j w hw).1 ((hch (s j)).value w hw l) ?_
    rw [he]
    exact (hch (s j)).value w' hw' l
  obtain ⟨V, hV⟩ : ∃ V : Fin r → Fin r → Set (Fin (p + 1) → ℂ), ∀ i j, V i j =
      {w ∈ chartDomain (s j) | chartCoordinates (s j) w (basePoint27 (s i)) ≠ 0 ∧
        (chartCoordinates (s j) w (basePoint27 (s i)))⁻¹ • chartCoordinates (s j) w ∈ chartImage (s i)} := ⟨_, fun _ _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Fin r → (Fin (p + 1) → ℂ) → ℂ, ∀ j, ∀ w ∈ chartDomain (s j),
      HasValueAt2 X (wedgeDerivativeEvaluation (lineCoeffs (s j)) c y) (chartCoordinates (s j) w) (h j w) :=
    ⟨fun j w => Classical.epsilon (HasValueAt2 X (wedgeDerivativeEvaluation (lineCoeffs (s j)) c y) (chartCoordinates (s j) w)),
      fun j w hw => Classical.epsilon_spec (hreg (s j) w hw).1⟩
  obtain ⟨coeffFun, hbf⟩ : ∃ coeffFun : Fin r → Fin (p + 1) → (Fin (p + 1) → ℂ) → ℂ, ∀ j l, ∀ w ∈ chartDomain (s j),
      HasValueAt2 X (wedgeEvaluation (lineCoeffs (s j)) c y (chartSections (s j) l) * ∏ i ∈ Finset.univ.erase l, chartSections (s j) i)
        (chartCoordinates (s j) w) (coeffFun j l w) :=
    ⟨fun j l w => Classical.epsilon (HasValueAt2 X
        (wedgeEvaluation (lineCoeffs (s j)) c y (chartSections (s j) l) * ∏ i ∈ Finset.univ.erase l, chartSections (s j) i) (chartCoordinates (s j) w)),
      fun j l w hw => Classical.epsilon_spec ((hreg (s j) w hw).2 l)⟩
  have hCocycle : ∀ i j, ∀ w ∈ V i j, h j w = (fderiv ℂ (T i j) w).det * h i (T i j w) ∧
      ((∀ l, w l ≠ 0 ∧ T i j w l ≠ 0) → ∀ l, ∑ a, coeffFun j a w / prodExcept a w *
        fderiv ℂ (T i j) w (Pi.single a 1) l =
          (fderiv ℂ (T i j) w).det * (coeffFun i l (T i j w) / prodExcept l (T i j w))) := by
    intro i j w hw
    rw [hV] at hw
    obtain ⟨hMemDomain3, hNonzero, hmem⟩ := hw
    obtain ⟨hTU, hTransition, -, hTProp, hA⟩ := hT i j w hMemDomain3 hNonzero hmem
    have sc : ∀ r v, HasValueAt2 X r (chartCoordinates (s i) (T i j w)) v → HasValueAt2 X r (chartCoordinates (s j) w) v := by
      intro r v hWitness
      refine has_complex_value_of_inv_smul scale hNonzero ?_
      rw [← hTransition]
      exact hWitness
    exact overlap K X p t (chartCoordinates (s j) w) (lineCoeffs (s j)) (lineCoeffs (s i)) (chartSections (s j)) (chartSections (s i)) c y w (T i j w)
      (fun l => coeffFun j l w) (fun l => coeffFun i l (T i j w)) (h j w) (h i (T i j w)) _
      (fun a l => fderiv ℂ (T i j) w (Pi.single a 1) l) (pt j w hMemDomain3).1 (hch (s j)).dual
      (hch (s i)).dual (fun l => ⟨(hch (s j)).value w hMemDomain3 l, sc _ _ ((hch (s i)).value _ hTU l),
        hbf j l w hMemDomain3, sc _ _ (hbf i l _ hTU), fun a => hA a l⟩) (hh j w hMemDomain3)
      (sc _ _ (hh i _ hTU)) hTProp

  have hA : CompatibleChartIntegralData (fun j => chartDomain (s j)) V T (fun k j w => χ k (chartCoordinates (s j) w)) h coeffFun := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      refine ⟨(hch (s j)).isOpen.1, ?_, ?_⟩
      · rw [hV]
        exact (hTrans i j).1
      · rw [hV]
        exact Set.sep_subset _ _
    · intro i j w hw
      rw [hV] at hw
      obtain ⟨hMemDomain3, hNonzero, hmem⟩ := hw
      obtain ⟨hTU, hTransition, hTMaps, -, -⟩ := hT i j w hMemDomain3 hNonzero hmem
      have hPt := pt j w hMemDomain3
      have hCoordNe : chartCoordinates (s i) (T i j w) (basePoint27 (s j)) ≠ 0 := by
        rw [hTransition, Pi.smul_apply, smul_eq_mul, hPt.2.1]
        simpa using hNonzero
      have hScaleEq : (chartCoordinates (s i) (T i j w) (basePoint27 (s j)))⁻¹ • chartCoordinates (s i) (T i j w) = chartCoordinates (s j) w := by
        rw [hTransition, Pi.smul_apply, smul_eq_mul, hPt.2.1, mul_one, inv_inv, smul_inv_smul₀ hNonzero]
      have hScaleMem : (chartCoordinates (s i) (T i j w) (basePoint27 (s j)))⁻¹ • chartCoordinates (s i) (T i j w) ∈ chartImage (s j) := by
        rw [hScaleEq]
        exact hPt.2.2
      refine ⟨?_, ?_, hTMaps⟩
      · rw [hV]
        exact ⟨hTU, hCoordNe, hScaleMem⟩
      · obtain ⟨hTBack, hTransitionRev, -⟩ := hT j i (T i j w) hTU hCoordNe hScaleMem
        exact inj j _ hTBack w hMemDomain3 (by rw [hTransitionRev, hScaleEq])
    · intro k j
      exact ⟨(hχ k).1.comp ((hch (s j)).smooth.restrict_scalars ℝ)
        (fun w hw => (pt j w hw).1.1), fun w _ => ((hχ k).2.1 _).1⟩
    · intro k i j w hw
      rw [hV] at hw
      obtain ⟨hMemDomain3, hNonzero, hmem⟩ := hw
      obtain ⟨-, hTransition, -⟩ := hT i j w hMemDomain3 hNonzero hmem
      show χ k (chartCoordinates (s i) (T i j w)) = χ k (chartCoordinates (s j) w)
      rw [hTransition]
      exact ((hχ k).2.1 _).2 _ (inv_ne_zero hNonzero)
    · intro i j w hw
      by_contra hNonzero
      apply hw.2
      obtain ⟨h1, h2⟩ := hMemPair2 i _ hNonzero
      rw [hV]
      exact ⟨hw.1, h1, hMemCover3 i h2⟩
    · intro j
      refine ⟨{w ∈ chartDomain (s j) | chartCoordinates (s j) w ∈ C j}, Set.sep_subset _ _,
        (hch (s j)).compact _ (hMemCover3 j) (hC j), ?_⟩
      intro w hw
      by_contra hNonzero
      apply hw.2
      obtain ⟨-, h2⟩ := hMemPair2 j _ hNonzero
      refine ⟨hw.1, ?_⟩
      rwa [(pt j w hw.1).2.1, inv_one, one_smul] at h2
    · intro j w hw
      exact hsum _ (pt j w hw).1
    · intro j
      exact ⟨(chartEval K X (p + 1) _ _ _ _ _ _ (chartDomain (s j)) _ (h j) (hch (s j))
        (hch (s j)).isOpen.1 subset_rfl (hh j)).1, fun l => (chartEval K X (p + 1) _ _ _ _ _ _
          (chartDomain (s j)) _ (coeffFun j l) (hch (s j)) (hch (s j)).isOpen.1 subset_rfl (hbf j l)).1⟩
    · intro j w hw hnz
      exact chartCompatibility2 K X p t _ _ _ _ _ _ c y (h j w) (coeffFun j) (hch (s j)) (hbf j) w hw
        (hh j w hw) hnz
    · intro i j w hw
      exact (hCocycle i j w hw).1
    · intro i j w hw hnz
      funext l
      rw [Pi.smul_apply, smul_eq_mul, ← (hCocycle i j w hw).2 hnz l, linear_map_coord_eq_sum]

  have h0 := levelReduction (p + 1) (Fin r) _ _ _ _ _ _ hA
  by_contra hs
  have hsj : ∀ j, wedgeDerivativeEvaluation (lineCoeffs (s j)) c y ≠ 0 := by
    intro j hj
    apply hs
    rw [((differentialData ℂ K p t D c y 0).2 (lineCoeffs (s j)) (chartSections (s j)) (hch (s j)).dual).2.2, hj, mul_zero]
  obtain ⟨P0, hP0, hPZeroVal⟩ :=
    (chartAux K X).2 (Finset.univ.image fun j => (wedgeDerivativeEvaluation (lineCoeffs (s j)) c y)⁻¹)
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by rw [hsum P0 hP0]; exact one_ne_zero)
  obtain ⟨hBaseCoordNeZero, hBaseCoordAux⟩ := hMemPair2 k P0 hk
  have hP1 := (scale ℂ K X P0 _ (inv_ne_zero hBaseCoordNeZero)).1 hP0
  obtain ⟨w, hMemDomain3, hWEq⟩ := (hch (s k)).surjective3 _ (hMemCover3 k hBaseCoordAux) hP1 (by simp [hBaseCoordNeZero])
  have hHAt := hh k w hMemDomain3
  rw [h0 k w hMemDomain3, hWEq] at hHAt
  obtain ⟨v, hWitness⟩ := hPZeroVal _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  exact false_of_zero_value_and_inverse placeResidue hP1 (hsj k) hHAt
    ((scale ℂ K X P0 _ (inv_ne_zero hBaseCoordNeZero)).2 _ _ hWitness)


end ArithmeticCore.imports
