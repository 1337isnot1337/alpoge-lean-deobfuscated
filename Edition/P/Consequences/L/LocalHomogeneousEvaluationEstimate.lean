/- Reading edition
Bounds a local logarithmic expression involving a normalized homogeneous polynomial
evaluation using a supremum of absolute values and an explicit correction for coefficients
and archimedean places.
-/

module
public import P.Consequences.C.CotangentMinorNormsAndFrameBounds
public import P.Consequences.B.BoundedDenominatorClearingForMinors
public import P.Consequences.C.CotangentFormsInAffineCoordinates
public import P.Consequences.E.EffectiveIntegralityOfChartMinors
public import P.Consequences.N.NonzeroMinorOfSpanningRows
import P.Vojta.S.SpecializationAndDeterminantBounds
import P.Consequences.B.BoundedCotangentDataProperties
import P.Vojta.A.ArithmeticAndEvaluationBoundProjections

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

namespace Vojta
open ArithmeticCore.V.Vojta AlgebraicSize

variable {r : ℕ} {B : Finset (Fin (r + 1))}

open Classical in
theorem local_homogeneous_eval_log_bound {G : ℕ → ℕ} (hG : Good G) (hBoxEst : Size2.BoxEstimates G) {g : ℕ} {k : Type}
    [Field k] [NumberField k] {θ : k} {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {deg : ι → ℕ} (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : CotangentGenerators ρ)
    (hThetaData4 : DataOfSize2 g θ ρ ω) {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ}
    (hs : (specialise2 θ qs).IsHomogeneous e) {F : Type} [Field F] [Algebra k F]
    {z : Fin (r + 1) → F} (hEvalNe50 : aeval z (specialise2 θ qs) ≠ 0) {o : Fin (r + 1)}
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0)
    {μ : MvPolynomial Unit ℤ} {m₀ : ℕ} (hm₀ : G g ≤ m₀) (chartData8 : ChartLift G θ ρ μ qs e z o B m₀)
    (hFieldBound8 : Field.LabelHeightStatement G) :
    ∃ (N : ℕ) (𝒢 : Finset chartData8.Z.K) (S : Finset k) (R : ℕ), 0 < N ∧ N ≤ G^[8] chartData8.m ∧
      R ≤ G^[11] chartData8.m ∧ S.card ≤ G^[11] chartData8.m ∧
      (∀ c ∈ S, ∃ p : MvPolynomial Unit ℤ,
        p ≠ 0 ∧ Bounded2 (G^[11] chartData8.m) p ∧ aeval (fun _ => c) p = 0) ∧
      Field.IsAdmissible8 (G^[11] chartData8.m) (fun t : chartData8.T => chartData8.w t) 𝒢 ∧
      ∀ φ : ArithmeticCore.V.RationalPoint2 chartData8.Z.K F, chartData8.Z.IsSpecialization 𝒢 z φ →
      (∀ i, chartData8.w i ∈ φ.A ∧ φ.val (chartData8.w i) = chartPoint θ qs e z o i) →
        (fun I => φ.val (chartData8.Z.selectedRowDet (cotangentRows chartData8.Z ω) I)) ≠ 0 ∧
        ∀ (v : AbsoluteValue F ℝ) (b : Fin (r + 1)), (∀ b', v (z b') ≤ v (z b)) →
          (e : ℝ) * Real.log (⨆ l, v (z l / z o)) +
              N * Real.log (⨆ I, v (φ.val (chartData8.Z.selectedRowDet (cotangentRows chartData8.Z ω) I))) -
              Real.log (v (aeval (fun l => z l / z o) (specialise2 θ qs))) ≤
            N * Real.log (chartMinorSup chartData8.Z ω (aeval chartData8.Z.ξ (specialise2 θ qs)) e φ v b) +
              Real.log ((if IsNonarchimedean v then 1 else (R : ℝ)) *
                max 1 (⨆ c : S, v (algebraMap k F c))) := by
  have hgm : g < chartData8.m := (hG.lowerTail g).trans_le (hm₀.trans chartData8.hMZeroLe3)
  have hr : r + 1 ≤ chartData8.m := hThetaData4.r_succ_le_size.trans hgm.le
  have hgLeM : ω.g ≤ chartData8.m := hThetaData4.form_count_le.trans hgm.le
  have hθ := hThetaData4.adjoin_theta_eq_top
  have hc := hThetaData4.exists_bounded_specialisation_eq_coeff
  have hg : g ≤ G chartData8.m := hgm.le.trans (hG.lowerTail _).le
  set t := aeval chartData8.Z.ξ (specialise2 θ qs) with ht
  set W := cotangentRows chartData8.Z ω with hW
  set N := G^[6] chartData8.m with hN
  obtain ⟨I₀, hI₀⟩ : ∃ I, chartData8.Z.selectedRowDet W I ≠ 0 :=
    exists_det_ne_zero_of_span_eq_top W (cotangent_generator_properties k r ι ρ deg hρ ω chartData8.Z chartData8.eqns).2.1
  have hDetMem : ∀ (b : Fin (r + 1)) I, chartData8.Z.selectedRowDet W I ∈ chartData8.Z.chartMinors W t e b := fun b I =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))
  let quot : B → chartData8.Z.K → (Fin chartData8.Z.n → Fin ω.g) → chartData8.Z.K := fun b f₀ I =>
    (chartData8.Z.selectedRowDet W I / f₀) ^ N / chartData8.w (ChartVariable.sectionRatio b)
  have hquot : ∀ (b : B) (f₀ : chartData8.Z.chartMinors W t e b) (I : Fin chartData8.Z.n → Fin ω.g),
      ∃ S : Finset chartData8.Z.K, f₀.1 ≠ 0 →
      Field.IsAdmissible8 (G^[8] chartData8.m) chartData8.independentCoordinates.y S ∧ (∀ a ∈ S, a ∈ gen chartData8.parameterFamily3) ∧
      ∀ (F' : Type) [Field F'] (p : ArithmeticCore.V.RationalPoint2 chartData8.Z.K F'), (∀ a ∈ S, a ∈ p.A) →
        (∀ i, chartData8.chartGeneratorFamily ω b f₀.1 i ∈ p.A) → quot b f₀.1 I ∈ p.A →
        ∀ (w : AbsoluteValue F' ℝ) (μ' : ℝ), 1 ≤ μ' → (∀ a ∈ S, w (p.val a) ≤ μ') →
        (∀ i, w (p.val (chartData8.chartGeneratorFamily ω b f₀.1 i)) ≤ 1) →
        w (p.val (quot b f₀.1 I)) ≤ G^[8] chartData8.m * μ' ∧
          (IsNonarchimedean w → w (p.val (quot b f₀.1 I)) ≤ μ') := by
    intro b f₀ I
    by_cases h0 : f₀.1 = 0
    · exact ⟨∅, fun h => absurd h0 h⟩
    · have hIter5Le7 : G^[5] chartData8.m ≤ G^[7] chartData8.m := hG.iterate_growth_le_tower (by norm_num) le_rfl
      obtain ⟨S, hS⟩ := hFieldBound8 chartData8.independentCoordinates (G^[7] chartData8.m) Unit _ chartData8.parameterFamily3 (chartData8.chartGeneratorFamily ω b f₀.1)
        (quot b f₀.1 I) (graded_family_mono hIter5Le7 (chartData8.graded_parameterFamily hG hr))
        (graded_family_mono hIter5Le7 (chartData8.graded_chartGeneratorFamily_and_card hG hBoxEst hr hg hgLeM hc hs hEvalNe50 hB b f₀.2 h0).1)
        (chartData8.alg_size_minor_ratio_pow_div_section hG hBoxEst hr hg hc hs hEvalNe50 hB b f₀.2 h0 I)
        (chartData8.isIntegral_chart_minor_power_div hG hBoxEst hr hθ hρ hg hgLeM hc hs hEvalNe50 hB b f₀.2 h0 I)
      exact ⟨S, fun _ => hS⟩
  choose quotientGens hQuotSpec using hquot
  have hConstLift : ∀ a : chartData8.Z.K, ∃ c : k, a ∈ gen chartData8.parameterFamily3 → algebraMap k chartData8.Z.K c = a :=
    fun a => by
      by_cases ha : a ∈ gen chartData8.parameterFamily3
      · obtain ⟨c, hc⟩ := chartData8.exists_algebra_map_eq_of_mem_gen ha
        exact ⟨c, fun _ => hc⟩
      · exact ⟨0, fun h => absurd h ha⟩
  choose pull hConstLift using hConstLift
  let nonzero : ∀ b : B, Finset (chartData8.Z.chartMinors W t e b) := fun b =>
    Finset.univ.filter fun f₀ => f₀.1 ≠ 0
  let S : Finset k := Finset.univ.biUnion fun b : B => (nonzero b).biUnion fun f₀ =>
    Finset.univ.biUnion fun I => (quotientGens b f₀ I).image pull
  let 𝒢 : Finset chartData8.Z.K := insert (chartData8.Z.selectedRowDet W I₀)⁻¹ (Finset.univ.biUnion fun b : B =>
    chartData8.Z.chartMinors W t e b ∪ (nonzero b).biUnion fun f₀ =>
      (chartData8.Z.chartMinors W t e b).image (· / f₀.1) ∪ Finset.univ.image fun I => quot b f₀.1 I)
  have hInvDetMem : (chartData8.Z.selectedRowDet W I₀)⁻¹ ∈ 𝒢 := Finset.mem_insert_self _ _
  have hFamilyMem3 : ∀ (b : B) {f}, f ∈ chartData8.Z.chartMinors W t e b → f ∈ 𝒢 := fun b f hf =>
    Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, Finset.mem_union_left _ hf⟩)
  have hNonzeroFamilyMem : ∀ (b : B) (f₀ : chartData8.Z.chartMinors W t e b) {f}, f₀.1 ≠ 0 →
      f ∈ chartData8.Z.chartMinors W t e b → f / f₀.1 ∈ 𝒢 :=
    fun b f₀ f h0 hf => Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _,
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩,
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)⟩)⟩)
  have hQuotMem2 : ∀ (b : B) (f₀ : chartData8.Z.chartMinors W t e b) (I), f₀.1 ≠ 0 → quot b f₀.1 I ∈ 𝒢 :=
    fun b f₀ I h0 => Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _,
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩,
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))⟩)⟩)
  have hI : Fintype.card (Fin chartData8.Z.n → Fin ω.g) ≤ G chartData8.m := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact hG.twice_pow_le (i := 0) hgLeM ((Nat.le_succ_of_le chartData8.derivation_rank_le).trans hr)
  have hNonzeroCard : ∀ b : B, (nonzero b).card ≤ G^[3] chartData8.m := fun b =>
    (Finset.card_filter_le _ _).trans (by
      rw [Finset.card_univ, Fintype.card_coe]
      exact chartData8.card_chartMinors_le hG hr hgLeM t b)
  have hCardLeM : (Finset.univ : Finset B).card ≤ chartData8.m := by
    rw [Finset.card_univ, Fintype.card_coe]
    exact (Finset.card_le_univ B).trans (by simpa using hr)
  refine ⟨N, 𝒢, S, G^[8] chartData8.m, lt_of_lt_of_le (by omega) (hG.le_growth_iterate 6 _),
    hG.iterate_growth_le_tower (by norm_num) le_rfl, hG.iterate_growth_le_tower (by norm_num) le_rfl, ?_, ?_, ?_, ?_⟩
  · have hParamCard : ∀ b f₀ I, f₀ ∈ nonzero b → (quotientGens b f₀ I).card ≤ G^[8] chartData8.m :=
      fun b f₀ I h => (hQuotSpec b f₀ I (Finset.mem_filter.mp h).2).1.1
    have hMulLeIter9 : G chartData8.m * G^[8] chartData8.m ≤ G^[9] chartData8.m :=
      hG.val_prod_le_add (hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl) le_rfl
    have hMulLeIter10 : G^[3] chartData8.m * (G chartData8.m * G^[8] chartData8.m) ≤ G^[10] chartData8.m :=
      hG.val_prod_le_add (hG.iterate_growth_le_tower (by norm_num) le_rfl) hMulLeIter9
    have hMulLeIter11 : chartData8.m * (G^[3] chartData8.m * (G chartData8.m * G^[8] chartData8.m)) ≤ G^[11] chartData8.m :=
      hG.val_prod_le_add (hG.le_growth_iterate 10 _) hMulLeIter10
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun b _ => ?_).trans
      ((Nat.mul_le_mul hCardLeM le_rfl).trans hMulLeIter11)
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun f₀ hf₀ => ?_).trans
      (Nat.mul_le_mul (hNonzeroCard b) le_rfl)
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun I _ =>
      Finset.card_image_le.trans (hParamCard b f₀ I hf₀)).trans (Nat.mul_le_mul ?_ le_rfl)
    simpa using hI
  · intro c hc'
    simp only [S, nonzero, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at hc'
    obtain ⟨b, f₀, hf₀, I, a, ha, rfl⟩ := hc'
    obtain ⟨hfBound, hgen, -⟩ := hQuotSpec b f₀ I hf₀
    have hac := hConstLift a (hgen a ha)
    have halg : IsAlgebraic ℚ a :=
      hac ▸ (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (pull a)).algebraMap
    obtain ⟨p, hp0, hpb, hpa⟩ := exists_bounded_univariate_relation chartData8.indep (hfBound.2 a ha) halg
    refine ⟨p, hp0, Bounded2.mono (hG.iterate_growth_le_tower (by norm_num) le_rfl) hpb,
      (algebraMap k chartData8.Z.K).injective ?_⟩
    rw [map_zero, ← hpa]
    conv_rhs => rw [← hac]
    rw [← MvPolynomial.aeval_algebraMap_apply]
    rfl
  · have hsize := fun (b : B) {f} (hf : f ∈ chartData8.Z.chartMinors W t e b) =>
      chartData8.alg_size_of_mem_chart_family hG hBoxEst hr hg hc hs hEvalNe50 hB b hf
    have hOneLeIter4 : 1 ≤ G^[4] chartData8.m := le_trans (by omega) (hr.trans (hG.le_growth_iterate 4 _))
    refine ⟨?_, fun y hy => ?_⟩
    · have h4 : G^[3] chartData8.m + G chartData8.m ≤ G^[4] chartData8.m :=
        hG.val_add_le le_rfl (hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl)
      have h5 : G^[3] chartData8.m * G^[4] chartData8.m ≤ G^[5] chartData8.m :=
        hG.val_prod_le_add (hG.iterate_growth_le_tower (by norm_num) le_rfl) le_rfl
      have hSumLeIter6 : G^[3] chartData8.m + G^[3] chartData8.m * G^[4] chartData8.m ≤ G^[6] chartData8.m :=
        hG.val_add_le (hG.iterate_growth_le_tower (by norm_num) le_rfl) h5
      have h7 : chartData8.m * G^[6] chartData8.m ≤ G^[7] chartData8.m := hG.val_prod_le_add (hG.le_growth_iterate 6 _) le_rfl
      have hIter7LeIter11 : G^[7] chartData8.m + 1 ≤ G^[11] chartData8.m :=
        (Nat.add_le_add_right (hG.iterate_growth_le_tower (i := 7) (j := 10) (by norm_num) le_rfl) 1).trans
          ((hG.lowerTail _).trans_le (by rw [← Function.iterate_succ_apply' G 10 chartData8.m]))
      refine (Finset.card_insert_le _ _).trans (le_trans (Nat.add_le_add_right ?_ 1) hIter7LeIter11)
      refine (Finset.card_biUnion_le_card_mul _ _ _ fun b _ => ?_).trans
        ((Nat.mul_le_mul hCardLeM le_rfl).trans h7)
      refine (Finset.card_union_le _ _).trans
        (le_trans (Nat.add_le_add (chartData8.card_chartMinors_le hG hr hgLeM t b) ?_) hSumLeIter6)
      refine (Finset.card_biUnion_le_card_mul _ _ _ fun f₀ _ => ?_).trans
        (Nat.mul_le_mul (hNonzeroCard b) le_rfl)
      refine (Finset.card_union_le _ _).trans (le_trans (Nat.add_le_add
        (Finset.card_image_le.trans (chartData8.card_chartMinors_le hG hr hgLeM t b))
        (Finset.card_image_le.trans ?_)) h4)
      simpa using hI
    · simp only [𝒢, nonzero, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_union,
        Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter] at hy
      rcases hy with rfl | ⟨b, hy | ⟨f₀, hfNe14, ⟨f, hf, rfl⟩ | ⟨I, rfl⟩⟩⟩
      · have h := hsize ⟨o, (hB o).mpr chartData8.base_coordinate_ne_zero⟩ (hDetMem o I₀)
        exact AlgOfSize2.mono (hG.iterate_growth_le_tower (i := 5) (by norm_num) le_rfl)
          (hBoxEst.arithmetic.inv2 h)
      · exact AlgOfSize2.mono (hG.iterate_growth_le_tower (by norm_num) le_rfl) (hsize b hy)
      · exact AlgOfSize2.mono (hG.iterate_growth_le_tower (i := 5) (by norm_num) le_rfl)
          (alg_of_size_div2 hBoxEst _ hOneLeIter4 (hsize b hf) (hsize b f₀.2) hfNe14)
      · exact AlgOfSize2.mono (hG.iterate_growth_le_tower (by norm_num) le_rfl)
          (chartData8.alg_size_minor_ratio_pow_div_section hG hBoxEst hr hg hc hs hEvalNe50 hB b f₀.2 hfNe14 I)
  · intro φ hApprox hPhiEval
    have hInvDetVal := NormalizedFunctionField.IsSpecialization.val_ne_zero_and_val_inv2 _ hApprox
      (hFamilyMem3 ⟨o, (hB o).mpr chartData8.base_coordinate_ne_zero⟩ (hDetMem o I₀)) hInvDetMem hI₀
    refine ⟨fun h => hInvDetVal.1 (congrFun h I₀), fun v b hb => ?_⟩
    have hValZPos : 0 < v (z o) := v.pos chartData8.base_coordinate_ne_zero
    have hzb : z b ≠ 0 := fun h => by
      have h1 := hb o
      rw [h, map_zero] at h1
      exact absurd h1 (not_le.mpr hValZPos)
    let bElem : B := ⟨b, (hB b).mpr hzb⟩
    obtain ⟨f₀, hf₀, hmax⟩ :=
      Finset.exists_max_image (chartData8.Z.chartMinors W t e b) (fun f => v (φ.val f)) ⟨_, hDetMem b I₀⟩
    obtain ⟨I₁, -, hI1Max⟩ := Finset.exists_max_image Finset.univ
      (fun I => v (φ.val (chartData8.Z.selectedRowDet W I))) ⟨I₀, Finset.mem_univ _⟩
    have hDetValPos : 0 < v (φ.val (chartData8.Z.selectedRowDet W I₀)) := v.pos hInvDetVal.1
    have hY : 0 < v (φ.val f₀) := hDetValPos.trans_le (hmax _ (hDetMem b I₀))
    have hX : 0 < v (φ.val (chartData8.Z.selectedRowDet W I₁)) := hDetValPos.trans_le (hI1Max _ (Finset.mem_univ _))
    have hfNe14 : f₀ ≠ 0 := fun h => by
      rw [h, ArithmeticCore.V.RationalPoint2.val_zero2, map_zero] at hY
      exact lt_irrefl _ hY
    obtain ⟨-, hgen, hbound⟩ := hQuotSpec bElem ⟨f₀, hf₀⟩ I₁ hfNe14
    have hSA : ∀ a ∈ quotientGens bElem ⟨f₀, hf₀⟩ I₁, a ∈ φ.A ∧ φ.val a = algebraMap k F (pull a) :=
      fun a ha => by
        have h := hApprox.2.2.2 (pull a)
        rw [hConstLift a (hgen a ha)] at h
        exact h
    have hPullMem : ∀ a ∈ quotientGens bElem ⟨f₀, hf₀⟩ I₁, pull a ∈ S := fun a ha =>
      Finset.mem_biUnion.mpr ⟨bElem, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨⟨f₀, hf₀⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfNe14⟩,
        Finset.mem_biUnion.mpr ⟨I₁, Finset.mem_univ _, Finset.mem_image_of_mem _ ha⟩⟩⟩
    have hζ : ∀ l, v (z l / z o) ≤ v (z b / z o) := fun l => by
      rw [map_div₀, map_div₀]
      exact div_le_div_of_nonneg_right (hb l) hValZPos.le
    have hRatioPos : 0 < v (z b / z o) := v.pos (div_ne_zero hzb chartData8.base_coordinate_ne_zero)
    have hBoundF := hbound F φ (fun a ha => (hSA a ha).1) (fun i => ?_)
      (hApprox.2.1 _ (hQuotMem2 bElem ⟨f₀, hf₀⟩ I₁ hfNe14)) v (max 1 (⨆ c : S, v (algebraMap k F c)))
      (le_max_left _ _) (fun a ha => ?_) (fun i => ?_)
    rotate_left
    · rcases i with l | ⟨f, hf⟩
      · exact (hPhiEval _).1
      · exact hApprox.2.1 _ (hNonzeroFamilyMem bElem ⟨f₀, hf₀⟩ hfNe14 hf)
    · rw [(hSA a ha).2]
      exact le_max_of_le_right (le_ciSup (f := fun c : S => v (algebraMap k F c))
        (Finite.bddAbove_range _) (⟨pull a, hPullMem a ha⟩ : S))
    · rcases i with l | ⟨f, hf⟩
      · change v (φ.val (chartData8.w (ChartVariable.differenceQuotient l bElem))) ≤ 1
        rw [(hPhiEval _).2]
        change v ((z l / z o) / (z b / z o)) ≤ 1
        rw [map_div₀]
        exact div_le_one_of_le₀ (hζ l) hRatioPos.le
      · change v (φ.val (f / f₀)) ≤ 1
        have h1 : φ.val (f / f₀ * f₀) = φ.val (f / f₀) * φ.val f₀ :=
          φ.mem_and_val_mul (hApprox.2.1 _ (hNonzeroFamilyMem bElem ⟨f₀, hf₀⟩ hfNe14 hf)) (hApprox.2.1 _ (hFamilyMem3 bElem hf₀))
        rw [div_mul_cancel₀ _ hfNe14] at h1
        have h2 : v (φ.val f) ≤ v (φ.val f₀) := hmax f hf
        rw [h1, map_mul] at h2
        exact (mul_le_iff_le_one_left hY).mp h2
    have hCoordSup : ⨆ l, v (z l / z o) = v (z b / z o) :=
      le_antisymm (ciSup_le hζ)
        (le_ciSup (f := fun l => v (z l / z o)) (Finite.bddAbove_range _) b)
    have : Nonempty (Fin chartData8.Z.n → Fin ω.g) := ⟨I₀⟩
    have hDetSup : ⨆ I, v (φ.val (chartData8.Z.selectedRowDet W I)) = v (φ.val (chartData8.Z.selectedRowDet W I₁)) :=
      le_antisymm (ciSup_le fun I => hI1Max I (Finset.mem_univ _))
        (le_ciSup (f := fun I => v (φ.val (chartData8.Z.selectedRowDet W I))) (Finite.bddAbove_range _) I₁)
    have hValEqF0 : chartMinorSup chartData8.Z ω t e φ v b = v (φ.val f₀) := by
      have : Nonempty (chartData8.Z.chartMinors W t e b) := ⟨⟨f₀, hf₀⟩⟩
      exact le_antisymm (ciSup_le fun f => hmax f f.2)
        (le_ciSup (f := fun f : chartData8.Z.chartMinors W t e b => v (φ.val f)) (Finite.bddAbove_range _)
          ⟨f₀, hf₀⟩)
    have hs0 := chartData8.chart_section_ne_zero hs hEvalNe50 hB bElem
    have hσ : 0 < v (aeval (fun l => z l / z o) (specialise2 θ qs)) :=
      v.pos (chartData8.normalized_specialisation_ne_zero hs hEvalNe50)
    have hxK : quot bElem f₀ I₁ * chartData8.w (ChartVariable.sectionRatio bElem) * f₀ ^ N = chartData8.Z.selectedRowDet W I₁ ^ N := by
      simp only [quot]
      field_simp
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hfNe14)]
    have hApproxQuot := hApprox.2.1 _ (hQuotMem2 bElem ⟨f₀, hf₀⟩ I₁ hfNe14)
    have hfApprox := hApprox.2.1 _ (hFamilyMem3 bElem hf₀)
    have hApproxSingle := hApprox.2.1 _ (hFamilyMem3 bElem (hDetMem b I₁))
    have hPhiChart := hPhiEval (ChartVariable.sectionRatio bElem)
    have hValProdEq : φ.val (quot bElem f₀ I₁) * φ.val (chartData8.w (ChartVariable.sectionRatio bElem)) * φ.val f₀ ^ N =
        φ.val (chartData8.Z.selectedRowDet W I₁) ^ N := by
      rw [← φ.val_pow_of_mem4 hfApprox, ← φ.mem_and_val_mul hApproxQuot hPhiChart.1,
        ← φ.mem_and_val_mul (φ.A.mul_mem hApproxQuot hPhiChart.1) (pow_mem hfApprox N), hxK, φ.val_pow_of_mem4 hApproxSingle]
    have hDefEq : chartPoint (B := B) θ qs e z o (ChartVariable.sectionRatio bElem) =
        aeval (fun l => z l / z o) (specialise2 θ qs) / (z b / z o) ^ e := rfl
    rw [hPhiChart.2, hDefEq] at hValProdEq
    have hrel := congrArg v hValProdEq
    simp only [map_mul] at hrel
    rw [map_div₀ v (aeval (fun l => z l / z o) (specialise2 θ qs)) ((z b / z o) ^ e)] at hrel
    simp only [map_pow] at hrel
    have hQ : v (φ.val (quot bElem f₀ I₁)) ≤ (if IsNonarchimedean v then 1 else (G^[8] chartData8.m : ℝ)) *
        max 1 (⨆ c : S, v (algebraMap k F c)) := by
      split_ifs with hna
      · rw [one_mul]
        exact hBoundF.2 hna
      · exact hBoundF.1
    rw [hCoordSup, hDetSup, hValEqF0]
    exact log_bound_of_power_identity hX hY hσ hRatioPos hrel hQ

end Vojta

end ArithmeticResults.GeneratedCotangent2
