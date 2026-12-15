/- Reading edition
Combines bounds for chart generators and cotangent minors with an integrality estimate to
prove integrality of normalized minor powers divided by the chart section.
-/

module
public import P.Consequences.A.AlgebraicSizeOfCotangentMinorExpressions
public import P.Consequences.B.BoundedDenominatorClearingForMinors
public import P.Consequences.C.CotangentGeneratorsOnRationalCharts
import P.Vojta.A.ArithmeticAndEvaluationBoundProjections

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

namespace Vojta
open ArithmeticCore.V.Vojta AlgebraicSize

variable {r : ℕ} {B : Finset (Fin (r + 1))}

section Integral

variable {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
  {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
  {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ} (chartData8 : ChartLift G θ ρ μ qs e z o B m₀)

private theorem exists_bounded_integral_minor_power {G : ℕ → ℕ} (hint : Size2.Integral G) (E : IndependentParameterField)
    (g : ℕ) {γ κ : Type} [Fintype γ] [Fintype κ] (c : γ → E.K) (a : κ → E.K) (hc : E.StructuralData g c)
    (ha : E.StructuralData g a) (hcard : Fintype.card κ + 1 ≤ g) {n' g' : ℕ} (hn' : 0 < n')
    (D : Basis (Fin n') E.K (Derivation ℚ E.K E.K))
    (hK : ∀ x : E.K, ∃ p ∈ Algebra.adjoin (gen c) (Set.range a),
      ∃ q ∈ Algebra.adjoin (gen c) (Set.range a), x = p / q)
    (w : Fin g' → Fin n' → E.K) (s f : E.K)
    (hw : ∀ j, w j ∈ Submodule.span (Algebra.adjoin (gen c) (Set.range a))
      {y | ∃ u ∈ Algebra.adjoin (gen c) (Set.range a), y = fun i => D i u})
    (hs : s ∈ Algebra.adjoin (gen c) (Set.range a)) (hs0 : s ≠ 0) (hfNe14 : f ≠ 0)
    (hDetMem3 : ∀ I : Fin n' → Fin g',
      (Matrix.of fun i => w (I i)).det / f ∈ Algebra.adjoin (gen c) (Set.range a))
    (hDetUpdate3 : ∀ (J : Fin n' → Fin g') (i₀ : Fin n'),
      (Matrix.updateRow (Matrix.of fun i => w (J i)) i₀ fun i => D i s / s).det / f ∈
        Algebra.adjoin (gen c) (Set.range a))
    (hEvalNe50 : AlgOfSize2 g E.y s⁻¹)
    (hyz : ∀ I : Fin n' → Fin g', AlgOfSize2 g E.y ((Matrix.of fun i => w (I i)).det / f)⁻¹)
    (I₀ : Fin n' → Fin g') :
    ∃ N : ℕ, N ≤ G g ∧ ∀ I : Fin n' → Fin g',
      IsIntegral (Algebra.adjoin (gen c) (Set.range a))
        (((Matrix.of fun i => w (I i)).det / f) ^ N / s) := by
  obtain ⟨n, rfl⟩ : ∃ n, n' = n + 1 := ⟨n' - 1, by omega⟩
  refine (exists_pos_bounded_integral_minor_pow hint E g c a hc ha hcard D hK w s f hw hs hs0 hfNe14 hDetMem3
    (fun J => ?_) hEvalNe50 hyz).imp fun N h => ⟨h.2.1, h.2.2⟩
  convert hDetUpdate3 (Fin.cons (I₀ 0) J) 0 using 3
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [Matrix.updateRow_apply, Fin.succ_ne_zero]

def ChartLift.parameterFamily3 : Unit → chartData8.Z.K := fun _ => chartData8.w ChartVariable.doubleLowerThreshold

open Classical in
def ChartLift.chartGeneratorFamily (ω : CotangentGenerators ρ) (b : B) (f₀ : chartData8.Z.K) :
    Fin (r + 1) ⊕ (chartData8.Z.chartMinors (cotangentRows chartData8.Z ω) (aeval chartData8.Z.ξ (specialise2 θ qs)) e b) →
      chartData8.Z.K :=
  Sum.elim (fun l => chartData8.w (ChartVariable.differenceQuotient l b)) fun f => f / f₀

theorem ChartLift.algebra_map_mem_gen (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (c : k) :
    algebraMap k chartData8.Z.K c ∈ gen chartData8.parameterFamily3 := by
  have h : c ∈ IntermediateField.adjoin ℚ {θ} := hθ ▸ IntermediateField.mem_top
  have h2 : (algebraMap k chartData8.Z.K).toRatAlgHom c ∈
      (IntermediateField.adjoin ℚ {θ}).map (algebraMap k chartData8.Z.K).toRatAlgHom :=
    ⟨c, h, rfl⟩
  rw [IntermediateField.adjoin_map, Set.image_singleton] at h2
  have hr : Set.range chartData8.parameterFamily3 = {algebraMap k chartData8.Z.K θ} := by
    ext
    simp [ChartLift.parameterFamily3, chartData8.thresholdEq, eq_comm]
  rw [gen, hr]
  simpa using h2

theorem ChartLift.exists_algebra_map_eq_of_mem_gen {a : chartData8.Z.K} (ha : a ∈ gen chartData8.parameterFamily3) :
    ∃ c : k, algebraMap k chartData8.Z.K c = a := by
  have hle : gen chartData8.parameterFamily3 ≤ (algebraMap k chartData8.Z.K).toRatAlgHom.fieldRange := by
    rw [gen, IntermediateField.adjoin_le_iff]
    rintro _ ⟨u, rfl⟩
    exact ⟨θ, by simp [ChartLift.parameterFamily3, chartData8.thresholdEq]⟩
  exact hle ha

theorem ChartLift.mem_adjoin_of_mem_chart (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (ω : CotangentGenerators ρ) (b : B)
    (f₀ : chartData8.Z.K) {x : chartData8.Z.K} (hx : x ∈ chartData8.Z.chart2 b) :
    x ∈ Algebra.adjoin (gen chartData8.parameterFamily3) (Set.range (chartData8.chartGeneratorFamily ω b f₀)) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    have h : chartData8.w (ChartVariable.differenceQuotient l b) = chartData8.Z.ξ l / chartData8.Z.ξ b := by
      rw [eq_div_iff (chartData8.xi_ne_zero b), chartData8.quotient_mul_coord_eq]
    exact Algebra.subset_adjoin ⟨Sum.inl l, by simp [ChartLift.chartGeneratorFamily, h]⟩
  | algebraMap c =>
    exact Subalgebra.algebraMap_mem _ (⟨_, chartData8.algebra_map_mem_gen hθ c⟩ : gen chartData8.parameterFamily3)
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem ChartLift.mem_span_chart_generator_derivatives (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (ω : CotangentGenerators ρ)
    (b : B) (f₀ : chartData8.Z.K) {v : Fin chartData8.Z.n → chartData8.Z.K} (hWitness : v ∈ chartData8.Z.chartDifferentialSpan b) :
    v ∈ Submodule.span (Algebra.adjoin (gen chartData8.parameterFamily3) (Set.range (chartData8.chartGeneratorFamily ω b f₀)))
      {y | ∃ u ∈ Algebra.adjoin (gen chartData8.parameterFamily3) (Set.range (chartData8.chartGeneratorFamily ω b f₀)),
        y = fun i => chartData8.Z.D i u} := by
  induction hWitness using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    exact Submodule.subset_span ⟨u, chartData8.mem_adjoin_of_mem_chart hθ ω b f₀ hu, rfl⟩
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx =>
    exact Submodule.smul_mem _ (⟨c, chartData8.mem_adjoin_of_mem_chart hθ ω b f₀ c.2⟩ :
      Algebra.adjoin (gen chartData8.parameterFamily3) (Set.range (chartData8.chartGeneratorFamily ω b f₀))) hx

open Classical in
theorem ChartLift.card_chartMinors_le (hG : Good G) (hr : r + 1 ≤ chartData8.m) {ω : CotangentGenerators ρ}
    (hOmegaGLe : ω.g ≤ chartData8.m) (t : chartData8.Z.K) (b : Fin (r + 1)) :
    (chartData8.Z.chartMinors (cotangentRows chartData8.Z ω) t e b).card ≤ G^[3] chartData8.m := by
  have hn : chartData8.Z.n ≤ chartData8.m := (Nat.le_succ_of_le chartData8.derivation_rank_le).trans hr
  have h1 : ω.g ^ chartData8.Z.n ≤ G^[1] chartData8.m := hG.twice_pow_le (i := 0) hOmegaGLe hn
  have h2 : ω.g ^ chartData8.Z.n * chartData8.Z.n ≤ G^[2] chartData8.m := hG.val_prod_le_add h1 (hG.up (i := 0) hn (by norm_num))
  have h3 := hG.val_add_le (hG.up h1 (by norm_num : 1 ≤ 2)) h2
  refine (Finset.card_union_le _ _).trans (le_trans ?_ h3)
  refine Nat.add_le_add (Finset.card_image_le.trans ?_) (Finset.card_image_le.trans ?_) <;> simp

theorem ChartLift.graded_parameterFamily (hG : Good G) (hr : r + 1 ≤ chartData8.m) :
    chartData8.independentCoordinates.StructuralData (G^[5] chartData8.m) chartData8.parameterFamily3 :=
  ⟨(Nat.le_succ_of_le chartData8.card_free_le_r).trans (hr.trans (hG.le_growth_iterate 5 _)),
    Fintype.card_unit.trans_le (le_trans (by omega) (hr.trans (hG.le_growth_iterate 5 _))),
    fun _ => AlgOfSize2.mono (hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl) (chartData8.size _)⟩

open Classical in
theorem ChartLift.graded_chartGeneratorFamily_and_card (hG : Good G) (hBoxEst : Size2.BoxEstimates G) (hr : r + 1 ≤ chartData8.m)
    {ω : CotangentGenerators ρ} {g : ℕ} (hg : g ≤ G chartData8.m) (hOmegaGLe : ω.g ≤ chartData8.m)
    (hc : ∀ a b l, ∃ q, Bounded2 g q ∧ specialise2 θ q = ω.c a b l)
    (hs : (specialise2 θ qs).IsHomogeneous e) (hEvalNe50 : aeval z (specialise2 θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) {f₀ : chartData8.Z.K}
    (hf₀ : f₀ ∈ chartData8.Z.chartMinors (cotangentRows chartData8.Z ω) (aeval chartData8.Z.ξ (specialise2 θ qs)) e b)
    (hfNe14 : f₀ ≠ 0) :
    chartData8.independentCoordinates.StructuralData (G^[5] chartData8.m) (chartData8.chartGeneratorFamily ω b f₀) ∧
      Fintype.card (Fin (r + 1) ⊕
        (chartData8.Z.chartMinors (cotangentRows chartData8.Z ω) (aeval chartData8.Z.ξ (specialise2 θ qs)) e b)) + 1 ≤
        G^[5] chartData8.m := by
  have hOneLeIter2 : 1 ≤ G^[4] chartData8.m := le_trans (by omega) (hr.trans (hG.le_growth_iterate 4 _))
  have hcard : Fintype.card (Fin (r + 1) ⊕
      (chartData8.Z.chartMinors (cotangentRows chartData8.Z ω) (aeval chartData8.Z.ξ (specialise2 θ qs)) e b)) + 1 ≤
      G^[5] chartData8.m := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    have h3 := chartData8.card_chartMinors_le hG hr hOmegaGLe (aeval chartData8.Z.ξ (specialise2 θ qs)) b
    have h4 : r + 1 + 1 ≤ G^[3] chartData8.m :=
      (Nat.add_le_add_right hr 1).trans ((by omega : chartData8.m + 1 ≤ chartData8.m + 2).trans
        ((hG.add_two_le_growth _).trans (hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl)))
    have h5 := hG.val_add_le h4 h3
    exact (by omega : r + 1 + _ + 1 ≤ r + 1 + 1 + _).trans
      (h5.trans (hG.iterate_growth_le_tower (by norm_num) le_rfl))
  refine ⟨⟨(Nat.le_succ_of_le chartData8.card_free_le_r).trans (hr.trans (hG.le_growth_iterate 5 _)),
    (Nat.le_succ _).trans hcard, ?_⟩, hcard⟩
  rintro (l | ⟨f, hf⟩)
  · exact AlgOfSize2.mono (hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl) (chartData8.size _)
  · exact alg_of_size_div2 hBoxEst _ hOneLeIter2 (chartData8.alg_size_of_mem_chart_family hG hBoxEst hr hg hc hs hEvalNe50 hB b hf)
      (chartData8.alg_size_of_mem_chart_family hG hBoxEst hr hg hc hs hEvalNe50 hB b hf₀) hfNe14

open Classical in
theorem ChartLift.isIntegral_chart_minor_power_div (hG : Good G) (hBoxEst : Size2.BoxEstimates G) (hr : r + 1 ≤ chartData8.m)
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {deg : ι → ℕ}
    (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) {ω : CotangentGenerators ρ} {g : ℕ} (hg : g ≤ G chartData8.m)
    (hOmegaGLe : ω.g ≤ chartData8.m) (hc : ∀ a b l, ∃ q, Bounded2 g q ∧ specialise2 θ q = ω.c a b l)
    (hs : (specialise2 θ qs).IsHomogeneous e) (hEvalNe50 : aeval z (specialise2 θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) {f₀ : chartData8.Z.K}
    (hf₀ : f₀ ∈ chartData8.Z.chartMinors (cotangentRows chartData8.Z ω) (aeval chartData8.Z.ξ (specialise2 θ qs)) e b)
    (hfNe14 : f₀ ≠ 0) (I : Fin chartData8.Z.n → Fin ω.g) :
    IsIntegral (Algebra.adjoin (gen chartData8.parameterFamily3) (Set.range (chartData8.chartGeneratorFamily ω b f₀)))
      ((chartData8.Z.selectedRowDet (cotangentRows chartData8.Z ω) I / f₀) ^ (G^[6] chartData8.m) / chartData8.w (ChartVariable.sectionRatio b)) := by
  set A := Algebra.adjoin (gen chartData8.parameterFamily3) (Set.range (chartData8.chartGeneratorFamily ω b f₀))
  set s := chartData8.w (ChartVariable.sectionRatio b)
  set t := aeval chartData8.Z.ξ (specialise2 θ qs)
  have hs0 : s ≠ 0 := chartData8.chart_section_ne_zero hs hEvalNe50 hB b
  have hsub : ∀ f ∈ chartData8.Z.chartMinors (cotangentRows chartData8.Z ω) t e b, f / f₀ ∈ A :=
    fun f hf => Algebra.subset_adjoin ⟨Sum.inr ⟨f, hf⟩, rfl⟩
  have hDetMem : ∀ I, chartData8.Z.selectedRowDet (cotangentRows chartData8.Z ω) I ∈ chartData8.Z.chartMinors (cotangentRows chartData8.Z ω) t e b :=
    fun I => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))
  suffices h : ∃ N ≤ G^[6] chartData8.m, IsIntegral A ((chartData8.Z.selectedRowDet (cotangentRows chartData8.Z ω) I / f₀) ^ N / s) by
    obtain ⟨N, hN, hint⟩ := h
    rw [show G^[6] chartData8.m = (G^[6] chartData8.m - N) + N by omega, pow_add, mul_div_assoc]
    exact ((isIntegral_algebraMap (R := A) (x := ⟨_, hsub _ (hDetMem I)⟩)).pow _).mul hint
  by_cases hn : chartData8.Z.n = 0
  · exact ⟨0, Nat.zero_le _, (chartData8.Z.isAlgebraic_of_n_eq_zero hn _).isIntegral.tower_top⟩
  have hMLeIter : chartData8.m ≤ G^[5] chartData8.m := hG.le_growth_iterate 5 _
  have hOneLeIter2 : 1 ≤ G^[4] chartData8.m := le_trans (by omega) (hr.trans (hG.le_growth_iterate 4 _))
  have hsize := fun {f} (hf : f ∈ chartData8.Z.chartMinors (cotangentRows chartData8.Z ω) t e b) =>
    chartData8.alg_size_of_mem_chart_family hG hBoxEst hr hg hc hs hEvalNe50 hB b hf
  obtain ⟨hThetaSpec12, hcard⟩ := chartData8.graded_chartGeneratorFamily_and_card hG hBoxEst hr hg hOmegaGLe hc hs hEvalNe50 hB b hf₀ hfNe14
  have hThetaAux20 := chartData8.graded_parameterFamily hG hr
  have hK : ∀ x : chartData8.Z.K, ∃ p ∈ A, ∃ q ∈ A, x = p / q := fun x => by
    obtain ⟨p, hp, q, hq, rfl⟩ := chartData8.Z.exists_div_of_mem_chart b (chartData8.xi_ne_zero b) x
    exact ⟨p, chartData8.mem_adjoin_of_mem_chart hθ ω b f₀ hp, q, chartData8.mem_adjoin_of_mem_chart hθ ω b f₀ hq, rfl⟩
  have hw : ∀ j, cotangentRows chartData8.Z ω j ∈ Submodule.span A {y | ∃ u ∈ A, y = fun i => chartData8.Z.D i u} :=
    fun j => chartData8.mem_span_chart_generator_derivatives hθ ω b f₀
      ((cotangent_generator_properties k r ι ρ deg hρ ω chartData8.Z chartData8.eqns).1 j b (chartData8.xi_ne_zero b))
  have hsA : s ∈ A := by
    have h := chartData8.Z.homogeneous_aeval_div_pow_mem_chart _ hs b (chartData8.xi_ne_zero b)
    rw [← chartData8.section_mul_coord_pow_eq b, mul_div_cancel_right₀ _ (pow_ne_zero _ (chartData8.xi_ne_zero b))] at h
    exact chartData8.mem_adjoin_of_mem_chart hθ ω b f₀ h.2
  have hDetUpdate3 : ∀ (J : Fin chartData8.Z.n → Fin ω.g) (i₀ : Fin chartData8.Z.n),
      (Matrix.updateRow (Matrix.of fun i => cotangentRows chartData8.Z ω (J i)) i₀
        fun i => chartData8.Z.D i s / s).det / f₀ ∈ A := by
    intro J i₀
    have hd : (fun i => chartData8.Z.D i s / s) = chartData8.Z.chartLogDifferential2 t e b :=
      funext fun i => (chartData8.log_derivative_eq_chart_quotient b i).symm
    have hm : chartData8.Z.rowReplacementMinor (cotangentRows chartData8.Z ω) (chartData8.Z.chartLogDifferential2 t e b) J i₀ ∈
        chartData8.Z.chartMinors (cotangentRows chartData8.Z ω) t e b :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(J, i₀), Finset.mem_univ _, rfl⟩)
    rw [hd]
    exact hsub _ hm
  have hInvAlg2 : AlgOfSize2 (G^[5] chartData8.m) chartData8.independentCoordinates.y s⁻¹ :=
    AlgOfSize2.mono (hG.iterate_growth_le_tower (i := 2) (j := 5) (by norm_num) le_rfl)
      (hBoxEst.arithmetic.inv2 (chartData8.size _))
  have hyz : ∀ I, AlgOfSize2 (G^[5] chartData8.m) chartData8.independentCoordinates.y (chartData8.Z.selectedRowDet (cotangentRows chartData8.Z ω) I / f₀)⁻¹ := by
    intro I
    rw [inv_div]
    by_cases h0 : chartData8.Z.selectedRowDet (cotangentRows chartData8.Z ω) I = 0
    · rw [h0, div_zero]
      exact AlgOfSize2.mono (le_trans (by omega : 2 ≤ chartData8.m + 2) ((hG.add_two_le_growth _).trans
        (hG.iterate_growth_le_tower (i := 1) (j := 5) (by norm_num) le_rfl)))
        (alg_of_size_of_eq_zero_or_one _ (Or.inl rfl))
    · exact alg_of_size_div2 hBoxEst _ hOneLeIter2 (hsize hf₀) (hsize (hDetMem I)) h0
  obtain ⟨N, hN, hint⟩ := exists_bounded_integral_minor_power hBoxEst.integral2 chartData8.independentCoordinates
    (G^[5] chartData8.m) chartData8.parameterFamily3 (chartData8.chartGeneratorFamily ω b f₀) hThetaAux20 hThetaSpec12 hcard (Nat.pos_of_ne_zero hn)
    chartData8.Z.D hK (cotangentRows chartData8.Z ω) s f₀ hw hsA hs0 hfNe14 (fun I => hsub _ (hDetMem I)) hDetUpdate3 hInvAlg2
    hyz I
  exact ⟨N, hN, hint I⟩

end Integral

end Vojta

end ArithmeticResults.GeneratedCotangent2
