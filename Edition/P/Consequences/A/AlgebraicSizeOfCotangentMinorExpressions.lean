/- Reading edition
Bounds the algebraic sizes of specialized polynomial values, coordinate derivatives,
cotangent entries and powered minor ratios divided by normalized homogeneous evaluations.
-/

module
public import P.Consequences.A.AlgebraicSizeAndCoefficientBounds
public import P.Consequences.C.CotangentMinorNormsAndFrameBounds
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.A.ArithmeticAndEvaluationBoundProjections
import P.AdditionalResults.H.HomogeneousPolynomialEvaluationScaling

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

namespace Vojta
open ArithmeticCore.V.Vojta AlgebraicSize

variable {r : ℕ} {B : Finset (Fin (r + 1))}

variable {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
  {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
  {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ}

abbrev ChartLift.independentCoordinates (chartData8 : ChartLift G θ ρ μ qs e z o B m₀) : IndependentParameterField :=
  ⟨chartData8.Z.K, chartData8.T, fun t => chartData8.w t, chartData8.indep⟩

variable (chartData8 : ChartLift G θ ρ μ qs e z o B m₀)

include chartData8 in
theorem ChartLift.base_coordinate_ne_zero : z o ≠ 0 := by
  intro h0
  have h1 : chartData8.w (ChartVariable.coord2 o) = 1 := by rw [chartData8.coordEq, chartData8.xi_origin_eq_one]
  have h := chartData8.spec (X (ChartVariable.coord2 o) - 1) (by simp [h1])
  simp [chartPoint, augmentedCoordinates2, ChartVariable.coord2, h0] at h

include chartData8 in
theorem ChartLift.normalized_specialisation_ne_zero (hs : (specialise2 θ qs).IsHomogeneous e)
    (hEvalNe50 : aeval z (specialise2 θ qs) ≠ 0) :
    aeval (fun l => z l / z o) (specialise2 θ qs) ≠ 0 := by
  have h := hs.aeval_const_mul (z o)⁻¹ z
  simp only [← div_eq_inv_mul] at h
  rw [h]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero chartData8.base_coordinate_ne_zero)) hEvalNe50

theorem ChartLift.chart_section_ne_zero (hs : (specialise2 θ qs).IsHomogeneous e)
    (hEvalNe50 : aeval z (specialise2 θ qs) ≠ 0) (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) :
    chartData8.w (ChartVariable.sectionRatio b) ≠ 0 := by
  intro h0
  have h := chartData8.spec (X (ChartVariable.sectionRatio b)) (by simp [h0])
  simp only [aeval_X, chartPoint, augmentedCoordinates2, ChartVariable.sectionRatio, div_eq_zero_iff,
    pow_eq_zero_iff', ne_eq] at h
  rcases h with h | ⟨h, -⟩
  · exact chartData8.normalized_specialisation_ne_zero hs hEvalNe50 h
  · exact h.elim ((hB b).mp b.2) chartData8.base_coordinate_ne_zero

theorem ChartLift.alg_size_specialised_aeval (hBoxEst : Size2.BoxEstimates G) {g : ℕ}
    {q : MvPolynomial (Option (Fin (r + 1))) ℤ} (hq : Bounded2 g q) (hg : g ≤ G chartData8.m) :
    AlgOfSize2 (G^[2] chartData8.m) chartData8.independentCoordinates.y (aeval chartData8.Z.ξ (specialise2 θ q)) := by
  have hAllCoords : ∀ o' : Option (Fin (r + 1)),
      AlgOfSize2 (G chartData8.m) chartData8.independentCoordinates.y (o'.elim (chartData8.w ChartVariable.doubleLowerThreshold) chartData8.Z.ξ) := by
    rintro (_ | l)
    · exact chartData8.size _
    · rw [Option.elim_some, ← chartData8.coordEq]
      exact chartData8.size _
  refine (hBoxEst.independence chartData8.independentCoordinates _ _).1 _ _ hAllCoords
    ⟨q, 1, Bounded2.mono hg hq, bounded_one _, by simp, ?_⟩
  rw [map_one, one_mul, aeval_specialise_option, chartData8.thresholdEq]

theorem ChartLift.graded_parameter_derivatives (hG : Good G) (hr : r + 1 ≤ chartData8.m) (i : Fin chartData8.Z.n) :
    chartData8.independentCoordinates.StructuralData (G chartData8.m) fun t => chartData8.Z.D i (chartData8.independentCoordinates.y t) := by
  have hm : r + 1 ≤ G chartData8.m := hr.trans (hG.lowerTail _).le
  have hT : Fintype.card chartData8.T ≤ G chartData8.m := (Nat.le_succ_of_le chartData8.card_free_le_r).trans hm
  refine ⟨hT, hT, fun t =>
    AlgOfSize2.mono ((Nat.le_add_left 2 chartData8.m).trans (hG.add_two_le_growth _))
      (alg_of_size_of_eq_zero_or_one _ ?_)⟩
  have h := chartData8.dual i (chartData8.free.symm t)
  rw [Equiv.apply_symm_apply] at h
  change chartData8.Z.D i (chartData8.w t) = 0 ∨ chartData8.Z.D i (chartData8.w t) = 1
  rw [h]
  split_ifs <;> simp

theorem ChartLift.alg_size_variable_derivative (hG : Good G) (hBoxEst : Size2.BoxEstimates G) (hr : r + 1 ≤ chartData8.m)
    (i : Fin chartData8.Z.n) (j : ChartVariable r B) :
    AlgOfSize2 (G^[2] chartData8.m) chartData8.independentCoordinates.y (chartData8.Z.D i (chartData8.w j)) :=
  hBoxEst.derivation_size_bound chartData8.independentCoordinates _ (chartData8.Z.D i) _ (chartData8.graded_parameter_derivatives hG hr i) (chartData8.size j)

theorem ChartLift.alg_size_cotangent_entry (hG : Good G) (hBoxEst : Size2.BoxEstimates G) (hr : r + 1 ≤ chartData8.m)
    {ω : CotangentGenerators ρ} {g : ℕ} (hg : g ≤ G chartData8.m)
    (hc : ∀ a b l, ∃ q, Bounded2 g q ∧ specialise2 θ q = ω.c a b l) (a : Fin ω.g)
    (i : Fin chartData8.Z.n) : AlgOfSize2 (G^[3] chartData8.m) chartData8.independentCoordinates.y (cotangentRows chartData8.Z ω a i) := by
  let u : Fin (r + 1) ⊕ Fin (r + 1) → chartData8.Z.K :=
    Sum.elim (fun l => aeval chartData8.Z.ξ (ω.c a chartData8.Z.o l)) fun l => chartData8.Z.D i (chartData8.Z.ξ l)
  have hu : ∀ j, AlgOfSize2 (G^[2] chartData8.m) chartData8.independentCoordinates.y (u j) := by
    rintro (l | l)
    · obtain ⟨q, hq, hq'⟩ := hc a chartData8.Z.o l
      simpa [u, ← hq'] using chartData8.alg_size_specialised_aeval hBoxEst hq hg
    · simpa [u, ← chartData8.coordEq] using chartData8.alg_size_variable_derivative hG hBoxEst hr i (ChartVariable.coord2 l)
  have hb : r + 1 + 2 ≤ G^[2] chartData8.m :=
    (Nat.add_le_add_right hr 2).trans
      ((hG.add_two_le_growth _).trans (hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl))
  refine (hBoxEst.independence chartData8.independentCoordinates _ _).1 u _ hu ⟨∑ l, X (Sum.inl l) * X (Sum.inr l), 1,
    Bounded2.mono (by simpa using hb) (bounded_sum_mul_vars Finset.univ _ _), bounded_one _,
    by simp, ?_⟩
  simp [u, cotangentRows, NormalizedFunctionField.tripleForm]

theorem ChartLift.log_derivative_eq_chart_quotient (b : B) (j : Fin chartData8.Z.n) :
    chartData8.Z.chartLogDifferential2 (aeval chartData8.Z.ξ (specialise2 θ qs)) e b j =
      chartData8.Z.D j (chartData8.w (ChartVariable.sectionRatio b)) / chartData8.w (ChartVariable.sectionRatio b) := by
  have h : aeval chartData8.Z.ξ (specialise2 θ qs) / chartData8.Z.ξ b ^ e = chartData8.w (ChartVariable.sectionRatio b) := by
    rw [← chartData8.section_mul_coord_pow_eq b, mul_div_cancel_right₀ _ (pow_ne_zero _ (chartData8.xi_ne_zero b))]
  simp only [NormalizedFunctionField.chartLogDifferential2, h, Pi.smul_apply, smul_eq_mul, NormalizedFunctionField.derivationVector]
  rw [inv_mul_eq_div]

open Classical in
theorem ChartLift.alg_size_of_mem_chart_family (hG : Good G) (hBoxEst : Size2.BoxEstimates G) (hr : r + 1 ≤ chartData8.m)
    {ω : CotangentGenerators ρ} {g : ℕ} (hg : g ≤ G chartData8.m)
    (hc : ∀ a b l, ∃ q, Bounded2 g q ∧ specialise2 θ q = ω.c a b l)
    (hs : (specialise2 θ qs).IsHomogeneous e) (hEvalNe50 : aeval z (specialise2 θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) {f : chartData8.Z.K}
    (hf : f ∈ chartData8.Z.chartMinors (cotangentRows chartData8.Z ω) (aeval chartData8.Z.ξ (specialise2 θ qs)) e b) :
    AlgOfSize2 (G^[4] chartData8.m) chartData8.independentCoordinates.y f := by
  have hW := chartData8.alg_size_cotangent_entry hG hBoxEst hr hg hc
  have hn : Fintype.card (Fin chartData8.Z.n) ≤ G^[3] chartData8.m := by
    rw [Fintype.card_fin]
    exact (Nat.le_succ_of_le chartData8.derivation_rank_le).trans (hr.trans (hG.le_growth_iterate 3 _))
  have h1 : 1 ≤ G^[2] chartData8.m := le_trans (by omega) (hr.trans (hG.le_growth_iterate 2 _))
  have hdl : ∀ j, AlgOfSize2 (G^[3] chartData8.m) chartData8.independentCoordinates.y
      (chartData8.Z.chartLogDifferential2 (aeval chartData8.Z.ξ (specialise2 θ qs)) e b j) := by
    intro j
    rw [chartData8.log_derivative_eq_chart_quotient b j]
    exact alg_of_size_div2 hBoxEst _ h1 (chartData8.alg_size_variable_derivative hG hBoxEst hr j _)
      (AlgOfSize2.mono (hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl) (chartData8.size _))
      (chartData8.chart_section_ne_zero hs hEvalNe50 hB b)
  rw [NormalizedFunctionField.chartMinors, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hf
  rcases hf with ⟨I, -, rfl⟩ | ⟨⟨J, i₀⟩, -, rfl⟩
  · exact (hBoxEst.independence _ _ (Fin chartData8.Z.n)).2 _ hn fun i j => hW _ _
  · refine (hBoxEst.independence _ _ (Fin chartData8.Z.n)).2 _ hn fun i j => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · exact hdl j
    · exact hW _ _

open Classical in
theorem ChartLift.alg_size_minor_ratio_pow_div_section (hG : Good G) (hBoxEst : Size2.BoxEstimates G) (hr : r + 1 ≤ chartData8.m)
    {ω : CotangentGenerators ρ} {g : ℕ} (hg : g ≤ G chartData8.m)
    (hc : ∀ a b l, ∃ q, Bounded2 g q ∧ specialise2 θ q = ω.c a b l)
    (hs : (specialise2 θ qs).IsHomogeneous e) (hEvalNe50 : aeval z (specialise2 θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) {f₀ : chartData8.Z.K}
    (hf₀ : f₀ ∈ chartData8.Z.chartMinors (cotangentRows chartData8.Z ω) (aeval chartData8.Z.ξ (specialise2 θ qs)) e b)
    (hfNe14 : f₀ ≠ 0) (I : Fin chartData8.Z.n → Fin ω.g) :
    AlgOfSize2 (G^[7] chartData8.m) chartData8.independentCoordinates.y
      ((chartData8.Z.selectedRowDet (cotangentRows chartData8.Z ω) I / f₀) ^ (G^[6] chartData8.m) / chartData8.w (ChartVariable.sectionRatio b)) := by
  have h1 : 1 ≤ G^[4] chartData8.m := le_trans (by omega) (hr.trans (hG.le_growth_iterate 4 _))
  have hs0 := chartData8.chart_section_ne_zero hs hEvalNe50 hB b
  have hx : AlgOfSize2 (G^[5] chartData8.m) chartData8.independentCoordinates.y (chartData8.Z.selectedRowDet (cotangentRows chartData8.Z ω) I / f₀) :=
    alg_of_size_div2 hBoxEst _ h1 (chartData8.alg_size_of_mem_chart_family hG hBoxEst hr hg hc hs hEvalNe50 hB b
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))))
      (chartData8.alg_size_of_mem_chart_family hG hBoxEst hr hg hc hs hEvalNe50 hB b hf₀) hfNe14
  have hIterFiveLeSix : G^[5] chartData8.m ≤ G^[6] chartData8.m := hG.iterate_growth_le_tower (by norm_num) le_rfl
  have hGLeIterSix : G chartData8.m ≤ G^[6] chartData8.m := hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl
  refine (hBoxEst.independence chartData8.independentCoordinates (G^[6] chartData8.m) (Fin 2)).1
    ![chartData8.Z.selectedRowDet (cotangentRows chartData8.Z ω) I / f₀, chartData8.w (ChartVariable.sectionRatio b)] _
    (fun j => by fin_cases j; exacts [AlgOfSize2.mono hIterFiveLeSix hx, AlgOfSize2.mono hGLeIterSix (chartData8.size _)])
    ⟨X 0 ^ G^[6] chartData8.m, X 1, bounded_X_pow _ _,
      Bounded2.mono (h1.trans (hG.iterate_growth_le_tower (by norm_num) le_rfl)) (bounded_X _),
      by simpa using hs0, ?_⟩
  simp [mul_div_cancel₀ _ hs0]

end Vojta

end ArithmeticResults.GeneratedCotangent2
