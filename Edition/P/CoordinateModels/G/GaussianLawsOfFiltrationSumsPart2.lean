/- Reading edition
Extends Gaussian laws from nonnegative to real linear combinations, constructs joint laws
with covariance given by Gram pairings, and derives independence for orthogonal
coordinates.
-/

module
public import P.CoordinateModels.Z.ZetaEmbeddingsOfLevelLatticesPart3
import P.CoordinateModels.C.CenteredGaussianLinearCombinationsPart2
import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2
import P.Auxiliary.F.FlatRepresentationsOfFiltrations

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone

theorem gaussian_of_nonneg_combos {ι : Type} [Fintype ι] (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (h : ∀ a : ι → ℝ≥0, ∃ v : ℝ≥0, μ.map (fun x => ∑ i, (a i : ℝ) * x i) = gaussianReal 0 v)
    (c : ι → ℝ) : μ.map (fun x => ∑ i, c i * x i) =
      gaussianReal 0 (∑ i, ∑ k, c i * c k * ∫ x, x i * x k ∂μ).toNNReal := by
  exact CenteredGaussianCombinations.gaussian_of_nonneg_combos (X := fun i (x : ι → ℝ) => x i) (fun i => measurable_pi_apply i) h c

theorem eq_pi_gaussian {ι : Type} [Fintype ι] (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (v : ι → ℝ≥0) (h : ∀ c : ι → ℝ,
      μ.map (fun x => ∑ i, c i * x i) = gaussianReal 0 (∑ i, (c i ^ 2).toNNReal * v i)) :
    μ = Measure.pi fun i => gaussianReal 0 (v i) := by
  classical
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  set c : ι → ℝ := fun i => L (Pi.single i 1)
  have hc : ∀ i, ⇑(L.comp (.single ℝ (fun _ : ι => ℝ) i)) = (c i * ·) := fun i => funext fun t => by
    simp [c, mul_comm,
      show (Pi.single i t : ι → ℝ) = t • Pi.single i 1 by ext j; by_cases j = i <;> simp [*]]
  have hL : ⇑L = fun x => ∑ i, c i * x i := funext fun x => by
    rw [← ContinuousLinearMap.sum_comp_single (L := L) (v := x)]
    exact Finset.sum_congr rfl fun i _ => congrFun (hc i) (x i)
  rw [charFunDual_pi]
  simp_rw [charFunDual_eq_charFun_map_one, hc, hL, h, charFun_map_mul, charFun_gaussianReal,
    ← Complex.exp_sum]
  congr 1
  push_cast [Real.coe_toNNReal _ (sq_nonneg _)]
  simp [Finset.sum_div, mul_comm]

variable {L : Type} [CompleteValuedLattice L]

theorem MatchedGenerated.of_eventually_measure_eq {y : Filtration2 L} {v : ℝ≥0} (h : y.extendedGroupLaw = gaussianReal 0 v) : MatchedGenerated y := by
  have hNormYSqEqV : norm2 y ^ 2 = v := by rw [Filtration2.norm_sq_eq_integral_sq, h, CenteredGaussianCombinations.integral_sq_gaussianReal_zero]
  rw [MatchedGenerated, h, hNormYSqEqV, Real.toNNReal_coe]

theorem MatchedGenerated.pairSub {y : Filtration2 L} (h : MatchedGenerated y) (h0 : y ≠ 0) (a : ℝ) : y.extendedGroupLaw {a} = 0 := by
  have : (norm2 y ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (pow_pos (dist_pos.2 h0) 2)).ne'
  have := nullSingletonClass_gaussianReal (μ := 0) this
  rw [h]; exact measure_singleton a

theorem MatchedGenerated.mass2 {y : Filtration2 L} (h : MatchedGenerated y) : mass2 L = 1 := by
  rw [← Filtration2.distribution_univ y, h]; simp

theorem MatchedGenerated.gaussian_moments_and_box {y : Filtration2 L} (h : MatchedGenerated y) : PrimeCoordinates.HasGaussianMoments y := by
  intro k
  have hm := memLp_id_gaussianReal (μ := 0) (v := 1) ((2 * k : ℕ) : ℝ≥0)
  rw [ENNReal.coe_natCast] at hm
  rw [h, ← Real.sq_sqrt (sq_nonneg (norm2 y)), Real.sqrt_sq (normOf_nonneg y), CenteredGaussianCombinations.gaussianReal_eq_map_mul,
    integrable_map_measure (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, mul_pow, integral_const_mul, gaussian_even_moment_eq_doubleFactorial]
  refine ⟨?_, le_of_eq (mul_comm _ _)⟩
  refine (hm.integrable_norm_pow'.const_mul (norm2 y ^ (2 * k))).congr (.of_forall fun t => ?_)
  simp [Real.norm_eq_abs, (even_two_mul k).pow_abs]

section Cells
variable {Ω : Type} [MeasurableSpace Ω] (C : MeasureLattice Ω L)

private theorem filtration_sum {J : Type} (s : Finset J) (g : J → Lp ℝ 2 C.ν) :
    C.level2 (∑ j ∈ s, g j) = PrimeCoordinates.coneSum s fun j => C.level2 (g j) := by
  rw [PrimeCoordinates.coneSum, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp [C.apply_zero]
  | cons a l ih => simp [C.filtration_add, ih]

private theorem isProbabilityMeasure_of_mass_one (h : mass2 L = 1) : IsProbabilityMeasure C.ν := by
  have : C.ν.real Set.univ = 1 := by rw [← C.valCell _ .univ, C.cellUniv]; exact h
  exact ⟨by simpa [measureReal_def, ENNReal.toReal_eq_one_iff] using this⟩

variable {C} {z : Filtration2 L} {μ : Measure (Ω × ℝ)} [IsFiniteMeasure μ]
  (hMeasureRect : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a))
  {g : Lp ℝ 2 C.ν} {g' : Ω → ℝ} (hg : Measurable g') (eg : g =ᵐ[C.ν] g')
include hMeasureRect hg eg

private theorem joint_measure_eq_map : Filtration2.jointMeasure (C.level2 g) z = μ.map fun q => (g' q.1, q.2) := by
  refine Filtration2.jointMeasure_unique _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    C.step_level_relation g hg eg a,    ← hMeasureRect {ω | a ≤ g' ω} b (hg measurableSet_Ici)]
  congr 1

private theorem distribution_smul_add_eq_map (b : ℝ≥0) :
    (b • z ⊞₂ C.level2 g).extendedGroupLaw = μ.map fun q => g' q.1 + b * q.2 := by
  have h2 : Filtration2.jointMeasure z (C.level2 g) = μ.map fun q => (q.2, g' q.1) := by
    rw [Filtration2.jointMeasure_swap, joint_measure_eq_map hMeasureRect hg eg, Measure.map_map measurable_swap (by fun_prop)]; rfl
  rw [Filtration2.distribution_box, Filtration2.smul_eq_actOn, ← Filtration2.scale_one (C.level2 g), Filtration2.jointMeasure_scale, h2,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext q; simp [add_comm]

end Cells

section RepresentsPoint
variable {J : Type} [Fintype J] (C : MeasureLattice (J → ℝ) L) {x : J → Filtration2 L} {f : J → Lp ℝ 2 C.ν}
  (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.level2 (f j) = x j)
include hf hx

private theorem exists_lp_combination (a : J → ℝ≥0) :
    ∃ g : Lp ℝ 2 C.ν, (g =ᵐ[C.ν] fun q => ∑ j, (a j : ℝ) * q j) ∧
    C.level2 g = PrimeCoordinates.coneSum Finset.univ fun j => a j • x j := by
  classical
  have key : ∀ s : Finset J, (⇑(∑ j ∈ s, (a j : ℝ) • f j) : (J → ℝ) → ℝ) =ᵐ[C.ν]
      fun q => ∑ j ∈ s, (a j : ℝ) * q j := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 C.ν
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add ((a i : ℝ) • f i) (∑ j ∈ s, (a j : ℝ) • f j),
        Lp.coeFn_smul (a i : ℝ) (f i), hf i, ih] with q h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]
  refine ⟨∑ j, (a j : ℝ) • f j, key _, ?_⟩
  rw [filtration_sum]
  exact PrimeCoordinates.finsetBoxSum_congr fun j _ => by rw [C.filtration_smul, hx]

omit [Fintype J] in
private theorem integral_mul_eq_gram (j k : J) : ∫ q, q j * q k ∂C.ν = pairing2 (x j) (x k) := by
  rw [← hx j, ← hx k, C.inner_filtration, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf j, hf k] with q hj hk
  simp [hj, hk, mul_comm]

end RepresentsPoint

theorem exists_joint_gaussian {J : Type} [Fintype J] (C : MeasureLattice (J → ℝ) L) {x : J → Filtration2 L}
    {f : J → Lp ℝ 2 C.ν} (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.level2 (f j) = x j)
    {z : Filtration2 L} (hz : ∀ a, C.IsCellSplit (z.step a)) (h : ∀ (a : J → ℝ≥0) (b : ℝ≥0),
      MatchedGenerated (b • z ⊞₂ PrimeCoordinates.coneSum Finset.univ fun j => a j • x j)) :
    ∃ μ : Measure ((J → ℝ) × ℝ), IsProbabilityMeasure μ ∧ μ.map Prod.fst = C.ν ∧
      (∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a)) ∧
      ∀ (c : J → ℝ) (b : ℝ), μ.map (fun q => ∑ j, c j * q.1 j + b * q.2) = gaussianReal 0
        (∑ j, ∑ k, c j * c k * pairing2 (x j) (x k) + 2 * b * ∑ j, c j * pairing2 (x j) z +
          b ^ 2 * norm2 z ^ 2).toNNReal := by
  obtain ⟨μ, _, h1, h2, hMeasureRect, -⟩ := C.exists_coupling hz
  have := isProbabilityMeasure_of_mass_one C (h 0 0).mass2
  have : IsProbabilityMeasure μ :=
    ⟨by rw [← Set.preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst .univ, h1,
      measure_univ]⟩
  refine ⟨μ, inferInstance, h1, hMeasureRect, fun c b => ?_⟩
  let X : Option J → (J → ℝ) × ℝ → ℝ := fun i q => i.elim q.2 q.1
  have hX : ∀ i, Measurable (X i) := fun i => by cases i <;> simp only [X, Option.elim] <;> fun_prop
  have cone : ∀ a : Option J → ℝ≥0, ∃ v : ℝ≥0,
      μ.map (fun q => ∑ i, (a i : ℝ) * X i q) = gaussianReal 0 v := fun a => by
    obtain ⟨g, eg, hl⟩ := exists_lp_combination C hf hx (a ∘ some)
    have hn : MatchedGenerated _ := h (a ∘ some) (a none)
    rw [← hl, MatchedGenerated] at hn
    refine ⟨_, Eq.trans ?_ hn⟩
    rw [distribution_smul_add_eq_map hMeasureRect (by fun_prop) eg]
    congr 1; funext q; simp [X, Fintype.sum_option, add_comm]
  have key := CenteredGaussianCombinations.gaussian_of_nonneg_combos (μ := μ) hX cone (fun i => i.elim b c)
  have e1 : ∀ j k, ∫ q, q.1 j * q.1 k ∂μ = pairing2 (x j) (x k) := fun j k => by
    rw [← integral_mul_eq_gram C hf hx j k, ← h1, integral_map measurable_fst.aemeasurable (by fun_prop)]
  have e2 : ∀ j, ∫ q, q.1 j * q.2 ∂μ = pairing2 (x j) z := fun j => by
    rw [← hx j, Filtration2.inner_eq_integral_mul, joint_measure_eq_map hMeasureRect (measurable_pi_apply j) (hf j),
      integral_map (by fun_prop) (by fun_prop)]
  have hIntegralProductEqGram : ∀ j, ∫ q, q.2 * q.1 j ∂μ = pairing2 (x j) z := fun j => by
    rw [← e2 j]; congr 1; funext q; ring
  have hIntegralSndSq : ∫ q, q.2 * q.2 ∂μ = norm2 z ^ 2 := by
    rw [Filtration2.norm_sq_eq_integral_sq, ← h2, integral_map measurable_snd.aemeasurable (by fun_prop)]; simp [sq]
  convert key using 2
  · funext q; simp [X, Fintype.sum_option, add_comm]
  · congr 1
    simp only [Fintype.sum_option, X, Option.elim, e1, e2, hIntegralProductEqGram, hIntegralSndSq]
    simp only [Finset.mul_sum, Finset.sum_add_distrib]
    ring_nf
    rw [Finset.sum_mul]

theorem law_eq_pi_gaussian {J : Type} [Fintype J] (C : MeasureLattice (J → ℝ) L) {x : J → Filtration2 L}
    {f : J → Lp ℝ 2 C.ν} (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.level2 (f j) = x j)
    (h : ∀ a : J → ℝ≥0, MatchedGenerated (PrimeCoordinates.coneSum Finset.univ fun j => a j • x j))
    (trace_zero_on_real_span : ∀ j k, j ≠ k → pairing2 (x j) (x k) = 0) :
    C.ν = Measure.pi fun j => gaussianReal 0 (norm2 (x j) ^ 2).toNNReal := by
  have := isProbabilityMeasure_of_mass_one C (h 0).mass2
  refine eq_pi_gaussian C.ν _ fun c => ?_
  have cone : ∀ a : J → ℝ≥0, ∃ v : ℝ≥0,
      C.ν.map (fun q => ∑ j, (a j : ℝ) * q j) = gaussianReal 0 v := fun a => by
    obtain ⟨g, eg, hl⟩ := exists_lp_combination C hf hx a
    have hn : MatchedGenerated _ := h a
    rw [← hl, MatchedGenerated] at hn
    exact ⟨_, (Measure.map_congr eg).symm.trans ((C.law_eq_map g).symm.trans hn)⟩
  rw [gaussian_of_nonneg_combos C.ν cone c]
  congr 1
  simp only [integral_mul_eq_gram C hf hx]
  rw [Finset.sum_congr rfl fun j _ =>
    Finset.sum_eq_single j (fun k _ hk => by rw [trace_zero_on_real_span j k (Ne.symm hk), mul_zero]) (by simp)]
  rw [Real.toNNReal_sum_of_nonneg fun j _ => by
    rw [inner_self]; exact mul_nonneg (mul_self_nonneg _) (sq_nonneg _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_self, ← Real.toNNReal_mul (sq_nonneg _)]
  ring_nf

theorem matched_of_cancel {V V' z : Filtration2 L} (o : Filtration2.IsOpposite V V') (k : Filtration2.CancelsOnSteps V V' z)
    (h : ∀ a b : ℝ≥0, MatchedGenerated (a • z ⊞₂ b • V)) (c : ℝ≥0) : MatchedGenerated (z ⊞₂ c • V') := by
  have comm : Filtration2.CompatibleOppositePairs (fun _ : Unit => V) (fun _ => V') :=
    ⟨fun _ => o, fun _ _ => ⟨o.compatible_left, o.compatible_right⟩⟩
  obtain ⟨C, hc, hCellsSpec⟩ := comm.exists_cellDecomposition
  obtain ⟨f, hf, hMapAux, hMapDetermined⟩ := Filtration2.exists_witness2 C hc ()
  obtain ⟨μ, hμ, -, hMeasureRect, hMeasureSpec⟩ := exists_joint_gaussian C (x := fun _ => V) (f := fun _ => f) (fun _ => hf)
    (fun _ => hMapAux) (z := z) (fun a => hCellsSpec _ fun _ => k a)
    (fun a b => by simpa [Finset.univ_unique, PrimeCoordinates.finsetBoxSum_singleton] using h b (a ()))
  have eg : ⇑((c : ℝ) • -f) =ᵐ[C.ν] fun q => c * -q () := by
    filter_upwards [Lp.coeFn_smul (c : ℝ) (-f), Lp.coeFn_neg f, hf] with q h1 h2 h3
    rw [h1, Pi.smul_apply, h2, Pi.neg_apply, h3, smul_eq_mul]
  have hl : C.level2 ((c : ℝ) • -f) = c • V' := by rw [C.filtration_smul, hMapDetermined]
  have hOneSmul : (1 : ℝ≥0) • z = z := by rw [Filtration2.smul_eq_actOn, Filtration2.scale_one]
  have e : (z ⊞₂ c • V').extendedGroupLaw = μ.map fun q => ∑ j : Unit, -(c : ℝ) * q.1 j + (1 : ℝ) * q.2 := by
    rw [← hOneSmul, ← hl, distribution_smul_add_eq_map hMeasureRect (by fun_prop) eg 1]
    congr 1; funext q; simp
  exact MatchedGenerated.of_eventually_measure_eq (e.trans (hMeasureSpec _ 1))

end AuxiliaryTheory.CoordinateModels
