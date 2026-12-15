/- Reading edition
Combines slice restriction, extension of sections from generic slices, and homogeneous
elimination polynomials to show section dimensions grow by the slice dimension for almost
every slicing hyperplane.
-/

import P.GeometricBounds.S.SectionCountingStatements

noncomputable section

namespace ArithmeticCore.MilnorWood2.Count2

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic2 (ComplexVec normSq2)


namespace dimension_recursion_holds

variable {X : Type} {n : ℕ}

theorem sum_norm_sq_nonneg7 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ normSq2 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem coord_sq_le_sqNorm {ι : Type} [Fintype ι] (v : ι → ℂ) (i : ι) : ‖v i‖ ^ 2 ≤ normSq2 v :=
  Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem holomorphic_congr_on [TopologicalSpace X] (U : BranchedDomain X n) {f g : X → ℂ}
    (hfg : ∀ x ∈ U.Ω, f x = g x) (hf : U.IsRegularAlong f) :
    U.IsRegularAlong g := by
  intro O σ hσ
  refine (hf O σ hσ).congr ?_
  intro ξ hξ
  exact (hfg _ (hσ.2.2 ξ hξ).1).symm

theorem holomorphic_mul [TopologicalSpace X] (U : BranchedDomain X n) {f g : X → ℂ} (hf : U.IsRegularAlong f)
    (hg : U.IsRegularAlong g) : U.IsRegularAlong (f * g) :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

theorem holomorphic_const [TopologicalSpace X] (U : BranchedDomain X n) (c : ℂ) : U.IsRegularAlong fun _ => c :=
  fun _ _ _ => differentiableOn_const c

def holomorphicSections [TopologicalSpace X] (U : BranchedDomain X n) : Submodule ℂ (X → ℂ) where
  carrier := {f | U.IsRegularAlong f ∧ ∀ x ∉ U.Ω, f x = 0}
  add_mem' := fun {f g} hf hg =>
    ⟨fun O σ hσ => (hf.1 O σ hσ).add (hg.1 O σ hσ), fun x hx => by
      simp [hf.2 x hx, hg.2 x hx]⟩
  zero_mem' := ⟨fun _ _ _ => differentiableOn_const 0, fun _ _ => rfl⟩
  smul_mem' := fun c {f} hf =>
    ⟨fun O σ hσ => (hf.1 O σ hσ).const_smul c, fun x hx => by simp [hf.2 x hx]⟩

theorem mass_congr_on3 (U : BranchedDomain X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x = g' x) :
    U.mass2 g = U.mass2 g' := by
  unfold BranchedDomain.mass2
  congr 1
  funext ξ
  exact tsum_congr fun x => h x x.2.1

theorem mass_mono_on2 (U : BranchedDomain X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x ≤ g' x) :
    U.mass2 g ≤ U.mass2 g' :=
  lintegral_mono fun _ => ENNReal.tsum_le_tsum fun x => h x x.2.1

theorem mass_const_mul (U : BranchedDomain X n) (c : ℝ≥0∞) (hc : c ≠ ⊤) (g : X → ℝ≥0∞) :
    U.mass2 (fun x => c * g x) = c * U.mass2 g := by
  unfold BranchedDomain.mass2
  simp_rw [ENNReal.tsum_mul_left]
  exact lintegral_const_mul' c _ hc

theorem regularFunctions_congr [TopologicalSpace X] (U : BranchedDomain X n) {w w' : X → ℝ≥0∞}
    (h : ∀ x ∈ U.Ω, w x = w' x) :
    U.weightedBergmanSpace w = U.weightedBergmanSpace w' := by
  ext f
  simp only [BranchedDomain.weightedBergmanSpace, Set.mem_ofPred_eq]
  rw [mass_congr_on3 U (g' := fun x => ‖f x‖ₑ ^ 2 * w' x) (fun x hx => by rw [h x hx])]

theorem enorm_sq_mul_ofReal_exp2 (z : ℂ) (t : ℝ) :
    ‖z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp t) = ENNReal.ofReal (‖z‖ ^ 2 * Real.exp t) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem directionalLoss_eq_ofReal_exp {ι : Type} [Fintype ι] (V : BranchedDomain X n) (W : ι → X → ℂ) (B : X → ℝ)
    (k : ℕ) (x : X)    (hpos : 0 < exists_lattice_matrix_factorization W x) (hB : B x = Real.log (exists_lattice_matrix_factorization W x)) :
    V.singularPolynomialWeight W 1 k x = ENNReal.ofReal (Real.exp (-(B + (k : ℝ) • V.α) x)) := by
  have ht : 0 < 1 + normSq2 (V.p x) := by linarith [sum_norm_sq_nonneg7 (V.p x)]
  simp only [BranchedDomain.singularPolynomialWeight, Pi.add_apply, Pi.smul_apply, smul_eq_mul, BranchedDomain.α, hB]
  rw [ENNReal.rpow_neg_one, ← ENNReal.ofReal_inv_of_pos hpos, ← Real.log_pow, ← Real.log_mul
    hpos.ne' (pow_pos ht k).ne', Real.exp_neg, Real.exp_log (mul_pos hpos (pow_pos ht k)), mul_inv,
    ENNReal.ofReal_mul (inv_nonneg.2 hpos.le)]

variable [TopologicalSpace X]

theorem mul_mem_of_coord_bound (U : BranchedDomain X n) {h g : X → ℂ} {φ : X → ℝ} (hh : U.IsRegularAlong h)
    (hle : ∀ x ∈ U.Ω, ‖h x‖ ^ 2 ≤ 1 + normSq2 (U.p x)) (hg : g ∈ U.bergmanSpaceWithPotential φ) :
    h * g ∈ U.bergmanSpaceWithPotential (φ + U.α) := by
  obtain ⟨hgh, hg0, hgm⟩ := hg
  refine ⟨holomorphic_mul U hh hgh, fun x hx => by simp [hg0 x hx],
    lt_of_le_of_lt (mass_mono_on2 U fun x hx => ?_) hgm⟩
  have hpos : 0 < 1 + normSq2 (U.p x) := by linarith [sum_norm_sq_nonneg7 (U.p x)]
  simp only [Pi.mul_apply, Pi.add_apply]
  rw [enorm_sq_mul_ofReal_exp2, enorm_sq_mul_ofReal_exp2]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : Real.exp (-(φ x + U.α x)) = Real.exp (-φ x) / (1 + normSq2 (U.p x)) := by
    rw [neg_add, Real.exp_add, Real.exp_neg (U.α x), BranchedDomain.α, Real.exp_log hpos]
    ring
  rw [e, norm_mul, mul_pow]
  calc ‖h x‖ ^ 2 * ‖g x‖ ^ 2 * (Real.exp (-φ x) / (1 + normSq2 (U.p x)))
      = (‖h x‖ ^ 2 / (1 + normSq2 (U.p x))) * (‖g x‖ ^ 2 * Real.exp (-φ x)) := by ring
    _ ≤ 1 * (‖g x‖ ^ 2 * Real.exp (-φ x)) :=
        mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (hle x hx) hpos.le) (by positivity)
    _ = ‖g x‖ ^ 2 * Real.exp (-φ x) := one_mul _

theorem holomorphic_coord (l : BoxEstimates) (U : BranchedDomain X n) (hU : U.IsFiniteCover) (i : Fin n) :
    U.IsRegularAlong fun x => U.p x i := by
  have := ((l.hData27 n X U hU).1 (MvPolynomial.X i)).1
  simpa using this

theorem admissible_add_smul_alpha (l : BoxEstimates) (U : BranchedDomain X n) (hU : U.IsFiniteCover) {B : X → ℝ} (hB : U.IsLogSumOfSquares B)
    (c : ℝ) :
    U.IsAdmissibleFunction (B + c • U.α) :=
  Submodule.add_mem _ (Submodule.subset_span hB)
    (Submodule.smul_mem _ c (Submodule.subset_span (l.hData27 n X U hU).2.2.2.2.2.2.1))

theorem continuousOn_of_admissible (l : BoxEstimates) (U : BranchedDomain X n) (hU : U.IsFiniteCover) {φ : X → ℝ}
    (hφ : U.IsAdmissibleFunction φ) :
    ContinuousOn φ U.Ω :=
  ((l.hData27 n X U hU).2.2.2.2.2.2.2.2 φ hφ).1

theorem continuousOn_weighted_norm_sq (l : BoxEstimates) (U : BranchedDomain X n) (hU : U.IsFiniteCover) {f : X → ℂ} (hf : U.IsRegularAlong f)
    {φ : X → ℝ} (hφ : ContinuousOn φ U.Ω) :
    ContinuousOn (fun x => ‖f x‖ ^ 2 * Real.exp (-φ x)) U.Ω :=
  ((((l.hAddition3 n X U hU).2.2.2.2.2.1 f hf).norm).pow 2).mul
    (Real.continuous_exp.comp_continuousOn hφ.neg)

theorem span_sections_eq (l : BoxEstimates) (U : BranchedDomain X n) (hU : U.IsFiniteCover) {φ : X → ℝ}
    (hφ : U.IsAdmissibleFunction φ) :
    (Submodule.span ℂ (U.bergmanSpaceWithPotential φ) : Set (X → ℂ)) = U.bergmanSpaceWithPotential φ :=
  (l.mass n X U hU).2.1 _ (ENNReal.continuous_ofReal.comp_continuousOn
    (Real.continuous_exp.comp_continuousOn (continuousOn_of_admissible l U hU hφ).neg))

theorem mem_span_sections_iff (l : BoxEstimates) (U : BranchedDomain X n) (hU : U.IsFiniteCover) {φ : X → ℝ}
    (hφ : U.IsAdmissibleFunction φ) (f : X → ℂ) :
    f ∈ Submodule.span ℂ (U.bergmanSpaceWithPotential φ) ↔ f ∈ U.bergmanSpaceWithPotential φ := by
  rw [← SetLike.mem_coe, span_sections_eq l U hU hφ]

theorem mass_finset_sum_ofReal (l : BoxEstimates) (U : BranchedDomain X n) (hU : U.IsFiniteCover) {ι : Type} (s : Finset ι)
    (F : ι → X → ℝ) (hF : ∀ i, ContinuousOn (F i) U.Ω) :
    U.mass2 (fun x => ∑ i ∈ s, ENNReal.ofReal (F i x)) =
      ∑ i ∈ s, U.mass2 fun x => ENNReal.ofReal (F i x) := by
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨μ, -, -, hμ⟩ := (l.mass n X U hU).1.2.2.2
  have hm : ∀ i, Measurable (U.Ω.domRestrict fun x => ENNReal.ofReal (F i x)) := fun i =>
    (continuousOn_iff_continuous_domRestrict.1
      (ENNReal.continuous_ofReal.comp_continuousOn (hF i))).measurable
  have hms : Measurable (U.Ω.domRestrict fun x => ∑ i ∈ s, ENNReal.ofReal (F i x)) := by
    have := Finset.measurable_sum s (fun i _ => hm i)
    convert this using 1
    funext x
    simp [Set.domRestrict_apply]
  rw [(hμ _ hms).2]
  simp only [fun i => (hμ _ (hm i)).2]
  exact lintegral_finsetSum s fun i _ => hm i

theorem mem_of_coord_mul_mem (l : BoxEstimates) (U : BranchedDomain X n) (hU : U.IsFiniteCover) {φ : X → ℝ} (hφ : U.IsAdmissibleFunction φ)
    {g : X → ℂ} (hg : U.IsRegularAlong g) (hg0 : ∀ x ∉ U.Ω, g x = 0) (h1 : g ∈ U.bergmanSpaceWithPotential (φ + U.α))
    (hp : ∀ i, (fun x => U.p x i * g x) ∈ U.bergmanSpaceWithPotential (φ + U.α)) : g ∈ U.bergmanSpaceWithPotential φ := by
  refine ⟨hg, hg0, ?_⟩
  have hα : ContinuousOn (φ + U.α) U.Ω := continuousOn_of_admissible l U hU
    (Submodule.add_mem _ hφ (Submodule.subset_span (l.hData27 n X U hU).2.2.2.2.2.2.1))
  let F : Option (Fin n) → X → ℝ := fun i x =>
    ‖Option.elim i (g x) (fun j => U.p x j * g x)‖ ^ 2 * Real.exp (-(φ + U.α) x)
  have hF : ∀ i, ContinuousOn (F i) U.Ω := by
    intro i
    cases i with
    | none => exact continuousOn_weighted_norm_sq l U hU hg hα
    | some j => exact continuousOn_weighted_norm_sq l U hU (holomorphic_mul U (holomorphic_coord l U hU j) hg) hα
  have heq : U.mass2 (fun x => ‖g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) =
      U.mass2 (fun x => ∑ i ∈ Finset.univ, ENNReal.ofReal (F i x)) := by
    congr 1
    funext x
    have hpos : 0 < 1 + normSq2 (U.p x) := by linarith [sum_norm_sq_nonneg7 (U.p x)]
    rw [enorm_sq_mul_ofReal_exp2, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    congr 1
    have e : Real.exp (-(φ x + U.α x)) = Real.exp (-φ x) / (1 + normSq2 (U.p x)) := by
      rw [neg_add, Real.exp_add, Real.exp_neg (U.α x), BranchedDomain.α, Real.exp_log hpos]
      ring
    have hs : ∑ j, ‖U.p x j‖ ^ 2 = normSq2 (U.p x) := rfl
    simp only [F, Fintype.sum_option, Option.elim_none, Option.elim_some, norm_mul, mul_pow,
      Pi.add_apply, e]
    rw [← Finset.sum_mul, ← Finset.sum_mul, hs]
    field_simp
  rw [heq, mass_finset_sum_ofReal l U hU _ F hF]
  refine ENNReal.sum_lt_top.2 fun i _ => ?_
  cases i with
  | none => exact lt_of_eq_of_lt (congrArg U.mass2 (funext fun x => (enorm_sq_mul_ofReal_exp2 _ _).symm)) h1.2.2
  | some j =>
    exact lt_of_eq_of_lt (congrArg U.mass2 (funext fun x => (enorm_sq_mul_ofReal_exp2 _ _).symm)) (hp j).2.2

theorem slice_restriction_mem (l : BoxEstimates) (U : BranchedDomain X (n + 1)) (hU : U.IsFiniteCover) (a : ComplexVec (n + 1))
    (ha : (U.slice a).Δ ≠ 0) {B : X → ℝ} (m : ℕ) {F : X → ℂ}
    (hF : F ∈ U.bergmanSpaceWithPotential (B + ((m + 1 : ℕ) : ℝ) • U.α))
    (hSliceMass2 : (U.slice a).mass2 (fun x => ‖F x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)) *
        ENNReal.ofReal (1 + normSq2 ((U.slice a).p x))) < ⊤) :
    (U.slice a).Ω.indicator F ∈ (U.slice a).bergmanSpaceWithPotential (B + (m : ℝ) • (U.slice a).α) := by
  have hSlice2 := (l.slice n X U hU).2 a ha
  refine ⟨holomorphic_congr_on _ (fun x hx => (Set.indicator_of_mem hx F).symm) (hSlice2.2.2.1 F hF.1),
    fun x hx => Set.indicator_of_notMem hx F, ?_⟩
  obtain ⟨C, hC⟩ := hSlice2.2.2.2.2.2.1
  refine lt_of_le_of_lt (mass_mono_on2 _ (g' := fun x => ENNReal.ofReal (Real.exp ((m + 1) * C)) *
    (‖F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)) *
      ENNReal.ofReal (1 + normSq2 ((U.slice a).p x)))) fun x hx => ?_) ?_
  · rw [Set.indicator_of_mem hx, enorm_sq_mul_ofReal_exp2]
    have hIntegralBound : ENNReal.ofReal (Real.exp ((m + 1) * C) * ((‖F x‖ ^ 2 *
        Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)) * (1 + normSq2 ((U.slice a).p x)))) =
        ENNReal.ofReal (Real.exp ((m + 1) * C)) * (‖F x‖ₑ ^ 2 *
          ENNReal.ofReal (Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)) *
            ENNReal.ofReal (1 + normSq2 ((U.slice a).p x))) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), enorm_sq_mul_ofReal_exp2]
    rw [← hIntegralBound]
    apply ENNReal.ofReal_le_ofReal
    have hCx := hC x hx
    have ht : 0 < 1 + normSq2 ((U.slice a).p x) := by linarith [sum_norm_sq_nonneg7 ((U.slice a).p x)]
    have hExpAlpha : 1 + normSq2 ((U.slice a).p x) = Real.exp ((U.slice a).α x) := (Real.exp_log ht).symm
    rw [hExpAlpha]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    have hExpLe : Real.exp (-(B x + m * (U.slice a).α x)) ≤ Real.exp (((m : ℝ) + 1) * C +
        (-(B x + ((m : ℝ) + 1) * U.α x) + (U.slice a).α x)) := by
      apply Real.exp_le_exp.2
      nlinarith [mul_le_mul_of_nonneg_left hCx (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
    rw [Real.exp_add, Real.exp_add] at hExpLe
    calc _ ≤ ‖F x‖ ^ 2 * (Real.exp (((m : ℝ) + 1) * C) *
          (Real.exp (-(B x + ((m : ℝ) + 1) * U.α x)) * Real.exp ((U.slice a).α x))) :=
        mul_le_mul_of_nonneg_left hExpLe (by positivity)
      _ = _ := by ring
  · rw [mass_const_mul _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hSliceMass2

theorem exists_extension_from_slice (ext : L2ExtensionFromSlice) (U : BranchedDomain X (n + 1)) (hU : U.IsFiniteCover) (a : ComplexVec (n + 1))
    (ha : (U.slice a).Δ ≠ 0) {r : ℕ} (W : Fin r → X → ℂ) (hWHol : ∀ i, U.IsRegularFunction (W i))
    {B : X → ℝ} (hW : ∀ x ∈ U.Ω, 0 < exists_lattice_matrix_factorization W x ∧ B x = Real.log (exists_lattice_matrix_factorization W x)) (m : ℕ)
    (hm : 1 ≤ m)
    {f : X → ℂ} (hf : f ∈ (U.slice a).bergmanSpaceWithPotential (B + (m : ℝ) • (U.slice a).α)) :
    ∃ F ∈ U.bergmanSpaceWithPotential (B + ((m + 1 : ℕ) : ℝ) • U.α), (U.slice a).Ω.indicator F = f := by
  obtain ⟨C, hC⟩ := ext n
  have hf' : f ∈ (U.slice a).weightedBergmanSpace ((U.slice a).singularPolynomialWeight W 1 m) := by
    rw [regularFunctions_congr (U.slice a)
      (w' := fun x => ENNReal.ofReal (Real.exp (-(B + (m : ℝ) • (U.slice a).α) x)))
      (fun x hx => directionalLoss_eq_ofReal_exp _ W B m x (hW x hx.1).1 (hW x hx.1).2)]
    exact hf
  obtain ⟨F, hF, hFBound, -⟩ := hC X U a (Fin r) W 1 m hU ha (fun i => (hWHol i).1)
    zero_le_one hm f hf'
  refine ⟨F, ?_, ?_⟩
  · rw [regularFunctions_congr U
      (w' := fun x => ENNReal.ofReal (Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)))
      (fun x hx => directionalLoss_eq_ofReal_exp _ W B (m + 1) x (hW x hx).1 (hW x hx).2)] at hF
    exact hF
  · funext x
    by_cases hx : x ∈ (U.slice a).Ω
    · rw [Set.indicator_of_mem hx, hFBound hx]
    · rw [Set.indicator_of_notMem hx, hf.2.1 x hx]

theorem eval_smul_of_homogeneous18 {σ : Type} {P : MvPolynomial σ ℂ} {e : ℕ} (hP : P.IsHomogeneous e)
    (t : ℂ) (u : σ → ℂ) : MvPolynomial.eval (t • u) P = t ^ e * MvPolynomial.eval u P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hP.degree_eq_sum_deg_support hd]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

theorem ae_eval_ne_zero2 (l : BoxEstimates) (k : ℕ) (Q : MvPolynomial (Fin k) ℂ) (hQ : Q ≠ 0) :
    ∀ᵐ a : ComplexVec k, MvPolynomial.eval a Q ≠ 0 := by
  let T : BranchedDomain (ComplexVec k) k := ⟨Set.univ, id, 1⟩
  have hcov : IsCoveringMapOn (T.Ω.domRestrict T.p) {ξ | MvPolynomial.eval ξ T.Δ ≠ 0} := by
    have h : T.Ω.domRestrict T.p = Homeomorph.Set.univ (ComplexVec k) := by
      funext x
      rfl
    rw [h]
    exact (Homeomorph.Set.univ (ComplexVec k)).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
      (fun x _ => (Set.finite_singleton x).preimage (Homeomorph.injective _).injOn)
      (Homeomorph.isLocalHomeomorph _).isLocalHomeomorphOn
  have hT : T.IsFiniteCover := ⟨one_ne_zero, fun x _ => by simp [T], hcov,
    fun ξ => (Set.finite_singleton ξ).subset fun x hx => hx.2⟩
  have hEvalQ : T.IsRegularAlong fun a => MvPolynomial.eval a Q := ((l.hData27 k _ T hT).1 Q).1
  have hExistsNonzero : ∃ x ∈ T.Ω, MvPolynomial.eval x Q ≠ 0 := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact hQ (MvPolynomial.funext fun x => by simpa using h x trivial)
  have := ((l.hAddition3 k _ T hT).2.2.2.2.2.2.1 isPreconnected_univ _ hEvalQ hExistsNonzero).2
  rw [MeasureTheory.ae_iff]
  convert this using 2
  ext a
  simp [T]

def wt {k : ℕ} (a : ComplexVec (k + 1)) : Option (Fin (k + 1)) → ℂ :=
  fun v => Option.elim v (-a 0) fun j => if j = 0 then 1 else -a j

def dualFormPoly {k : ℕ} : Option (Fin (k + 1)) → MvPolynomial (Fin (k + 1)) ℂ :=
  fun v => Option.elim v (-MvPolynomial.X 0) fun j => if j = 0 then 1 else -MvPolynomial.X j

theorem eval_dualFormPoly {k : ℕ} (a : ComplexVec (k + 1)) (v : Option (Fin (k + 1))) :
    MvPolynomial.eval a (dualFormPoly v) = wt a v := by
  cases v with
  | none => simp [dualFormPoly, wt]
  | some j => by_cases hj : j = 0 <;> simp [dualFormPoly, wt, hj]

theorem eval_aeval_dualFormPoly {k : ℕ} (P : MvPolynomial (Option (Fin (k + 1))) ℂ) (a : ComplexVec (k + 1)) :
    MvPolynomial.eval a (MvPolynomial.aeval dualFormPoly P) = MvPolynomial.eval (wt a) P := by
  induction P using MvPolynomial.induction_on <;> simp_all [eval_dualFormPoly]

theorem aeval_dualFormPoly_ne_zero {k : ℕ} {P : MvPolynomial (Option (Fin (k + 1))) ℂ} {e : ℕ}
    (hP : P.IsHomogeneous e) (hP0 : P ≠ 0) : MvPolynomial.aeval dualFormPoly P ≠ 0 := by
  intro hQ
  have hz : ∀ a, MvPolynomial.eval (wt a) P = 0 := fun a => by
    rw [← eval_aeval_dualFormPoly, hQ, map_zero]
  apply hP0
  have h2 : MvPolynomial.X (some 0) * P = 0 := MvPolynomial.funext fun v => by
    simp only [map_mul, MvPolynomial.eval_X, map_zero]
    by_cases ht : v (some 0) = 0
    · simp [ht]
    · let a : ComplexVec (k + 1) := fun j =>
        if j = 0 then -(v none) / v (some 0) else -(v (some j)) / v (some 0)
      have hvEq : v = v (some 0) • wt a := by
        funext w
        cases w with
        | none =>
          simp only [wt, a, Option.elim_none, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
          field_simp
        | some j =>
          by_cases hj : j = 0
          · subst hj
            simp [wt]
          · simp only [wt, a, Option.elim_some, hj, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
            field_simp
      have : MvPolynomial.eval v P = 0 := by
        rw [hvEq, eval_smul_of_homogeneous18 hP, hz, mul_zero]
      rw [this, mul_zero]
  exact (mul_eq_zero.1 h2).resolve_left (MvPolynomial.X_ne_zero _)

def affineCoordinates2 (U : BranchedDomain X (n + 1)) : Option (Fin (n + 1)) → X → ℂ :=
  fun v => Option.elim v 1 fun j x => U.p x j

theorem holomorphic_homogCoord (l : BoxEstimates) (U : BranchedDomain X (n + 1)) (hU : U.IsFiniteCover) (i : Option (Fin (n + 1))) :
    U.IsRegularAlong (affineCoordinates2 U i) := by
  cases i with
  | none => exact holomorphic_const U 1
  | some j => exact holomorphic_coord l U hU j

omit [TopologicalSpace X] in
theorem homogCoord_sq_le (U : BranchedDomain X (n + 1)) (i : Option (Fin (n + 1))) (x : X) :
    ‖affineCoordinates2 U i x‖ ^ 2 ≤ 1 + normSq2 (U.p x) := by
  cases i with
  | none => simp [affineCoordinates2, sum_norm_sq_nonneg7 (U.p x)]
  | some j => simp only [affineCoordinates2, Option.elim_some]; linarith [coord_sq_le_sqNorm (U.p x) j]

omit [TopologicalSpace X] in
theorem sum_coeff_smul_eq_linearForm (U : BranchedDomain X (n + 1)) (a : ComplexVec (n + 1)) :
    (∑ i, wt a i • affineCoordinates2 U i) = U.linearForm9 a := by
  funext x
  simp [Finset.sum_apply, Fintype.sum_option, Fin.sum_univ_succ, affineCoordinates2, wt, BranchedDomain.linearForm9,
    Fin.succ_ne_zero]
  ring

omit [TopologicalSpace X] in
theorem linearForm_eq_zero_on_slice (U : BranchedDomain X (n + 1)) (a : ComplexVec (n + 1)) {x : X} (hx : x ∈ (U.slice a).Ω) :
    U.linearForm9 a x = 0 :=
  sub_eq_zero.2 hx.2

end dimension_recursion_holds

theorem dimension_recursion_holds : DimensionRecursionImplication := by
  intro l ext sat div hStep hDenomHeight n X _ U B m hU hB hm
  have hBf : U.IsLogSumOfSquares B := hB
  obtain ⟨r, W, hWHol, hW⟩ := hB
  have t1 := dimension_recursion_holds.admissible_add_smul_alpha l U hU hBf ((m + 1 : ℕ) : ℝ)
  have t0 := dimension_recursion_holds.admissible_add_smul_alpha l U hU hBf (m : ℝ)
  have hFinDim := (l.chartAux (n + 1) X U hU).2
  have : FiniteDimensional ℂ (Submodule.span ℂ (U.bergmanSpaceWithPotential (B + ((m + 1 : ℕ) : ℝ) • U.α))) :=
    (hFinDim _ t1).1
  have : FiniteDimensional ℂ (Submodule.span ℂ (U.bergmanSpaceWithPotential (B + (m : ℝ) • U.α))) := (hFinDim _ t0).1
  obtain ⟨χ, hχ, hChiBound⟩ := hDenomHeight n X U (B + ((m + 1 : ℕ) : ℝ) • U.α) hU t1
  have hShiftAdd : ∀ k : ℕ,
      B + ((m + (k + 1) : ℕ) : ℝ) • U.α = (B + ((m + k : ℕ) : ℝ) • U.α) + U.α := by
    intro k
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hAdmissible : ∀ k : ℕ, U.IsAdmissibleFunction (B + ((m + k : ℕ) : ℝ) • U.α) := fun k =>
    dimension_recursion_holds.admissible_add_smul_alpha l U hU hBf _
  obtain ⟨P, e, hP0, hPSpec, hPEq⟩ := sat (X → ℂ) (Option (Fin (n + 1))) (dimension_recursion_holds.affineCoordinates2 U)
    (dimension_recursion_holds.holomorphicSections U) (Submodule.span ℂ (U.boundedStepPoints χ))
    (fun k => Submodule.span ℂ (U.bergmanSpaceWithPotential (B + ((m + k : ℕ) : ℝ) • U.α)))
    (fun i g hg => ⟨dimension_recursion_holds.holomorphic_mul U (dimension_recursion_holds.holomorphic_homogCoord l U hU i) hg.1,
      fun x hx => by simp [hg.2 x hx]⟩)
    (fun k i g hg => by
      have hg' := (dimension_recursion_holds.mem_span_sections_iff l U hU (hAdmissible k) g).1 hg
      refine (dimension_recursion_holds.mem_span_sections_iff l U hU (hAdmissible (k + 1)) _).2 ?_
      rw [hShiftAdd k]
      exact dimension_recursion_holds.mul_mem_of_coord_bound U (dimension_recursion_holds.holomorphic_homogCoord l U hU i)
        (fun x _ => dimension_recursion_holds.homogCoord_sq_le U i x) hg')
    (fun k g hg hi => by
      refine (dimension_recursion_holds.mem_span_sections_iff l U hU (hAdmissible k) g).2 ?_
      have hi' : ∀ i,
          dimension_recursion_holds.affineCoordinates2 U i * g ∈ U.bergmanSpaceWithPotential ((B + ((m + k : ℕ) : ℝ) • U.α) + U.α) :=
        fun i => by
          rw [← hShiftAdd k]
          exact (dimension_recursion_holds.mem_span_sections_iff l U hU (hAdmissible (k + 1)) _).1 (hi i)
      have h1 := hi' none
      simp only [dimension_recursion_holds.affineCoordinates2, Option.elim_none, one_mul] at h1
      exact dimension_recursion_holds.mem_of_coord_mul_mem l U hU (hAdmissible k) hg.1 hg.2 h1 (fun j => hi' (some j)))
    (Submodule.span_le.2 fun f hf => ⟨hf.1, hf.2.1⟩)
    (Module.Finite.iff_fg.1 (hFinDim χ hχ).2.1)
  let b := Module.finBasis ℂ (Submodule.span ℂ (U.bergmanSpaceWithPotential (B + ((m + 1 : ℕ) : ℝ) • U.α)))
  have hbMem : ∀ j, (b j : X → ℂ) ∈ U.bergmanSpaceWithPotential (B + ((m + 1 : ℕ) : ℝ) • U.α) := fun j =>
    (dimension_recursion_holds.mem_span_sections_iff l U hU t1 _).1 (b j).2
  have hSliceMass : ∀ᵐ a : ComplexVec (n + 1), ∀ j,
      (U.slice a).mass2 (fun x => ‖(b j : X → ℂ) x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)) *
        ENNReal.ofReal (1 + normSq2 ((U.slice a).p x))) < ⊤ := by
    refine ae_all_iff.2 fun j => hStep n X U _ hU ?_ (hbMem j).2.2
    exact (ENNReal.continuous_ofReal.comp_continuousOn (dimension_recursion_holds.continuousOn_weighted_norm_sq l U hU
      (hbMem j).1 (dimension_recursion_holds.continuousOn_of_admissible l U hU t1))).congr
      fun x _ => dimension_recursion_holds.enorm_sq_mul_ofReal_exp2 _ _
  have hEvalNeZero18 : ∀ᵐ a : ComplexVec (n + 1), MvPolynomial.eval (dimension_recursion_holds.wt a) P ≠ 0 := by
    filter_upwards [dimension_recursion_holds.ae_eval_ne_zero2 l (n + 1) _ (dimension_recursion_holds.aeval_dualFormPoly_ne_zero hPSpec hP0)]
      with a ha
    rwa [dimension_recursion_holds.eval_aeval_dualFormPoly] at ha
  filter_upwards [(l.slice n X U hU).1, hSliceMass, hEvalNeZero18] with a ha hSliceMass2 hPa
  have hSlice2 := (l.slice n X U hU).2 a ha
  have hRecursion := dimension_recursion_holds.admissible_add_smul_alpha l (U.slice a) hSlice2.1 (hSlice2.2.2.2.2.1 B hBf) (m : ℝ)
  let r₀ : (X → ℂ) →ₗ[ℂ] (X → ℂ) :=
    { toFun := fun f => (U.slice a).Ω.indicator f
      map_add' := fun f g => by
        funext x
        by_cases hx : x ∈ (U.slice a).Ω <;> simp [hx]
      map_smul' := fun c f => by
        funext x
        by_cases hx : x ∈ (U.slice a).Ω <;> simp [hx] }
  let r' := r₀.comp (Submodule.span ℂ (U.bergmanSpaceWithPotential (B + ((m + 1 : ℕ) : ℝ) • U.α))).subtype
  have hrange : LinearMap.range r' =
      Submodule.span ℂ ((U.slice a).bergmanSpaceWithPotential (B + (m : ℝ) • (U.slice a).α)) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      show r₀ (v : X → ℂ) ∈ _
      rw [← b.sum_repr v, Submodule.coe_sum, map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [Submodule.coe_smul, map_smul]
      refine Submodule.smul_mem _ _ ((dimension_recursion_holds.mem_span_sections_iff l _ hSlice2.1 hRecursion _).2 ?_)
      exact dimension_recursion_holds.slice_restriction_mem l U hU a ha m (hbMem j) (hSliceMass2 j)
    · intro f hf
      obtain ⟨F, hF, hFf⟩ := dimension_recursion_holds.exists_extension_from_slice ext U hU a ha W hWHol hW m hm
        ((dimension_recursion_holds.mem_span_sections_iff l _ hSlice2.1 hRecursion f).1 hf)
      exact ⟨⟨F, (dimension_recursion_holds.mem_span_sections_iff l U hU t1 F).2 hF⟩, hFf⟩
  have hShiftOne : B + ((m + 1 : ℕ) : ℝ) • U.α = (B + (m : ℝ) • U.α) + U.α := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  let μ₀ := LinearMap.mulLeft ℂ (U.linearForm9 a)
  have hSpanMap : ∀ g : Submodule.span ℂ (U.bergmanSpaceWithPotential (B + (m : ℝ) • U.α)),
      (μ₀.comp (Submodule.span ℂ (U.bergmanSpaceWithPotential (B + (m : ℝ) • U.α))).subtype) g ∈
        Submodule.span ℂ (U.bergmanSpaceWithPotential (B + ((m + 1 : ℕ) : ℝ) • U.α)) := by
    intro g
    have hg := (dimension_recursion_holds.mem_span_sections_iff l U hU t0 g).1 g.2
    show U.linearForm9 a * (g : X → ℂ) ∈ _
    rw [← dimension_recursion_holds.sum_coeff_smul_eq_linearForm U a, Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [smul_mul_assoc]
    refine Submodule.smul_mem _ _ ((dimension_recursion_holds.mem_span_sections_iff l U hU t1 _).2 ?_)
    rw [hShiftOne]
    exact dimension_recursion_holds.mul_mem_of_coord_bound U (dimension_recursion_holds.holomorphic_homogCoord l U hU i)
      (fun x _ => dimension_recursion_holds.homogCoord_sq_le U i x) hg
  let μ := (μ₀.comp (Submodule.span ℂ (U.bergmanSpaceWithPotential (B + (m : ℝ) • U.α))).subtype).codRestrict
    (Submodule.span ℂ (U.bergmanSpaceWithPotential (B + ((m + 1 : ℕ) : ℝ) • U.α))) hSpanMap
  have hinj : Function.Injective μ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    have hg' : U.linearForm9 a * (g : X → ℂ) = 0 := congrArg Subtype.val hg
    have hgm := (dimension_recursion_holds.mem_span_sections_iff l U hU t0 g).1 g.2
    have h0 := (div n X U a g hU hgm.1).1 (fun x _ => by simpa using congrFun hg' x)
    apply Subtype.ext
    funext x
    show (g : X → ℂ) x = 0
    by_cases hx : x ∈ U.Ω
    · exact h0 x hx
    · exact hgm.2.1 x hx
  have hRangeEqKer : LinearMap.range μ = LinearMap.ker r' := by
    apply le_antisymm
    · rintro _ ⟨g, rfl⟩
      rw [LinearMap.mem_ker]
      show (U.slice a).Ω.indicator (U.linearForm9 a * (g : X → ℂ)) = 0
      funext x
      by_cases hx : x ∈ (U.slice a).Ω
      · rw [Set.indicator_of_mem hx, Pi.mul_apply, dimension_recursion_holds.linearForm_eq_zero_on_slice U a hx, zero_mul]
        rfl
      · rw [Set.indicator_of_notMem hx]
        rfl
    · intro F hF
      rw [LinearMap.mem_ker] at hF
      have hFMem := (dimension_recursion_holds.mem_span_sections_iff l U hU t1 F).1 F.2
      have hF0 : ∀ x ∈ (U.slice a).Ω, (F : X → ℂ) x = 0 := fun x hx => by
        have := congrFun hF x
        rwa [show r' F = (U.slice a).Ω.indicator (F : X → ℂ) from rfl,
          Set.indicator_of_mem hx] at this
      obtain ⟨g, hg, hgEq⟩ := (div n X U a F hU hFMem.1).2.1 hF0
      have hg' : U.IsRegularAlong (U.Ω.indicator g) :=
        dimension_recursion_holds.holomorphic_congr_on U (fun x hx => (Set.indicator_of_mem hx g).symm) hg
      have hIndicatorEq : U.linearForm9 a * U.Ω.indicator g = (F : X → ℂ) := by
        funext x
        by_cases hx : x ∈ U.Ω
        · rw [Pi.mul_apply, Set.indicator_of_mem hx]
          exact (hgEq x hx).symm
        · rw [Pi.mul_apply, Set.indicator_of_notMem hx, mul_zero]
          exact (hFMem.2.1 x hx).symm
      have hIndicatorMem : U.Ω.indicator g ∈ U.boundedStepPoints χ :=
        hChiBound a _ hg' (fun x hx => Set.indicator_of_notMem hx g) (by rw [hIndicatorEq]; exact hFMem)
      have hg0 := hPEq (dimension_recursion_holds.wt a) hPa _ (Submodule.subset_span hIndicatorMem)
        (by rw [dimension_recursion_holds.sum_coeff_smul_eq_linearForm, hIndicatorEq]; exact F.2)
      refine ⟨⟨U.Ω.indicator g, hg0⟩, ?_⟩
      apply Subtype.ext
      exact hIndicatorEq
  have hrn := LinearMap.finrank_range_add_finrank_ker r'
  rw [hrange, ← hRangeEqKer, LinearMap.finrank_range_of_inj hinj] at hrn
  simp only [dim]
  omega


end ArithmeticCore.MilnorWood2.Count2
