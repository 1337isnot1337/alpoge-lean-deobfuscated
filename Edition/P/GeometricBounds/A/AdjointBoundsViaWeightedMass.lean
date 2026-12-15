/- Reading edition
Combines a pointwise exponential weight inequality with monotonicity of chart mass to
derive the adjoint criterion from Jacobian hypotheses.
-/

import P.GeometricBounds.M.MonomialChartsAndAnalyticSectionBounds
import P.GeometricBounds.V.ValuationInputsForSolutionCounting

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace ArithmeticCore.MilnorWood2.Cone
open Hyperbolic2 (normSq2)

private lemma is_affine_pair_cover_id_one2 {X : Type} [TopologicalSpace X] {n : ℕ} (U : BranchedDomain X n) : U.IsCoveringOfDegree id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have : Subsingleton (id ⁻¹' {x} : Set X) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  refine ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ, ?_, ?_⟩
  · exact
    { toFun := fun e => (⟨e.1, mem_univ _⟩, ⟨x, rfl⟩)
      invFun := fun z => ⟨z.1.1, mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun z => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  · intro _
    rfl

private lemma constant_satisfies_chart_condition {X : Type} [TopologicalSpace X] {n : ℕ} (U : BranchedDomain X n) (c : ℂ) :
    U.IsRegularFunction fun _ => c := by
  refine ⟨fun O σ _ => differentiableOn_const c, 0, ‖c‖, fun x _ => ?_⟩
  simp

private lemma sum_norm_sq_nonneg2 {X ι : Type} [Fintype ι] (W : ι → X → ℂ) (x : X) : 0 ≤ ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization W x := by
  simp only [ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization, normSq2]
  positivity

private lemma mass_le_const_mul {X : Type} {n : ℕ} (U : BranchedDomain X n) {K : ℝ≥0∞} (hK : K ≠ ⊤) {g g' : X → ℝ≥0∞}
    (hg : ∀ x ∈ U.Ω, g x ≤ K * g' x) : U.mass2 g ≤ K * U.mass2 g' := by
  unfold BranchedDomain.mass2
  calc ∫⁻ ξ, ∑' x : U.stableLead ξ, g x ≤ ∫⁻ ξ, K * ∑' x : U.stableLead ξ, g' x := by
        refine lintegral_mono fun ξ => ?_
        rw [← ENNReal.tsum_mul_left]
        exact ENNReal.tsum_le_tsum fun x => hg x x.2.1
    _ = K * ∫⁻ ξ, ∑' x : U.stableLead ξ, g' x := lintegral_const_mul' _ _ hK

private lemma adjoint_weighted_integrand_le {k m : ℕ} (hk : 0 < k) {C₁ C expTerm s P : ℝ} (hC₁ : 1 ≤ C₁) (hC : 1 ≤ C)
    {fVal hx fx : ℂ} (hs : 0 ≤ s) (hP : 0 ≤ P) (hN : ‖hx‖ ^ 2 * (1 + P) ≤ C * (1 + s))
    (hf : ‖fx‖ ^ 2 ≤ C₁ * Real.exp (k * expTerm)) :
    ‖fVal * hx ^ m‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(expTerm + m * Real.log (1 + s)))) ≤
      ENNReal.ofReal (C₁ ^ (k : ℝ)⁻¹ * C ^ m) *
        (‖fVal‖ₑ ^ 2 * (ENNReal.ofReal (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹) * ENNReal.ofReal ((1 + P) ^ m)⁻¹)) := by
  have hK : 0 < C₁ ^ (k : ℝ)⁻¹ * C ^ m := by positivity
  have evalSquareZero : ∀ z : ℂ, ENNReal.ofReal (‖z‖ ^ 2) = ‖z‖ₑ ^ 2 := fun z => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  by_cases hfNe28 : fx = 0
  · by_cases hF0 : fVal = 0
    · simp [hF0]
    have htop : ENNReal.ofReal (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹) = ⊤ := by
      rw [hfNe28, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ENNReal.ofReal_zero]
      exact ENNReal.zero_rpow_of_neg (by simp [hk])
    rw [htop, ENNReal.top_mul (by simp; positivity),
      ENNReal.mul_top (by simp [hF0]), ENNReal.mul_top (by simp [hK])]
    exact le_top
  have ha : 0 < ‖fx‖ ^ 2 := pow_pos (norm_pos_iff.2 hfNe28) 2
  have hs1 : 0 < 1 + s := by linarith
  have hP1 : 0 < 1 + P := by linarith
  have e1 : ‖fVal * hx ^ m‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(expTerm + m * Real.log (1 + s)))) =
      ENNReal.ofReal (‖fVal * hx ^ m‖ ^ 2 * Real.exp (-(expTerm + m * Real.log (1 + s)))) := by
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ‖fVal * hx ^ m‖ ^ 2), evalSquareZero]
  have e2 : ENNReal.ofReal (C₁ ^ (k : ℝ)⁻¹ * C ^ m) *
        (‖fVal‖ₑ ^ 2 * (ENNReal.ofReal (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹) * ENNReal.ofReal ((1 + P) ^ m)⁻¹)) =
      ENNReal.ofReal (C₁ ^ (k : ℝ)⁻¹ * C ^ m *
        (‖fVal‖ ^ 2 * ((‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹) * ((1 + P) ^ m)⁻¹))) := by
    rw [ENNReal.ofReal_mul hK.le, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ‖fVal‖ ^ 2),
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹)),
      ← ENNReal.ofReal_rpow_of_pos ha, evalSquareZero fVal]
  rw [e1, e2]
  refine ENNReal.ofReal_le_ofReal ?_
  have hA : (‖hx‖ ^ 2) ^ m * ((1 + s) ^ m)⁻¹ ≤ C ^ m * ((1 + P) ^ m)⁻¹ := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← div_pow, ← div_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    rw [div_le_div_iff₀ hs1 hP1]
    exact hN
  have hB : Real.exp (-expTerm) ≤ C₁ ^ (k : ℝ)⁻¹ * (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹) := by
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have h1 : (‖fx‖ ^ 2) ^ (k : ℝ)⁻¹ ≤ C₁ ^ (k : ℝ)⁻¹ * Real.exp expTerm := by
      calc (‖fx‖ ^ 2) ^ (k : ℝ)⁻¹ ≤ (C₁ * Real.exp (k * expTerm)) ^ (k : ℝ)⁻¹ :=
            Real.rpow_le_rpow ha.le hf (by positivity)
        _ = C₁ ^ (k : ℝ)⁻¹ * Real.exp expTerm := by
          rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
          congr 2
          field_simp
    have h2 : 0 < (‖fx‖ ^ 2) ^ (k : ℝ)⁻¹ := Real.rpow_pos_of_pos ha _
    rw [Real.rpow_neg ha.le, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ h2, inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith [h1, mul_comm (Real.exp expTerm) (C₁ ^ (k : ℝ)⁻¹)]
  have hL : ‖fVal * hx ^ m‖ ^ 2 * Real.exp (-(expTerm + m * Real.log (1 + s))) =
      ‖fVal‖ ^ 2 * (Real.exp (-expTerm) * ((‖hx‖ ^ 2) ^ m * ((1 + s) ^ m)⁻¹)) := by
    rw [neg_add, Real.exp_add, ← Real.log_pow, Real.exp_neg (Real.log _), Real.exp_log (by positivity),
      norm_mul, norm_pow]
    ring
  rw [hL]
  calc ‖fVal‖ ^ 2 * (Real.exp (-expTerm) * ((‖hx‖ ^ 2) ^ m * ((1 + s) ^ m)⁻¹)) ≤
        ‖fVal‖ ^ 2 * ((C₁ ^ (k : ℝ)⁻¹ * (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹)) * (C ^ m * ((1 + P) ^ m)⁻¹)) := by
        gcongr
    _ = _ := by ring

theorem adjoint_from_jacobian_hypotheses : AdjointFromJacobianHypotheses := by
  intro h n r X _ U y b Λ hU hy hind hΛ hLambdaAux
  set W : Fin (r + 1) → X → ℂ := Fin.cons (fun _ => (1 : ℂ)) y with hW
  have hWRegular : ∀ i, U.IsRegularFunction (W i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [W] using constant_satisfies_chart_condition U 1
    · simpa [W] using hy j
  have hWIndep : U.Indep (W ∘ (Fin.succ ∘ b)) (W 0) := by
    have e1 : W ∘ (Fin.succ ∘ b) = y ∘ b := by funext i; simp [W]
    have e2 : W 0 = 1 := by funext x; simp [W]
    rw [e1, e2]
    exact hind
  have hNormSq : ∀ x, ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization W x = 1 + ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization y x := by
    intro x
    simp [ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization, normSq2, W, Fin.sum_univ_succ]
  obtain ⟨V, J, hh, C, hChartPart, hhProperty, hCoverSpec7⟩ :=
    h.additionLawsExistIff.regularity5 n X U (Fin (r + 1)) W 0 (Fin.succ ∘ b) hU hWRegular hWIndep
  obtain ⟨-, -, -, hcov⟩ := h.additionLawsExistIff.change n X U V J hU hChartPart
  obtain ⟨hChartValid, ⟨x₁, hx₁⟩, ⟨h', hStepSpec, hPreimageEq, -⟩, hDomain, -, hCompat, -⟩ := hChartPart
  obtain ⟨-, hCover, -, -, hadj⟩ := hcov X id 1 (is_affine_pair_cover_id_one2 U)
  obtain ⟨-, -, -, -, -, hcont, hLocal, -⟩ := h.additionLawsExistIff.hAddition3 n X U hU.1
  obtain ⟨k, hk, f, ⟨hfRegular, hfBound, C₁, hfC⟩, hfNe28⟩ := hLambdaAux
  have hf' : ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ max C₁ 1 * Real.exp (k * Λ x) := fun x hx =>
    (hfC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hfne : ∃ x ∈ U.Ω, f x ≠ 0 := by
    by_contra hNonzero
    simp only [not_exists, not_and, not_not] at hNonzero
    refine hfNe28 (funext fun x => ?_)
    by_cases hx : x ∈ U.Ω
    exacts [hNonzero x hx, hfBound x hx]
  have hx1Mem : x₁ ∈ U.Ω ∧ h' x₁ ≠ 0 := by rw [hPreimageEq] at hx₁; exact hx₁
  obtain ⟨x₀, hxZeroMem5, hhNeZero2⟩ : ∃ x₀, x₀ ∈ {x ∈ U.Ω | f x ≠ 0} ∧ h' x₀ ≠ 0 := by
    have hfZeroSet := (hLocal hU.2.isPreconnected f hfRegular hfne).1 hx1Mem.1
    have := mem_closure_iff_nhdsWithin_neBot.1 hfZeroSet
    have hEventNe : ∀ᶠ x in 𝓝[{x ∈ U.Ω | f x ≠ 0}] x₁, h' x ≠ 0 :=
      nhdsWithin_mono _ (sep_subset _ _)
        (Filter.Tendsto.eventually_ne (hcont h' hStepSpec.1 x₁ hx1Mem.1) hx1Mem.2)
    obtain ⟨x₀, hx₀, hhx0Ne⟩ := (hEventNe.and self_mem_nhdsWithin).exists
    exact ⟨x₀, hhx0Ne, hx₀⟩
  have hx0Mem : x₀ ∈ V.Ω := by rw [hPreimageEq]; exact ⟨hxZeroMem5.1, hhNeZero2⟩
  obtain ⟨C₂, hC₂⟩ := h.point n
  have hNormSqEq : ∀ x, ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization (fun _ : Unit => f) x = ‖f x‖ ^ 2 := by
    intro x
    simp [ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization, normSq2]
  obtain ⟨F, ⟨hFRegular, hFSpec12, hFProp⟩, hFRest, -, -⟩ :=
    hC₂ X V Unit (fun _ => f) (k : ℝ)⁻¹ hChartValid (fun _ => hCover f hfRegular) (by positivity) x₀ hx0Mem
      (by rw [hNormSqEq]; exact pow_pos (norm_pos_iff.2 hxZeroMem5.2) 2)
  set φ : X → ℝ := Λ + (n + 1 : ℝ) • fun x => Real.log (1 + ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization y x) with hφ
  have hyc : ∀ i, ContinuousOn (y i) U.Ω := fun i => hcont _ (hy i).1
  have hφc : ContinuousOn φ U.Ω := by
    have hs : ContinuousOn (fun x => ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization y x) U.Ω := by
      simp only [ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization, normSq2]
      exact continuousOn_finsetSum _ fun i _ => ((hyc i).norm).pow 2
    refine hΛ.add (ContinuousOn.const_smul ?_ _)
    refine (continuousOn_const.add hs).log fun x _ => ?_
    exact (by linarith [sum_norm_sq_nonneg2 y x] : (0 : ℝ) < 1 + ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization y x).ne'
  set G : X → ℂ := fun x => F x * hh x ^ (n + 1) with hG
  have hGMem : G ∈ V.bergmanSpaceWithPotential φ := by
    refine ⟨fun O σ hs => (hFRegular O σ hs).mul (((hDomain hh hhProperty).1 O σ hs).pow (n + 1)),
      fun x hx => by simp [G, hFSpec12 x hx], ?_⟩
    refine lt_of_le_of_lt (mass_le_const_mul V ENNReal.ofReal_ne_top (K := ENNReal.ofReal
      (max C₁ 1 ^ (k : ℝ)⁻¹ * max C 1 ^ (n + 1))) fun x hx => ?_)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFProp)
    obtain ⟨-, -, hN⟩ := hCoverSpec7 x hx
    have hxU : x ∈ U.Ω := by rw [hPreimageEq] at hx; exact hx.1
    have hs0 := sum_norm_sq_nonneg2 y x
    have hN' : ‖hh x‖ ^ 2 * (1 + normSq2 (V.p x)) ≤ max C 1 * (1 + ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization y x) := by
      rw [hNormSq] at hN
      exact hN.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
    have key := adjoint_weighted_integrand_le (m := n + 1) (fVal := F x) hk (le_max_right C₁ 1) (le_max_right C 1) hs0
      (by simp only [normSq2]; positivity) hN' (hf' x hxU)
    simp only [BranchedDomain.singularPolynomialWeight, hNormSqEq]
    convert key using 4
    simp [φ]
  obtain ⟨g, hg, hgSpec⟩ := (hadj φ hφc).1 G hGMem
  refine ⟨g, hg, fun hg0 => ?_⟩
  have := hgSpec x₀ hx0Mem
  rw [hg0] at this
  simp only [Pi.zero_apply, id, G, hFRest, one_mul] at this
  exact mul_ne_zero (pow_ne_zero _ ((hCoverSpec7 x₀ hx0Mem).1)) (hCompat x₀ hx0Mem) this.symm

end ArithmeticCore.MilnorWood2.Cone
