/- Reading edition
Introduces a logarithmic weight measuring distance to finitely many points and bounds how
adding multiples of it reduces section dimensions by at most a vanishing-order count,
yielding the twist-at-points step.
-/

import P.GeometricBounds.V.VolumeEstimatesAndPositivityAssembly

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.Normalization2
open Hyperbolic2 (ComplexVec normSq2)

private def logPointWeight {N r : ℕ} (ξ : Fin r → ComplexVec N) (v : ComplexVec N) : ℝ :=
  ∑ i, (Real.log (normSq2 (v - ξ i)) - Real.log (1 + normSq2 v))

private lemma sum_norm_sq_nonneg10 {N : ℕ} (v : ComplexVec N) : 0 ≤ normSq2 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma normSq_neg {N : ℕ} (v : ComplexVec N) : normSq2 (-v) = normSq2 v := by
  unfold Hyperbolic2.normSq2
  simp

private lemma sum_norm_sq_le_card_mul_norm_sq2 {N : ℕ} (v : ComplexVec N) : normSq2 v ≤ N * ‖v‖ ^ 2 := by
  unfold Hyperbolic2.normSq2
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = N * ‖v‖ ^ 2 := by simp

private lemma norm_sq_le_sum_norm_sq7 {N : ℕ} (v : ComplexVec N) : ‖v‖ ^ 2 ≤ normSq2 v := by
  have h : ‖v‖ ≤ Real.sqrt (normSq2 v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    have hi : ‖v i‖ ^ 2 ≤ normSq2 v :=
      Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    simpa [abs_of_nonneg (norm_nonneg (v i))] using Real.abs_le_sqrt hi
  calc ‖v‖ ^ 2 ≤ Real.sqrt (normSq2 v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = normSq2 v := Real.sq_sqrt (sum_norm_sq_nonneg10 v)

private lemma normSq_sub_le_two_mul {N : ℕ} (a b : ComplexVec N) : normSq2 (a - b) ≤ 2 * normSq2 a + 2 * normSq2 b := by
  unfold Hyperbolic2.normSq2
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ‖(a - b) i‖ ≤ ‖a i‖ + ‖b i‖ := by simpa using norm_sub_le (a i) (b i)
  nlinarith [norm_nonneg ((a - b) i), norm_nonneg (a i), norm_nonneg (b i), sq_nonneg (‖a i‖ - ‖b i‖)]

private lemma sum_norm_sq_sub_le_mul {N : ℕ} (v b : ComplexVec N) : normSq2 (v - b) ≤ 2 * (1 + normSq2 b) * (1 + normSq2 v) := by
  have := normSq_sub_le_two_mul v b
  nlinarith [sum_norm_sq_nonneg10 v, sum_norm_sq_nonneg10 b, mul_nonneg (sum_norm_sq_nonneg10 v) (sum_norm_sq_nonneg10 b)]

private lemma one_add_normSq_le_shift {N : ℕ} (v b : ComplexVec N) : 1 + normSq2 v ≤ 2 * (1 + normSq2 b) * (1 + normSq2 (v - b)) := by
  have h := normSq_sub_le_two_mul (v - b) (-b)
  rw [sub_neg_eq_add, sub_add_cancel, normSq_neg] at h
  nlinarith [sum_norm_sq_nonneg10 (v - b), sum_norm_sq_nonneg10 b, mul_nonneg (sum_norm_sq_nonneg10 (v - b)) (sum_norm_sq_nonneg10 b)]

private lemma exp_logWeight_eq_prod {N r : ℕ} (ξ : Fin r → ComplexVec N) (v : ComplexVec N) (hWitness : ∀ i, 0 < normSq2 (v - ξ i)) :
    Real.exp (logPointWeight ξ v) = ∏ i, normSq2 (v - ξ i) / (1 + normSq2 v) := by
  have h1 : 0 < 1 + normSq2 v := by linarith [sum_norm_sq_nonneg10 v]
  unfold logPointWeight
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.exp_sub, Real.exp_log (hWitness i), Real.exp_log h1]

private lemma logWeight_upper_bounds {N r : ℕ} (ξ : Fin r → ComplexVec N) (v : ComplexVec N) (hWitness : ∀ i, 0 < normSq2 (v - ξ i)) :
    logPointWeight ξ v ≤ ∑ j, Real.log (2 * (1 + normSq2 (ξ j))) ∧
      ∀ i, logPointWeight ξ v ≤ Real.log (normSq2 (v - ξ i)) + ∑ j, Real.log (2 * (1 + normSq2 (ξ j))) := by
  have hOnePosNorm : 0 < 1 + normSq2 v := by linarith [sum_norm_sq_nonneg10 v]
  have hLogBound56 : ∀ j, Real.log (normSq2 (v - ξ j)) - Real.log (1 + normSq2 v) ≤ Real.log (2 * (1 + normSq2 (ξ j))) := by
    intro j
    have hK : 0 < 2 * (1 + normSq2 (ξ j)) := by linarith [sum_norm_sq_nonneg10 (ξ j)]
    rw [sub_le_iff_le_add, ← Real.log_mul hK.ne' hOnePosNorm.ne']
    exact Real.log_le_log (hWitness j) (sum_norm_sq_sub_le_mul v (ξ j))
  have hK : ∀ j, 0 ≤ Real.log (2 * (1 + normSq2 (ξ j))) := fun j =>
    Real.log_nonneg (by linarith [sum_norm_sq_nonneg10 (ξ j)])
  have hle : ∀ j, Real.log (normSq2 (v - ξ j)) - Real.log (1 + normSq2 v) ≤ Real.log (normSq2 (v - ξ j)) := fun j => by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + normSq2 v by linarith [sum_norm_sq_nonneg10 v])
    linarith
  unfold logPointWeight
  refine ⟨Finset.sum_le_sum fun j _ => hLogBound56 j, fun i => ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h2 : ∑ j ∈ Finset.univ.erase i, (Real.log (normSq2 (v - ξ j)) - Real.log (1 + normSq2 v)) ≤
      ∑ j, Real.log (2 * (1 + normSq2 (ξ j))) :=
    (Finset.sum_le_sum fun j _ => hLogBound56 j).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ => hK j)
  linarith [hle i]

private lemma logWeight_lower_bounds {N r : ℕ} (ξ : Fin r → ComplexVec N) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ c > (0 : ℝ), ∀ v, (∀ i, 0 < normSq2 (v - ξ i)) →
      ((∀ j, ρ ≤ ‖v - ξ j‖) → c ≤ Real.exp (logPointWeight ξ v)) ∧
      ∀ i, ‖v - ξ i‖ < ρ → (∀ j, j ≠ i → ρ ≤ ‖v - ξ j‖) → c * ‖v - ξ i‖ ^ 2 ≤ Real.exp (logPointWeight ξ v) := by
  have hK : ∀ j, 0 < 2 * (1 + normSq2 (ξ j)) := fun j => by linarith [sum_norm_sq_nonneg10 (ξ j)]
  have hRhoSqPos : 0 < ρ ^ 2 := pow_pos hρ 2
  have hDenomPos : 0 < 1 + N * ρ ^ 2 := by positivity
  set b : Fin r → ℝ := fun j =>
    min (ρ ^ 2 / ((1 + ρ ^ 2) * (2 * (1 + normSq2 (ξ j))))) (1 / (2 * (1 + normSq2 (ξ j)) * (1 + N * ρ ^ 2))) with hbDef2
  have hb : ∀ j, 0 < b j := fun j =>
    lt_min (div_pos hRhoSqPos (mul_pos (by positivity) (hK j))) (div_pos one_pos (mul_pos (hK j) hDenomPos))
  refine ⟨∏ j, b j, Finset.prod_pos fun j _ => hb j, fun v hWitness => ?_⟩
  rw [exp_logWeight_eq_prod ξ v hWitness]
  have hfac : ∀ j, normSq2 (v - ξ j) / (2 * (1 + normSq2 (ξ j)) * (1 + normSq2 (v - ξ j))) ≤ normSq2 (v - ξ j) / (1 + normSq2 v) :=
    fun j => div_le_div_of_nonneg_left (hWitness j).le (by linarith [sum_norm_sq_nonneg10 v]) (one_add_normSq_le_shift v (ξ j))
  have hFarBound2 : ∀ j, ρ ≤ ‖v - ξ j‖ → b j ≤ normSq2 (v - ξ j) / (1 + normSq2 v) := by
    intro j hj
    have ht : ρ ^ 2 ≤ normSq2 (v - ξ j) := (pow_le_pow_left₀ hρ.le hj 2).trans (norm_sq_le_sum_norm_sq7 _)
    refine (min_le_left _ _).trans (le_trans ?_ (hfac j))
    rw [div_le_div_iff₀ (mul_pos (by positivity) (hK j)) (mul_pos (hK j) (by linarith))]
    nlinarith [hK j]
  have hLocalBound39 : ∀ j, ‖v - ξ j‖ < ρ → b j * ‖v - ξ j‖ ^ 2 ≤ normSq2 (v - ξ j) / (1 + normSq2 v) := by
    intro j hj
    have hDistSqLe : normSq2 (v - ξ j) ≤ N * ρ ^ 2 :=
      (sum_norm_sq_le_card_mul_norm_sq2 _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hj.le 2) (Nat.cast_nonneg _))
    have hNormSqLe : ‖v - ξ j‖ ^ 2 ≤ normSq2 (v - ξ j) := norm_sq_le_sum_norm_sq7 _
    refine le_trans ?_ (hfac j)
    calc b j * ‖v - ξ j‖ ^ 2 ≤ 1 / (2 * (1 + normSq2 (ξ j)) * (1 + N * ρ ^ 2)) * normSq2 (v - ξ j) :=
          mul_le_mul (min_le_right _ _) hNormSqLe (sq_nonneg _) (div_pos one_pos (mul_pos (hK j) hDenomPos)).le
      _ ≤ normSq2 (v - ξ j) / (2 * (1 + normSq2 (ξ j)) * (1 + normSq2 (v - ξ j))) := by
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (hWitness j).le (mul_pos (hK j) (by linarith [hWitness j]))
          (mul_le_mul_of_nonneg_left (by linarith) (hK j).le)
  have hq : ∀ j, 0 ≤ normSq2 (v - ξ j) / (1 + normSq2 v) := fun j => div_nonneg (hWitness j).le (by linarith [sum_norm_sq_nonneg10 v])
  refine ⟨fun hEach => Finset.prod_le_prod₀ (fun j _ => (hb j).le) fun j _ => hFarBound2 j (hEach j), fun i hi hOrderZeroOfNe => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => normSq2 (v - ξ j) / (1 + normSq2 v)) (Finset.mem_univ i)]
  calc b i * (∏ j ∈ Finset.univ.erase i, b j) * ‖v - ξ i‖ ^ 2
        = (b i * ‖v - ξ i‖ ^ 2) * ∏ j ∈ Finset.univ.erase i, b j := by ring
    _ ≤ normSq2 (v - ξ i) / (1 + normSq2 v) * ∏ j ∈ Finset.univ.erase i, normSq2 (v - ξ j) / (1 + normSq2 v) :=
        mul_le_mul (hLocalBound39 i hi)
          (Finset.prod_le_prod₀ (fun j _ => (hb j).le) fun j hj => hFarBound2 j (hOrderZeroOfNe j (Finset.ne_of_mem_erase hj)))
          (Finset.prod_nonneg fun j _ => (hb j).le) (hq i)

private lemma is_affine_pair_cover_id {X : Type} [TopologicalSpace X] {N : ℕ} (U : BranchedDomain X N) : U.IsCoveringOfDegree id 1 := by
  refine ⟨fun x _ => IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit)
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ, (Homeomorph.prodUnique _ Unit).symm,
      fun _ => rfl⟩, fun x _ => ?_⟩
  simp

private lemma locally_bounded_above_near_fiber (l : BoxEstimates) {X : Type} [TopologicalSpace X] {N : ℕ} (U : BranchedDomain X N) (hU : U.IsFiniteCover)
    {φ : X → ℝ} (hφ : U.IsAdmissibleFunction φ) {ξ : ComplexVec N} (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) :
    ∃ c : ℝ, ∀ᶠ ζ in 𝓝 ξ, ∀ x ∈ U.stableLead ζ, φ x ≤ c := by
  obtain ⟨a, C, hC⟩ := ((l.hData27 N X U hU).2.2.2.2.2.2.2.2 φ hφ).2
  set G : ComplexVec N → ℝ := fun ζ => a * ((U.Δ.totalDegree + 1) * Real.log (1 + normSq2 ζ) -
    Real.log ‖MvPolynomial.eval ζ U.Δ‖) + C
  have hNormSqCont : Continuous fun ζ : ComplexVec N => normSq2 ζ := by
    unfold Hyperbolic2.normSq2; fun_prop
  have hpos : (1 : ℝ) + normSq2 ξ ≠ 0 := by
    have : 0 ≤ normSq2 ξ := Finset.sum_nonneg fun _ _ => by positivity
    positivity
  have hG : ContinuousAt G ξ := by
    refine ContinuousAt.add (ContinuousAt.mul continuousAt_const (ContinuousAt.sub ?_ ?_)) continuousAt_const
    · exact continuousAt_const.mul ((continuousAt_const.add hNormSqCont.continuousAt).log hpos)
    · exact ((MvPolynomial.continuous_eval U.Δ).continuousAt.norm).log (norm_ne_zero_iff.mpr hξ)
  refine ⟨G ξ + 1, ?_⟩
  filter_upwards [hG.eventually (gt_mem_nhds (lt_add_one (G ξ)))] with ζ hζ x hx
  obtain ⟨hxMem31, hxp⟩ := hx
  have hxp : U.p x = ζ := hxp
  have h := hC x hxMem31
  simp only [BranchedDomain.α, hxp] at h
  linarith

private lemma exists_restriction_avoiding_points (l : BoxEstimates) {X : Type} [TopologicalSpace X] {n r : ℕ} (U : BranchedDomain X (n + 1))
    (hU : U.IsConnectedFiniteCover) (ξ : Fin r → ComplexVec (n + 1)) :
    ∃ V : BranchedDomain X (n + 1), U.IsLeadingScaledAuto V 1 ∧ V.p = U.p ∧ ∀ x ∈ V.Ω, ∀ i, 0 < normSq2 (U.p x - ξ i) := by
  classical
  set Q : MvPolynomial (Fin (n + 1)) ℂ := ∏ i, (MvPolynomial.X 0 - MvPolynomial.C (ξ i 0)) with hQ
  have hEvalQ : ∀ v : ComplexVec (n + 1), MvPolynomial.eval v Q = ∏ i, (v 0 - ξ i 0) := fun v => by
    simp [hQ]
  have hRegular65 : U.IsRegularFunction fun x => ∏ i, (U.p x 0 - ξ i 0) := by
    have := (l.hData27 (n + 1) X U hU.1).1 Q
    simpa only [hEvalQ] using this
  have hQNe : Q ≠ 0 := by
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (Finset.univ.image fun i => ξ i 0)
    intro h
    have h' := hEvalQ (fun _ => c)
    rw [h, map_zero] at h'
    refine (Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr ?_) h'.symm
    rintro rfl
    exact hc (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  obtain ⟨v, hWitness⟩ : ∃ v, MvPolynomial.eval v (U.Δ * Q) ≠ 0 := by
    by_contra h
    simp only [ne_eq, not_exists, not_not] at h
    exact mul_ne_zero hU.1.1 hQNe (MvPolynomial.funext fun v => by simpa using h v)
  rw [map_mul] at hWitness
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have hChangeVar := l.hAddition3 (n + 1) X U hU.1
  have hPos : 0 < U.indexWeight := by
    rw [← hChangeVar.2.1 (U.p x₀) (hU.1.2.1 x₀ hx₀)]
    exact (Set.ncard_pos (hU.1.2.2.2 _)).mpr ⟨x₀, hx₀, rfl⟩
  have hNonzero : (U.stableLead v).Nonempty := by
    rw [← Set.ncard_pos (hU.1.2.2.2 v), hChangeVar.2.1 v (left_ne_zero_of_mul hWitness)]
    exact hPos
  obtain ⟨x, hxMem31, hxp⟩ := hNonzero
  have hxp : U.p x = v := hxp
  obtain ⟨V, hUV, hp, hg⟩ := (l.extensionBound2 (n + 1) X U _ hU hRegular65
    ⟨x, hxMem31, by rw [hxp, ← hEvalQ]; exact right_ne_zero_of_mul hWitness⟩).1
  refine ⟨V, hUV, hp, fun y hy i => ?_⟩
  have hi : U.p y 0 - ξ i 0 ≠ 0 := Finset.prod_ne_zero_iff.mp (hg y hy) i (Finset.mem_univ i)
  exact Finset.sum_pos' (fun _ _ => by positivity)
    ⟨0, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr (by simpa using hi)) 2⟩

private lemma logWeight_isDifferenceOfLogWeights (l : BoxEstimates) {X : Type} [TopologicalSpace X] {N r : ℕ} (V : BranchedDomain X N)
    (hV : V.IsFiniteCover) (ξ : Fin r → ComplexVec N) (hpos : ∀ x ∈ V.Ω, ∀ i, 0 < normSq2 (V.p x - ξ i)) :
    V.IsDifferenceOfLogWeights (logPointWeight ξ ∘ V.p) := by
  classical
  obtain ⟨hPolyEval6, -, -, -, -, hRegular, hRegularAux, hPolySpec7, -⟩ := l.hData27 N X V hV
  have hsum : ∀ (s : Finset (Fin r)) (B : Fin r → X → ℝ), (∀ i, V.IsLogSumOfSquares (B i)) → V.IsLogSumOfSquares (∑ i ∈ s, B i) := by
    intro s B hB
    induction s using Finset.induction_on with
    | empty => simpa using hRegular
    | insert a s ha ih => rw [Finset.sum_insert ha]; exact hPolySpec7 _ _ (hB a) ih
  refine ⟨∑ i, fun x => Real.log (normSq2 (V.p x - ξ i)), ∑ _i : Fin r, V.α,
    hsum _ _ fun i => ?_, hsum _ _ fun _ => hRegularAux, ?_⟩
  · refine ⟨N, fun j x => V.p x j - ξ i j, fun j => ?_, fun x hx => ⟨hpos x hx i, rfl⟩⟩
    have h := hPolyEval6 (MvPolynomial.X j - MvPolynomial.C (ξ i j))
    simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C] at h
    exact h
  · funext x
    simp [logPointWeight, BranchedDomain.α, Finset.sum_apply, Finset.sum_sub_distrib]

private lemma exists_extension_vanishing_at_points (l : BoxEstimates) {X : Type} [TopologicalSpace X] {n r : ℕ} (U V : BranchedDomain X (n + 1))
    (hU : U.IsConnectedFiniteCover) (hUV : U.IsLeadingScaledAuto V 1) (ξ : Fin r → ComplexVec (n + 1))
    (hξ : ∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0) (hpos : ∀ x ∈ V.Ω, ∀ i, 0 < normSq2 (U.p x - ξ i))
    (Λ : X → ℝ) (μ : ℕ) (hΛ : U.IsAdmissibleFunction Λ) (f : X → ℂ) (hf : f ∈ V.boundedStepPoints (Λ + (μ : ℝ) • (logPointWeight ξ ∘ U.p))) :
    ∃ g ∈ U.boundedStepPoints Λ, EqOn g f V.Ω ∧ ∀ i, U.VanishesToOrderAt g (ξ i) μ := by
  obtain ⟨hfCond, hfProp, C, hC⟩ := hf
  set c0 : ℝ := ∑ j, Real.log (2 * (1 + normSq2 (ξ j))) with hc0
  obtain ⟨h, hh, hVOmegaEq, -⟩ := hUV.2.2.1
  have hVU : V.Ω ⊆ U.Ω := fun x hx => by rw [hVOmegaEq] at hx; exact hx.1
  set C' : ℝ := max C 0 with hC'
  have hCNonneg : 0 ≤ C' := le_max_right _ _
  have hbound : ∀ x ∈ V.Ω, ‖f x‖ ^ 2 ≤ C' * Real.exp (Λ x + μ * logPointWeight ξ (U.p x)) := by
    intro x hx
    have hx' := hC x hx
    simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul] at hx'
    exact hx'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hWeightBound : ∀ x ∈ V.Ω, logPointWeight ξ (U.p x) ≤ c0 ∧
      ∀ i, logPointWeight ξ (U.p x) ≤ Real.log (normSq2 (U.p x - ξ i)) + c0 :=
    fun x hx => logWeight_upper_bounds ξ (U.p x) (hpos x hx)
  have hfMem : f ∈ (V.pull id).boundedStepPoints Λ := by
    refine ⟨hfCond, hfProp, C' * Real.exp (μ * c0), fun x hx => (hbound x hx).trans ?_⟩
    rw [mul_assoc, ← Real.exp_add]
    have h1 := mul_le_mul_of_nonneg_left (hWeightBound x hx).1 (Nat.cast_nonneg μ : (0 : ℝ) ≤ μ)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hCNonneg
  obtain ⟨-, -, -, hcov⟩ := l.change (n + 1) X U V 1 hU hUV
  obtain ⟨-, -, -, -, hφ⟩ := hcov X id 1 (is_affine_pair_cover_id U)
  have hLamCont : ContinuousOn Λ U.Ω := ((l.hData27 (n + 1) X U hU.1).2.2.2.2.2.2.2.2 Λ hΛ).1
  obtain ⟨-, hExtend18, -, -⟩ := hφ Λ hLamCont
  obtain ⟨g, hg, hgf⟩ := hExtend18 f hfMem
  have hg' : g ∈ U.boundedStepPoints Λ := hg
  obtain ⟨hpc, -, -, -, -, hcont, hFiberProp, -⟩ := l.hAddition3 (n + 1) X U hU.1
  have hgCont : ContinuousOn g U.Ω := hcont g hg'.1
  obtain ⟨x₀, hx₀⟩ := hUV.2.1
  rw [hVOmegaEq] at hx₀
  have hDense : U.Ω ⊆ closure V.Ω := by
    rw [hVOmegaEq]; exact (hFiberProp hU.2.isPreconnected h hh.1 ⟨x₀, hx₀.1, hx₀.2⟩).1
  refine ⟨g, hg', hgf, fun i => ?_⟩
  obtain ⟨lamBound, hEventually⟩ := locally_bounded_above_near_fiber l U hU.1 hΛ (hξ i)
  obtain ⟨s, hs, hNbhdBound⟩ := hEventually.exists_mem
  obtain ⟨t, htSub, ht, hxMem⟩ := _root_.mem_nhds_iff.1 hs
  set D : ℝ := C' * (Real.exp lamBound * (Real.exp (μ * c0) * ((n + 1 : ℕ) : ℝ) ^ μ)) with hD
  have hD0 : 0 ≤ D := by positivity
  have hLocalGrowth : ∀ x ∈ V.Ω, U.p x ∈ t → ‖g x‖ ≤ Real.sqrt D * ‖U.p x - ξ i‖ ^ μ := by
    intro x hx hMemT16
    have hLamLe : Λ x ≤ lamBound := hNbhdBound (U.p x) (htSub hMemT16) x ⟨hVU hx, rfl⟩
    have hnpos := hpos x hx i
    have hAuxAt := (hWeightBound x hx).2 i
    have hsq : ‖g x‖ ^ 2 ≤ D * (‖U.p x - ξ i‖ ^ μ) ^ 2 := by
      rw [hgf hx]
      refine (hbound x hx).trans ?_
      have h2 := mul_le_mul_of_nonneg_left hAuxAt (Nat.cast_nonneg μ : (0 : ℝ) ≤ μ)
      have e1 : Real.exp (Λ x + μ * logPointWeight ξ (U.p x)) ≤
          Real.exp lamBound * (Real.exp (μ * c0) * normSq2 (U.p x - ξ i) ^ μ) := by
        calc Real.exp (Λ x + μ * logPointWeight ξ (U.p x))
            ≤ Real.exp (lamBound + (μ * c0 + μ * Real.log (normSq2 (U.p x - ξ i)))) :=
              Real.exp_le_exp.2 (by linarith)
          _ = Real.exp lamBound * (Real.exp (μ * c0) * normSq2 (U.p x - ξ i) ^ μ) := by
              rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hnpos]
      have e2 : normSq2 (U.p x - ξ i) ^ μ ≤ ((n + 1 : ℕ) : ℝ) ^ μ * (‖U.p x - ξ i‖ ^ μ) ^ 2 := by
        calc normSq2 (U.p x - ξ i) ^ μ ≤ (((n + 1 : ℕ) : ℝ) * ‖U.p x - ξ i‖ ^ 2) ^ μ :=
              pow_le_pow_left₀ hnpos.le (sum_norm_sq_le_card_mul_norm_sq2 _) μ
          _ = ((n + 1 : ℕ) : ℝ) ^ μ * (‖U.p x - ξ i‖ ^ μ) ^ 2 := by ring
      calc C' * Real.exp (Λ x + μ * logPointWeight ξ (U.p x))
          ≤ C' * (Real.exp lamBound * (Real.exp (μ * c0) * normSq2 (U.p x - ξ i) ^ μ)) :=
            mul_le_mul_of_nonneg_left e1 hCNonneg
        _ ≤ C' * (Real.exp lamBound * (Real.exp (μ * c0) * (((n + 1 : ℕ) : ℝ) ^ μ * (‖U.p x - ξ i‖ ^ μ) ^ 2))) := by
            gcongr
        _ = D * (‖U.p x - ξ i‖ ^ μ) ^ 2 := by rw [hD]; ring
    calc ‖g x‖ = Real.sqrt (‖g x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (D * (‖U.p x - ξ i‖ ^ μ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt D * ‖U.p x - ξ i‖ ^ μ := by
          rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hNormBound29 : ∀ x ∈ U.Ω, U.p x ∈ t → ‖g x‖ ≤ Real.sqrt D * ‖U.p x - ξ i‖ ^ μ := by
    intro x hxU hMemT16
    have hNonzero : (𝓝[V.Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hDense hxU)
    have hle : 𝓝[V.Ω] x ≤ 𝓝[U.Ω] x := nhdsWithin_mono x hVU
    have hgt : Tendsto (fun y => ‖g y‖) (𝓝[V.Ω] x) (𝓝 ‖g x‖) :=
      ((hgCont x hxU).norm).tendsto.mono_left hle
    have hTendsto : Tendsto (fun y => Real.sqrt D * ‖U.p y - ξ i‖ ^ μ) (𝓝[V.Ω] x)
        (𝓝 (Real.sqrt D * ‖U.p x - ξ i‖ ^ μ)) :=
      ((((hpc x hxU).sub continuousWithinAt_const).norm.pow μ).tendsto.mono_left hle).const_mul _
    have h1 : ∀ᶠ y in 𝓝[U.Ω] x, U.p y ∈ t := (hpc x hxU).eventually (ht.eventually_mem hMemT16)
    have hEvBound : ∀ᶠ y in 𝓝[V.Ω] x, ‖g y‖ ≤ Real.sqrt D * ‖U.p y - ξ i‖ ^ μ := by
      filter_upwards [hle h1, self_mem_nhdsWithin] with y hy hyV
      exact hLocalGrowth y hyV hy
    exact le_of_tendsto_of_tendsto hgt hTendsto hEvBound
  refine ⟨Real.sqrt D, Filter.mem_of_superset (ht.mem_nhds hxMem) fun ζ hζ x hx => ?_⟩
  obtain ⟨hxU, hxp⟩ := hx
  have hpx : U.p x = ζ := hxp
  have := hNormBound29 x hxU (by rw [hpx]; exact hζ)
  rwa [hpx] at this

private def indicatorLinearMap {Y : Type} (s : Set Y) : (Y → ℂ) →ₗ[ℂ] (Y → ℂ) where
  toFun f := s.indicator f
  map_add' f g := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  map_smul' c f := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]

private lemma eventually_ball_of_nhds {N : ℕ} {ξ : ComplexVec N} {P : ComplexVec N → Prop} (h : ∀ᶠ ζ in 𝓝 ξ, P ζ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ ζ, ‖ζ - ξ‖ < ρ → P ζ := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hε] with ρ hρ ζ hζ
  exact hP (by rw [dist_eq_norm]; linarith [hρ.2])

private lemma separated_radius_eventually {N r : ℕ} {ξ : Fin r → ComplexVec N} (hξ : Function.Injective ξ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → 2 * ρ ≤ ‖ξ i - ξ j‖ := by
  refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ h => absurd hij h
  · have hpos : 0 < ‖ξ i - ξ j‖ / 2 := by
      have := norm_pos_iff.2 (sub_ne_zero.2 (hξ.ne hij))
      linarith
    filter_upwards [Ioo_mem_nhdsGT hpos] with ρ hρ _
    linarith [hρ.2]

private lemma logWeight_nonvanishingNearCusp (l : BoxEstimates) {X : Type} [TopologicalSpace X] {N r : ℕ} (U V : BranchedDomain X N)
    (hU : U.IsConnectedFiniteCover) {J : X → ℂ} (hUV : U.IsLeadingScaledAuto V J) (ξ : Fin r → ComplexVec N)
    (hpos : ∀ x ∈ V.Ω, ∀ i, 0 < normSq2 (U.p x - ξ i)) : V.IsAdmissibleFunction (logPointWeight ξ ∘ U.p) := by
  obtain ⟨hPolyEval6, -, -, -, -, -, hα, -, -⟩ := l.hData27 N X U hU.1
  obtain ⟨-, hChangeProp, -, -⟩ := l.change N X U V J hU hUV
  have hRegular65 : ∀ f, U.IsRegularFunction f → V.IsRegularFunction f := hUV.2.2.2.1
  have hB : ∀ i, V.IsLogSumOfSquares fun x => Real.log (normSq2 (U.p x - ξ i)) := by
    intro i
    refine ⟨N, fun j x => U.p x j - ξ i j, fun j => hRegular65 _ ?_, fun x hx => ⟨hpos x hx i, rfl⟩⟩
    have h := hPolyEval6 (MvPolynomial.X j - MvPolynomial.C (ξ i j))
    have heq : (fun x => MvPolynomial.eval (U.p x) (MvPolynomial.X j - MvPolynomial.C (ξ i j))) =
        fun x => U.p x j - ξ i j := by
      funext x
      simp
    rwa [heq] at h
  have hsum : logPointWeight ξ ∘ U.p = ∑ i, ((fun x => Real.log (normSq2 (U.p x - ξ i))) - U.α) := by
    funext x
    simp [logPointWeight, BranchedDomain.α]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.sub_mem _ (Submodule.subset_span (hB i))
    (Submodule.subset_span (hChangeProp _ hα))

private lemma indicator_mem_twisted_sections (l : BoxEstimates) {X : Type} [TopologicalSpace X] {n r : ℕ} (U V : BranchedDomain X (n + 1))
    (hU : U.IsConnectedFiniteCover) (hUV : U.IsLeadingScaledAuto V 1) (ξ : Fin r → ComplexVec (n + 1)) (hInjective44 : Function.Injective ξ)
    (hξ : ∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0) (hpos : ∀ x ∈ V.Ω, ∀ i, 0 < normSq2 (U.p x - ξ i))
    {X' : Type} [TopologicalSpace X'] (π : X' → X) (d μ : ℕ) (L : X → ℝ) (hπ : U.IsCoveringOfDegree π d)
    (hL : U.IsAdmissibleFunction L) (f : X' → ℂ) (hf : f ∈ (U.pull π).boundedStepPoints (L ∘ π))
    (hVanish71 : ∀ i, (U.pull π).VanishesToOrderAt f (ξ i) μ) :
    (π ⁻¹' V.Ω).indicator f ∈ (V.pull π).boundedStepPoints ((L + (μ : ℝ) • (logPointWeight ξ ∘ U.p)) ∘ π) := by
  obtain ⟨-, -, -, hcov⟩ := l.change (n + 1) X U V 1 hU hUV
  obtain ⟨-, hCovProp, -⟩ := hcov X' π d hπ
  obtain ⟨hFamilyProp, -, -, -, -, hCoverPull3, -⟩ := l.cover (n + 1) X X' U π d hU.1 hπ
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨h, -, hOmegaEq, -⟩ := hUV.2.2.1
    rw [hOmegaEq]
    exact fun x hx => hx.1
  refine ⟨?_, ?_, ?_⟩
  · intro O σ hσ
    refine (hCovProp f hf.1 O σ hσ).congr fun ζ hζ => ?_
    exact Set.indicator_of_mem (show σ ζ ∈ π ⁻¹' V.Ω from (hσ.2.2 ζ hζ).1) f
  · intro x hx
    exact Set.indicator_of_notMem hx _
  have hneg : (U.pull π).IsAdmissibleFunction (-(L ∘ π)) := Submodule.neg_mem _ (hCoverPull3 L hL)
  obtain ⟨C₁, hC₁⟩ := hf.2.2
  have hLocalBound39 : ∀ i, ∃ c C : ℝ, ∀ᶠ ζ in 𝓝 (ξ i), ∀ x ∈ (U.pull π).stableLead ζ,
      -L (π x) ≤ c ∧ ‖f x‖ ≤ C * ‖ζ - ξ i‖ ^ μ := by
    intro i
    obtain ⟨c, hc⟩ := locally_bounded_above_near_fiber l (U.pull π) hFamilyProp hneg (hξ i)
    obtain ⟨C, hC⟩ := hVanish71 i
    exact ⟨c, C, (hc.and hC).mono fun ζ h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩
  choose c C hEventual9 using hLocalBound39
  obtain ⟨ρ, ⟨hsep, hball⟩, hρ⟩ := (((separated_radius_eventually hInjective44).and
    (Filter.eventually_all.2 fun i => eventually_ball_of_nhds (hEventual9 i))).and self_mem_nhdsWithin).exists
  obtain ⟨radius, hRadiusProp, hW⟩ := logWeight_lower_bounds ξ (show (0 : ℝ) < ρ from hρ)
  have hPowPos11 : 0 < radius ^ μ := pow_pos hRadiusProp μ
  have hLogBound56 : ∀ i, 0 ≤ C i ^ 2 / radius ^ μ * Real.exp (c i) := fun i => by positivity
  have hCoeffNonneg : 0 ≤ max C₁ 0 / radius ^ μ := by positivity
  refine ⟨max C₁ 0 / radius ^ μ + ∑ i, C i ^ 2 / radius ^ μ * Real.exp (c i), fun x hx => ?_⟩
  have hx' : π x ∈ V.Ω := hx
  rw [Set.indicator_of_mem (show x ∈ π ⁻¹' V.Ω from hx')]
  have hWitness := hpos (π x) hx'
  have hxU : π x ∈ U.Ω := hVU hx'
  have hExpEq : Real.exp (((L + (μ : ℝ) • (logPointWeight ξ ∘ U.p)) ∘ π) x) =
      Real.exp (L (π x)) * Real.exp (logPointWeight ξ (U.p (π x))) ^ μ := by
    simp only [Function.comp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Real.exp_add, Real.exp_nat_mul]
  rw [hExpEq]
  have hE : 0 ≤ Real.exp (L (π x)) * Real.exp (logPointWeight ξ (U.p (π x))) ^ μ := by positivity
  by_cases hFarBound2 : ∀ j, ρ ≤ ‖U.p (π x) - ξ j‖
  · have h1 := (hW (U.p (π x)) hWitness).1 hFarBound2
    have h2 : radius ^ μ ≤ Real.exp (logPointWeight ξ (U.p (π x))) ^ μ := pow_le_pow_left₀ hRadiusProp.le h1 μ
    have h3 : ‖f x‖ ^ 2 ≤ C₁ * Real.exp (L (π x)) := hC₁ x hxU
    calc ‖f x‖ ^ 2 ≤ max C₁ 0 * Real.exp (L (π x)) :=
          h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      _ = max C₁ 0 / radius ^ μ * (radius ^ μ * Real.exp (L (π x))) := by field_simp
      _ ≤ max C₁ 0 / radius ^ μ * (Real.exp (L (π x)) * Real.exp (logPointWeight ξ (U.p (π x))) ^ μ) := by
          rw [mul_comm (radius ^ μ)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) hCoeffNonneg
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hLogBound56 i)) hE
  · push Not at hFarBound2
    obtain ⟨i, hi⟩ := hFarBound2
    have hOrderZeroOfNe : ∀ j, j ≠ i → ρ ≤ ‖U.p (π x) - ξ j‖ := by
      intro j hj
      have hs := hsep i j (Ne.symm hj)
      have hTriangle : ‖ξ i - ξ j‖ ≤ ‖U.p (π x) - ξ j‖ + ‖U.p (π x) - ξ i‖ := by
        calc ‖ξ i - ξ j‖ = ‖(U.p (π x) - ξ j) - (U.p (π x) - ξ i)‖ := by congr 1; abel
          _ ≤ _ := norm_sub_le _ _
      linarith
    have h1 := (hW (U.p (π x)) hWitness).2 i hi hOrderZeroOfNe
    obtain ⟨hNear, hfi⟩ := hball i (U.p (π x)) hi x ⟨hxU, rfl⟩
    have ht : (‖U.p (π x) - ξ i‖ ^ 2) ^ μ ≤ Real.exp (logPointWeight ξ (U.p (π x))) ^ μ / radius ^ μ := by
      rw [← div_pow]
      refine pow_le_pow_left₀ (sq_nonneg _) ?_ μ
      rw [le_div_iff₀ hRadiusProp, mul_comm]
      exact h1
    have hExpGeOne : 1 ≤ Real.exp (c i) * Real.exp (L (π x)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc ‖f x‖ ^ 2 ≤ (C i * ‖U.p (π x) - ξ i‖ ^ μ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hfi 2
      _ = C i ^ 2 * (‖U.p (π x) - ξ i‖ ^ 2) ^ μ := by ring
      _ ≤ C i ^ 2 * (Real.exp (logPointWeight ξ (U.p (π x))) ^ μ / radius ^ μ) := by gcongr
      _ = C i ^ 2 / radius ^ μ * 1 * Real.exp (logPointWeight ξ (U.p (π x))) ^ μ := by ring
      _ ≤ C i ^ 2 / radius ^ μ * (Real.exp (c i) * Real.exp (L (π x))) *
          Real.exp (logPointWeight ξ (U.p (π x))) ^ μ := by gcongr
      _ = C i ^ 2 / radius ^ μ * Real.exp (c i) *
          (Real.exp (L (π x)) * Real.exp (logPointWeight ξ (U.p (π x))) ^ μ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((Finset.single_le_sum (fun j _ => hLogBound56 j)
          (Finset.mem_univ i)).trans (le_add_of_nonneg_left hCoeffNonneg)) hE

private lemma dim_le_twisted_add_vanishing (l : BoxEstimates) {X : Type} [TopologicalSpace X] {n r : ℕ} (U V : BranchedDomain X (n + 1))
    (hU : U.IsConnectedFiniteCover) (hUV : U.IsLeadingScaledAuto V 1) (ξ : Fin r → ComplexVec (n + 1)) (hInjective44 : Function.Injective ξ)
    (hξ : ∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0) (hpos : ∀ x ∈ V.Ω, ∀ i, 0 < normSq2 (U.p x - ξ i))
    (X' : Type) [TopologicalSpace X'] (π : X' → X) (d μ : ℕ) (L : X → ℝ) (hπ : U.IsCoveringOfDegree π d)
    (hL : U.IsAdmissibleFunction L) :
    dim ((U.pull π).boundedStepPoints (L ∘ π)) ≤ dim ((V.pull π).boundedStepPoints ((L + (μ : ℝ) • (logPointWeight ξ ∘ U.p)) ∘ π)) +
      r * (d * U.indexWeight * (μ + n).choose (n + 1)) := by
  classical
  obtain ⟨hChangeFst, -, hChangeThird, hcov⟩ := l.change (n + 1) X U V 1 hU hUV
  obtain ⟨hCovFst, -, -, -, hφ⟩ := hcov X' π d hπ
  obtain ⟨hFamilyProp, hCoverSnd, -, -, -, hCoverPull3, -⟩ := l.cover (n + 1) X X' U π d hU.1 hπ
  obtain ⟨hFamilyPropV, -, -, -, -, hCoverPullV, -⟩ := l.cover (n + 1) X X' V π d hChangeFst.1 hCovFst
  have hLCont : ContinuousOn L U.Ω := ((l.hData27 (n + 1) X U hU.1).2.2.2.2.2.2.2.2 L hL).1
  have hLCompCont : ContinuousOn (L ∘ π) (π ⁻¹' U.Ω) := hLCont.comp hπ.1.continuousOn fun x hx => hx
  obtain ⟨-, hExtend18, -, hdim⟩ := hφ (L ∘ π) hLCompCont
  let A := Submodule.span ℂ ((U.pull π).boundedStepPoints (L ∘ π))
  have hAEq : (A : Set (X' → ℂ)) = (U.pull π).boundedStepPoints (L ∘ π) := (l.mass (n + 1) X' (U.pull π) hFamilyProp).2.2.1 (L ∘ π)
  have : FiniteDimensional ℂ A := ((l.chartAux (n + 1) X' (U.pull π) hFamilyProp).2 (L ∘ π) (hCoverPull3 L hL)).2.1
  have hMemIff : ∀ f, f ∈ A ↔ f ∈ (U.pull π).boundedStepPoints (L ∘ π) := fun f => by rw [← hAEq]; rfl
  let R : A →ₗ[ℂ] (X' → ℂ) := indicatorLinearMap (π ⁻¹' V.Ω) ∘ₗ A.subtype
  have hrange : Submodule.span ℂ ((V.pull π).boundedStepPoints (L ∘ π)) ≤ LinearMap.range R := by
    rw [Submodule.span_le]
    intro f' hf'
    obtain ⟨g, hg, hgf⟩ := hExtend18 f' hf'
    refine ⟨⟨g, (hMemIff g).2 hg⟩, ?_⟩
    funext x
    show (π ⁻¹' V.Ω).indicator g x = f' x
    by_cases hx : x ∈ π ⁻¹' V.Ω
    · rw [Set.indicator_of_mem hx]
      exact hgf hx
    · rw [Set.indicator_of_notMem hx]
      exact (hf'.2.1 x hx).symm
  have hinj : Function.Injective R := by
    have h1 := LinearMap.finrank_range_add_finrank_ker R
    have h2 := Submodule.finrank_mono hrange
    have hd : Module.finrank ℂ (Submodule.span ℂ ((V.pull π).boundedStepPoints (L ∘ π))) = Module.finrank ℂ A := hdim
    have h3 : Module.finrank ℂ (LinearMap.ker R) = 0 := by omega
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.finrank_eq_zero.1 h3
  have hAProp : ∀ f ∈ A, (U.pull π).IsRegularAlong f := fun f hf => ((hMemIff f).1 hf).1
  have hLocal := fun i => l.lift23 (n + 1) μ X' (U.pull π) A (ξ i) hFamilyProp (hξ i) hAProp
  choose evalMaps hlj using hLocal
  let Φ := LinearMap.pi evalMaps
  let W := Submodule.span ℂ ((V.pull π).boundedStepPoints ((L + (μ : ℝ) • (logPointWeight ξ ∘ U.p)) ∘ π))
  have hχ := logWeight_nonvanishingNearCusp l U V hU hUV ξ hpos
  have : FiniteDimensional ℂ W := ((l.chartAux (n + 1) X' (V.pull π) hFamilyPropV).2 _
    (hCoverPullV _ (Submodule.add_mem _ (hChangeThird L hL) (Submodule.smul_mem _ _ hχ)))).2.1
  let T := R ∘ₗ (LinearMap.ker Φ).subtype
  have hT : Function.Injective T := hinj.comp Subtype.val_injective
  have hRangeLe : LinearMap.range T ≤ W := by
    rintro _ ⟨k, rfl⟩
    refine Submodule.subset_span (indicator_mem_twisted_sections l U V hU hUV ξ hInjective44 hξ hpos π d μ L hπ hL _
      ((hMemIff _).1 k.1.2) fun i => hlj i k.1 ?_)
    have := congrFun (LinearMap.mem_ker.1 k.2) i
    simpa [Φ] using this
  have hK : Module.finrank ℂ (LinearMap.ker Φ) ≤ Module.finrank ℂ W := by
    rw [← LinearMap.finrank_range_of_inj hT]
    exact Submodule.finrank_mono hRangeLe
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  have hR : Module.finrank ℂ (LinearMap.range Φ) ≤
      r * ((U.pull π).indexWeight * (μ + (n + 1) - 1).choose (n + 1)) := by
    refine (Submodule.finrank_le _).trans ?_
    simp [Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card]
  have hN : (U.pull π).indexWeight * (μ + (n + 1) - 1).choose (n + 1) = d * U.indexWeight * (μ + n).choose (n + 1) := by
    rw [hCoverSnd, show μ + (n + 1) - 1 = μ + n by omega]
  have hR' : Module.finrank ℂ (LinearMap.range Φ) ≤ r * (d * U.indexWeight * (μ + n).choose (n + 1)) :=
    hR.trans_eq (by rw [hN])
  show Module.finrank ℂ A ≤ Module.finrank ℂ W + _
  omega

theorem twist_at_points_step : TwistAtPointsStep := by
  intro l n r X _ U ξ hU hInjective44 hξ
  obtain ⟨V, hUV, hp, hpos⟩ := exists_restriction_avoiding_points l U hU ξ
  have hV : V.IsFiniteCover := hUV.1
  refine ⟨V, logPointWeight ξ ∘ U.p, hUV, hp, ?_, ?_, ?_⟩
  · rw [← hp]
    exact logWeight_isDifferenceOfLogWeights l V hV ξ (by simpa [hp] using hpos)
  · intro Λ μ hΛ f hf
    exact exists_extension_vanishing_at_points l U V hU hUV ξ hξ hpos Λ μ hΛ f hf
  · intro X' _ π d μ L hπ hL
    exact dim_le_twisted_add_vanishing l U V hU hUV ξ hInjective44 hξ hpos X' π d μ L hπ hL

end ArithmeticCore.MilnorWood2.Normalization2
