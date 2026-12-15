/- Reading edition
Shows that weighted root sums on separable polynomial fibers are continuous and satisfy
monic equations under suitable hypotheses, then reconstructs function values using the
derivative.
-/

module
public import P.AbelianHeights.C.ContinuousAlgebraicFunctionsRational

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial Finset

variable {d : ℕ}

private def chartFiberRoots (F : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ) : Finset ℂ :=
  (F.map (MvPolynomial.eval s)).roots.toFinset

private def chartFiberMoment (F : Polynomial (MvPolynomial (Fin d) ℂ)) (v : (Fin d → ℂ) × ℂ → ℂ)
    (k : ℕ) (s : Fin d → ℂ) : ℂ :=
  ∑ r ∈ chartFiberRoots F s, v (s, r) * r ^ k

private theorem mem_chartFiberRoots_iff {F : Polynomial (MvPolynomial (Fin d) ℂ)} (hF : F.Monic)
    (s : Fin d → ℂ) (y : ℂ) : y ∈ chartFiberRoots F s ↔ nestedEval F s y = 0 := by
  rw [chartFiberRoots, Multiset.mem_toFinset, Polynomial.mem_roots (hF.map _).ne_zero]
  rfl

private theorem card_chartFiberRoots {F : Polynomial (MvPolynomial (Fin d) ℂ)} (hF : F.Monic)
    {s : Fin d → ℂ} (hs : (F.map (MvPolynomial.eval s)).Separable) :
    #(chartFiberRoots F s) = F.natDegree := by
  rw [chartFiberRoots, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs),
    IsAlgClosed.card_roots_eq_natDegree, hF.natDegree_map]

private theorem chartPairEval_eq_prod_sub_roots {F : Polynomial (MvPolynomial (Fin d) ℂ)} (hF : F.Monic)
    {s : Fin d → ℂ} (hs : (F.map (MvPolynomial.eval s)).Separable) (y : ℂ) :
    nestedEval F s y = ∏ r ∈ chartFiberRoots F s, (y - r) := by
  have hp := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hF.map
    (MvPolynomial.eval s)) IsAlgClosed.card_roots_eq_natDegree
  rw [nestedEval, ← hp, Polynomial.eval_multiset_prod, Multiset.map_map, chartFiberRoots,
    Finset.prod_eq_multiset_prod, Multiset.toFinset_val, (Polynomial.nodup_roots hs).dedup]
  simp

private theorem exists_root_near_of_small_eval2 {F : Polynomial (MvPolynomial (Fin d) ℂ)} (hF : F.Monic)
    {s : Fin d → ℂ} (hs : (F.map (MvPolynomial.eval s)).Separable) {y : ℂ} {ε : ℝ}
    (hε : 0 ≤ ε) (h : ‖nestedEval F s y‖ < ε ^ F.natDegree) :
    ∃ r ∈ chartFiberRoots F s, ‖y - r‖ < ε := by
  by_contra hNonzero
  simp only [not_exists, not_and, not_lt] at hNonzero
  refine h.not_ge ?_
  rw [chartPairEval_eq_prod_sub_roots hF hs, norm_prod, ← card_chartFiberRoots hF hs, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => hε) hNonzero

private theorem chartPairEval_eq_sum_coeff (F : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y : ℂ) : nestedEval F s y =
      ∑ j ∈ range (F.natDegree + 1), MvPolynomial.eval s (F.coeff j) * y ^ j := by
  rw [nestedEval, Polynomial.eval_eq_sum_range'
    (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
  simp [Polynomial.coeff_map]

private theorem continuous_chartPairEval2 (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => nestedEval F p.1 p.2 := by
  simp_rw [chartPairEval_eq_sum_coeff]
  exact continuous_finsetSum _ fun j _ =>
    ((MvPolynomial.continuous_eval (p := F.coeff j)).comp continuous_fst).mul
      (continuous_snd.pow j)

private theorem continuousOn_chartFiberMoment {F : Polynomial (MvPolynomial (Fin d) ℂ)}
    {D : MvPolynomial (Fin d) ℂ} (hF : F.Monic)
    (hsep : ∀ s : Fin d → ℂ, eval s D ≠ 0 → (F.map (MvPolynomial.eval s)).Separable)
    {v : (Fin d → ℂ) × ℂ → ℂ}
    (hWitness : ContinuousOn v {p : (Fin d → ℂ) × ℂ | eval p.1 D ≠ 0 ∧ nestedEval F p.1 p.2 = 0})
    (k : ℕ) : ContinuousOn (chartFiberMoment F v k) {s : Fin d → ℂ | eval s D ≠ 0} := by
  have hU : IsOpen {s : Fin d → ℂ | eval s D ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval (p := D)) continuous_const
  refine hU.continuousOn_iff.2 fun s₀ hs₀ => ?_
  set C := {p : (Fin d → ℂ) × ℂ | eval p.1 D ≠ 0 ∧ nestedEval F p.1 p.2 = 0} with hC
  set g : (Fin d → ℂ) × ℂ → ℂ := fun p => v p * p.2 ^ k with hgDef2
  have hg : ContinuousOn g C := hWitness.mul (continuous_snd.pow k).continuousOn
  set n := F.natDegree with hn
  set R₀ := chartFiberRoots F s₀ with hR₀
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  have hEtaPos : 0 < η / (n + 1) := by positivity
  have h1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
  have h2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ a ∈ R₀, ∀ p ∈ C,
      dist p (s₀, a) < ε → dist (g p) (g (s₀, a)) < η / (n + 1) := by
    refine (Filter.eventually_all_finset R₀).2 fun a ha => ?_
    have hMemC : (s₀, a) ∈ C := ⟨hs₀, (mem_chartFiberRoots_iff hF s₀ a).1 ha⟩
    obtain ⟨δ, hδ, hDeltaBall⟩ := Metric.continuousWithinAt_iff.1 (hg _ hMemC) _ hEtaPos
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hδ)] with ε hε p hp hpd
    exact hDeltaBall hp (hpd.trans hε)
  have h3 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ a ∈ R₀, ∀ b ∈ R₀,
      a ≠ b → 2 * ε < ‖a - b‖ := by
    refine (Filter.eventually_all_finset R₀).2 fun a _ => ?_
    refine (Filter.eventually_all_finset R₀).2 fun b _ => ?_
    by_cases hab : a = b
    · exact Filter.Eventually.of_forall fun _ h => absurd hab h
    · have hpos : 0 < ‖a - b‖ / 2 := half_pos (norm_pos_iff.2 (sub_ne_zero.2 hab))
      filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hpos)] with ε hε _
      linarith
  obtain ⟨ε, hε0, hEpsSecond, hEpsThird⟩ := (h1.and (h2.and h3)).exists
  have hEvalSmall : ∀ a ∈ R₀, ∀ᶠ s in nhds s₀, ‖nestedEval F s a‖ < ε ^ n := by
    intro a ha
    have hcont : Continuous fun s => nestedEval F s a :=
      (continuous_chartPairEval2 F).comp (continuous_id.prodMk continuous_const)
    have h0 : ‖nestedEval F s₀ a‖ < ε ^ n := by
      rw [(mem_chartFiberRoots_iff hF s₀ a).1 ha, norm_zero]
      exact pow_pos hε0 n
    exact (hcont.norm.tendsto s₀).eventually (eventually_lt_nhds h0)
  filter_upwards [hU.mem_nhds hs₀, Metric.ball_mem_nhds s₀ hε0,
    (Filter.eventually_all_finset R₀).2 hEvalSmall] with s hs hsBall hsn
  have hSepS := hsep s hs
  have hSepBase := hsep s₀ hs₀
  choose! τ hRatio12 hTauSpec4 using fun a (ha : a ∈ R₀) =>
    exists_root_near_of_small_eval2 hF hSepS hε0.le (hsn a ha)
  have hinj : ∀ a ∈ R₀, ∀ b ∈ R₀, τ a = τ b → a = b := by
    intro a ha b hb hab
    by_contra hNonzero
    have hlt := hEpsThird a ha b hb hNonzero
    have : ‖a - b‖ < 2 * ε := by
      calc ‖a - b‖ = ‖(a - τ a) - (b - τ b)‖ := by rw [hab]; congr 1; ring
        _ ≤ ‖a - τ a‖ + ‖b - τ b‖ := norm_sub_le _ _
        _ < 2 * ε := by linarith [hTauSpec4 a ha, hTauSpec4 b hb]
    linarith
  have himage : R₀.image τ = chartFiberRoots F s := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hr
      exact hRatio12 a ha
    · rw [Finset.card_image_of_injOn (fun a ha b hb h => hinj a ha b hb h),
        card_chartFiberRoots hF hSepS, hR₀, card_chartFiberRoots hF hSepBase]
  have hsum : chartFiberMoment F v k s = ∑ a ∈ R₀, g (s, τ a) := by
    rw [chartFiberMoment, ← himage, Finset.sum_image hinj]
  have hSumAtBase : chartFiberMoment F v k s₀ = ∑ a ∈ R₀, g (s₀, a) := rfl
  have hTermClose : ∀ a ∈ R₀, ‖g (s, τ a) - g (s₀, a)‖ ≤ η / (n + 1) := by
    intro a ha
    rw [← dist_eq_norm]
    have hMemCTau : (s, τ a) ∈ C := ⟨hs, (mem_chartFiberRoots_iff hF s (τ a)).1 (hRatio12 a ha)⟩
    refine (hEpsSecond a ha (s, τ a) hMemCTau ?_).le
    rw [Prod.dist_eq]
    refine max_lt (Metric.mem_ball.1 hsBall) ?_
    rw [dist_eq_norm, ← norm_neg, neg_sub]
    exact hTauSpec4 a ha
  rw [dist_eq_norm, hsum, hSumAtBase, ← Finset.sum_sub_distrib]
  calc ‖∑ a ∈ R₀, (g (s, τ a) - g (s₀, a))‖ ≤ ∑ a ∈ R₀, ‖g (s, τ a) - g (s₀, a)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _a ∈ R₀, η / (n + 1) := Finset.sum_le_sum hTermClose
    _ = n * (η / (n + 1)) := by
        rw [Finset.sum_const, hR₀, card_chartFiberRoots hF hSepBase, nsmul_eq_mul]
    _ < η := by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith

private def evalOnPrincipalOpen (D : MvPolynomial (Fin d) ℂ) :
    MvPolynomial (Fin d) ℂ →+* ({s : Fin d → ℂ // eval s D ≠ 0} → ℂ) :=
  RingHom.pi fun s => MvPolynomial.eval s.1

private theorem evalOnPrincipalOpen_eval_apply {D : MvPolynomial (Fin d) ℂ}
    (P : Polynomial (MvPolynomial (Fin d) ℂ)) (x : {s : Fin d → ℂ // eval s D ≠ 0} → ℂ)
    (s : {s : Fin d → ℂ // eval s D ≠ 0}) :
    P.eval₂ (evalOnPrincipalOpen D) x s = (P.map (MvPolynomial.eval s.1)).eval (x s) := by
  rw [Polynomial.eval_map]
  change Pi.evalRingHom (fun _ => ℂ) s (P.eval₂ (evalOnPrincipalOpen D) x) = _
  rw [Polynomial.hom_eval₂]
  have h : (Pi.evalRingHom (fun _ => ℂ) s).comp (evalOnPrincipalOpen D) = MvPolynomial.eval s.1 :=
    RingHom.ext fun _ => rfl
  rw [h]
  rfl

private theorem exists_monic_annihilating_moment {F : Polynomial (MvPolynomial (Fin d) ℂ)}
    {D : MvPolynomial (Fin d) ℂ} (hF : F.Monic)
    (hsep : ∀ s : Fin d → ℂ, eval s D ≠ 0 → (F.map (MvPolynomial.eval s)).Separable)
    {Q : Polynomial (Polynomial (MvPolynomial (Fin d) ℂ))} {v : (Fin d → ℂ) × ℂ → ℂ}
    (hQ : Q.Monic)
    (hEvalZero44 : ∀ p : (Fin d → ℂ) × ℂ, eval p.1 D ≠ 0 → nestedEval F p.1 p.2 = 0 →
      (Q.map (Polynomial.eval₂RingHom (MvPolynomial.eval p.1) p.2)).eval (v p) = 0)
    (k : ℕ) : ∃ P : Polynomial (MvPolynomial (Fin d) ℂ), P.Monic ∧
      ∀ s : Fin d → ℂ, eval s D ≠ 0 →
        (P.map (MvPolynomial.eval s)).eval (chartFiberMoment F v k s) = 0 := by
  let U := {s : Fin d → ℂ // eval s D ≠ 0}
  let _ : Algebra (MvPolynomial (Fin d) ℂ) (U → ℂ) := (evalOnPrincipalOpen D).toAlgebra
  have halg : algebraMap (MvPolynomial (Fin d) ℂ) (U → ℂ) = evalOnPrincipalOpen D := rfl
  let σ : ∀ s : U, Fin F.natDegree ≃ chartFiberRoots F s.1 := fun s =>
    (Finset.equivFinOfCardEq (card_chartFiberRoots hF (hsep s.1 s.2))).symm
  let Y : Fin F.natDegree → U → ℂ := fun i s => (σ s i : ℂ)
  let W : Fin F.natDegree → U → ℂ := fun i s => v (s.1, Y i s)
  have hEvalZero13 : ∀ i s, nestedEval F s.1 (Y i s) = 0 := fun i s =>
    (mem_chartFiberRoots_iff hF _ _).1 (σ s i).2
  have hY : ∀ i, IsIntegral (MvPolynomial (Fin d) ℂ) (Y i) := fun i =>
    ⟨F, hF, funext fun s => by
      rw [halg, evalOnPrincipalOpen_eval_apply]
      exact hEvalZero13 i s⟩
  have hW : ∀ i, IsIntegral (MvPolynomial (Fin d) ℂ) (W i) := by
    intro i
    let S := integralClosure (MvPolynomial (Fin d) ℂ) (U → ℂ)
    let φ : Polynomial (MvPolynomial (Fin d) ℂ) →+* S :=
      (Polynomial.aeval (⟨Y i, (mem_integralClosure_iff _ _).2 (hY i)⟩ : S)).toRingHom
    refine isIntegral_trans (A := S) _ ⟨Q.map φ, hQ.map φ, funext fun s => ?_⟩
    rw [Polynomial.eval₂_map]
    change Pi.evalRingHom (fun _ => ℂ) s (Q.eval₂ ((algebraMap S (U → ℂ)).comp φ) (W i)) = 0
    rw [Polynomial.hom_eval₂]
    have hφ : (Pi.evalRingHom (fun _ : U => ℂ) s).comp ((algebraMap S (U → ℂ)).comp φ) =
        Polynomial.eval₂RingHom (MvPolynomial.eval s.1) (Y i s) := by
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · simp only [RingHom.comp_apply, φ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          Polynomial.aeval_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        rfl
      · simp [φ]
    rw [hφ]
    have h := hEvalZero44 (s.1, Y i s) s.2 (hEvalZero13 i s)
    rwa [Polynomial.eval_map] at h
  have hE : (fun s : U => chartFiberMoment F v k s.1) = ∑ i, W i * Y i ^ k := by
    funext s
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply]
    rw [chartFiberMoment, ← Finset.sum_coe_sort (chartFiberRoots F s.1)]
    exact ((σ s).sum_comp (fun r : chartFiberRoots F s.1 => v (s.1, r) * (r : ℂ) ^ k)).symm
  have hIsIntegral : IsIntegral (MvPolynomial (Fin d) ℂ) (fun s : U => chartFiberMoment F v k s.1) := by
    rw [hE, ← mem_integralClosure_iff]
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _
      ((mem_integralClosure_iff _ _).2 (hW i))
      (Subalgebra.pow_mem _ ((mem_integralClosure_iff _ _).2 (hY i)) k)
  obtain ⟨P, hPProp, hP⟩ := hIsIntegral
  refine ⟨P, hPProp, fun s hs => ?_⟩
  have h := congrFun hP ⟨s, hs⟩
  rw [halg, evalOnPrincipalOpen_eval_apply] at h
  exact h

private theorem exists_bezout_derivative {F : Polynomial (MvPolynomial (Fin d) ℂ)} (hF : F.Monic)
    (hirr : Irreducible F) :
    ∃ (H K : Polynomial (MvPolynomial (Fin d) ℂ)) (B : MvPolynomial (Fin d) ℂ), B ≠ 0 ∧
      H * Polynomial.derivative F + K * F = Polynomial.C B := by
  let L := FractionRing (MvPolynomial (Fin d) ℂ)
  have hIrred10 : Irreducible (F.map (algebraMap (MvPolynomial (Fin d) ℂ) L)) :=
    (hF.irreducible_iff_irreducible_map_fraction_map).1 hirr
  obtain ⟨a, b, hab⟩ := hIrred10.separable
  obtain ⟨α, hα, ha⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors (MvPolynomial (Fin d) ℂ)) a
  obtain ⟨β, hβ, hb⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors (MvPolynomial (Fin d) ℂ)) b
  refine ⟨Polynomial.C α *
      IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial (Fin d) ℂ)) b,
    Polynomial.C β *
      IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial (Fin d) ℂ)) a, α * β,
    mul_ne_zero (nonZeroDivisors.ne_zero hα) (nonZeroDivisors.ne_zero hβ), ?_⟩
  apply Polynomial.map_injective (algebraMap (MvPolynomial (Fin d) ℂ) L)
    (IsFractionRing.injective (MvPolynomial (Fin d) ℂ) L)
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at ha hb
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ha, hb,
    ← Polynomial.derivative_map, map_mul]
  linear_combination (Polynomial.C (algebraMap _ L α) * Polynomial.C (algebraMap _ L β)) * hab

private def hornerQuotient (F : Polynomial (MvPolynomial (Fin d) ℂ)) (k : ℕ) :
    Polynomial (MvPolynomial (Fin d) ℂ) :=
  ∑ j ∈ range (F.natDegree + 1),
    if k < j then Polynomial.C (F.coeff j) * Polynomial.X ^ (j - 1 - k) else 0

private theorem chartPairEval_mul (P R : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y : ℂ) : nestedEval (P * R) s y = nestedEval P s y * nestedEval R s y := by
  simp [nestedEval]

private theorem chartPairEval_add (P R : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y : ℂ) : nestedEval (P + R) s y = nestedEval P s y + nestedEval R s y := by
  simp [nestedEval]

private theorem chartPairEval_C (c : MvPolynomial (Fin d) ℂ) (s : Fin d → ℂ) (y : ℂ) :
    nestedEval (Polynomial.C c) s y = eval s c := by
  simp [nestedEval]

private theorem chartPairEval_sum (t : Finset ℕ) (P : ℕ → Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y : ℂ) : nestedEval (∑ k ∈ t, P k) s y = ∑ k ∈ t, nestedEval (P k) s y := by
  simp only [nestedEval, Polynomial.eval_map, Polynomial.eval₂_finsetSum]

private theorem chartPairEval_minpolyDivCoeff (F : Polynomial (MvPolynomial (Fin d) ℂ)) (k : ℕ)
    (s : Fin d → ℂ) (y : ℂ) : nestedEval (hornerQuotient F k) s y =
      ∑ j ∈ range (F.natDegree + 1),
        if k < j then eval s (F.coeff j) * y ^ (j - 1 - k) else 0 := by
  rw [hornerQuotient, chartPairEval_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [chartPairEval_mul, chartPairEval_C]
    simp [nestedEval]
  · simp [nestedEval]

private theorem sum_moments_eq_value_mul_derivative {F : Polynomial (MvPolynomial (Fin d) ℂ)}
    (hF : F.Monic) {s : Fin d → ℂ} (v : (Fin d → ℂ) × ℂ → ℂ) {y : ℂ}
    (hy : y ∈ chartFiberRoots F s) :
    ∑ k ∈ range F.natDegree, chartFiberMoment F v k s * nestedEval (hornerQuotient F k) s y =
      v (s, y) * nestedEval (Polynomial.derivative F) s y := by
  set n := F.natDegree
  let cross : ℂ → ℂ := fun r => ∑ j ∈ range (n + 1),
    eval s (F.coeff j) * ∑ i ∈ range j, r ^ i * y ^ (j - 1 - i)
  have hCrossExpand : ∀ r, ∑ k ∈ range n, r ^ k * nestedEval (hornerQuotient F k) s y = cross r := by
    intro r
    simp_rw [chartPairEval_minpolyDivCoeff, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hFilterEq : (range n).filter (· < j) = range j := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    simp_rw [mul_ite, mul_zero]
    rw [← Finset.sum_filter, hFilterEq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hmul : ∀ r, cross r * (r - y) = nestedEval F s r - nestedEval F s y := by
    intro r
    rw [chartPairEval_eq_sum_coeff, chartPairEval_eq_sum_coeff, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, Commute.geom_sum₂_mul (Commute.all r y), mul_sub]
  have hCrossDeriv : cross y = nestedEval (Polynomial.derivative F) s y := by
    rw [nestedEval, ← Polynomial.derivative_map,
      Polynomial.derivative_eval, Polynomial.sum_over_range' _ (fun _ => by simp) (n + 1)
        (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [geom_sum₂_self, Polynomial.coeff_map]
    ring
  have hCrossZero : ∀ r ∈ chartFiberRoots F s, r ≠ y → cross r = 0 := by
    intro r hr hNonzero
    have h := hmul r
    rw [(mem_chartFiberRoots_iff hF s r).1 hr, (mem_chartFiberRoots_iff hF s y).1 hy, sub_zero] at h
    exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hNonzero)
  calc ∑ k ∈ range n, chartFiberMoment F v k s * nestedEval (hornerQuotient F k) s y
      = ∑ r ∈ chartFiberRoots F s, v (s, r) *
          ∑ k ∈ range n, r ^ k * nestedEval (hornerQuotient F k) s y := by
        simp_rw [chartFiberMoment, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ r ∈ chartFiberRoots F s, v (s, r) * cross r := by simp_rw [hCrossExpand]
    _ = v (s, y) * cross y := Finset.sum_eq_single_of_mem y hy fun r hr hNonzero => by
        rw [hCrossZero r hr hNonzero, mul_zero]
    _ = v (s, y) * nestedEval (Polynomial.derivative F) s y := by rw [hCrossDeriv]

theorem chart_reduction_via_fiber_moments : polynomialToBranchImplication := by
  intro hbase d F D hF hirr hD hsep Q v hQ hEvalZero44 hWitness
  obtain ⟨H, K, B, hB, hHK⟩ := exists_bezout_derivative hF hirr
  have hc : ∀ k, ∃ c : MvPolynomial (Fin d) ℂ,
      ∀ s : Fin d → ℂ, eval s D ≠ 0 → chartFiberMoment F v k s = eval s c := by
    intro k
    obtain ⟨P, hP, hPEval⟩ := exists_monic_annihilating_moment hF hsep hQ hEvalZero44 k
    exact hbase d D P (chartFiberMoment F v k) hD hP hPEval (continuousOn_chartFiberMoment hF hsep hWitness k)
  choose c hc using hc
  refine ⟨B, H * ∑ k ∈ range F.natDegree, Polynomial.C (c k) * hornerQuotient F k, hB, ?_⟩
  rintro ⟨s, y⟩ hs hy
  dsimp only at hs hy ⊢
  have key := sum_moments_eq_value_mul_derivative hF v ((mem_chartFiberRoots_iff hF s y).2 hy)
  have h1 := congrArg (fun P => nestedEval P s y) hHK
  simp only [chartPairEval_add, chartPairEval_mul, chartPairEval_C, hy, mul_zero, add_zero] at h1
  rw [← h1, chartPairEval_mul, chartPairEval_sum, mul_assoc, mul_comm (nestedEval _ s y) (v (s, y)), ← key]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [chartPairEval_mul, chartPairEval_C, hc k s hs]

end ArithmeticCore.AbelianHeights2
