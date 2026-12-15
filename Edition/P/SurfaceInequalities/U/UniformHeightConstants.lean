/- Reading edition
Produces a uniform constant bounding heights of Wronskian data over extension fields, and
assembles the Wronskian height compatibility interface from finite orbit and box estimate
inputs.
-/

import P.SurfaceInequalities.E.EvaluationDeterminantBasisChange
import P.SurfaceInequalities.U.UltraproductTransferInterface

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded

open Module ValuedFunctionFields NumberField Coordinates4 TangentFrame HodgeIndexProperty Diophantine
open scoped Classical

theorem log_le_of_mul_le {a d x c : ℝ} (ha : 0 < a) (hd : 0 < d) (hx : 0 < x) (h : a * d * x ≤ c) :
    Real.log a ≤ Real.log c - Real.log d + -Real.log x := by
  have := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) hx.ne', Real.log_mul ha.ne' hd.ne'] at this
  linarith

theorem exists_uniform_height_constant (G : HodgeIndexProperty.ArithmeticPrerequisites) (fn : MassImpliesTraceIntegralBound) (gb : PlaceNormalizedBasesExist) (N₀ N m r : ℕ) (hN : m * N₀ ^ 2 + N₀ ≤ N)
    (hm : 0 < m) : ∃ A : ℝ, ForallCurveData fun F K _ _ _ _ _ _ P => ∀ (X : Frame Qbar K) (s : ℕ) (b : Fin s → Qbar) (V : ℝ),
      SectionPairData P X b N₀ → finrank Qbar (X.R m 0) = r → ExtendedGridPoint X b N m V → ForallNumberField fun E _ _ _ =>
        ∀ (C : SmoothCurveData E) (j : C.field →+* K), IsGeneratingCurveEmbedding C j → (∀ y, P.IsDefinedOver F y → y ∈ Set.range j) →
          VolumeBoundedBy E (Set.range j) X m (finrank ℚ E * (V + A)) := by
  obtain ⟨c, pl, ch, dl⟩ : _ ∧ _ ∧ _ ∧ _ := ⟨G.saturated_of_lift_base, G.place, G.valuationData3, G.branchEstimate⟩
  obtain ⟨A, hA, hinf⟩ := ch.inf N₀ (m * 2) (by omega)
  set k : ℕ := N₀ ^ 2 * m + 1 with hk
  refine ⟨Real.log r.factorial + r * (A + k * Real.log N₀.factorial), ?_⟩
  rintro F K _ _ _ _ _ _ n P X s b V hP hr ⟨r₀, f₀, Z, i₀, s₀, hV⟩ E _ _ _ C j hj hDim16 r₁ f γ γ' hf
  obtain rfl : r = r₀ := by rw [← hr, ← s₀, finrank_span_eq_card i₀, Fintype.card_fin]
  obtain rfl : r = r₁ := by rw [← hr, ← hf.basis.2, finrank_span_eq_card hf.basis.1, Fintype.card_fin]
  have hmem : ∀ i, f i ∈ X.R m 0 := fun i => hf.basis.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have m₀ : ∀ i, f₀ i ∈ X.R m 0 := fun i => s₀ ▸ Submodule.subset_span ⟨i, rfl⟩
  have hsum : ∀ a : Fin r → Qbar, ∑ i, a i • f i ∈ X.R m 0 := fun a =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem i)
  choose M hM using fun i => (Submodule.mem_span_range_iff_exists_fun Qbar).1 (s₀ ▸ hmem i)
  set D := (Matrix.of M).det with hScoreEq
  have hD : D ≠ 0 := fun e => by
    obtain ⟨a, h0, ha⟩ := Matrix.exists_vecMul_eq_zero_iff.2 e
    refine h0 (funext (Fintype.linearIndependent_iff.1 hf.basis.1 a ?_))
    simp only [← hM, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [← Finset.sum_smul, show ∑ i, a i * M i l = 0 from congrFun ha l, zero_smul]
  have pd : ∀ (v : AbsoluteValue Qbar ℝ) (Q : Fin r → Place5 Qbar K), (∀ j, (Q j).OrderAtLeast3 0 X.x) →
      weightedEvaluationDet v X b m f Q = v D * weightedEvaluationDet v X b m f₀ Q := fun v Q hQ => by
    rw [← weighted_eval_det_change_basis c ch.eq hP.branch v hm m₀ _ hQ]
    exact congrArg (weightedEvaluationDet v X b m · Q) (funext fun i => (hM i).symm)
  obtain ⟨Z', hZ'⟩ := gb N₀ N m K X s b hP.branch hP.le hN hm r f₀ i₀ m₀
  obtain ⟨E', _, _, _, hE, hEProp⟩ := (pl.plain E).2.1 (insert D (Z ∪ Z'))
  obtain ⟨T, hT⟩ := pl.ext E'
  obtain ⟨B⟩ := pl.below E E' T hE
  obtain ⟨g1, g2⟩ := hZ' E' fun a ha => hEProp a (by simp [ha])
  have gp : ∀ (v : AbsoluteValue E' ℝ) (v' : AbsoluteValue Qbar ℝ), (∀ a, v' (up a) = v a) →
      0 < evaluationDetSup v' X b N m f₀ := fun v v' h => by
    obtain ⟨δ, hδ⟩ := g2 v
    exact pos_of_mul_pos_right (one_pos.trans_eq (hδ v' h).1.symm) (v.nonneg _)
  have hLogDetLe : ∀ v, Real.log (B.inf v (γ (B.inf v)).det) ≤ Real.log r.factorial + r * A - Real.log (T.inf v D) +
      -Real.log (evaluationDetSup (T.inf v) X b N m f₀) := by
    intro v
    obtain ⟨σ, hσ⟩ := hT.inf v
    have h := fun Q hQ => (dl K X s b hP.branch (T.inf v) m r f (Matrix.of fun i j => up (γ (B.inf v) i j)) (Real.exp A)
      hm (Real.exp_pos _).le hmem ?_ Q hQ).1
    · have hp := InfinitePlace.pos_iff (w := B.inf v).2 (hf.inf (B.inf v)).1
      have h' := log_le_of_mul_le hp ((T.inf v).pos hD) (gp v.1 _ (T.inf_eq v)) (evaluation_det_sup_le (by positivity) (by positivity)
        fun Q hQ => (h Q hQ).trans_eq' (by rw [det_map_up, B.inf_eq, pd _ Q hQ, mul_assoc]))
      rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp] at h'
    intro i y hy ρ hρ hb
    simp only [Matrix.of_apply]
    set φ := ∑ j, up (γ (B.inf v) i j) • f j with hφ
    have h1 : φ ∈ Set.range j := by
      choose g hg using hf.mem
      refine ⟨∑ l, algebraMap E _ (γ (B.inf v) i l) * g l, ?_⟩
      simp only [map_sum, map_mul, hj.1, hg, hφ, Algebra.smul_def]
    have h2 := (fn E K C j hj F n P X σ m hDim16 hP.rat φ h1
      ((hf.inf _).2 i σ fun a => by rw [← hσ, B.inf_eq])).2 hm
    have h3 := hinf F K n P X X s b σ hP _ ((ch.form K X).2.1 m 2 φ (hsum _)) h2 y hy ρ hρ fun l => hσ _ ▸ hb l
    have h4 : y.OrderAtLeast3 0 φ := (ch.eq K X s b hP.branch m φ (hsum _) y hy fun ⟨l, hl⟩ => by
      have := hb l
      rw [hl, sub_self, map_zero] at this
      exact absurd hρ this.not_gt).1
    rw [X.hD, one_pow, mul_one, sq, y.val_mul50 c.existence3 c.dualSpan c.valZero c.valMul h4 h4, map_mul, norm_mul,
      ← hσ, pow_mul] at h3
    have h5 : 1 ≤ Real.exp A := Real.one_le_exp hA
    have hNonneg : 0 ≤ T.inf v (y.val φ) * ρ ^ m := by positivity
    nlinarith
  have hFinLogLe : ∀ v, B.t v * Real.log (B.fin v (γ' (B.fin v)).det) ≤ -(r * k * Real.log (v (N₀.factorial : ℕ))) -
      Real.log (T.fin v D) + -Real.log (evaluationDetSup (T.fin v) X b N m f₀) := by
    intro v
    have h0 : 0 < T.fin v (N₀.factorial : ℕ) := (T.fin v).pos (Nat.cast_ne_zero.2 N₀.factorial_ne_zero)
    have hWitness : T.fin v (N₀.factorial : ℕ) = v (N₀.factorial : ℕ) := by
      rw [← T.finPow, up, map_natCast (algebraMap E' Qbar)]
    obtain ⟨v', h1, h2⟩ := pl.root E (T.fin v) (B.fin v) ⟨hT.fin v, B.t v, one_pos.trans_le (B.pos v), B.finPow v⟩
    have h := fun Q hQ => (dl K X s b hP.branch (T.fin v) m r f (Matrix.of fun i j => up (γ' (B.fin v) i j))
      (T.fin v (N₀.factorial : ℕ) ^ k)⁻¹ hm (by positivity) hmem ?_ Q hQ).2 (hT.fin v)
    · have hp := FinitePlace.pos_iff (w := B.fin v).2 (hf.fin (B.fin v)).1
      have h' := log_le_of_mul_le (Real.rpow_pos_of_pos hp (B.t v)) ((T.fin v).pos hD) (gp v.1 _ (T.finPow v))
        (evaluation_det_sup_le (by positivity) (by positivity)
          fun Q hQ => (h Q hQ).trans_eq' (by rw [det_map_up, B.finPow, pd _ Q hQ, mul_assoc]))
      rwa [Real.log_rpow hp, Real.log_pow, Real.log_inv, Real.log_pow, hWitness, mul_neg, ← mul_assoc] at h'
    intro i y hy ρ hρ hb
    have h3 := ch.fin K X s b hP.branch (T.fin v) N₀ m (hT.fin v) (le_self_add.trans hP.le) _
      (hsum fun l => up (γ' (B.fin v) i l)) (fun V hV => by
        obtain ⟨a, ha, u, -, hu⟩ := (hf.fin _).2 i v' V h1 fun a => (hV a).trans (h2 a).symm
        exact ⟨a, ha, u, hu⟩) y hy ρ hρ hb
    rw [← one_div, le_div_iff₀' (by positivity)]
    exact h3
  obtain ⟨D', hD'⟩ := hEProp D (Finset.mem_insert_self _ _)
  have s1 := (pl.sum E' T Unit (fun _ => D) fun _ => ⟨D', hD'⟩).1 fun e => hD (congrFun e ())
  simp only [ciSup_const] at s1
  have s1' : 0 ≤ finrank ℚ E' * absoluteLogHeight2 fun _ : Unit => D := by
    rw [← hD', ← pl.rel E' Unit fun _ => D']
    exact Height.logHeight_nonneg _
  have s2 : (Function.support fun v => -Real.log (evaluationDetSup (T.fin v) X b N m f₀)).Finite :=
    (g1 T).subset fun l hl e => hl (by simp only [e, Real.log_one, neg_zero])
  have hPlain := (pl.plain E').2.2.2.2 _ N₀.factorial_ne_zero
  have u1 : (Function.support fun l : FinitePlace E => Real.log (l (γ' l).det)).Finite :=
    hf.unit.subset fun l hl e => hl (by simp only [e, Real.log_one])
  have hSuppFinite : (Function.support fun v => B.t v * Real.log (B.fin v (γ' (B.fin v)).det)).Finite :=
    (u1.biUnion fun l _ => B.fibre l).subset fun v hWitness =>
      Set.mem_biUnion (x := B.fin v) (right_ne_zero_of_mul hWitness) rfl
  obtain ⟨S, hS⟩ := (((hSuppFinite.union s1.1).union hPlain.1).union s2).exists_finset_coe
  have e1 := B.sumMultFormula fun l => Real.log (l (γ l).det)
  have e2 := B.finsum_fibre_eq_finrank_mul _ u1
  have hS1 := s1.2
  have hS2 := hPlain.2
  have hV2 := hV E' T fun a ha => hEProp a (by simp [ha])
  rw [finsum_eq_sum_of_support_subset (s := S) _ (hS ▸ fun _ h => Or.inl (Or.inl (Or.inl h)))] at e2
  rw [Ext.total_layout_size_le, finsum_eq_sum_of_support_subset (s := S) _ (hS ▸ fun _ h => Or.inl (Or.inl (Or.inr h)))] at hS1
  rw [finsum_eq_sum_of_support_subset (s := S) _ (hS ▸ fun _ h => Or.inl (Or.inr h))] at hS2
  rw [Ext.total_layout_size_le, finsum_eq_sum_of_support_subset (s := S) _ (hS ▸ fun _ h => Or.inr h)] at hV2
  have hSumInf := Finset.sum_le_sum (s := Finset.univ) fun v _ => mul_le_mul_of_nonneg_left (hLogDetLe v) (Nat.cast_nonneg v.mult)
  have hSumFin := Finset.sum_le_sum (s := S) fun v _ => hFinLogLe v
  have hMultSum : ∑ v : InfinitePlace E', (v.mult : ℝ) = finrank ℚ E' := by exact_mod_cast InfinitePlace.sum_mult_eq
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hMultSum] at hSumInf
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, hS2] at hSumFin
  have p1 : (0 : ℝ) < finrank ℚ E' := Nat.cast_pos.2 finrank_pos
  refine le_of_mul_le_mul_left ?_ p1
  rw [TangentFrame.determinantNorm, mul_add, ← e1, ← e2, ← mul_add, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  linarith

theorem wronskian_height_compatibility_proof (G : HodgeIndexProperty.ArithmeticPrerequisites) (sp : HasBoundedFibers.BoxEstimates) : boundCondition := by
  intro N₀ N w g ε hε hN hw hg
  have tr := branch_taylor_bound_step_holds G.saturated_of_lift_base G.val G.valuationData3.eq progression_interpolation_holds
  have gb := place_normalization_step_holds G.saturated_of_lift_base G.valuationData3.eq (grid_point_count_holds G.saturated_of_lift_base G.val) det_normalization_step_holds
  have lo := valuation_gradient_step_holds G.place (nonarch_integrality_step_holds G.val G.valuation2 tr)
    (archimedean_mass_step_holds G.val (archimedean_pointwise_step_holds G.val tr (taylor_vanishing_at_branch_holds G.saturated_of_lift_base G.val) complex_polynomial_pointwise_holds) uniform_parameters_step_holds) finite_field_model_step_holds (branch_separation_step_holds G.place) gb
  have hInputs := embedding_sum_eq_of_restriction G.scheme_inputs_hold
  have hAssembly := curve_bound_iff_frame_bound G.saturated_of_lift_base G.place G.scheme_inputs_hold G.schemeData2 G.isGalois2 G.varietyData G.varietyBounds G.valuationExtension G.schemeExtension hInputs
  have ex := curve_field_embedding_after_base_change G.scheme_inputs_hold G.place
  obtain ⟨A, hA⟩ := lo N₀ N w (if w = 1 then g else dim g w) ε hε hN hw
  obtain ⟨A', hA'⟩ := exists_uniform_height_constant G (frame_estimates_of_mass_le_one G.saturated_of_lift_base G.scheme_inputs_hold G.schemeData2 G.schemeComparison hInputs) gb N₀ N w
    (if w = 1 then g else dim g w) hN hw
  refine ⟨max A A', fun F K _ _ _ _ _ _ C j hj n P X s b V hgen hDim16 hP hV => ?_⟩
  have hr : finrank Qbar (X.R w 0) = if w = 1 then g else dim g w := by
    subst hgen
    split_ifs with h
    exacts [(sp.dim Qbar K X w hg).2.1 h, (sp.dim Qbar K X w hg).2.2 (by omega)]
  have mul : ∀ (E : Type) [Field E] [NumberField E] [Algebra F E], (finrank ℚ E : ℝ) = finrank F E * finrank ℚ F :=
    fun E _ _ _ => by exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm.trans (mul_comm _ _)
  refine ⟨fun E _ _ _ C' p hp => ?_, fun h hh => ?_⟩
  · have : Algebra.IsAlgebraic ℚ E := NumberField.isAlgebraic E
    have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
    let φ : E →ₐ[F] Qbar := IsAlgClosed.lift
    let _ : Algebra E Qbar := φ.toRingHom.toAlgebra
    obtain ⟨j', hj', hRadiusEstimate⟩ := ex F K C j hj n P hDim16 E C' p (fun a => φ.commutes a) hp
    have hF : ∀ y, P.IsDefinedOver F y → y ∈ Set.range j' := fun y hy => (hRadiusEstimate y).1 fun γ _ => hy γ fun a => γ.commutes a
    refine (hAssembly E K C' j' hj' X w _ (hF _ hP.rat) hw).2 fun r f γ γ' hf =>
      (hA' F K n P X s b V hP hr hV E C' j' hj' hF r f γ γ' hf).trans ?_
    rw [← mul_assoc, ← mul E]
    exact mul_le_mul_of_nonneg_left (by linarith [le_max_right A A']) (Nat.cast_nonneg _)
  obtain ⟨r, f, Z, hf, hrSpan, hV⟩ := hV
  obtain rfl : r = if w = 1 then g else dim g w := by rw [← hr, ← hrSpan, finrank_span_eq_card hf, Fintype.card_fin]
  obtain ⟨Z', hZ'⟩ := hA F K n P X s b f hP hf hrSpan
  obtain ⟨E, _, _, _, hFE, hEPlace⟩ := (G.place.plain F).2.1 (Z ∪ Z')
  obtain ⟨T, -⟩ := G.place.ext E
  obtain ⟨γ, γ', hGamma, hGammaPrime⟩ := hZ' E hFE (fun a ha => hEPlace a (by simp [ha])) T
  let _ : Algebra F E := (frame_height_bounds_holds2.inclusionHom3 hFE).toAlgebra
  obtain ⟨⟨C', p, hp⟩, -⟩ := G.change F E C
  obtain ⟨j', hj', hRadiusEstimate⟩ := ex F K C j hj n P hDim16 E C' p (frame_height_bounds_holds2.up_fieldEmbedding_eq hFE) hp
  rw [show {y | P.IsDefinedOver E y} = Set.range j' from Set.ext hRadiusEstimate] at hGamma
  have hle := (hAssembly E K C' j' hj' X w _ ((hRadiusEstimate _).1 fun γ _ => hP.rat γ fun a => γ.commutes a) hw).1 (hh E C' p hp)
    _ f γ γ' hGamma
  have hm := mul_le_mul_of_nonneg_left (le_max_left A A') (Nat.cast_nonneg (α := ℝ) (finrank ℚ E))
  rw [hV E T fun a ha => hEPlace a (by simp [ha])] at hGammaPrime
  rw [mul E] at hGammaPrime hm
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < finrank F E by exact_mod_cast Module.finrank_pos)
  linarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded
