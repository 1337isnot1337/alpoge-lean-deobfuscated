/- Reading edition
Relates shifted theta values to level-indexed theta vectors, shows the theta vector map is
a C¹ immersion transverse to scaling, and deduces points satisfying all vanishing
relations are scalar multiples of theta vectors.
-/

import P.MixedShimura.S.ShiftedThetaSeriesAndStripParameter
import P.Siegel.T.ThetaEmbeddingLevelStructure
import P.AbelianHeights.T.ThetaCharacteristicAveraging
import P.AbelianHeights.W.WeightedThetaCosetTailEstimates
import P.AbelianHeights.G.GaussianThetaSumBounds
import P.AbelianHeights.D.DerivedThetaCharacteristicShifts

set_option autoImplicit false

noncomputable section
namespace MixedShimura2.B
open ArithmeticCore.AbelianHeights2 Matrix Complex MvPolynomial Siegel2
open Siegel2.Relations2 (selectCoordinateBlock logDeriv2 toScaledCoord)

variable {g M : ℕ}

theorem shiftedTheta_eq_weighted (τ : CoordinateFamily g) (x : SymplecticIndex g → ℝ) (z : Fin g → ℂ) :
    shiftedTeich τ x z = ex (finiteness_statement_holds x ⬝ᵥ pre_finiteness_statement_holds x / 2) * weightedShiftedThetaSum 0 τ (fun j => -x (.inr j)) (pre_finiteness_statement_holds x + z) := by
  rw [shiftedTeich, weightedShiftedThetaSum, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hu : (fun j => (((n j : ℝ) + -x (.inr j) : ℝ) : ℂ)) = intVecToComplex n - finiteness_statement_holds x := by
    funext j; simp [intVecToComplex, finiteness_statement_holds, sub_eq_add_neg]
  rw [multisetMonomial, Multiset.map_zero, Multiset.prod_zero, one_mul, thetaExpTerm, hu, shiftedThetaSummand, ex, ex, ← exp_add]
  congr 1; ring

theorem shiftedTheta_level_eq [NeZero M] (τ : CoordinateFamily g) (c : LayeredIndex g M) (z : Fin g → ℂ) :
    shiftedTeich τ (fun i => ((c i : ℕ) : ℝ) / M) z = logDeriv2 c * thetaSeries M τ z (selectCoordinateBlock c) := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have e : (fun i => -(((c (.inr i) : ℕ) : ℝ) / M)) = fun i => (((selectCoordinateBlock c).1 i : ℕ) : ℝ) / M +
      ((fun i => if (c (.inr i) : ℕ) = 0 then (0 : ℤ) else -1) i : ℤ) := by
    funext i
    show _ = (((-c (.inr i) : Fin M) : ℕ) : ℝ) / M + _
    rcases Relations2.fin_neg_zero_or_add_eq (c (.inr i)) with ⟨h1, h2⟩ | h
    · simp [h1, h2]
    · have h0 : (c (.inr i) : ℕ) ≠ 0 := fun h0 => by have := (-c (.inr i)).2; omega
      have h' : (((-c (.inr i) : Fin M) : ℕ) : ℝ) + (c (.inr i) : ℕ) = M := by exact_mod_cast h
      simp only [if_neg h0]
      push_cast; field_simp
      linear_combination -h'
  rw [shiftedTheta_eq_weighted, e, derivedTheta_char_add_int]
  congr 1
  · rw [logDeriv2]
    congr 1
    simp only [dotProduct, pre_finiteness_statement_holds, finiteness_statement_holds]
    push_cast
    rw [Finset.sum_div, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  · refine tsum_congr fun n => ?_
    have hb : pre_finiteness_statement_holds (fun i => ((c i : ℕ) : ℝ) / M) + z = fun j => z j + (((selectCoordinateBlock c).2 j : ℕ) : ℂ) / M := by
      funext j
      show _ = z j + ((c (.inl j) : ℕ) : ℂ) / M
      simp [pre_finiteness_statement_holds, add_comm]
    rw [hb]
    simp [multisetMonomial, thetaExpTerm]

theorem levelTheta_eq_thetaVector [NeZero M] {τ : CoordinateFamily g} (hτ : τ.IsSymm) (y : SymplecticIndex g → ℝ) :
    toScaledCoord (eval2 M τ y) = ex (-(finiteness_statement_holds y ⬝ᵥ periodMap2 τ y) / 2) • thetaVector M τ (periodMap2 τ y) := by
  ext c
  obtain ⟨i, rfl⟩ := selectCoordinateBlock.surjective c
  refine mul_left_cancel₀ (Relations2.blockVector_ne_zero i) ?_
  rw [Relations2.phase_mul_rescale_apply, eval2, lower_tail_eq_ex_mul hτ, shiftedTheta_level_eq, mul_left_comm]; rfl

theorem thetaVector_immersion (hM : 0 < M) (h2 : 2 ∣ M) {τ : CoordinateFamily g} (hτ : sourceSiegel τ) : ContDiff ℂ 1 (thetaVector M τ) ∧
    ∀ (z : Fin g → ℂ) (s : ℂ) (v : Fin g → ℂ),
      s • thetaVector M τ z + fderiv ℂ (thetaVector M τ) z v = 0 → s = 0 ∧ v = 0 := by
  have hd := fun c => theta_series_differentiable g M τ c hτ
  refine ⟨?_, fun z s v hWitness => ?_⟩
  · obtain ⟨ε, hε, -, hs⟩ := thetaSeries_contDiff_joint g M τ hτ
    refine contDiff_pi.2 fun c => ?_
    have h1 : ContDiff ℂ 1 fun z : Fin g → ℂ => ((0 : SymmetricIndex g → ℂ), z) := by fun_prop
    have := (hs c).comp_contDiff h1 fun z => ⟨Metric.mem_ball_self hε, Set.mem_univ _⟩
    simpa [Function.comp_def, perturbedPeriod, thetaVector] using this
  · have hl := Fintype.linearIndependent_iff.1 (ArithmeticCore.AbelianHeights2.ThetaNonvanishing3.theta_derivatives_linearIndependent g M τ z hM h2 hτ)
      (fun o => o.elim s v) (by
        rw [Fintype.sum_option, ← hWitness]
        congr 1
        ext c
        have e1 : fderiv ℂ (thetaVector M τ) z v c =
            fderiv ℂ (fun w => thetaSeries M τ w c) z v := by
          have := fderiv_pi (𝕜 := ℂ) (x := z) (φ := fun c w => thetaSeries M τ w c) fun c => hd c z
          exact congrFun (congrArg (fun L : (Fin g → ℂ) →L[ℂ] ThetaCharacteristic g M → ℂ => L v) this) c
        have e2 : v = ∑ j, v j • (Pi.single j 1 : Fin g → ℂ) := by
          ext j; simp [Pi.single_apply]
        rw [e1]
        conv_rhs => rw [e2]
        simp)
    exact ⟨hl none, funext fun j => hl (some j)⟩

theorem exists_scalar_thetaVector_of_vanishing (hF : AlgebraicLocusFromLocalCharts) (hM : 0 < M) (h2 : 2 ∣ M) {τ : CoordinateFamily g} (hτ : sourceSiegel τ) (x : ThetaCharacteristic g M → ℂ)
    (hx : x ≠ 0) (h : ∀ k (P : MvPolynomial (ThetaCharacteristic g M) ℂ), P.IsHomogeneous k →
      (∀ z, eval (thetaVector M τ z) P = 0) → eval x P = 0) :
    ∃ (s : ℂ) (z : Fin g → ℂ), x = s • thetaVector M τ z := by
  classical
  obtain ⟨hs, hDecomp24⟩ := thetaVector_immersion hM h2 hτ
  obtain ⟨k, hrel⟩ := Relations2.exists_nontrivial_linear_relation g M hM
  replace hrel := hrel τ hτ
  have hPointwiseEstimate := fun z => ThetaNonvanishing3.theta_values_not_all_zero g M τ z hM h2 hτ
  have hper : ∀ z, ∃ y ∈ Set.Icc (0 : SymplecticIndex g → ℝ) fun _ => 2 * M, ∃ κ : ℂ,
      thetaVector M τ z = κ • thetaVector M τ (periodMap2 τ y) := by
    intro z
    obtain ⟨y, rfl⟩ := stripParam_surjective hτ z
    have hM' : (0 : ℝ) < 2 * M := by positivity
    let l : SymplecticIndex g → ℤ := fun i => ⌊y i / (2 * M)⌋
    refine ⟨fun i => y i - l i * (2 * M), ⟨fun i => Int.sub_floor_div_mul_nonneg _ hM',
      fun i => (Int.sub_floor_div_mul_lt _ hM').le⟩, ?_⟩
    have e : periodMap2 τ y = periodMap2 τ (fun i => y i - l i * (2 * M)) + (2 * M : ℂ) • intVecToComplex2 (fun j => l (.inl j)) +
        (2 * M : ℂ) • τ *ᵥ intVecToComplex2 fun j => -l (.inr j) := by
      have e1 : pre_finiteness_statement_holds y = pre_finiteness_statement_holds (fun i => y i - l i * (2 * M)) + (2 * M : ℂ) • intVecToComplex2 fun j => l (.inl j) := by
        funext j; simp [pre_finiteness_statement_holds, intVecToComplex2]; ring
      have e2 : finiteness_statement_holds y = finiteness_statement_holds (fun i => y i - l i * (2 * M)) - (2 * M : ℂ) • intVecToComplex2 fun j => -l (.inr j) := by
        funext j; simp [finiteness_statement_holds, intVecToComplex2]; ring
      rw [periodMap2, periodMap2, e1, e2, mulVec_sub, mulVec_smul]; abel
    exact ⟨_, funext fun c => by
      rw [e, thetaVector, Relations2.thetaSeries_quasiperiodic_tau hM hτ.1, Relations2.thetaSeries_periodic_lattice hM hτ.1]; rfl⟩
  have hContinuousTau : Continuous (periodMap2 τ) := by unfold periodMap2 pre_finiteness_statement_holds finiteness_statement_holds; fun_prop
  generalize thetaVector M τ = φ at *
  have hd : Differentiable ℂ φ := hs.differentiable one_ne_zero
  have hcd : Differentiable ℂ (ConeMap.cone2 φ) := by unfold ConeMap.cone2; fun_prop
  have hRangeClosed : IsClosed (Set.range (ConeMap.cone2 φ)) := by
    haveI : CompactSpace (Set.Icc (0 : SymplecticIndex g → ℝ) fun _ => 2 * M) := isCompact_iff_compactSpace.1 isCompact_Icc
    have hc := hd.continuous
    have := isClosedMap_fst_of_compactSpace (X := ThetaCharacteristic g M → ℂ)
      {p : (ThetaCharacteristic g M → ℂ) × Set.Icc (0 : SymplecticIndex g → ℝ) fun _ => 2 * M |
        ∀ a b, φ (periodMap2 τ p.2) a * p.1 b = φ (periodMap2 τ p.2) b * p.1 a}
      (by simp only [Set.setOf_forall]
          exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq (by fun_prop) (by fun_prop))
    convert this using 1
    ext w
    constructor
    · rintro ⟨⟨s, z⟩, rfl⟩
      obtain ⟨y, hy, κ, e⟩ := hper z
      exact ⟨(_, ⟨y, hy⟩), fun a b => by simp only [ConeMap.cone2, e, Pi.smul_apply, smul_eq_mul]; ring, rfl⟩
    · rintro ⟨⟨w, y⟩, hp, rfl⟩
      obtain ⟨a, ha⟩ := Function.ne_iff.1 (hPointwiseEstimate (periodMap2 τ y))
      exact ⟨(_, _), (ConeMap.eq_smul_of_cross_mul_eq ha (hp a)).symm⟩
  have hmem : ∀ P, P ∈ vanishingIdeal ℂ (Set.range (ConeMap.cone2 φ)) ↔ ∀ q, eval (ConeMap.cone2 φ q) P = 0 := fun P =>
    ⟨fun h q => h _ ⟨q, rfl⟩, by rintro h _ ⟨q, rfl⟩; exact h q⟩
  generalize hP : vanishingIdeal ℂ (Set.range (ConeMap.cone2 φ)) = P at hmem
  haveI hprime : P.IsPrime := ⟨fun h1 => by simpa using (hmem 1).1 (h1 ▸ Submodule.mem_top) 0, fun {p q} hpq => by
    by_contra hc
    rw [not_or, hmem, hmem, not_forall, not_forall] at hc
    obtain ⟨w, hw⟩ := ConeMap.exists_prod_ne_zero Finset.univ (fun (b : Bool) w => eval (ConeMap.cone2 φ w) (cond b p q))
      (fun b => by
        have := (ConeMap.differentiable_eval_mvPolynomial (cond b p q)).comp hcd
        exact this) (by rintro (_ | _); exacts [hc.2, hc.1])
    exact hw (by simpa using (hmem _).1 hpq w)⟩
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 hx
  obtain ⟨q, e⟩ := hF _ P (X c₀) (g + 1) _ hprime hP
    (fun q => by
      by_contra hc
      push Not at hc
      have hi : AlgebraicIndependent ℂ fun i => Ideal.Quotient.mkₐ ℂ P (q i) := by
        rw [algebraicIndependent_iff]
        intro R hR
        by_contra hMaxNonneg5
        refine hc R hMaxNonneg5 (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
        rw [← comp_aeval] at hR
        exact hR
      haveI : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range fun c => Ideal.Quotient.mkₐ ℂ P (X c)))
          (MvPolynomial (ThetaCharacteristic g M) ℂ ⧸ P) := ⟨fun d => by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ P d
        refine isAlgebraic_algebraMap (⟨_, ?_⟩ : Algebra.adjoin ℂ (Set.range fun c => Ideal.Quotient.mkₐ ℂ P (X c)))
        rw [Algebra.adjoin_range_eq_range_aeval]
        exact ⟨f, (DFunLike.congr_fun (aeval_unique (Ideal.Quotient.mkₐ ℂ P)) f).symm⟩⟩
      haveI : FaithfulSMul ℂ (MvPolynomial (ThetaCharacteristic g M) ℂ ⧸ P) :=
        (faithfulSMul_iff_algebraMap_injective _ _).2 hi.algebraMap_injective
      obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_subset (R := ℂ)
        (Set.range fun c => Ideal.Quotient.mkₐ ℂ P (X c))
      have hle : Cardinal.mk (Option (Option (Fin g))) ≤ Cardinal.mk t := by
        rw [hb.cardinalMk_eq_trdeg]
        exact le_trans (by simp) hi.cardinalMk_le_trdeg
      obtain ⟨ι⟩ := (Cardinal.le_def _ _).1 hle
      choose j hj using fun o => ht (ι o).2
      obtain ⟨R, hRCond, hRelation14, hRelationEq⟩ := hrel (LinearMap.funLeft ℂ ℂ j)
      refine hRCond (algebraicIndependent_iff.1 (hb.1.comp ι ι.injective) R ?_)
      rw [show (Subtype.val ∘ ι) = fun o => Ideal.Quotient.mkₐ ℂ P (X (j o)) from funext fun o => (hj o).symm,
        ← comp_aeval]
      refine Ideal.Quotient.eq_zero_iff_mem.2 ((hmem _).2 fun w => ?_)
      have := ConeMap.eval_smul_of_isHomogeneous32 hRelation14 w.1 (LinearMap.funLeft ℂ ℂ j (φ w.2))
      rw [hRelationEq, mul_zero] at this
      rw [← this]
      change eval (ConeMap.cone2 φ w) (aeval (fun o => X (j o)) R) = _
      rw [show aeval (fun o => X (j o)) R = rename j R from DFunLike.congr_fun (rename_eq_aeval j).symm R,
        eval_rename]
      rfl)
    (fun w hw _ => hRangeClosed.closure_subset hw)
    (by
      rintro _ ⟨q, rfl⟩ h0
      have hq : q.1 ≠ 0 := fun e => h0 (by simp [ConeMap.cone2, e])
      let e : (Fin (g + 1) → ℂ) ≃L[ℂ] ℂ × (Fin g → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp [add_comm])
      have h3 := (hasFDerivAt_fst (𝕜 := ℂ) (p := q)).smul ((hd q.2).hasFDerivAt.comp q hasFDerivAt_snd)
      have h4 : HasFDerivAt (fun w => q + e w) (e : (Fin (g + 1) → ℂ) →L[ℂ] ℂ × (Fin g → ℂ)) 0 :=
        e.hasFDerivAt.const_add q
      have h5 := HasFDerivAt.comp (g := ConeMap.cone2 φ) 0 (by rw [map_zero, add_zero]; exact h3) h4
      refine ⟨ConeMap.cone2 φ ∘ fun w => q + e w, 1, one_pos, by simp,
        (hcd.comp (e.differentiable.const_add q)).differentiableOn, ?_, fun w _ => ⟨_, rfl⟩⟩
      rw [h5.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v hWitness => ?_
      have hv' : (e v).1 • φ q.2 + fderiv ℂ φ q.2 (q.1 • (e v).2) = 0 := by
        rw [map_smul, add_comm]
        simpa using hWitness
      obtain ⟨e1, e2⟩ := hDecomp24 _ _ _ hv'
      exact e.map_eq_zero_iff.1 (Prod.ext e1 ((smul_eq_zero.1 e2).resolve_left hq)))
    x (fun p hp => by
      show eval x p = 0
      rw [← sum_homogeneousComponent p, map_sum]
      exact Finset.sum_eq_zero fun k _ => h k _ (homogeneousComponent_isHomogeneous k p) fun z =>
        Relations2.eval_homogeneous_component_eq_zero p _ (fun s => by simpa only [ConeMap.cone2] using (hmem p).1 hp (s, z)) k)
    (by simpa using hc₀)
  exact ⟨q.1, q.2, e.symm⟩

theorem relative_scaled_basis_bound (hF : AlgebraicLocusFromLocalCharts) : RelativeScaledBasisBound := by
  intro g M hM h2 τ hτ
  haveI : NeZero M := ⟨hM.ne'⟩
  have e := levelTheta_eq_thetaVector (M := M) hτ.1
  refine ⟨fun y h0 => ?_, fun y y' ⟨s, hs, hScalarRelation⟩ => ?_, fun y η s hd => ?_, fun x hx h => ?_⟩
  · have := e y
    rw [h0, map_zero] at this
    exact ThetaNonvanishing3.theta_values_not_all_zero g M τ _ hM h2 hτ ((smul_eq_zero.1 this.symm).resolve_left (ex_ne_zero _))
  · have h1 := congrArg toScaledCoord hScalarRelation
    rw [map_smul, e, e, ← eq_inv_smul_iff₀ (ex_ne_zero _), smul_smul, smul_smul] at h1
    obtain ⟨p, q, h3⟩ := theta_even_level_from_level_two ThetaNonvanishing3.theta_level_two_equiv_translate_proof
      ThetaNonvanishing3.theta_values_not_all_zero g M τ _ _ hM h2 hτ
      ⟨_, mul_ne_zero (mul_ne_zero (inv_ne_zero (ex_ne_zero _)) hs) (ex_ne_zero _), h1⟩
    refine ⟨Sum.elim q (-p), period_map_injective3 hτ ?_⟩
    rw [h3, stripParam_add]
    congr 1
    funext j
    simp [periodMap2, pre_finiteness_statement_holds, finiteness_statement_holds, periodVector2, mulVec, dotProduct, Finset.mul_sum, mul_add, add_comm, mul_left_comm]
  · obtain ⟨hs, hDecomp24⟩ := thetaVector_immersion hM h2 hτ
    have d0 : HasDerivAt (fun t : ℂ => periodMap2 τ y + t • periodMap2 τ η) (periodMap2 τ η) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (periodMap2 τ η)).const_add (periodMap2 τ y)
    have d1 := HasFDerivAt.comp_hasDerivAt (l := thetaVector M τ) (0 : ℂ)
      (by rw [zero_smul, add_zero]; exact (hs.differentiable one_ne_zero (periodMap2 τ y)).hasFDerivAt) d0
    have d2 : DifferentiableAt ℂ (fun t : ℂ => ex (-((finiteness_statement_holds y + t • finiteness_statement_holds η) ⬝ᵥ (periodMap2 τ y + t • periodMap2 τ η)) / 2)) 0 := by
      unfold ex dotProduct; fun_prop
    obtain ⟨κ, d3⟩ : ∃ κ, HasDerivAt (fun t : ℂ => ex (-((finiteness_statement_holds y + t • finiteness_statement_holds η) ⬝ᵥ (periodMap2 τ y + t • periodMap2 τ η)) / 2)) κ 0 :=
      ⟨_, d2.hasDerivAt⟩
    refine eq_zero_of_stripParam_eq_zero hτ ((smul_eq_zero.1 (hDecomp24 (periodMap2 τ y) (κ - s * ex (-(finiteness_statement_holds y ⬝ᵥ periodMap2 τ y) / 2))
      (ex (-(finiteness_statement_holds y ⬝ᵥ periodMap2 τ y) / 2) • periodMap2 τ η) (funext fun c => ?_)).2).resolve_left (ex_ne_zero _))
    obtain ⟨i, rfl⟩ := selectCoordinateBlock.surjective c
    have hRealDerivAtZero := ((d3.mul (hasDerivAt_pi.1 d1 (selectCoordinateBlock i))).const_mul (logDeriv2 i)).comp_ofReal (z := 0)
    have e1 : ∀ w, eval2 M τ w i = logDeriv2 i * (ex (-(finiteness_statement_holds w ⬝ᵥ periodMap2 τ w) / 2) * thetaVector M τ (periodMap2 τ w) (selectCoordinateBlock i)) :=
      fun w => by rw [← Relations2.phase_mul_rescale_apply (eval2 M τ w), e]; rfl
    have hDerivCoord := hd i
    simp only [e1, bottomCoords_add, bottomCoords_smul, stripParam_add, stripParam_smul] at hDerivCoord
    have hDerivEq := hDerivCoord.unique hRealDerivAtZero
    simp only [Function.comp_apply, zero_smul, add_zero] at hDerivEq
    refine mul_left_cancel₀ (Relations2.blockVector_ne_zero i) ?_
    simp only [map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination -hDerivEq
  · obtain ⟨s, z, h1⟩ := exists_scalar_thetaVector_of_vanishing hF hM h2 hτ (toScaledCoord x) (fun h0 => hx (Relations2.rescale_injective (by rw [h0, map_zero])))
      fun k P hP hWitness => by
        obtain ⟨Q, hQ, hQSpec⟩ := ConeMap.isForm_comp_linear hP (toScaledCoord (g := g) (M := M))
        refine (hQSpec x).trans (h k Q hQ fun y => (hQSpec _).symm.trans ?_)
        show eval (toScaledCoord (eval2 M τ y)) P = 0
        rw [e, ConeMap.eval_smul_of_isHomogeneous32 hP, hWitness, mul_zero]
    obtain ⟨y, rfl⟩ := stripParam_surjective hτ z
    have h3 : x = (s / ex (-(finiteness_statement_holds y ⬝ᵥ periodMap2 τ y) / 2)) • eval2 M τ y :=
      Relations2.rescale_injective (by rw [map_smul, e, smul_smul, div_mul_cancel₀ _ (ex_ne_zero _), h1])
    exact ⟨y, _, fun h0 => hx (by rw [h3, h0, zero_smul]), h3⟩

end MixedShimura2.B
