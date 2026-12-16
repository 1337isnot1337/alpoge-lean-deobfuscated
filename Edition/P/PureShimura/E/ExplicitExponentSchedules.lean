/- Reading edition
Packages several statements as explicit exponent schedules and derives concrete exponents
for chart generation, fiber equivalence and transport from a principal reduction bound and
chain hypotheses.
-/

import P.SpecialPoints.A.AckermannTowerComparisons
import P.PureShimura.B.BadPrimeModulusAssembly
import P.PureShimura.P.PeriodicMapUnipotence
import P.PureShimura.U.UnipotenceAndSpanAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FinitenessEstimates.encodedChartWitness
open Matrix Complex PureShimura2.Datum2 PureShimura2.H Filter Topology Metric
open MvPolynomial (eval)
open Siegel2.uniformHeightOrSubspace (Control RelChain IsWellSeparated hPrimeCase valuation_condition_algebraic_iff IsMaximalFiber IsHeightBounded3 complexify2 upperRay IsShortProduct IsSpanQuotient IsAffineModFour placeDividesInt ApproximableFamily squareThickening IsNearPair chain_zero_iff chain_succ_iff add_nat_mem_region I_mem_region exists_pow_dominates_cubic_and_sum combine_exceptional_moduli)
open Siegel2.AnalyticUniformization (upperHalf)
open PureShimura2.FunctionalTranscendence (ActionDatum ParameterFiberPair StepFiber IsEquivariantSheetCover actFiber act5 SubFamily Point3)
open PureShimuraBounds2.Setup6 (rowSchedule)
variable {D : Datum2} {c c₀ c₁ c₂ c₃ c₄ stepCount C : ℕ}
open Function.Periodic
def chartGenerationExponent := rowSchedule fun h : AnalyticDiscChainCover => h
def fiberEquivalenceExponent (D : Datum2) := rowSchedule fun h : AnalyticDiscDistortionBound => cellsFromWires h D
def transportExponent (D : Datum2) := rowSchedule fun h : periodicCurveStatement => h D
def assemblyExponent (D : Datum2) (c₀ : ℕ) := rowSchedule fun h : uniformHeightBound => h D c₀

theorem rowSchedule_of_principalReduction (two : rowSchedule (fun h : Siegel2.uniformHeightOrSubspace.ProductCompatibility4 => h) C) : rowSchedule (fun h : BoundedChartGeneration => h) (6 * C + 10) := by
  classical
  have hBasic := Siegel2.uniformHeightOrSubspace.assemble_height_transfer Siegel2.uniformHeightOrSubspace.chain_field_results
  refine fun g d e _ _ h S Γ b o ρ Y hc hH hP hn hsep hY hSepAux hρ hAfter ⟨q₀, hq₀⟩ hj => ?_
  have hStruct : ApproximableFamily h S := ⟨fun p hp => (hc.mem p hp).1, coveringMap_holds g d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := lemma_main g d e h S Γ b o hc hH hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ valuation_condition_algebraic_iff S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [valuation_condition_algebraic_iff]
  let act := fiberMulAction hc hH b o
  let el : valuation_condition_algebraic_iff S b o Set.univ → SubmoduleReindexing g := fun p => ⟨p.1.1, infDist p.1.1 (hPrimeCase h b o), fun t => (σ p.1 t).1⟩
  let r : valuation_condition_algebraic_iff S b o Set.univ → valuation_condition_algebraic_iff S b o Set.univ → Prop := fun p q =>
    IsNearPair (hPrimeCase h b o) p.1.1 q.1.1 ∧ σ p.1 q.1.1 = q.1.2
  have lift : ∀ (k : ℕ) (x : valuation_condition_algebraic_iff S b o Set.univ) s, RelChain (IsNearPair (hPrimeCase h b o)) k x.1.1 s →
      ∃ y : valuation_condition_algebraic_iff S b o Set.univ, y.1.1 = s ∧ RelChain r k x y := by
    intro k x
    induction k with
    | zero => exact fun s hs => ⟨x, chain_zero_iff.1 hs, chain_zero_iff.2 rfl⟩
    | succ k ih =>
      intro s hs
      obtain ⟨s', a1, a2⟩ := chain_succ_iff.1 hs
      obtain ⟨y, rfl, a3⟩ := ih s' a1
      exact ⟨⟨(s, σ y.1 s), trivial, (H1 _ y.2).2.1 s (a2.mem_ball_infDist hP hn)⟩, rfl, chain_succ_iff.2 ⟨y, a3, a2, rfl⟩⟩
  obtain ⟨T₀, hT0Card, -, hT0Cover⟩ := hAfter b
  obtain ⟨T, hT, hT'⟩ : ∃ T : Finset (valuation_condition_algebraic_iff S b o Set.univ), (T.card : ℝ) ≤ Y ∧
      ∀ x : valuation_condition_algebraic_iff S b o Set.univ, x.1.1 = 0 → x.1.2 ∈ T₀ → x ∈ T := by
    refine ⟨(T₀.image fun q => ((0 : ℂ), q)).subtype _, le_trans (Nat.cast_le.2 ?_) hT0Card, fun x a1 a2 =>
      Finset.mem_subtype.2 (Finset.mem_image.2 ⟨_, a2, Prod.ext a1.symm rfl⟩)⟩
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  obtain ⟨k₀, hk₀, hk₁⟩ : ∃ k₀ : ℕ, C * Y ^ 2 ≤ k₀ ∧ k₀ ≤ C * Y ^ 2 + 1 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  let f₀ : valuation_condition_algebraic_iff S b o Set.univ := ⟨(0, q₀), (fib _).2 hq₀⟩
  have key := hBasic Γ (valuation_condition_algebraic_iff S b o Set.univ) r {x | x.1.1 = 0} {x | x.1.1 ∈ squareThickening (hPrimeCase h b o) ρ} T k₀ f₀
    (fun x => (H1 _ x.2).1) (fun x y a => ((H1 _ x.2).2.2.1 _ a).1)
    (fun γ x y a => ((H1 _ x.2).2.2.1 _ a).2.2 γ.1 γ.2) (fun γ f hf => hf)
    (fun x hx => lift _ x 0 (two _ ρ Y _ _ hP hn hsep hY hSepAux hρ hx hk₀)) ?_ ?_ rfl
  rotate_left
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0) ⟨⟨t', q'⟩, hq'⟩ (rfl : t' = 0)
    have a1 := H2 _ _ _ (move d _ h S b o o ρ q q' hStruct hP hsep (fun s _ t ht h0 => ?_)
      (hj q q' ((fib _).1 hq) ((fib _).1 hq')))
    · generalize ((0 : ℂ), q') = y at a1 hq'
      induction a1 with
      | refl => exact .refl
      | tail _ a2 ih => exact (ih ⟨trivial, a2.2.1.2⟩).tail ⟨a2.1, a2.2.1.1, a2.2.2.1⟩
    · rw [← add_smul, sub_add_cancel, one_smul] at h0
      have := ht.2 t h0
      rw [sub_self, norm_zero] at this
      linarith [hsep.1]
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0)
    obtain ⟨γ, hγ, a⟩ := hT0Cover q ((fib _).1 hq)
    exact ⟨⟨γ, hγ⟩, hT' _ rfl a⟩
  have hK : (((2 * T.card + 1) * (2 * k₀ + 1) : ℕ) : ℝ) + 1 ≤ (6 * C + 10) * Y ^ 3 := by
    have a2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have a3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
    push_cast
    calc _ ≤ (3 * Y) * ((2 * C + 3) * Y ^ 2) + Y ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  generalize (2 * T.card + 1) * (2 * k₀ + 1) = K at key hK
  obtain ⟨hFirstRel, G2⟩ := key
  have adj : ∀ x y, r x y → IntegralAdjoints (el x) (el y) := fun x y a => ((H1 _ x.2).2.2.1 _ a).2.1
  have last : ∀ k (γ : Γ) x, RelChain r k f₀ (γ • x) → RelChain IntegralAdjoints (k + 1) (el f₀) ((el x).modularAction γ.1) :=
    fun k γ x a => chain_succ_iff.2 ⟨_, a.map el adj, (H1 _ x.2).2.2.2 γ.1 γ.2⟩
  refine ⟨el f₀, K + 1, (adj _ _ (H1 _ f₀.2).1).1, rfl, ?_, ?_,
    fun t ht => ⟨_, (H1 _ f₀.2).2.1 t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; exact hK
  · exact eq_top_iff.2 (hFirstRel.symm.le.trans (Submonoid.closure_mono fun γ hγ => last _ γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ.1, γ.2, _, last _ γ _ a, congrArg (fun x : StepFiber g e => act5 γ.1 x.1) (H1 _ ((fib _).2 hq)).1.2⟩
theorem chartGenerationExponent_of_principal (two : rowSchedule (fun h : Siegel2.uniformHeightOrSubspace.ProductCompatibility4 => h) C) : chartGenerationExponent (6 * C + 10) :=
  fun g d e _ _ h Δ S Γ b o ρ Y hc hS h1 h2 a1 a2 a3 hMulLeftLe hFifth hSixth a7 hLast =>
  rowSchedule_of_principalReduction two g d e h S Γ b o ρ Y hc (isBasedInDomain_of_compatible hc) a1 a2 a3 hMulLeftLe hFifth hSixth a7 hLast (intMatrixCastLinearMap g d e h Δ S Γ b o hc (isBasedInDomain_of_compatible hc) hS h1 h2)
theorem fiberEquivalenceExponent_of_bound (h : PureShimuraBounds2.H.domainShapeConst D c) : fiberEquivalenceExponent D c := fun g R a ha t ht j => by
  have r := ha.1
  have m : Set.MapsTo (fun t => R.pt j (a.β t)) (ball a.c a.R) D.X := fun t ht => (R.mem j _ (ha.2.2 ht)).1
  have b := closedBall_subset_ball (half_lt_self r) ht
  rw [mem_closedBall_iff_norm] at ht
  exact eqv_of_le (m (mem_ball_self r)) (m b) (pow_le_pow_left₀ (div_nonneg r.le (by linarith)) (by
    rw [div_le_iff₀ (by linarith)]; linarith) c) (h _ _ _ m ((R.hAnalytic2 j).comp ha.2.1 ha.2.2) t b)
theorem transportExponent_six_mul (hc : PureShimuraBounds2.H.domainShapeConst D c) : transportExponent D (6 * c) := by
  have un := unique_up_to_congruence
  obtain ⟨c', he⟩ := gram_bound_holds D
  refine fun m β T mp hAnalytic2 m0 hMBound p => ?_
  have ha : ∀ (Y δ κ : ℝ) t, 0 < δ → ‖t - Y * I‖ ≤ Y - δ → Y ≤ κ * δ → Eqv D (κ ^ c) (β (Y * I)) (β t) := fun Y δ κ t h1 h2 h3 => by
    have s : ball (Y * I) Y ⊆ upperHalf := fun u h => by
      have := (abs_lt.1 ((abs_im_le_norm _).trans_lt (mem_ball_iff_norm.1 h))).1
      simpa [upperHalf] using this
    have b : t ∈ ball (Y * I) Y := mem_ball_iff_norm.2 (by linarith)
    have hRadiusPos := pos_of_mem_ball b
    exact eqv_of_le (mp (s (mem_ball_self hRadiusPos))) (mp (s b)) (pow_le_pow_left₀ (div_nonneg hRadiusPos.le (by linarith))
      ((div_le_div_of_nonneg_left hRadiusPos.le h1 (by linarith)).trans ((div_le_iff₀ h1).2 h3)) c) (hc β _ Y (mp.mono_left s) (hAnalytic2.mono s) t b)
  have E : ∀ x : ℕ, Eqv D ((x + 2) ^ (6 * c)) (β I) (β (I + x)) := fun x => by
    have x0 : (0 : ℝ) ≤ x := x.cast_nonneg
    have k : ∀ z : ℝ, z ^ 2 ≤ x ^ 2 → Eqv D (((x + 2) ^ 3) ^ c) (β ((x ^ 2 + 1 : ℝ) * I)) (β (I + z)) := fun z h =>
      ha _ (1 / 2) _ _ one_half_pos ((abs_le_of_sq_le_sq' (by
        rw [Complex.sq_norm, normSq_apply]
        simp only [sub_re, add_re, I_re, ofReal_re, mul_re, ofReal_im, I_im, sub_im, add_im, mul_im]
        nlinarith) (by nlinarith)).2) (by nlinarith [pow_nonneg x0 3])
    have := eqv_trans2 (by positivity) (by positivity) (eqv_symm2 (k 0 (by simp))) (k x le_rfl)
    rwa [ofReal_zero, add_zero, ofReal_natCast, ← mul_pow, ← pow_add, ← pow_mul] at this
  have hPeriodic : ∀ n : ℕ, ∀ u ∈ upperHalf, β (u + (n * m : ℕ)) = act2 (T ^ n).1 (β u) := fun n u h => by
    induction n with
    | zero => rw [zero_mul, Nat.cast_zero, add_zero]; exact (arithmeticAction_one_apply _).symm
    | succ n ih => rw [Nat.succ_mul, Nat.cast_add, ← add_assoc, p _ (add_nat_mem_region u h _), ih, pow_succ']; exact (arithmeticAction_mul_apply _ _ _).symm
  have i0 := mp I_mem_region
  have rc : SourceCodeIndex D β → T = 1 := fun ⟨B, h⟩ => by
    obtain ⟨B', b1, b2, first_index_card_le_two_pow_T⟩ : ∃ B' : ℝ, 2 ≤ B' ∧ 2 ^ c ≤ B' ∧ B ≤ B' :=
      ⟨max 2 (max (2 ^ c) B), le_max_left _ _, le_max_of_le_right (le_max_left _ _), le_max_of_le_right (le_max_right _ _)⟩
    obtain ⟨y, ⟨γ, g1, g2⟩, hyLarge⟩ := (h.and_eventually (eventually_gt_atTop
      (2 * ((bounded_int_matrices_finite D.n (B' ^ c')).toFinset.card * m : ℕ) : ℝ))).exists
    have hyPos : 0 < y := lt_of_le_of_lt (by positivity) hyLarge
    have hyIMem : (y : ℂ) * I ∈ upperHalf := by simpa [upperHalf] using hyPos
    lift γ to D.level2 3 using g1
    obtain ⟨j, -, k, -, ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (_ + 1))
      (t := (bounded_int_matrices_finite D.n (B' ^ c')).toFinset) (by rw [Finset.card_range]; exact Nat.lt_succ_self _)
      (f := fun j => (γ * T ^ j * γ⁻¹).1.1) fun j hj => by
        have l : ((j * m : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 (Nat.mul_le_mul_right m (Nat.le_of_lt_succ (Finset.mem_range.1 hj)))
        have := eqv_arithmeticAction γ (ha y (y / 2) 2 (y * I + (j * m : ℕ)) (by positivity) (by
          rw [add_sub_cancel_left, norm_natCast]; linarith) (by linarith))
        exact (bounded_int_matrices_finite _ _).mem_toFinset.2 ((((((he _ (arithmeticAction_mem_of_terms γ (mp hyIMem))).2 _ (arithmeticAction_mem_of_terms γ (mp (add_nat_mem_region _ hyIMem _)))).2 _ this).2 B' b1 b2
          (g2.trans first_index_card_le_two_pow_T)).2 _ (γ * T ^ j * γ⁻¹).2 (by
            rw [hPeriodic j _ hyIMem, Subgroup.coe_mul, Subgroup.coe_mul, arithmeticAction_mul_apply, arithmeticAction_mul_apply, Subgroup.coe_inv, arithmetic_action_inv_apply2])).1)
    obtain ⟨C, hC⟩ := ((not_not.1 (mt injective_pow_iff_not_isOfFinOrder.2 fun i => ne (i (mul_left_cancel (mul_right_cancel
      (Subtype.ext (Units.ext e) : γ * T ^ j * γ⁻¹ = γ * T ^ k * γ⁻¹)))))).finite_powers.image
        fun A : D.level2 3 => ‖fun i j => A.1.1 i j‖).bddAbove
    exact Subtype.ext (Units.ext ((un _ T.1.1 C 0 hMBound fun n i j => by
      rw [pow_zero, mul_one]
      exact ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (fun i j => (T ^ n).1.1 i j) i)).trans (hC ⟨_, ⟨n, rfl⟩, rfl⟩)).2 rfl))
  have hTrivialCase : T = 1 → ∃ b, HasTaggedMatrixLimit D β b ∧ Eqv D ((m + 2) ^ (6 * c)) (β I) b := fun h => by
    have m1 : (0 : ℝ) < m := Nat.cast_pos.2 m0
    obtain ⟨β', a1, a2, a3, hMulLeftLe⟩ := remaining_condition m1 mp hAnalytic2 fun u hu => (p u hu).trans (h ▸ arithmeticAction_one_apply _)
    have z := a1 (mem_ball_self one_pos)
    refine ⟨β' 0, ⟨z, (a3.tendsto.comp (((qParam_tendsto m1).mono_right nhdsWithin_le_nhds).comp (tendsto_comap_iff.2
      (tendsto_id.congr fun y => by simp)))).congr' ((eventually_gt_atTop 0).mono fun y h => hMulLeftLe _ (by simpa [upperHalf] using h))⟩, ?_⟩
    have hNormLtOne := norm_qParam_lt_one m1 I_mem_region
    have := hc β' 0 1 a1 a2 _ (mem_ball_zero_iff.2 hNormLtOne)
    rw [hMulLeftLe _ I_mem_region, sub_zero] at this
    refine eqv_of_le i0 z ((pow_le_pow_left₀ (div_nonneg zero_le_one (by linarith)) ?_ c).trans (pow_le_pow_right₀ (by linarith)
      (by omega))) (eqv_symm2 this)
    have k : ‖qParam m I‖ * (1 / m + 1) ≤ 1 := by
      rw [norm_qParam, I_im, mul_one]
      refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, ← add_div]
      exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_gt_three]) m1.le)
    rw [div_add_one m1.ne', ← mul_div_assoc, div_le_one m1] at k
    rw [div_le_iff₀ (by linarith)]
    linarith
  refine ⟨(un _ T.1.1 ((‖β I‖ + (m + 2) ^ (6 * c) + 2) ^ c') (6 * c * c') hMBound fun n => ?_).1, fun h => (hTrivialCase h).imp fun _ h => h.1,
    rc, p I I_mem_region ▸ E m, fun b hb => ?_⟩
  · have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have m1 : (0 : ℝ) ≤ m := m.cast_nonneg
    have n1 : (1 : ℝ) ≤ (n + 1) ^ (6 * c) := one_le_pow₀ (by linarith)
    have neg_one_zpow_mul_self3 : (0 : ℝ) ≤ (m + 2) ^ (6 * c) := by positivity
    have hNormNonneg := norm_nonneg (β I)
    have hLeMul := le_mul_of_one_le_right (show 0 ≤ ‖β I‖ + (m + 2) ^ (6 * c) + 2 by positivity) n1
    rw [pow_mul _ (6 * c), ← mul_pow]
    refine ((((((he _ i0).2 _ (mp (add_nat_mem_region _ I_mem_region _))).2 _ (E (n * m))).2 _ (le_trans (by linarith) hLeMul) ?_
      (le_trans (by linarith) hLeMul)).2 _ (T ^ n).2 (hPeriodic n I I_mem_region)).1 :)
    calc _ ≤ (((m : ℝ) + 2) * (n + 1)) ^ (6 * c) := pow_le_pow_left₀ (by positivity) (by push_cast; nlinarith) _
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · obtain ⟨b', h1, h2⟩ := hTrivialCase (rc ⟨‖b‖ + 1, ((hb.2.norm.eventually_lt_const (lt_add_one _)).mono fun y h =>
      ⟨1, one_mem _, by rw [arithmeticAction_one_apply]; exact h.le⟩).frequently⟩)
    exact tendsto_nhds_unique h1.2 hb.2 ▸ h2
theorem rowSchedule_trivial_bound (c₁ C c₀ : ℕ) : rowSchedule (fun _ : True => exists_pow_dominates_cubic_and_sum c₁ C c₀) (3 * (C + 3) + (c₁ + 1) * 3 + (c₁ + 2) * c₀) := by
  refine fun X hX => ⟨?_, ?_⟩
  · have h1 : ((3 * (C + 3) : ℕ) : ℝ) ≤ X ^ (3 * (C + 3)) :=
      le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n := 3 * (C + 3))).le) (pow_le_pow_left₀ zero_le_two hX _)
    push_cast at h1
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
    rw [← mul_assoc, pow_add X (3 * (C + 3)), pow_mul X (c₁ + 1)]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h1 : 1 ≤ X ^ c₁ := one_le_pow₀ (by linarith)
    have h2 : X + 1 ≤ X ^ 2 := by nlinarith
    rw [pow_add]
    nlinarith [mul_le_mul_of_nonneg_left h2 (zero_le_one.trans h1)]
theorem bound_of_component_bounds (hRecursiveBound : FunctionalTranscendence.recursive_bound_spec) (ind : Siegel2.uniformHeightOrSubspace.InducedHomFamilyExists) (bp : rowSchedule (fun h : Siegel2.uniformHeightOrSubspace.UniformStatement => h) c₁) (short : chartGenerationExponent C) (ch : PureShimuraBounds2.H.frobeniusPrimeConst D c₂)
    (hf : fiberEquivalenceExponent D c₃) (periodStatement : transportExponent D c₄) (hc : rowSchedule (fun _ : True => exists_pow_dominates_cubic_and_sum c₁ (c₂ * (C + 1) + c₃ + 2 * c₄ + C) c₀) c) :
    assemblyExponent D c₀ c := by
  classical
  refine fun g R d e _ _ X h S Γ hX hXPos hz hS hcon h4 hO hA => ?_
  have hH := isBasedInDomain_of_compatible hS
  obtain ⟨n1, neg_one_zpow_mul_self3⟩ := hc X hX
  obtain ⟨r, ε, a, o, Δ, hr, hε, hPowNe, hD, ho, hfin, hnon, hcard, hsep, hSepBound⟩ :=
    bp d h X hX hXPos (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := hPowNe a (mem_ball_self hε) I I_mem_region
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have hPowMono : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  obtain ⟨a₀, k, ha0Spec, hc0, hR, hk, hBound, hgen, hrep⟩ := short _ _ e _ Δ S Γ _ o _ (X ^ (c₁ + 1)) hS hcon.isPreconnected hD ho
    hfin hnon hsep (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg hPowMono))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (hRecursiveBound _ _ e _ S Γ hS hcon.nonempty _ hb)
  have hPowCube : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have hx0 : 0 ≤ X ^ c₁ := by positivity
  obtain ⟨V, n1, hKLeV, hV2, hV4, hVLast⟩ : ∃ V, 3 * V ≤ X ^ c ∧ (k : ℝ) ≤ V ∧ c₂ * ((k : ℝ) + 1) + c₃ ≤ V ∧ c₄ * (X + 1) ≤ V ∧
      X + X ^ c₁ ≤ V := by
    refine ⟨_, n1, ?_⟩
    generalize (X ^ (c₁ + 1)) ^ 3 = Z at hPowCube hk
    have z : 1 ≤ Z := by linarith
    have a1 : c₂ * ((k : ℝ) + 1) ≤ c₂ * ((C + 1) * Z) := mul_le_mul_of_nonneg_left (by linarith) c₂.cast_nonneg
    have a2 : (c₃ : ℝ) ≤ c₃ * Z := le_mul_of_one_le_right c₃.cast_nonneg z
    have a3 : c₄ * (X + 1) ≤ c₄ * (2 * Z) := mul_le_mul_of_nonneg_left (by linarith) c₄.cast_nonneg
    have p1 : 0 ≤ c₂ * ((C + 1) * Z) := by positivity
    have p2 : 0 ≤ c₃ * Z := by positivity
    have hC4Nonneg : 0 ≤ c₄ * (2 * Z) := by positivity
    have hCZNonneg : 0 ≤ C * Z := by positivity
    push_cast
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  generalize X ^ c = W at n1 neg_one_zpow_mul_self3 ⊢
  have hV0 := (Real.exp_pos V).le
  have hVW : Real.exp V * Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hExpMul : Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hPowLeExp : (2 : ℝ) ^ (c₂ * (k + 1)) * 2 ^ c₃ ≤ Real.exp V := by
    rw [← pow_add, ← one_add_one_eq_two]; exact one_add_pow_le_exp zero_le_one (by push_cast; linarith)
  have hm : ∀ p ∈ S, ∀ j, R.pt j p.2.1 ∈ D.X := fun p hp j => (R.mem j _ (hH p hp)).1
  have hact : ∀ p ∈ S, ∀ γ j, R.pt j (act5 γ p.2.1) = act2 (R.ρ j γ).1 (R.pt j p.2.1) := fun p hp γ j => (R.mem j _ (hH p hp)).2 γ
  have hch : ∀ a', RelChain IntegralAdjoints k a₀ a' → ∀ j, Eqv D (2 ^ (c₂ * (k + 1))) (R.pt j (a₀.β 0)) (R.pt j (a'.β a'.c)) := fun a' s j =>
    hc0 ▸ ((ch g R k a₀ ha0Spec).1 a' s).2 _ (mem_closedBall_self (half_pos ((ch g R k a₀ ha0Spec).1 a' s).1.1).le) j
  obtain ⟨hA0, h₀⟩ := hBound 0 (mem_ball_self ha0Spec.1)
  obtain ⟨ε', hε', hEps⟩ := exists_local_disc_connecting_fiber hS hb
  obtain ⟨y, hy, hind⟩ := ind d a (min ε ε') (lt_min hε hε')
  have hY2 := hPowNe y (ball_subset_ball (min_le_left _ _) hy)
  have hyb : upperRay r y I ∈ ball (upperRay r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hy (min_le_right _ _))
  obtain ⟨hMonoLeft, hMonoRight⟩ := monoElt _ d e _ S Γ X r y hS hO hY2
  obtain ⟨T₀, hT₀, hTS, hT0Spec⟩ := hO (upperRay r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, IsUpperRayLift S r y β ∧ β I = actFiber γ (T₀.equivFin.symm i).1 ∧
      ∀ j, Eqv D (Real.exp V) (R.pt j (a₀.β 0)) (R.pt j (β I).1) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', a'', hq', b1, b2, t, first_index_card_le_two_pow_T, hTagSpec⟩ := hEps _ hyb _ hq
    obtain ⟨γ, hγ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := hMonoLeft I I_mem_region _ (hS.exists_stabilize_of_monotone γ hγ _ hq)
    refine ⟨β, γ, hγ, hβ, e1, fun j => ?_⟩
    have e2 := hch a' hst j
    have hRho := eqv_arithmeticAction (R.ρ j γ) (hf g R a'' b1 t first_index_card_le_two_pow_T j)
    rw [b2, hTagSpec, ← hact _ hq', ← hact _ hq, ← e0] at hRho
    rw [e1]
    exact eqv_of_le (hm _ h₀ j) (hm _ (hS.exists_stabilize_of_monotone γ hγ _ hq) j) hPowLeExp (eqv_trans2 (by positivity) (by positivity) e2 hRho)
  choose β γ hγ hβ hBetaMem3 hMem55 using h1
  have h2 := fun i => (hMonoRight _ (hβ i)).2
  choose remaining_condition T hT hp0 hpX hper using h2
  have hM := fun i j => periodStatement (remaining_condition i) (fun u => R.pt j (β i u).1) (R.ρ j (T i)) (fun u hu => hm _ ((hβ i).2 u hu) j)
    ((R.hAnalytic2 j).comp (analyticOnNhd_fst (hβ i).1) fun u hu => hH _ ((hβ i).2 u hu)) (hp0 i) (h4 _ (hT i) j) fun u hu => by
      beta_reduce
      rw [hper i u hu]
      exact hact _ ((hβ i).2 u hu) (T i) j
  have hs₀ : ∀ j, R.pt j (a₀.β 0) ∈ D.X := hm _ h₀
  refine ⟨r, y, T₀.card, β, remaining_condition, fun i => ⟨T i, hT i⟩, _, a₀,
    ⟨hind, hr, hY2, hT₀, hβ, fun β' hβ' => ?_, hMonoLeft, fun i => ⟨hp0 i, hpX i, hper i⟩,
      fun i j => (hM i j).1, fun i j => (hM i j).2.1, fun i j => (hM i j).2.2.1⟩,
    ⟨by linarith, ⟨hS, hcon⟩, h4, hgen, ⟨ha0Spec, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR, fun t ht =>
      (hBound t ht).elim fun _ h => ⟨_, h, rfl⟩⟩, ⟨k, by linarith, fun δ hδ => hδ⟩, fun δ hδ j => ?_, fun m Q hQ hQLe hlt => ?_⟩,
    by linarith, ?_, fun i j => ?_⟩
  · have hq := hβ'.2 I I_mem_region
    obtain ⟨δ, hδ, hmem⟩ := hT0Spec _ hq
    refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
      (hMonoRight _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
    rw [hBetaMem3, Equiv.symm_apply_apply, ← transform_mul _ _ _ (hH _ hq), action_inv_action7 _ _ (hH _ hq)]
  · have e2 : Eqv D _ _ (R.pt j (act5 δ.1 (a₀.β a₀.c))) := hch _ hδ j
    rw [hc0, hact _ h₀] at e2
    exact eqv_of_le (hs₀ j) (arithmeticAction_mem_of_terms _ (hs₀ j)) ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two)).trans
      (hPowLeExp.trans (Real.exp_le_exp.2 (by linarith)))) e2
  · obtain ⟨ξ, hξ⟩ := hBound ((m : ℂ) / Q) (by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
    have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
    obtain ⟨N, a1, a3⟩ := (hA _ (by linarith) _ hξ (hSepBound m Q hQ hQLe)).1
    exact ⟨N, a1, a3.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩
  · have := hSepBound 0 1 one_pos zero_le_one
    rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at this
    obtain ⟨α, m, hα⟩ := (hA _ hx0 _ h₀ this).2
    exact ⟨⟨α, m⟩, hα.trans (Real.exp_le_exp.2 neg_one_zpow_mul_self3)⟩
  · have hm2 := hm _ ((hβ i).2 I I_mem_region) j
    have hp : ((remaining_condition i : ℝ) + 2) ^ c₄ ≤ Real.exp V := by
      rw [← one_add_one_eq_two, ← add_assoc]
      exact one_add_pow_le_exp (by positivity) ((mul_le_mul_of_nonneg_left (by linarith [hpX i]) c₄.cast_nonneg).trans hV4)
    exact ⟨eqv_of_le (hs₀ j) (arithmeticAction_mem_of_terms _ (hs₀ j)) hVW (eqv_trans2 (by positivity) hV0 (eqv_trans2 hV0 hV0 (hMem55 i j) (eqv_of_le hm2
      (arithmeticAction_mem_of_terms _ hm2) hp (hM i j).2.2.2.1)) (eqv_arithmeticAction _ (eqv_symm2 (hMem55 i j)))), fun b hb => eqv_of_le (hs₀ j) hb.1 hExpMul
      (eqv_trans2 hV0 hV0 (hMem55 i j) (eqv_of_le hm2 hb.1 hp ((hM i j).2.2.2.2 b hb)))⟩
end PureShimura2.FinitenessEstimates.encodedChartWitness
