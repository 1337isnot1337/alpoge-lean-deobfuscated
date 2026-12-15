/- Reading edition
Proves monotonicity of prime sets avoided by a bounded modulus, allows excluding small
primes at a quadratic cost, and assembles these into prime-wise subspace-avoidance
conclusions for mixed models.
-/

import P.Shimura.R.ReductionStepStatements
import P.PureShimura.C.CoordinateStepDivisorDichotomy

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FinitenessEstimates.ExponentAssembly
open Matrix Complex PureShimura2.Datum2 PureShimura2.H Filter Topology Metric PureShimura2.FinitenessEstimates.encodedChartWitness
open MvPolynomial (eval)
open Siegel2.uniformHeightOrSubspace (Control RelChain IsWellSeparated hPrimeCase valuation_condition_algebraic_iff IsMaximalFiber IsHeightBounded3 complexify2 upperRay IsShortProduct IsSpanQuotient IsAffineModFour placeDividesInt combine_exceptional_moduli)
open Siegel2.AnalyticUniformization (upperHalf)
open PureShimura2.FunctionalTranscendence (ActionDatum ParameterFiberPair StepFiber IsEquivariantSheetCover actFiber act5 SubFamily Point3)
open Siegel2.uniformHeightOrSubspace.G (has_small_quotient_mono two_le_exp_of_two_le)
open MixedShimura3 (DoubleBracketRelation)

theorem isAdapted_mono2 {W W' : ℝ} {p p' : ℕ → Prop} (l : W ≤ W') (h : ∀ l, l.Prime → p l → p' l) : IsAdapted W p → IsAdapted W' p' :=
  fun ⟨N, a, b, c⟩ => ⟨N, a, b.trans (Real.exp_le_exp.2 l), fun l x y => h l x (c l x y)⟩
theorem isAdapted_exclude_small_primes {W : ℝ} {p : ℕ → Prop} (k : ℕ) : IsAdapted W p → IsAdapted (W + k * k) fun l => k < l ∧ p l := fun ⟨N, a, b, c⟩ =>
  ⟨N * k.factorial, Nat.mul_pos a k.factorial_pos, by
    rw [Nat.cast_mul, Real.exp_add, Real.exp_nat_mul]
    exact mul_le_mul b (le_trans (by exact_mod_cast k.factorial_le_pow) (pow_le_pow_left₀ k.cast_nonneg
      (by linarith [Real.add_one_le_exp (k : ℝ)]) k)) (by positivity) (by positivity),
    fun l x y => ⟨not_le.1 fun z => y ((x.dvd_factorial.2 z).mul_left _), c l x fun z => y (z.mul_right _)⟩⟩
theorem forall_of_commuting_reductions_dvd {n l m : ℕ} {G : Type} [Group G] {C : Set (SquareMatrix n ℤ)} {w} (c : w ∈ C) (o : G → SquareMatrix n ℤ) {P : SquareMatrix n ℤ → Prop}
    (h : (∀ γ, Commute (gatherAt l (o γ)) (gatherAt l w)) → l ∣ m) (k : ∀ u, ((∀ γ, Commute (gatherAt l (o γ)) (gatherAt l u)) → l ∣ m) → P u) : EntrywiseLimit C l P := by
  by_cases d : l ∣ m
  · exact .inl fun u => k u fun _ => d
  · exact .inr ⟨⨅ γ, LinearMap.eqLocus (LinearMap.mulLeft _ (gatherAt l (o γ))) (LinearMap.mulRight _ (gatherAt l (o γ))),
      ⟨w, c, fun z => d (h ((Submodule.mem_iInf _).1 z))⟩, fun u z => k u fun a => absurd ((Submodule.mem_iInf _).2 a) z⟩

theorem one2 (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties) (defectIdeal : LatticeIndexBound) (gram_bound_holds : heightComparison3) (weightedColumnBlocks : GradedFamilyAuxiliaryData) (gp : QuadraticFieldExtensionBound) (height_bound_of_growth_and_placement : SpanCongruenceBound) (main_assembly2 : ConjugateCommutationDivisorBound) (hNormSmul : MainReduction3) (D : Datum2) (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (g : ActionDatum) (R : pairConsistencyIndicator D g) (d e : Type) [Fintype d] [Fintype e] h (S : Set (ParameterFiberPair g d e)) Γ A a Y, FrameReduction c₀ R h S Γ A a Y →
    ‖R.pt false (a.β 0)‖ ≤ Real.exp Y → ∀ s ∈ S, ∀ U (N : ℕ) v (K : ℕ), IsSubalgebraAdmissible D U (R.pt false s.2.1) → D.IsCellProjection U N v →
    ¬ Small2 D (R.pt false s.2.1) (Y ^ c) →
    (∀ b, (fun _ => b) ∈ weightPairs R S → (∀ j, Eqv D (Real.exp Y) (R.pt j (a.β 0)) b) → R.pt true s.2.1 ≠ R.pt false s.2.1 →
      IsAdapted ((Y + K) ^ c) fun l => EntrywiseLimit {w | DoubleBracketRelation D (R.pt false s.2.1) v w} l fun w => ∀ v', IsSpanQuotient K c fun γ : Γ =>
        gatherAt l (R.ρ true γ * (R.ρ false γ)⁻¹).1.1 * gatherAt l w = v' * gatherAt l (R.ρ true γ * (R.ρ false γ)⁻¹).1.1) ∧
    ∀ T : Γ, Eqv D (Real.exp Y) (R.pt false (a.β 0)) (act2 (R.ρ false T).1 (R.pt false (a.β 0))) → R.ρ false T ≠ 1 →
      IsAdapted ((Y + K) ^ c) fun l => EntrywiseLimit {w | DoubleBracketRelation D (R.pt false s.2.1) v w} l fun w =>
        IsSpanQuotient K c fun γ : Γ => Commute (gatherAt l (R.ρ false (γ * T * γ⁻¹)).1.1) (gatherAt l w) := by
  obtain ⟨c₁, gram_bound_holds⟩ := gram_bound_holds D
  obtain ⟨c₂, main_assembly2⟩ := main_assembly2 D
  obtain ⟨c₃, fin⟩ := fin height_bound_of_growth_and_placement gp D ((c₁ + 1) * (c₁ + 1) * (c₁ + 1)) c₂
  obtain ⟨c₄, en⟩ := small_of_coordStep energyBounds minLie defectIdeal D
  obtain ⟨auxConst, hNormSmul⟩ := hNormSmul D c₀
  refine ⟨c₃ + (auxConst + 1) * c₄, fun g R d e _ _ h S Γ A a Y P hb s hs U N v K ha hp hAux => ?_⟩
  have G := P.hRelation3 weightedColumnBlocks
  have hY := P.two
  have ms := mem_weightPairs (R := R) P.cast_val_of_dvd.1 hs
  have hNotRel : ¬ CoordStepRel (weightPairs R S) v (R.pt false s.2.1) := fun k => by
    obtain ⟨τ, hτ, U', N', h1, h2, h3, h4⟩ := hNormSmul g R Γ _ A a Y G hb
    refine hAux (small_mono27 ?_ (en _ _ (hY.trans (scale_le_level_bound hY auxConst)) _ ms τ hτ U N v U' N' ha hp k h1 h2
      (h3.trans (pow_le_pow_right₀ (by linarith) auxConst.le_succ)) (h4 _ ms)))
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _)
  have e0 := two_le_exp_of_two_le hY
  have l1 := scale_le_level_bound e0 c₁
  have routing_lower_bound := l1.trans (scale_le_level_bound (e0.trans l1) c₁)
  have hTrans := routing_lower_bound.trans (scale_le_level_bound (e0.trans routing_lower_bound) c₁)
  have m0 : ∀ j, R.pt j (a.β 0) ∈ D.X := (G.base.2.2.2 0 (mem_ball_self G.base.1.1)).2
  have sz := fun y m y' m' (q : Eqv D (Real.exp Y) y y') B (l : Real.exp Y ≤ B) =>
    ((((gram_bound_holds y m).2 y' m').2 _ q).2 B (e0.trans l) l)
  have up : ∀ {B : ℝ}, Real.exp Y ≤ B → B ^ c₁ ≤ B ^ (c₁ + 1) := fun l => pow_le_pow_right₀ (by linarith) c₁.le_succ
  have hSz := fun j (γ : D.level2 3) q n => ((sz _ (m0 j) _ (arithmeticAction_mem_of_terms γ (m0 j)) q _ routing_lower_bound n).2 _ γ.2 rfl).imp (isLinearApproach_mono · (up routing_lower_bound))
    (isLinearApproach_mono · (up routing_lower_bound))
  have s0 : TaggedSlotIndex (taggedConsistencyRows R Γ false) A _ := fun γ m => hSz false _ (P.eq γ m false) (hb.trans routing_lower_bound)
  obtain ⟨r1, r2⟩ := main_assembly2 Γ _ _ A _ G.weightedColumnBlocks G.gen (e0.trans hTrans) _ ms U N v (L.compatible_of_admissible ha.1) hp s0 hNotRel
  have w : (Y + K) ^ c₃ ≤ (Y + K) ^ (c₃ + (auxConst + 1) * c₄) :=
    pow_le_pow_right₀ (by linarith [K.cast_nonneg (α := ℝ)]) (Nat.le_add_right _ _)
  refine ⟨fun b hbSpec q ne => ?_, fun T q ne => ?_⟩
  · have s1 : TaggedSlotIndex (taggedConsistencyRows R Γ true) A _ := fun γ m => hSz true _ (P.eq γ m true) ((sz _ (hbSpec.2 true) _ (m0 true) (eqv_symm2 (q true)) _ l1
      ((sz _ (m0 false) _ (hbSpec.2 true) (q false) _ le_rfl hb).1.trans (up le_rfl))).1.trans (up l1))
    obtain ⟨u, m, hK6, k1_2, k2, hLower8⟩ := r1 s1 ⟨b, hbSpec⟩ ne
    refine isAdapted_mono2 w (fun l p k => forall_of_commuting_reductions_dvd (G := Γ) hK6 _ (hLower8 l p) fun u z v' => has_small_quotient_mono (fun _ x => x) (Nat.le_add_right _ _)
      (k _ v' fun a => z ?_)) (fin Γ _ _ A 1 (fun γ => (R.ρ true γ * (R.ρ false γ)⁻¹).1.1) Y _ K m (fun γ => by rw [mul_one]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.weightedColumnBlocks.four true) (G.weightedColumnBlocks.four false) hY (e0.trans hTrans) (fun i j => le_trans (by
          rw [one_apply]; split_ifs <;> simp) (e0.trans hTrans)) s1 s0 k1_2 k2)
    obtain rfl : gatherAt l u = v' := by simpa using a 1
    exact a
  · have hFalse := (hSz false _ q (hb.trans routing_lower_bound)).1
    obtain ⟨u, m, hK6, k1_2, k2, hLower8⟩ := r2 T hFalse ne
    exact isAdapted_mono2 w (fun l p k => forall_of_commuting_reductions_dvd (G := Γ) hK6 _ (hLower8 l p) fun u z => has_small_quotient_mono (fun _ x => x) (Nat.le_add_right _ _) (k _ _ z))
      (fin Γ _ _ A _ (fun γ => (R.ρ false (γ * T * γ⁻¹)).1.1) Y _ K m (fun γ => by rw [map_mul, map_mul, Subgroup.coe_inv Γ γ, map_inv]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.weightedColumnBlocks.four false) (G.weightedColumnBlocks.four false) hY (e0.trans hTrans) hFalse s0 s0 k1_2 k2)

theorem _root_.MixedShimura3.R.assemble_mixed_model_consequence (lv : F.CanonicalHeights2) (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties) (defectIdeal : LatticeIndexBound) (hRecursiveBound : FunctionalTranscendence.recursive_bound_spec) (bp : Siegel2.uniformHeightOrSubspace.UniformStatement) (ind : Siegel2.uniformHeightOrSubspace.InducedHomFamilyExists) (us : AnalyticDiscDistortionBound)
    (chartWithDiscriminant_holds : AnalyticDiscChainCover) (monoElt : algebraicPeriodicity) (gram_bound_holds : heightComparison3) (un : PolyGrowthCongruentIsUnipotent) (periodStatement : periodicCurveStatement) (weightedColumnBlocks : GradedFamilyAuxiliaryData) (gp : QuadraticFieldExtensionBound) (height_bound_of_growth_and_placement : SpanCongruenceBound) (ch : BoundedFrobeniusPrime) (hNormSmul : MainReduction3) : MixedShimura3.R.GeometryFromTransportAndInverse := by
  intro cg D c₀ d _
  obtain ⟨c1, h1⟩ := zilber_pink2 hRecursiveBound bp ind us chartWithDiscriminant_holds monoElt periodStatement ch D c₀
  obtain ⟨c2, h2⟩ := one2 energyBounds minLie defectIdeal gram_bound_holds weightedColumnBlocks gp height_bound_of_growth_and_placement (main_assembly2 lv gram_bound_holds un height_bound_of_growth_and_placement cg) hNormSmul D c₀
  refine ⟨(c1 + 2) * c2 + 5, fun g R e _ X h S Γ hX a1 a2 a3 hFourthArg hFifthArg hSixthArg a7 => ?_⟩
  obtain ⟨r, y, n, β, hBetaSpec, T, A, a, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 g R d e X h S Γ hX a1 a2 a3 hFourthArg hFifthArg hSixthArg a7
  refine ⟨r, y, n, β, hBetaSpec, T, hP, fun s hs U N v K κ hKappaE hKappaF => or_iff_not_imp_left.2 fun hNotLeft => ?_⟩
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hOneLeXK : 1 ≤ X + K := by linarith
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ hOneLeXK (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ hOneLeXK (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have cc : c2 ≤ (c1 + 2) * c2 + 5 := by nlinarith
  have H := fun i => h2 g _ _ e _ S Γ A a _ (hG.modularAction fun j => cond j (α * (κ i)⁻¹) α) hα s hs _ N _ K (bracketClosed_action α hKappaE)
    (Ab.cellProjection_conj (isAut_unipotent_real α) hKappaF) fun k => hNotLeft (small_mono27 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ hX1 (by nlinarith)) (arithmetic_action_inv_apply2 α.1 (R.pt false s.2.1) ▸ small_action α⁻¹ k))
  have hActionComp : ∀ i z, act2 (α * (κ i)⁻¹).1 (act2 (κ i).1 z) = act2 α.1 z := fun i z => (arithmeticAction_mul_apply _ _ _).trans (congrArg _ (arithmetic_action_inv_apply2 _ z))
  have p0 : 0 ≤ (X ^ c1 + K) ^ c2 := by positivity
  have A1 : ∀ i, IsAdapted ((X ^ c1 + K) ^ c2) fun l => (∃ b, HasTaggedMatrixLimit D (fun u => R.pt false (β i u).1) b ∧
      HasTaggedMatrixLimit D (fun u => R.pt true (β i u).1) (act2 (κ i).1 b)) → R.pt true s.2.1 ≠ act2 (κ i).1 (R.pt false s.2.1) →
      EntrywiseLimit {w | DoubleBracketRelation D (R.pt false s.2.1) v w} l fun w =>
        ∀ v', IsSpanQuotient K ((c1 + 2) * c2 + 5) fun γ : Γ => lam R l (gatherAt l w) v' (κ i) (T i) γ true := fun i => by
    refine IsAdapted.imp_of_const p0 fun ⟨b, l1, routing_lower_bound⟩ => IsAdapted.imp_of_const p0 fun ne => IsAdapted.mono le_rfl (fun l => avoidsSubspace_of_conj α fun w k v' => ?_)
      ((H i).1 (act2 α.1 b) ?_ ?_ fun z => ne ?_)
    · refine has_small_quotient_mono (fun γ q => ?_) cc (k (gatherAt l (α * (κ i)⁻¹).1.1 * v' * gatherAt l (α * (κ i)⁻¹).1⁻¹.1))
      have := conj_commutation_transfer l α (α * (κ i)⁻¹) (R.ρ true γ * κ i * (R.ρ false γ)⁻¹) q
      rw [show α * (κ i)⁻¹ * (R.ρ true γ * κ i * (R.ρ false γ)⁻¹) * α⁻¹ = α * (κ i)⁻¹ * R.ρ true γ * (α * (κ i)⁻¹)⁻¹ *
        (α * R.ρ false γ * α⁻¹)⁻¹ by group] at this
      exact this
    · have hActionCont : ∀ γ : D.level2 3, Continuous (act2 γ.1) := fun γ => (L.hgZero2 ℝ γ.1).mulVecLin.continuous_of_finiteDimensional
      refine ⟨mem_closure_of_tendsto (b := atTop) (f := fun (t : ℝ) j => act2 (cond j (α * (κ i)⁻¹) α).1 (R.pt j (β i (t * I)).1))
        (tendsto_pi_nhds.2 fun j => ?_) ((eventually_gt_atTop (0 : ℝ)).mono fun t ht =>
        ⟨_, (hP.monoElt i).2 (t * I) (by simpa [upperHalf] using ht), rfl⟩), fun _ => arithmeticAction_mem_of_terms α l1.1⟩
      cases j
      · exact ((hActionCont α).tendsto _).comp l1.2
      · have := ((hActionCont (α * (κ i)⁻¹)).tendsto _).comp routing_lower_bound.2
        rw [hActionComp] at this
        exact this
    · rintro (_ | _)
      · exact eqv_arithmeticAction α ((hE i false).2 b l1)
      · have := eqv_arithmeticAction (α * (κ i)⁻¹) ((hE i true).2 _ routing_lower_bound)
        rw [hActionComp] at this
        exact this
    · exact (arithmetic_action_inv_apply2 (α * (κ i)⁻¹).1 _).symm.trans ((congrArg _ (Eq.trans z (hActionComp i _).symm)).trans (arithmetic_action_inv_apply2 _ _))
  have A2 : ∀ i, IsAdapted ((X ^ c1 + K) ^ c2) fun l => R.ρ false (T i) ≠ 1 → EntrywiseLimit {w | DoubleBracketRelation D (R.pt false s.2.1) v w} l fun w =>
      ∀ v', IsSpanQuotient K ((c1 + 2) * c2 + 5) fun γ : Γ => lam R l (gatherAt l w) v' (κ i) (T i) γ false := fun i => by
    refine IsAdapted.imp_of_const p0 fun ne => IsAdapted.mono le_rfl (fun l => avoidsSubspace_of_conj α fun w k _ => has_small_quotient_mono (fun γ q => ?_) cc k) ((H i).2 (T i)
      ((congrArg (Eqv D _ _) (action_conj_comm α _ _)).mpr (eqv_arithmeticAction α (hE i false).1)) fun z => ne ((MulAut.conj α).map_eq_one_iff.1 z))
    have := conj_commutation_transfer l α α (R.ρ false (γ * T i * γ⁻¹)) q
    rw [← reduction_mul4 l α.1.1, ← reduction_mul4 l (α.1.1 * w)] at this
    exact this
  refine isAdapted_mono2 ?_ (fun l p k => ?_) (isAdapted_exclude_small_primes (n + n) (combine_exceptional_moduli _ _ A1 A2))
  · have := hP.card
    have e1 : (n : ℝ) * (2 * (X ^ c1 + K) ^ c2) ≤ (X + K) * ((X + K) ^ 3 * ((X + K) ^ (c1 + 2)) ^ c2) := by
      have : 2 ≤ (X + K) ^ 3 := le_trans (by linarith) (le_self_pow₀ hOneLeXK three_ne_zero)
      gcongr; linarith
    have e2 : ((n + n : ℕ) : ℝ) ≤ (X + K) ^ 2 := by push_cast; nlinarith
    have hMulLe := le_mul_of_one_le_right (a := (X + K) ^ 2 * (X + K) ^ 2) (by positivity) (one_le_pow₀ (n := c2) (one_le_pow₀ (n := c1 + 2) hOneLeXK))
    calc _ ≤ 2 * ((X + K) ^ 4 * ((X + K) ^ (c1 + 2)) ^ c2) := by
          linarith [mul_le_mul e2 e2 (by positivity) (by positivity)]
      _ ≤ (X + K) * ((X + K) ^ 4 * ((X + K) ^ (c1 + 2)) ^ c2) := by gcongr; linarith
      _ = _ := by rw [← pow_mul]; ring
  · obtain ⟨w, m, z⟩ := card_avoiding_permutations_bound (ι := Fin n ⊕ Fin n) (P := Sum.elim _ _) p (by simpa using k.1)
      (Sum.forall.2 ⟨fun i => avoidsSubspace_imp fun a => avoidsSubspace_imp ((k.2 i).1 a), fun i => avoidsSubspace_imp (k.2 i).2⟩)
    exact ⟨w, m, fun i v' => ⟨fun a b => z (.inl i) a b v', fun a => z (.inr i) a v'⟩⟩

end PureShimura2.FinitenessEstimates.ExponentAssembly
