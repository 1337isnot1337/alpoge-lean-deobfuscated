/- Reading edition
Packages the bad-prime and core-modulus lemmas as explicit constant schedules and proves
arithmetic relations between their exponents, assembling the constants required in the
final reduction.
-/

import P.PureShimura.E.ExplicitExponentSchedules
import P.PureShimura.B.BadPrimeModulusAssembly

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
open Siegel2.uniformHeightOrSubspace.G (has_small_quotient_mono two_le_exp_of_two_le)
def levelBoundRows (D : Datum2) (c₁ c₂ : ℕ) := rowSchedule fun h : SpanCongruenceBound ∧ QuadraticFieldExtensionBound => fin h.1 h.2 D c₁ c₂
def coreModulusRows (D : Datum2) (c₀ : ℕ) := rowSchedule fun h : (heightComparison3 ∧ GradedFamilyAuxiliaryData ∧ QuadraticFieldExtensionBound) ∧ SpanCongruenceBound ∧ periodBound ∧ LieEnvelopeDimensionCondition ∧ MainReduction3 =>
  one2 h.1.1 h.1.2.1 h.1.2.2 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 D c₀

theorem combined_bound3 (height_bound_of_growth_and_placement : PureShimuraBounds2.H.chartConst2 D c₃) (gp : PureShimuraBounds2.H.dimensionConst D.n c₄) : levelBoundRows D c₁ c₂ (c₁ * c₂ + c₁ * (c₃ + 1) + (c₄ + 1) + c₄) := by
  have hc := PureShimuraBounds2.H.doubleCoverPoly (K := c₁ * c₂ + c₁ * (c₃ + 1)) (a := c₁ * c₂ + c₁ * (c₃ + 1)) (by push_cast; exact le_rfl) (c₄ + 1)
  generalize c₁ * c₂ + c₁ * (c₃ + 1) + (c₄ + 1) = c at hc ⊢
  refine fun G _ σ σ' A y o Y B K m ho e gen f f' hY hB hy s s' m1 hM2 => ?_
  obtain rfl := funext ho
  subst e
  obtain ⟨b, -⟩ := height_bound_of_growth_and_placement G σ σ' A y _ hB hy s s'
  obtain ⟨n0, n1, hN1Bound, hGpSpec⟩ := gp G _ A K ((Real.exp Y ^ c₁) ^ (c₃ + 1)) gen (twistMap2 σ σ' f f' y) (hB.trans (scale_le_level_bound hB _))
    fun k γ hw => isLinearApproach_mono (b k γ hw).1
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  refine ⟨m * n0, Nat.mul_pos m1 n1, ?_, fun l hl hd v v' h => ?_⟩
  · have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have hW : 2 ≤ Y + K := by linarith
    rw [Nat.cast_mul]
    refine (mul_le_mul hM2 hN1Bound (by positivity) (by positivity)).trans ?_
    simp only [← pow_mul, ← pow_add]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 (le_trans ?_ ((hc _ hW).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right c c₄))))
    have h1 : ((K : ℝ) + 2) ^ c₄ ≤ (Y + K) ^ c₄ := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : 1 ≤ (Y + K) ^ c₄ := one_le_pow₀ (by linarith)
    push_cast
    rw [pow_succ, ← mul_assoc]
    refine mul_le_mul ?_ (by linarith) (by linarith) (by positivity)
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) h2) (mul_le_mul_of_nonneg_left h1 (by positivity))
  · exact (hGpSpec l hl (fun k => hd (k.mul_left _)) ((AddMonoidHom.mulRight v - AddMonoidHom.mulLeft v').comp
      (Int.castRingHom (ZMod l)).mapMatrix.toAddMonoidHom)).elim (fun k => (hd ((h fun γ => sub_eq_zero.1 (k γ)).mul_right _)).elim)
      (has_small_quotient_mono (fun _ k => sub_eq_zero.2 k) (by omega))
theorem combine_finiteness_exponents (weightedColumnBlocks : GradedFamilyAuxiliaryData) (gram_bound_holds : PureShimuraBounds2.H.killingPositivityConst D c₁) (main_assembly2 : PureShimuraBounds2.H.reducedFinitenessBound D c₂) (fin : levelBoundRows D ((c₁ + 1) * (c₁ + 1) * (c₁ + 1)) c₂ c₃)
    (en : PureShimuraBounds2.H.transferConst2 D c₄) (hNormSmul : PureShimuraBounds2.H.scheduledBound D c₀ stepCount) : coreModulusRows D c₀ (c₃ + (stepCount + 1) * c₄) := by
  refine fun g R d e _ _ h S Γ A a Y P hb s hs U N v K ha hp hN hKBound => ?_
  have G := P.hRelation3 weightedColumnBlocks
  have hY := P.two
  have ms := mem_weightPairs (R := R) P.cast_val_of_dvd.1 hs
  have hNotCore : ¬ Core (taggedConsistencyRows R Γ false) v (R.pt false s.2.1) := fun k => by
    obtain ⟨τ, hτ, U', N', h1, h2, h3, h4⟩ := hNormSmul g R Γ _ A a Y G hb
    refine hKBound (small_mono27 ?_ (en Γ _ _ A _ G.weightedColumnBlocks G.gen (hY.trans (scale_le_level_bound hY stepCount)) _ ms τ hτ U N v U' N' ha hp k h1 h2
      (h3.trans (pow_le_pow_right₀ (by linarith) stepCount.le_succ)) (h4 _ ms)))
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _)
  have e0 := two_le_exp_of_two_le hY
  have l1 := scale_le_level_bound e0 c₁
  have routing_lower_bound := l1.trans (scale_le_level_bound (e0.trans l1) c₁)
  have exists_singleton_norm_lower_bound := routing_lower_bound.trans (scale_le_level_bound (e0.trans routing_lower_bound) c₁)
  have m0 : ∀ j, R.pt j (a.β 0) ∈ D.X := (G.base.2.2.2 0 (mem_ball_self G.base.1.1)).2
  have sz := fun y m y' m' (q : Eqv D (Real.exp Y) y y') B (l : Real.exp Y ≤ B) =>
    ((((gram_bound_holds y m).2 y' m').2 _ q).2 B (e0.trans l) l)
  have up : ∀ {B : ℝ}, Real.exp Y ≤ B → B ^ c₁ ≤ B ^ (c₁ + 1) := fun l => pow_le_pow_right₀ (by linarith) c₁.le_succ
  have rowSchedule := fun j (γ : D.level2 3) q n => ((sz _ (m0 j) _ (arithmeticAction_mem_of_terms γ (m0 j)) q _ routing_lower_bound n).2 _ γ.2 rfl).imp (isLinearApproach_mono · (up routing_lower_bound))
    (isLinearApproach_mono · (up routing_lower_bound))
  have s0 : TaggedSlotIndex (taggedConsistencyRows R Γ false) A _ := fun γ m => rowSchedule false _ (P.eq γ m false) (hb.trans routing_lower_bound)
  obtain ⟨r1, r2⟩ := main_assembly2 Γ _ _ A _ G.weightedColumnBlocks G.gen (e0.trans exists_singleton_norm_lower_bound) _ ms U N v (L.compatible_of_admissible ha.1) hp (hN.trans exists_singleton_norm_lower_bound) s0
  have w : (Y + K) ^ c₃ ≤ (Y + K) ^ (c₃ + (stepCount + 1) * c₄) :=
    pow_le_pow_right₀ (by linarith [K.cast_nonneg (α := ℝ)]) (Nat.le_add_right _ _)
  refine ⟨fun b hbSpec q ne => ?_, fun T q ne => ?_⟩
  · have s1 : TaggedSlotIndex (taggedConsistencyRows R Γ true) A _ := fun γ m => rowSchedule true _ (P.eq γ m true) ((sz _ (hbSpec.2 true) _ (m0 true) (eqv_symm2 (q true)) _ l1
      ((sz _ (m0 false) _ (hbSpec.2 true) (q false) _ le_rfl hb).1.trans (up le_rfl))).1.trans (up l1))
    obtain ⟨m, k1_2, k2, hLower8⟩ := (r1 s1 ⟨b, hbSpec⟩ ne).resolve_left hNotCore
    exact IsAdapted.mono w (fun l k v' => has_small_quotient_mono (fun _ x => x) (Nat.le_add_right _ _) (k _ v' (hLower8 l v')))
      (fin Γ _ _ A 1 (fun γ => (R.ρ true γ * (R.ρ false γ)⁻¹).1.1) Y _ K m (fun γ => by rw [mul_one]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.weightedColumnBlocks.four true) (G.weightedColumnBlocks.four false) hY (e0.trans exists_singleton_norm_lower_bound) (fun i j => le_trans (by
          rw [one_apply]; split_ifs <;> simp) (e0.trans exists_singleton_norm_lower_bound)) s1 s0 k1_2 k2)
  · have hTMem := (rowSchedule false _ q (hb.trans routing_lower_bound)).1
    obtain ⟨m, k1_2, k2, hLower8⟩ := (r2 T hTMem ne).resolve_left hNotCore
    exact IsAdapted.mono w (fun l k => has_small_quotient_mono (fun _ x => x) (Nat.le_add_right _ _) (k _ _ (hLower8 l)))
      (fin Γ _ _ A _ (fun γ => (R.ρ false (γ * T * γ⁻¹)).1.1) Y _ K m (fun γ => by rw [map_mul, map_mul, Subgroup.coe_inv Γ γ, map_inv]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.weightedColumnBlocks.four false) (G.weightedColumnBlocks.four false) hY (e0.trans exists_singleton_norm_lower_bound) hTMem s0 s0 k1_2 k2)
theorem secondary_bound_of_combined_bounds {c1 c2 : ℕ} (h1 : assemblyExponent D c₀ c1) (h2 : coreModulusRows D c₀ c2) (d : Type) [Fintype d] :
    PureShimuraBounds2.H.blockDecompositionConst D c₀ d ((c1 + 2) * c2 + 2) := by
  obtain ⟨_, consequence_of_common_and_shared⟩ := Ab.consequence_of_common_and_shared L.canonical_heights_holds3 D
  refine fun g R e _ X h S Γ hX a1 a2 a3 hA4 hA5 hAckLe a7 => ?_
  obtain ⟨r, y, n, β, hBetaSpec, T, A, a, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 g R d e X h S Γ hX a1 a2 a3 hA4 hA5 hAckLe a7
  refine ⟨r, y, n, β, hBetaSpec, T, hP, fun s hs U N v K κ hScaledLe hTagCap hFirstCardLe => or_iff_not_imp_left.2 fun hNotLeft => ?_⟩
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hOneLeXK : 1 ≤ X + K := by linarith
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ hOneLeXK (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ hOneLeXK (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have cc : c2 ≤ (c1 + 2) * c2 + 2 := by nlinarith
  have H := fun i => h2 g _ _ e _ S Γ A a _ (hG.modularAction fun j => cond j (α * (κ i)⁻¹) α) hα s hs _ N _ K (bracketClosed_action α hScaledLe)
    ((consequence_of_common_and_shared U _ N v (L.compatible_of_admissible hScaledLe.1) hTagCap).2.2 _ α.2) (hFirstCardLe.trans (Real.exp_le_exp.2 hXY)) fun k => hNotLeft (small_mono27 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ hX1 (by nlinarith)) (arithmetic_action_inv_apply2 α.1 (R.pt false s.2.1) ▸ small_action α⁻¹ k))
  have hActionComp : ∀ i z, act2 (α * (κ i)⁻¹).1 (act2 (κ i).1 z) = act2 α.1 z := fun i z => (arithmeticAction_mul_apply _ _ _).trans (congrArg _ (arithmetic_action_inv_apply2 _ z))
  have p0 : 0 ≤ (X ^ c1 + K) ^ c2 := by positivity
  have A1 : ∀ i, IsAdapted ((X ^ c1 + K) ^ c2) fun l => (∃ b, HasTaggedMatrixLimit D (fun u => R.pt false (β i u).1) b ∧
      HasTaggedMatrixLimit D (fun u => R.pt true (β i u).1) (act2 (κ i).1 b)) → R.pt true s.2.1 ≠ act2 (κ i).1 (R.pt false s.2.1) →
      ∀ v', IsSpanQuotient K ((c1 + 2) * c2 + 2) fun γ : Γ => lam R l (gatherAt l v) v' (κ i) (T i) γ true := fun i => by
    refine IsAdapted.imp_of_const p0 fun ⟨b, l1, routing_lower_bound⟩ => IsAdapted.imp_of_const p0 fun ne => IsAdapted.mono le_rfl (fun l k v' => ?_)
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
  have A2 : ∀ i, IsAdapted ((X ^ c1 + K) ^ c2) fun l => R.ρ false (T i) ≠ 1 →
      ∀ v', IsSpanQuotient K ((c1 + 2) * c2 + 2) fun γ : Γ => lam R l (gatherAt l v) v' (κ i) (T i) γ false := fun i => by
    refine IsAdapted.imp_of_const p0 fun ne => IsAdapted.mono le_rfl (fun l k _ => has_small_quotient_mono (fun γ q => ?_) cc k) ((H i).2 (T i)
      ((congrArg (Eqv D _ _) (action_conj_comm α _ _)).mpr (eqv_arithmeticAction α (hE i false).1)) fun z => ne ((MulAut.conj α).map_eq_one_iff.1 z))
    have := conj_commutation_transfer l α α (R.ρ false (γ * T i * γ⁻¹)) q
    rw [← reduction_mul4 l α.1.1, ← reduction_mul4 l (α.1.1 * v)] at this
    exact this
  refine IsAdapted.mono ?_ (fun l k i v' => ⟨fun x z => (k i).1 x z v', fun x => (k i).2 x v'⟩) (combine_exceptional_moduli _ _ A1 A2)
  have := hP.card
  calc (n : ℝ) * (2 * (X ^ c1 + K) ^ c2) ≤ (X + K) * ((X + K) * ((X + K) ^ (c1 + 2)) ^ c2) := by gcongr <;> linarith
    _ = _ := by rw [← pow_mul]; ring
theorem geometryFromTransportAndInverse_holds : PureShimuraBounds2.H.GeometryFromTransportAndInverse := fun core bp two ind weightedColumnBlocks g1 D R c₀ d _ z hRelMass => by
  have hZProp := z.hundred_le_lam
  obtain ⟨⟨_, l1, eq⟩, ⟨_, routing_lower_bound, height_bound_of_growth_and_placement⟩, ⟨_, exists_singleton_norm_lower_bound, gp⟩, ⟨_, hRoutingCost, main_assembly2⟩, ⟨_, hOverflowLe, en⟩, ⟨_, hHSuccLe, ch⟩, _, hBLeT, hNormSmul⟩ := g1 D R c₀ z hRelMass
  obtain ⟨_, hBpSpec, bp⟩ := PureShimuraBounds2.H.ofE (bp R hZProp)
  obtain ⟨_, hTwoSpec, two⟩ := PureShimuraBounds2.H.ofE (two R hZProp)
  obtain ⟨_, hUsSpec, us⟩ := z.us
  refine ⟨_, ?_, secondary_bound_of_combined_bounds (bound_of_component_bounds core ind bp (chartGenerationExponent_of_principal two) ch (fiberEquivalenceExponent_of_bound us) (transportExponent_six_mul us) (rowSchedule_trivial_bound _ _ _))
    (combine_finiteness_exponents weightedColumnBlocks eq main_assembly2 (combined_bound3 height_bound_of_growth_and_placement gp) en hNormSmul) d⟩
  clear eq height_bound_of_growth_and_placement gp main_assembly2 en ch hNormSmul bp two us
  repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hZProp (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hZProp | apply PureShimuraBounds2.Setup6.segmentProfile hZProp
end PureShimura2.FinitenessEstimates.encodedChartWitness
