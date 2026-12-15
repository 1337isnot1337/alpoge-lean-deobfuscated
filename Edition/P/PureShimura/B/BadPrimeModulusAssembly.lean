/- Reading edition
Bounds bad primes by an integer of exponential size where twisted matrix cocycles fail to
be generic. Combines lattice span, level and core dichotomy lemmas to prove the main
assembly statement.
-/

import P.PureShimura.F.FrameReductionData
import P.Siegel.C.ConjugatedRepresentationsAndSmallQuotients
import P.Siegel.M.MonotonicityAndModulusCombination

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FinitenessEstimates.encodedChartWitness
open Matrix Complex PureShimura2.Datum2 PureShimura2.H Filter Topology Metric
open MvPolynomial (eval)
open Siegel2.uniformHeightOrSubspace (Control RelChain IsWellSeparated hPrimeCase valuation_condition_algebraic_iff IsMaximalFiber IsHeightBounded3 complexify2 upperRay IsShortProduct IsSpanQuotient IsAffineModFour placeDividesInt combine_exceptional_moduli)
open Siegel2.AnalyticUniformization (upperHalf)
open PureShimura2.FunctionalTranscendence (ActionDatum ParameterFiberPair StepFiber IsEquivariantSheetCover actFiber act5 SubFamily Point3)
open Siegel2.uniformHeightOrSubspace.G (has_small_quotient_mono two_le_exp_of_two_le)
variable {D : Datum2}

theorem isLinearApproach_mono {n : ℕ} {A : SquareMatrix n ℤ} {B B' : ℝ} (h : Control B A) (l : B ≤ B') : Control B' A := fun i j => (h i j).trans l
theorem scale_le_level_bound {B : ℝ} (h : 2 ≤ B) (c : ℕ) : B ≤ B ^ (c + 1) := le_self_pow₀ (one_le_two.trans h) c.succ_ne_zero
theorem small_mono27 {y : Vec2 D.n ℝ} {Y Y' : ℝ} (h : Y ≤ Y') : Small2 D y Y → Small2 D y Y' :=
  fun ⟨n, N, a, b, c, d, e⟩ => ⟨n, N, a, b, c, d, e.trans h⟩
theorem reduction_mul4 {n : ℕ} (l : ℕ) (a b : SquareMatrix n ℤ) : gatherAt l (a * b) = gatherAt l a * gatherAt l b := Matrix.map_mul (f := Int.castRingHom (ZMod l))
theorem conj_commutation_transfer (l : ℕ) (α δ x : D.level2 3) {v : SquareMatrix D.n ℤ} {w : SquareMatrix D.n (ZMod l)} (h : gatherAt l x.1.1 * gatherAt l v = w * gatherAt l x.1.1) :
    gatherAt l (δ * x * α⁻¹).1.1 * gatherAt l (α.1.1 * v * α.1⁻¹.1) = gatherAt l δ.1.1 * w * gatherAt l δ.1⁻¹.1 * gatherAt l (δ * x * α⁻¹).1.1 := by
  have k : ∀ (γ : D.level2 3) (z : SquareMatrix D.n (ZMod l)), gatherAt l γ.1⁻¹.1 * (gatherAt l γ.1.1 * z) = z := fun γ z => by
    rw [← mul_assoc, show gatherAt l γ.1⁻¹.1 * gatherAt l γ.1.1 = 1 from (L.cast_integral_matrix_inv_products γ.1).2, one_mul]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, reduction_mul4, mul_assoc, k]
  rw [← mul_assoc (gatherAt l x.1.1), h, mul_assoc]

theorem twistMap2 {G : Type} [Group G] (σ σ' : G →* D.level2 3) (h : ∀ γ, sameValueAt 4 (σ γ).1.1 1) (h' : ∀ γ, sameValueAt 4 (σ' γ).1.1 1)
    (y : SquareMatrix D.n ℤ) : IsAffineModFour fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1 := fun γ => by
  obtain ⟨p, hp⟩ := congr_four_iff.1 (h γ)
  obtain ⟨q, hq⟩ := congr_four_iff.1 (h' γ⁻¹)
  rw [map_inv] at hq
  refine ⟨(AddMonoidHom.mulRight (1 + 4 • q)).comp (AddMonoidHom.mulLeft p) + AddMonoidHom.mulRight q, fun δ => ?_⟩
  simp only [map_mul, _root_.mul_inv_rev, Subgroup.coe_mul, Units.val_mul, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.coe_mulLeft, AddMonoidHom.coe_mulRight]
  rw [hp, hq]
  noncomm_ring

theorem fin (height_bound_of_growth_and_placement : SpanCongruenceBound) (gp : QuadraticFieldExtensionBound) (D : Datum2) (c₁ c₂ : ℕ) : ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* D.level2 3) (A : Set G)
    (y : SquareMatrix D.n ℤ) (o : G → SquareMatrix D.n ℤ) (Y B : ℝ) (K m : ℕ), (∀ γ, o γ = (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) → B = Real.exp Y ^ c₁ →
    Submonoid.closure A = ⊤ → (∀ γ, sameValueAt 4 (σ γ).1.1 1) → (∀ γ, sameValueAt 4 (σ' γ).1.1 1) → 2 ≤ Y → 2 ≤ B → Control B y → TaggedSlotIndex σ A B →
    TaggedSlotIndex σ' A B → 0 < m → (m : ℝ) ≤ B ^ c₂ → ∃ levelPowerOperator : ℕ, 0 < levelPowerOperator ∧ (levelPowerOperator : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime →
      ¬ l ∣ levelPowerOperator → ∀ v v' : SquareMatrix D.n (ZMod l), ((∀ γ, gatherAt l (o γ) * v = v' * gatherAt l (o γ)) → l ∣ m) →
        IsSpanQuotient K c fun γ => gatherAt l (o γ) * v = v' * gatherAt l (o γ) := by
  obtain ⟨c₃, height_bound_of_growth_and_placement⟩ := height_bound_of_growth_and_placement D
  obtain ⟨c₄, gp⟩ := gp D.n
  obtain ⟨c, hc⟩ := scale2 (c₁ * c₂ + c₁ * (c₃ + 1)) (c₄ + 1)
  refine ⟨c + c₄, fun G _ σ σ' A y o Y B K m ho e gen f f' hY hB hy s s' m1 hCond => ?_⟩
  obtain rfl := funext ho
  subst e
  obtain ⟨b, -⟩ := height_bound_of_growth_and_placement G σ σ' A y _ hB hy s s'
  obtain ⟨levelPowerOperator, n1, hN1Bound, hGpSpec⟩ := gp G _ A K ((Real.exp Y ^ c₁) ^ (c₃ + 1)) gen (twistMap2 σ σ' f f' y) (hB.trans (scale_le_level_bound hB _))
    fun k γ hw => isLinearApproach_mono (b k γ hw).1
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  refine ⟨m * levelPowerOperator, Nat.mul_pos m1 n1, ?_, fun l hl hd v v' h => ?_⟩
  · have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have hW : 2 ≤ Y + K := by linarith
    rw [Nat.cast_mul]
    refine (mul_le_mul hCond hN1Bound (by positivity) (by positivity)).trans ?_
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

def IsAdapted (W : ℝ) (p : ℕ → Prop) : Prop := ∃ levelPowerOperator : ℕ, 0 < levelPowerOperator ∧ (levelPowerOperator : ℝ) ≤ Real.exp W ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ levelPowerOperator → p l
theorem IsAdapted.mono {W W' : ℝ} {p p' : ℕ → Prop} (l : W ≤ W') (h : ∀ l, p l → p' l) : IsAdapted W p → IsAdapted W' p' :=
  fun ⟨N, a, b, c⟩ => ⟨N, a, b.trans (Real.exp_le_exp.2 l), fun l x y => h l (c l x y)⟩
theorem IsAdapted.imp_of_const {W : ℝ} {q : Prop} {p : ℕ → Prop} (l : 0 ≤ W) (h : q → IsAdapted W p) : IsAdapted W fun l => q → p l := by
  by_cases k : q
  exacts [(h k).mono le_rfl fun _ a _ => a, ⟨1, one_pos, Nat.cast_one.trans_le (Real.one_le_exp l), fun _ _ _ a => absurd a k⟩]

theorem one2 (gram_bound_holds : heightComparison3) (weightedColumnBlocks : GradedFamilyAuxiliaryData) (gp : QuadraticFieldExtensionBound) (height_bound_of_growth_and_placement : SpanCongruenceBound) (main_assembly2 : periodBound) (en : LieEnvelopeDimensionCondition) (hNormSmul : MainReduction3) (D : Datum2) (c₀ : ℕ) : ∃ c : ℕ,
    ∀ (g : ActionDatum) (R : pairConsistencyIndicator D g) (d e : Type) [Fintype d] [Fintype e] h (S : Set (ParameterFiberPair g d e)) Γ A a Y, FrameReduction c₀ R h S Γ A a Y →
    ‖R.pt false (a.β 0)‖ ≤ Real.exp Y → ∀ s ∈ S, ∀ U (N : ℕ) v (K : ℕ), IsSubalgebraAdmissible D U (R.pt false s.2.1) → D.IsCellProjection U N v →
    (N : ℝ) ≤ Real.exp Y → ¬ Small2 D (R.pt false s.2.1) (Y ^ c) →
    (∀ b, (fun _ => b) ∈ weightPairs R S → (∀ j, Eqv D (Real.exp Y) (R.pt j (a.β 0)) b) → R.pt true s.2.1 ≠ R.pt false s.2.1 →
      IsAdapted ((Y + K) ^ c) fun l => ∀ v', IsSpanQuotient K c fun γ : Γ =>
        gatherAt l (R.ρ true γ * (R.ρ false γ)⁻¹).1.1 * gatherAt l v = v' * gatherAt l (R.ρ true γ * (R.ρ false γ)⁻¹).1.1) ∧
    ∀ T : Γ, Eqv D (Real.exp Y) (R.pt false (a.β 0)) (act2 (R.ρ false T).1 (R.pt false (a.β 0))) → R.ρ false T ≠ 1 →
      IsAdapted ((Y + K) ^ c) fun l => IsSpanQuotient K c fun γ : Γ => Commute (gatherAt l (R.ρ false (γ * T * γ⁻¹)).1.1) (gatherAt l v) := by
  obtain ⟨c₁, gram_bound_holds⟩ := gram_bound_holds D
  obtain ⟨c₂, main_assembly2⟩ := main_assembly2 D
  obtain ⟨c₃, fin⟩ := fin height_bound_of_growth_and_placement gp D ((c₁ + 1) * (c₁ + 1) * (c₁ + 1)) c₂
  obtain ⟨c₄, en⟩ := en D
  obtain ⟨gaussConst, hNormSmul⟩ := hNormSmul D c₀
  refine ⟨c₃ + (gaussConst + 1) * c₄, fun g R d e _ _ h S Γ A a Y P hb s hs U N v K ha hp hN hScaleChain => ?_⟩
  have G := P.hRelation3 weightedColumnBlocks
  have hY := P.two
  have ms := mem_weightPairs (R := R) P.cast_val_of_dvd.1 hs
  have hNotCore : ¬ Core (taggedConsistencyRows R Γ false) v (R.pt false s.2.1) := fun k => by
    obtain ⟨τ, hτ, U', N', h1, h2, h3, h4⟩ := hNormSmul g R Γ _ A a Y G hb
    refine hScaleChain (small_mono27 ?_ (en Γ _ _ A _ G.weightedColumnBlocks G.gen (hY.trans (scale_le_level_bound hY gaussConst)) _ ms τ hτ U N v U' N' ha hp k h1 h2
      (h3.trans (pow_le_pow_right₀ (by linarith) gaussConst.le_succ)) (h4 _ ms)))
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
  obtain ⟨r1, r2⟩ := main_assembly2 Γ _ _ A _ G.weightedColumnBlocks G.gen (e0.trans hTrans) _ ms U N v (L.compatible_of_admissible ha.1) hp (hN.trans hTrans) s0
  have w : (Y + K) ^ c₃ ≤ (Y + K) ^ (c₃ + (gaussConst + 1) * c₄) :=
    pow_le_pow_right₀ (by linarith [K.cast_nonneg (α := ℝ)]) (Nat.le_add_right _ _)
  refine ⟨fun b hbSpec q ne => ?_, fun T q ne => ?_⟩
  · have s1 : TaggedSlotIndex (taggedConsistencyRows R Γ true) A _ := fun γ m => hSz true _ (P.eq γ m true) ((sz _ (hbSpec.2 true) _ (m0 true) (eqv_symm2 (q true)) _ l1
      ((sz _ (m0 false) _ (hbSpec.2 true) (q false) _ le_rfl hb).1.trans (up le_rfl))).1.trans (up l1))
    obtain ⟨m, k1_2, k2, hLower8⟩ := (r1 s1 ⟨b, hbSpec⟩ ne).resolve_left hNotCore
    exact IsAdapted.mono w (fun l k v' => has_small_quotient_mono (fun _ x => x) (Nat.le_add_right _ _) (k _ v' (hLower8 l v')))
      (fin Γ _ _ A 1 (fun γ => (R.ρ true γ * (R.ρ false γ)⁻¹).1.1) Y _ K m (fun γ => by rw [mul_one]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.weightedColumnBlocks.four true) (G.weightedColumnBlocks.four false) hY (e0.trans hTrans) (fun i j => le_trans (by
          rw [one_apply]; split_ifs <;> simp) (e0.trans hTrans)) s1 s0 k1_2 k2)
  · have hTMem := (hSz false _ q (hb.trans routing_lower_bound)).1
    obtain ⟨m, k1_2, k2, hLower8⟩ := (r2 T hTMem ne).resolve_left hNotCore
    exact IsAdapted.mono w (fun l k => has_small_quotient_mono (fun _ x => x) (Nat.le_add_right _ _) (k _ _ (hLower8 l)))
      (fin Γ _ _ A _ (fun γ => (R.ρ false (γ * T * γ⁻¹)).1.1) Y _ K m (fun γ => by rw [map_mul, map_mul, Subgroup.coe_inv Γ γ, map_inv]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.weightedColumnBlocks.four false) (G.weightedColumnBlocks.four false) hY (e0.trans hTrans) hTMem s0 s0 k1_2 k2)

theorem main_assembly_holds : MainAssemblyReduction := by
  intro _ _ _ auxLemma bp ind us chartWithDiscriminant_holds monoElt gram_bound_holds auxStep weightedColumnBlocks gp height_bound_of_growth_and_placement consequence_of_common_and_shared main_assembly2 en ch hNormSmul D c₀ d _
  obtain ⟨c1, h1⟩ := zilber_pink2 auxLemma bp ind us chartWithDiscriminant_holds monoElt auxStep ch D c₀
  obtain ⟨c2, h2⟩ := one2 gram_bound_holds weightedColumnBlocks gp height_bound_of_growth_and_placement main_assembly2 en hNormSmul D c₀
  obtain ⟨_, consequence_of_common_and_shared⟩ := consequence_of_common_and_shared D
  refine ⟨(c1 + 2) * c2 + 2, fun g R e _ X h S Γ hX a1 a2 a3 hIterTwoPowAck hIterTwoPowLeAck hIterAckFourLe a7 => ?_⟩
  obtain ⟨r, y, n, β, hBetaSpec, T, A, a, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 g R d e X h S Γ hX a1 a2 a3 hIterTwoPowAck hIterTwoPowLeAck hIterAckFourLe a7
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

end PureShimura2.FinitenessEstimates.encodedChartWitness
