/- Reading edition
Rewrites clamped rounding as an integer cast and describes clamped stage steps as suprema
of jets. Proves ceiling invariance for zero, clamped and combined stages. Embeds shifted
jet subspaces into combined stage steps. Bounds the sampled jet dimension loss above by
the square root of q times the distance to the combined stage. The `Probabilistic`
namespace states no probability result. The name `hIndexBound12` carries two meanings.
The name `hNormEstimate` states θ < b, with no norm.
-/

module

public import P.Zeta.C.ClampedRoundingStageDefinitions
public import P.Zeta.S.ScaledFamilyDefectBoundTruncated
public import P.Zeta.S.ShiftedJetSpaceDimension
public import P.Zeta.S.ShiftedJetFiltrationSteps
public import P.Zeta.C.CeilingInvariantSums
public import P.Zeta.T.TruncatedJetShiftInclusions
public import P.Zeta.M.MultiplicationShiftInclusion

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.ClampedStage.ClampedCeiling

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone ZetaTheory.Probabilistic.JetComparison ZetaTheory.Probabilistic.JetComparison.Preliminaries

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem le_natCast_iff_ceil_le (a : ℝ) (m : ℕ) : a ≤ (m : ℝ) ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ (m : ℝ) := by
  have h1 : ((m : ℤ) : ℝ) = (m : ℝ) := Int.cast_natCast m
  rw [← h1, Int.cast_le, Int.ceil_le]

theorem le_intCast_iff_ceil_le (a : ℝ) (m : ℤ) : a ≤ (m : ℝ) ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ (m : ℝ) := by
  rw [Int.cast_le, Int.ceil_le]

theorem zeroFiltration_step_eq (q : ℕ) (a : ℝ) :
    (shiftedJetFiltration (0 : M.F) q).step a = productSub fun j : Fin q => if a ≤ ((j : ℕ) : ℝ) then ⊤ else ⊥ := by
  simp only [shiftedJetFiltration, coordinateFiltration, IsFiltration.toFiltration_step, Filtration2.step_translate, Filtration2.zero_step, sub_nonpos]

theorem zeroFiltration_step_ceil (q : ℕ) (a : ℝ) :
    (shiftedJetFiltration (0 : M.F) q).step a = (shiftedJetFiltration (0 : M.F) q).step ((⌈a⌉ : ℤ) : ℝ) := by
  rw [zeroFiltration_step_eq, zeroFiltration_step_eq]
  simp only [le_natCast_iff_ceil_le a]

theorem clampedRound_eq_intCast (κ : ℝ) (b radius : ℕ) (θ x : ℝ) :
    clampedRound κ b radius θ x = (((b : ℤ) * ⌊min (max (x / κ + radius + θ) 0) (2 * (radius : ℝ)) / b⌋ : ℤ) : ℝ) := by
  unfold clampedRound
  push_cast
  ring

theorem clampedStage_step_eq_iSup (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b radius : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (clampedJetFiltration c g hg hκ b radius θ q).step a = ⨆ t ∈ {t | a ≤ clampedRound κ b radius θ t}, (c.step t).jets g q := by
  simp only [clampedJetFiltration, Filtration2.step_comp, SaturatedFiltration.jets, IsFiltration.toFiltration_step]

theorem clampedStage_step_ceil (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b radius : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (clampedJetFiltration c g hg hκ b radius θ q).step a = (clampedJetFiltration c g hg hκ b radius θ q).step ((⌈a⌉ : ℤ) : ℝ) := by
  rw [clampedStage_step_eq_iSup, clampedStage_step_eq_iSup]
  simp only [Set.mem_setOf_eq, clampedRound_eq_intCast, le_intCast_iff_ceil_le a]

theorem clampedCombinedStage_step_ceil (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b radius : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (clampedCombinedStage c g hg hκ b radius θ q).step a = (clampedCombinedStage c g hg hκ b radius θ q).step ((⌈a⌉ : ℤ) : ℝ) :=
  CeilSum.add_step_ceil_of_ceil (zeroFiltration_step_ceil q) (clampedStage_step_ceil c hg hκ b radius θ q) a

theorem shiftedJetSpace_le_clampedCombined_step (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b radius : ℕ} (hb : 1 ≤ b) (θ : ℝ) {q n : ℕ} (hn : 2 * radius ≤ n) (hnq : n ≤ q) :
    shiftedJetSpace q radius (n - 2 * radius) (sampledJetSpace g radius b (fun i => c.step (κ * ((i : ℝ) - radius - θ)))) ≤
      (clampedCombinedStage c g hg hκ b radius θ q).step (n : ℝ) := by
  have hKappaNeZero : κ ≠ 0 := hκ.ne'
  have hBPos : (0 : ℝ) < b := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos hb
  have hxi : ∀ t x : ℝ, x ≤ clampedRound κ b radius θ t → (c.step t).jets g q ≤ (clampedJetFiltration c g hg hκ b radius θ q).step x := by
    intro t x hx
    rw [clampedStage_step_eq_iSup]
    exact le_iSup₂_of_le t hx le_rfl
  have hStepTopOfNeg : ∀ x : ℝ, x < 0 → (clampedJetFiltration c g hg hκ b radius θ q).step x = ⊤ := by
    intro x hx
    refine top_unique ?_
    have hJetTop := (c.jets g hg q).top
    simp only [SaturatedFiltration.jets, IsFiltration.toFiltration_step] at hJetTop
    rw [← hJetTop]
    exact iSup_le fun t => hxi t x (hx.le.trans (clampedRound_nonneg κ b radius θ t))
  have hIndexBound12 : ∀ i ∈ sampledJetOrders radius b, i ≤ 2 * radius ∧ clampedRound κ b radius θ (κ * ((i : ℝ) - radius - θ)) = i := by
    intro i hi
    simp only [sampledJetOrders, Finset.mem_image, Finset.mem_Icc] at hi
    obtain ⟨k, ⟨_, hKLeDiv⟩, rfl⟩ := hi
    have hKbLeTwiceR : k * b ≤ 2 * radius :=
      calc k * b ≤ (2 * radius / b) * b := Nat.mul_le_mul_right _ hKLeDiv
        _ ≤ 2 * radius := Nat.div_mul_le_self _ _
    refine ⟨hKbLeTwiceR, ?_⟩
    have hle : ((k * b : ℕ) : ℝ) ≤ 2 * (radius : ℝ) := by exact_mod_cast hKbLeTwiceR
    unfold clampedRound
    rw [mul_div_cancel_left₀ _ hKappaNeZero]
    have h0 : ((k * b : ℕ) : ℝ) - radius - θ + radius + θ = ((k * b : ℕ) : ℝ) := by ring
    rw [h0, max_eq_left (Nat.cast_nonneg _), min_eq_left hle]
    have h3 : ((k * b : ℕ) : ℝ) / b = (k : ℝ) := by
      rw [div_eq_iff hBPos.ne']
      push_cast
      ring
    rw [h3, Int.floor_natCast]
    push_cast
    ring
  have hU : (shiftedJetFiltration (0 : M.F) q).step (n : ℝ) ≤ (clampedCombinedStage c g hg hκ b radius θ q).step (n : ℝ) := by
    show _ ≤ (shiftedJetFiltration (0 : M.F) q ⊞₂ clampedJetFiltration c g hg hκ b radius θ q).step (n : ℝ)
    rw [Filtration2.box_step_eq_iSup_int]
    refine le_iInf₂ fun c' hc' => le_iSup_of_le (n : ℝ) ?_
    rw [hStepTopOfNeg (c' - n) (by simp only [Set.mem_Iio] at hc'; linarith), inf_top_eq]
  have hV : ∀ i ∈ sampledJetOrders radius b, ((c.step (κ * ((i : ℝ) - radius - θ))).jets g i).map
      (multMatrix ((X : K[X]) ^ (n - i)) i q) ≤ (clampedCombinedStage c g hg hκ b radius θ q).step (n : ℝ) := by
    intro i hi
    obtain ⟨hILeTwiceRadius, hri⟩ := hIndexBound12 i hi
    have hILeN : i ≤ n := hILeTwiceRadius.trans hn
    have hStepComparison := JetShift.map_jets_le_jets_sup_zeroStep (c.step (κ * ((i : ℝ) - radius - θ))) hg hILeN hnq
    have hC := MultShift.map_multMatrix_le_zeroStep ((c.step (κ * ((i : ℝ) - radius - θ))).jets g i) (n - i) q
    have hJetStepLeSub : (shiftedJetFiltration (0 : M.F) q).step (n : ℝ) ≤ (shiftedJetFiltration (0 : M.F) q).step ((n - i : ℕ) : ℝ) :=
      (shiftedJetFiltration (0 : M.F) q).anti (by push_cast [hILeN]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    have hJC : (c.step (κ * ((i : ℝ) - radius - θ))).jets g q ⊓ (shiftedJetFiltration (0 : M.F) q).step ((n - i : ℕ) : ℝ) ≤
        (clampedCombinedStage c g hg hκ b radius θ q).step (n : ℝ) := by
      show _ ≤ (shiftedJetFiltration (0 : M.F) q ⊞₂ clampedJetFiltration c g hg hκ b radius θ q).step (n : ℝ)
      rw [Filtration2.box_step_eq_iSup_int]
      refine le_iInf₂ fun c' hc' => le_iSup_of_le ((n - i : ℕ) : ℝ) ?_
      rw [inf_comm]
      refine inf_le_inf_left _ (hxi _ _ ?_)
      rw [hri]
      simp only [Set.mem_Iio] at hc'
      push_cast [hILeN]
      linarith
    calc _ ≤ ((shiftedJetFiltration (0 : M.F) q).step (n : ℝ) ⊔ (c.step (κ * ((i : ℝ) - radius - θ))).jets g q) ⊓
          (shiftedJetFiltration (0 : M.F) q).step ((n - i : ℕ) : ℝ) := le_inf (hStepComparison.trans (le_of_eq (sup_comm _ _))) hC
      _ = (shiftedJetFiltration (0 : M.F) q).step (n : ℝ) ⊔ (c.step (κ * ((i : ℝ) - radius - θ))).jets g q ⊓
          (shiftedJetFiltration (0 : M.F) q).step ((n - i : ℕ) : ℝ) := sup_inf_assoc_of_le _ hJetStepLeSub
      _ ≤ _ := sup_le hU hJC
  unfold shiftedJetSpace
  rw [Nat.sub_add_cancel hn]
  refine sup_le ?_ hU
  rw [SubmoduleModel.Sub.map_le_iff_le_comap3]
  unfold sampledJetSpace
  refine iSup₂_le fun i hi => ?_
  have hILeTwiceRadius := (hIndexBound12 i hi).1
  rw [← SubmoduleModel.Sub.map_le_iff_le_comap3, SubmoduleModel.Sub.map_map2,
    Truncation.mulMatrix_mul_mulMatrix _ (by rw [natDegree_X_pow]; omega), ← pow_add,
    show n - 2 * radius + (2 * radius - i) = n - i by omega]
  exact hV i hi


theorem val_sub_val_inf_le_dist {L : Type*} [CompleteValuedLattice L] {S Y Z : L} (hS : S ≤ Y) :
    val S - val (S ⊓ Z) ≤ ValuedLattice.dist2 Z Y := by
  have m := ValuedLattice.val_sup_add_val_inf2 S Z
  have h1 : val (S ⊔ Z) ≤ val (Z ⊔ Y) := ValuedLattice.strict.monotone (sup_le (le_sup_right.trans' hS) le_sup_left)
  have h2 : val (Z ⊓ Y) ≤ val Z := ValuedLattice.strict.monotone inf_le_left
  unfold ValuedLattice.dist2
  linarith

theorem eq_of_mem_Ioc_sub_one {m n : ℕ} {a : ℝ} (hm : a ∈ Set.Ioc ((m : ℝ) - 1) m) (hn : a ∈ Set.Ioc ((n : ℝ) - 1) n) :
    m = n := by
  have h1 : ⌈a⌉ = (m : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [hm.1], by push_cast; exact hm.2⟩
  have h2 : ⌈a⌉ = (n : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [hn.1], by push_cast; exact hn.2⟩
  exact_mod_cast h1.symm.trans h2

end ZetaTheory.Probabilistic.ClampedStage.ClampedCeiling

namespace ZetaTheory.Probabilistic.ClampedStage

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone MeasureTheory ZetaTheory.Probabilistic.JetComparison ZetaTheory.Probabilistic.JetComparison.Preliminaries

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

open ClampedCeiling in
theorem excess_mul_le_sqrt_dist (hM : M.mass2 = 1) (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b radius : ℕ} (hb : 1 ≤ b) (hBDvd : b ∣ 2 * radius) {θ : ℝ} (hθ : 0 ≤ θ) (hNormEstimate : θ < b)
    {z : M.F} (hz : IsIntegerStep z radius) {q : ℕ} (hq : 2 * radius ≤ q) :
    ((q : ℝ) - (2 * radius : ℕ)) * sampledJetDimLoss g radius b (scaledStepFamily c κ radius θ) z ≤
      √(q : ℝ) * dist (shiftedJetFiltration (z.translate2 radius) q) (clampedCombinedStage c g hg hκ b radius θ q) := by
  show ((q : ℝ) - (2 * radius : ℕ)) * sampledJetDimLoss g radius b (fun i => c.step (κ * ((i : ℝ) - radius - θ))) z ≤ _
  classical
  have hIndexBound12 : ∀ n : ℕ, 2 * radius ≤ n → n ≤ q →
      sampledJetDimLoss g radius b (fun i => c.step (κ * ((i : ℝ) - radius - θ))) z ≤
        ValuedLattice.dist2 ((shiftedJetFiltration (z.translate2 radius) q).step (n : ℝ)) ((clampedCombinedStage c g hg hκ b radius θ q).step (n : ℝ)) := by
    intro n hn hnq
    have h := val_sub_val_inf_le_dist (Z := (shiftedJetFiltration (z.translate2 radius) q).step (n : ℝ))
      (shiftedJetSpace_le_clampedCombined_step c hg hκ hb θ hn hnq)
    rw [FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim] at h
    have hc := shiftedJetSpace_dim_diff_eq (M := M) (k := n - 2 * radius) (q := q) (by omega)
      (sampledJetSpace g radius b fun i => c.step (κ * ((i : ℝ) - radius - θ))) (jetStepSpace z radius)
    rw [← shiftedJetFiltration_step_natCast hz hn hnq] at hc
    unfold sampledJetDimLoss
    linarith
  have hint := Filtration2.integrable_step_dist_and_bound (shiftedJetFiltration (z.translate2 radius) q) (clampedCombinedStage c g hg hκ b radius θ q)
  have hconst : ∀ n : ℕ, ∀ a ∈ Set.Ioc ((n : ℝ) - 1) n,
      ValuedLattice.dist2 ((shiftedJetFiltration (z.translate2 radius) q).step a) ((clampedCombinedStage c g hg hκ b radius θ q).step a) =
        ValuedLattice.dist2 ((shiftedJetFiltration (z.translate2 radius) q).step (n : ℝ)) ((clampedCombinedStage c g hg hκ b radius θ q).step (n : ℝ)) := by
    intro n a ha
    have hc : ⌈a⌉ = (n : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [ha.1], by push_cast; exact ha.2⟩
    rw [shiftedJetFiltration_step_ceil hz q a, clampedCombinedStage_step_ceil c hg hκ b radius θ q a, hc, Int.cast_natCast]
  have hUnitIntervalIntegral : ∀ n : ℕ, ∫ a in Set.Ioc ((n : ℝ) - 1) n,
      ValuedLattice.dist2 ((shiftedJetFiltration (z.translate2 radius) q).step a) ((clampedCombinedStage c g hg hκ b radius θ q).step a) =
        ValuedLattice.dist2 ((shiftedJetFiltration (z.translate2 radius) q).step (n : ℝ)) ((clampedCombinedStage c g hg hκ b radius θ q).step (n : ℝ)) := by
    intro n
    rw [setIntegral_congr_fun measurableSet_Ioc (hconst n), setIntegral_const]
    simp [Measure.real, Real.volume_Ioc]
  have hnn : ∀ a, 0 ≤ ValuedLattice.dist2 ((shiftedJetFiltration (z.translate2 radius) q).step a) ((clampedCombinedStage c g hg hκ b radius θ q).step a) :=
    fun a => sub_nonneg.2 (ValuedLattice.strict.monotone inf_le_sup)
  have hdisj : Set.Pairwise (↑(Finset.Ioc (2 * radius) q) : Set ℕ)
      (Function.onFun Disjoint fun n : ℕ => Set.Ioc ((n : ℝ) - 1) n) := by
    intro m _ n _ hmn
    rw [Function.onFun, Set.disjoint_left]
    intro a ha hb
    exact hmn (eq_of_mem_Ioc_sub_one ha hb)
  have hsum : ∑ n ∈ Finset.Ioc (2 * radius) q,
      ValuedLattice.dist2 ((shiftedJetFiltration (z.translate2 radius) q).step (n : ℝ)) ((clampedCombinedStage c g hg hκ b radius θ q).step (n : ℝ)) ≤
        ∫ a, ValuedLattice.dist2 ((shiftedJetFiltration (z.translate2 radius) q).step a) ((clampedCombinedStage c g hg hκ b radius θ q).step a) := by
    rw [← Finset.sum_congr rfl fun n _ => hUnitIntervalIntegral n,
      ← integral_biUnion_finset _ (fun n _ => measurableSet_Ioc) hdisj fun n _ => hint.1.integrableOn]
    exact setIntegral_le_integral hint.1 (ae_of_all _ hnn)
  have hcard : (((Finset.Ioc (2 * radius) q).card : ℕ) : ℝ) = (q : ℝ) - (2 * radius : ℕ) := by
    rw [Nat.card_Ioc, Nat.cast_sub hq]
  have hWeightedSumBound : ((q : ℝ) - (2 * radius : ℕ)) * sampledJetDimLoss g radius b (fun i => c.step (κ * ((i : ℝ) - radius - θ))) z ≤
      ∑ n ∈ Finset.Ioc (2 * radius) q,
        ValuedLattice.dist2 ((shiftedJetFiltration (z.translate2 radius) q).step (n : ℝ)) ((clampedCombinedStage c g hg hκ b radius θ q).step (n : ℝ)) := by
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [Finset.mem_Ioc] at hn
    exact hIndexBound12 n (by omega) hn.2
  have hSubMassEqQ : AuxiliaryTheory.mass2 (M.Sub (Fin q)) = q := by
    rw [FiniteRankModel.lattice_unitDim_pi, hM]
    simp
  calc _ ≤ _ := hWeightedSumBound
    _ ≤ _ := hsum
    _ ≤ √(AuxiliaryTheory.mass2 (M.Sub (Fin q))) * dist (shiftedJetFiltration (z.translate2 radius) q) (clampedCombinedStage c g hg hκ b radius θ q) := hint.2
    _ = _ := by rw [hSubMassEqQ]

end ZetaTheory.Probabilistic.ClampedStage
