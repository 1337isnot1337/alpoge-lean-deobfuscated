/- Reading edition
Proves ceiling characterizations of inequalities and shows the zero, rounded stage, and
combined stage filtrations are invariant under ceiling. Embeds shifted jet subspaces of
the averaged jets into steps of the combined stage filtration.
-/

module
public import P.Zeta.S.ShiftedJetSpaceDefinition
import P.Zeta.C.CeilingInvariantSums
import P.Zeta.T.TruncatedJetShiftInclusions
import P.Zeta.M.MultiplicationShiftInclusion
import P.Auxiliary.T.TruncatedFamiliesOfSaturatedGradings
import P.Auxiliary.P.PolynomialMultiplicationMatrixIdentities

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.JetComparison.Preliminaries.CeilingInvariance

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone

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

theorem roundDown_eq_intCast (κ : ℝ) (b radius8 : ℕ) (θ x : ℝ) :
    blockFloor κ b radius8 θ x = (((b : ℤ) * ⌊(x / κ + radius8 + θ) / b⌋ : ℤ) : ℝ) := by
  unfold blockFloor
  push_cast
  ring

theorem roundedStage_step_eq_iSup (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b radius8 : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (jetFiltration2 c g hg hκ b radius8 θ q).step a = ⨆ t ∈ {t | a ≤ blockFloor κ b radius8 θ t}, (c.step t).jets g q := by
  simp only [jetFiltration2, Filtration2.step_comp, SaturatedFiltration.jets, IsFiltration.toFiltration_step]

theorem roundedStage_step_ceil (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b radius8 : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (jetFiltration2 c g hg hκ b radius8 θ q).step a = (jetFiltration2 c g hg hκ b radius8 θ q).step ((⌈a⌉ : ℤ) : ℝ) := by
  rw [roundedStage_step_eq_iSup, roundedStage_step_eq_iSup]
  simp only [Set.mem_setOf_eq, roundDown_eq_intCast, le_intCast_iff_ceil_le a]

end ZetaTheory.Probabilistic.JetComparison.Preliminaries.CeilingInvariance

namespace ZetaTheory.Probabilistic.JetComparison.Preliminaries

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem combinedStage_step_ceil (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b radius8 : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (composeLeft c g hg hκ b radius8 θ q).step a = (composeLeft c g hg hκ b radius8 θ q).step ((⌈a⌉ : ℤ) : ℝ) :=
  CeilSum.add_step_ceil_of_ceil (CeilingInvariance.zeroFiltration_step_ceil q) (CeilingInvariance.roundedStage_step_ceil c hg hκ b radius8 θ q) a

theorem shiftedJetSpace_le_combinedStage_step (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b radius8 : ℕ} (hb : 1 ≤ b) (hBDvd : b ∣ 2 * radius8) {θ : ℝ} (hθ : 0 ≤ θ) (hNormEstimate : θ < b)
    (htop : ∀ x ≤ -κ * ((radius8 : ℝ) - b), c.step x = SaturatedFamily.const ⊤) {q n : ℕ} (hn : 2 * radius8 ≤ n) (hnq : n ≤ q) :
    shiftedJetSpace q radius8 (n - 2 * radius8) (sampledJetSpace g radius8 b (fun i => c.step (κ * ((i : ℝ) - radius8 - θ)))) ≤
      (composeLeft c g hg hκ b radius8 θ q).step (n : ℝ) := by
  have hKappaNeZero : κ ≠ 0 := hκ.ne'
  have hBPos : (0 : ℝ) < b := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos hb
  have hxi : ∀ t x : ℝ, x ≤ blockFloor κ b radius8 θ t → (c.step t).jets g q ≤ (jetFiltration2 c g hg hκ b radius8 θ q).step x := by
    intro t x hx
    rw [CeilingInvariance.roundedStage_step_eq_iSup]
    exact le_iSup₂_of_le t hx le_rfl
  have hValueEqB : blockFloor κ b radius8 θ (-κ * ((radius8 : ℝ) - b)) = b := by
    unfold blockFloor
    rw [neg_mul, neg_div, mul_div_cancel_left₀ _ hKappaNeZero]
    have h2 : ⌊(-((radius8 : ℝ) - b) + radius8 + θ) / b⌋ = 1 := by
      rw [Int.floor_eq_iff]
      refine ⟨?_, ?_⟩
      · rw [Int.cast_one, le_div_iff₀ hBPos]; linarith
      · rw [Int.cast_one, div_lt_iff₀ hBPos]; linarith
    rw [h2]
    push_cast
    ring
  have hStepNegEqTop : ∀ x : ℝ, x < 0 → (jetFiltration2 c g hg hκ b radius8 θ q).step x = ⊤ := by
    intro x hx
    refine top_unique ?_
    have h := hxi (-κ * ((radius8 : ℝ) - b)) x (by rw [hValueEqB]; linarith)
    rwa [htop _ le_rfl, Truncation.jet_const hg, sigmaTensor_top] at h
  have hIndexMemProp : ∀ i ∈ sampledJetOrders radius8 b, i ≤ 2 * radius8 ∧ blockFloor κ b radius8 θ (κ * ((i : ℝ) - radius8 - θ)) = i := by
    intro i hi
    simp only [sampledJetOrders, Finset.mem_image, Finset.mem_Icc] at hi
    obtain ⟨k, ⟨_, hkUpper⟩, rfl⟩ := hi
    refine ⟨?_, ?_⟩
    · calc k * b ≤ (2 * radius8 / b) * b := Nat.mul_le_mul_right _ hkUpper
        _ ≤ 2 * radius8 := Nat.div_mul_le_self _ _
    · unfold blockFloor
      rw [mul_div_cancel_left₀ _ hKappaNeZero]
      have h3 : (((k * b : ℕ) : ℝ) - radius8 - θ + radius8 + θ) / b = (k : ℝ) := by
        rw [div_eq_iff hBPos.ne']
        push_cast
        ring
      rw [h3, Int.floor_natCast]
      push_cast
      ring
  have hU : (shiftedJetFiltration (0 : M.F) q).step (n : ℝ) ≤ (composeLeft c g hg hκ b radius8 θ q).step (n : ℝ) := by
    show _ ≤ (shiftedJetFiltration (0 : M.F) q ⊞₂ jetFiltration2 c g hg hκ b radius8 θ q).step (n : ℝ)
    rw [Filtration2.box_step_eq_iSup_int]
    refine le_iInf₂ fun c' hc' => le_iSup_of_le (n : ℝ) ?_
    rw [hStepNegEqTop (c' - n) (by simp only [Set.mem_Iio] at hc'; linarith), inf_top_eq]
  have hV : ∀ i ∈ sampledJetOrders radius8 b, ((c.step (κ * ((i : ℝ) - radius8 - θ))).jets g i).map
      (multMatrix ((X : K[X]) ^ (n - i)) i q) ≤ (composeLeft c g hg hκ b radius8 θ q).step (n : ℝ) := by
    intro i hi
    obtain ⟨hIntegrable20, hri⟩ := hIndexMemProp i hi
    have hILeN : i ≤ n := hIntegrable20.trans hn
    have hStepComparison := JetShift.map_jets_le_jets_sup_zeroStep (c.step (κ * ((i : ℝ) - radius8 - θ))) hg hILeN hnq
    have hC := MultShift.map_multMatrix_le_zeroStep ((c.step (κ * ((i : ℝ) - radius8 - θ))).jets g i) (n - i) q
    have hJetStepLeSub : (shiftedJetFiltration (0 : M.F) q).step (n : ℝ) ≤ (shiftedJetFiltration (0 : M.F) q).step ((n - i : ℕ) : ℝ) :=
      (shiftedJetFiltration (0 : M.F) q).anti (by push_cast [hILeN]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    have hJC : (c.step (κ * ((i : ℝ) - radius8 - θ))).jets g q ⊓ (shiftedJetFiltration (0 : M.F) q).step ((n - i : ℕ) : ℝ) ≤
        (composeLeft c g hg hκ b radius8 θ q).step (n : ℝ) := by
      show _ ≤ (shiftedJetFiltration (0 : M.F) q ⊞₂ jetFiltration2 c g hg hκ b radius8 θ q).step (n : ℝ)
      rw [Filtration2.box_step_eq_iSup_int]
      refine le_iInf₂ fun c' hc' => le_iSup_of_le ((n - i : ℕ) : ℝ) ?_
      rw [inf_comm]
      refine inf_le_inf_left _ (hxi _ _ ?_)
      rw [hri]
      simp only [Set.mem_Iio] at hc'
      push_cast [hILeN]
      linarith
    calc _ ≤ ((shiftedJetFiltration (0 : M.F) q).step (n : ℝ) ⊔ (c.step (κ * ((i : ℝ) - radius8 - θ))).jets g q) ⊓
          (shiftedJetFiltration (0 : M.F) q).step ((n - i : ℕ) : ℝ) := le_inf (hStepComparison.trans (le_of_eq (sup_comm _ _))) hC
      _ = (shiftedJetFiltration (0 : M.F) q).step (n : ℝ) ⊔ (c.step (κ * ((i : ℝ) - radius8 - θ))).jets g q ⊓
          (shiftedJetFiltration (0 : M.F) q).step ((n - i : ℕ) : ℝ) := sup_inf_assoc_of_le _ hJetStepLeSub
      _ ≤ _ := sup_le hU hJC
  unfold shiftedJetSpace
  rw [Nat.sub_add_cancel hn]
  refine sup_le ?_ hU
  rw [SubmoduleModel.Sub.map_le_iff_le_comap3]
  unfold sampledJetSpace
  refine iSup₂_le fun i hi => ?_
  have hIntegrable20 := (hIndexMemProp i hi).1
  rw [← SubmoduleModel.Sub.map_le_iff_le_comap3, SubmoduleModel.Sub.map_map2,
    Truncation.mulMatrix_mul_mulMatrix _ (by rw [natDegree_X_pow]; omega), ← pow_add,
    show n - 2 * radius8 + (2 * radius8 - i) = n - i by omega]
  exact hV i hi

end ZetaTheory.Probabilistic.JetComparison.Preliminaries
