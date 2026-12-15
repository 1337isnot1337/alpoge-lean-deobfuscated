/- Reading edition
Develops a class of functions holomorphic and nonvanishing for Im τ > 1/3 with a limiting
q-leading coefficient, closes it under products and inverses, and bounds logarithmic
series to place exponentials in it.
-/

module
public import P.Consequences.C.CyclotomicProductsAndDoubleQExpansions
public import P.Consequences.F.FrickeFunctionStatementsDuplicatePart2
import P.Consequences.M.ModularMatrixCoefficientEstimates
import P.Consequences.P.PowerSeriesUniquenessAndQExpansion
import P.AdditionalResults.I.IntegralJInvariantQExpansion

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real Function.Periodic Filter Topology
open scoped MatrixGroups Manifold ModularForm

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : CoeffFamily p}
  {F : ModMatrix p → ModMatrix p → ℍ → ℂ} {ψ : ModMatrix p}

private theorem eq_const_of_invariant_nonvanishing {f u : ℍ → ℂ} (hf : MDiff f)
    (hinv : ∀ (g : SL(2, ℤ)) τ, f (g • τ) = f τ) (h0 : ∀ τ, f τ ≠ 0) {n : ℕ} {L : ℂ}
    (hu : Tendsto u atImInfty (𝓝 L)) (h : ∀ τ, f τ = u τ * qParam p τ ^ n) (τ : ℍ) : f τ = L := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hlim : Tendsto f atImInfty (𝓝 (L * 0 ^ n)) :=
    (hu.mul ((qParam_tendsto_atImInfty hp).pow n)).congr fun τ => (h τ).symm
  have hs : ∀ γ : SL(2, ℤ), f ∣[(0 : ℤ)] γ = f := fun γ => by
    funext τ
    rw [ModularForm.SL_slash_apply, hinv, neg_zero, zpow_zero, mul_one]
  let G : ModularForm 𝒮ℒ 0 :=
    { toFun := f
      slash_action_eq' := fun _ ⟨γ, hγ⟩ => hγ ▸ hs γ
      holo' := hf
      bdd_at_cusps' := fun {a} ha => by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at ha
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z ha]
        intro γ _
        rw [hs γ]
        exact hlim.isBigO_one ℝ }
  obtain ⟨a, ha⟩ := ModularFormClass.levelOne_weight_zero_const G
  have hf : f = fun _ => a := ha
  subst hf
  have hL := tendsto_nhds_unique tendsto_const_nhds hlim
  rcases n with _ | n
  · simpa using hL
  · exact absurd (by simpa using hL) (h0 τ)

variable (p) in
structure NonvanishingNearCusp (g : ℍ → ℂ) (L : ℂ) : Prop where
  mdifferentiable2 : ∀ τ : ℍ, 1 / 3 < τ.im → MDiffAt g τ
  ne_zero : ∀ τ : ℍ, 1 / 3 < τ.im → g τ ≠ 0
  neZero2 : L ≠ 0
  tendsto : ∃ k : ℤ, Tendsto (fun τ : ℍ => g τ * qParam p τ ^ k) atImInfty (𝓝 L)

omit [Fact p.Prime] in
theorem NonvanishingNearCusp.const {a : ℂ} (ha : a ≠ 0) : NonvanishingNearCusp p (fun _ => a) a :=
  ⟨fun _ _ => mdifferentiableAt_const, fun _ _ => ha, ha, 0, by simp⟩

omit [Fact p.Prime] in
theorem NonvanishingNearCusp.mul {f g : ℍ → ℂ} {L L' : ℂ} (hf : NonvanishingNearCusp p f L) (hg : NonvanishingNearCusp p g L') :
    NonvanishingNearCusp p (fun τ => f τ * g τ) (L * L') := by
  obtain ⟨k, hk⟩ := hf.tendsto
  obtain ⟨l, hl⟩ := hg.tendsto
  refine ⟨fun τ h => (hf.mdifferentiable2 τ h).mul (hg.mdifferentiable2 τ h), fun τ h => mul_ne_zero (hf.ne_zero τ h)
    (hg.ne_zero τ h), mul_ne_zero hf.neZero2 hg.neZero2, k + l,
    (hk.mul hl).congr fun τ => ?_⟩
  rw [zpow_add₀ (qParam_ne_zero _)]
  ring

omit [Fact p.Prime] in
theorem NonvanishingNearCusp.inv2 {f : ℍ → ℂ} {L : ℂ} (hf : NonvanishingNearCusp p f L) :
    NonvanishingNearCusp p (fun τ => (f τ)⁻¹) L⁻¹ := by
  obtain ⟨k, hk⟩ := hf.tendsto
  refine ⟨fun τ h => ?_, fun τ h => inv_ne_zero (hf.ne_zero τ h), inv_ne_zero hf.neZero2, -k,
    (hk.inv₀ hf.neZero2).congr fun τ => by rw [mul_inv, _root_.zpow_neg]⟩
  exact mdifferentiableAt_iff.2 ((mdifferentiableAt_iff.1 (hf.mdifferentiable2 τ h)).inv
    (by simpa using hf.ne_zero τ h))

omit [Fact p.Prime] in
theorem NonvanishingNearCusp.prod6 {ι : Type*} {s : Finset ι} {f : ι → ℍ → ℂ} {L : ι → ℂ}
    (h : ∀ i ∈ s, NonvanishingNearCusp p (f i) (L i)) :
    NonvanishingNearCusp p (fun τ => ∏ i ∈ s, f i τ) (∏ i ∈ s, L i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using NonvanishingNearCusp.const one_ne_zero
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

omit [Fact p.Prime] in
theorem NonvanishingNearCusp.pow {f : ℍ → ℂ} {L : ℂ} (hf : NonvanishingNearCusp p f L) (n : ℕ) :
    NonvanishingNearCusp p (fun τ => f τ ^ n) (L ^ n) := by
  simpa using NonvanishingNearCusp.prod6 (s := Finset.range n) fun _ _ => hf

omit [Fact p.Prime] in
theorem nonvanishingNearCusp_qParam_zpow (k : ℤ) : NonvanishingNearCusp p (fun τ => qParam p τ ^ k) 1 := by
  refine ⟨fun τ _ => ?_, fun τ _ => zpow_ne_zero _ (qParam_ne_zero _), one_ne_zero, -k, ?_⟩
  · exact ((differentiable_qParam.zpow (Or.inl fun z => qParam_ne_zero z)).mdifferentiable.comp
      mdifferentiable_coe) τ
  · simp [_root_.zpow_neg, zpow_ne_zero k (qParam_ne_zero _)]

theorem NonvanishingNearCusp.eq_limit_of_invariant_ratio {N M g : ℍ → ℂ} {L : ℂ} (hg : NonvanishingNearCusp p g L)
    (hN : ∀ (γ : SL(2, ℤ)) τ, N (γ • τ) = N τ) (hM : ∀ (γ : SL(2, ℤ)) τ, M (γ • τ) = M τ)
    (hMDiff : MDiff M) (hMNe9 : M ≠ 0) (h : ∀ τ : ℍ, 1 / 3 < τ.im → N τ = g τ * M τ) {τ : ℍ}
    (hτ : 1 / 3 < τ.im) : g τ = L := by
  have hU : IsOpen {τ : ℍ | 1 / 3 < τ.im} := isOpen_lt continuous_const continuous_im
  have hSmulMDiff : ∀ γ : SL(2, ℤ), MDiff fun τ : ℍ => γ • τ := fun γ =>
    mdifferentiable_smul (g := (γ : GL (Fin 2) ℝ)) (by simp)
  have hImEventually : ∀ (γ : SL(2, ℤ)) (τ : ℍ), 1 / 3 < (γ • τ).im → ∀ᶠ z in 𝓝 τ, 1 / 3 < (γ • z).im :=
    fun γ τ h => (hSmulMDiff γ τ).continuousAt.eventually (hU.mem_nhds h)
  have key : ∀ (γ : SL(2, ℤ)) (τ : ℍ), 1 / 3 < τ.im → 1 / 3 < (γ • τ).im → g (γ • τ) = g τ := by
    intro γ τ h₁ h₂
    have hM' : ∀ᶠ z in 𝓝[≠] τ, M z ≠ 0 :=
      not_frequently.1 fun hf => hMNe9 (eq_zero_of_frequently hMDiff hf)
    refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] τ)
      (((hg.mdifferentiable2 _ h₂).comp τ (hSmulMDiff γ τ)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hg.mdifferentiable2 _ h₁).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [hM', nhdsWithin_le_nhds (hU.mem_nhds h₁), nhdsWithin_le_nhds (hImEventually γ τ h₂)]
      with z hz hz₁ hz₂
    refine mul_right_cancel₀ hz ?_
    rw [← h z hz₁, ← hN γ z, h _ hz₂, hM, Function.comp_apply]
  choose γ hγ using ModularGroup.exists_one_half_le_im_smul
  have hγ' : ∀ z, 1 / 3 < (γ z • z).im := fun z => lt_of_lt_of_le (by norm_num) (hγ z)
  have hf : ∀ (δ : SL(2, ℤ)) z, 1 / 3 < (δ • z).im → g (γ z • z) = g (δ • z) := fun δ z hz => by
    have := key (γ z * δ⁻¹) (δ • z) hz (by simpa [mul_smul] using hγ' z)
    simpa [mul_smul] using this
  have hfd : MDiff fun z => g (γ z • z) := fun z =>
    ((hg.mdifferentiable2 _ (hγ' z)).comp z (hSmulMDiff (γ z) z)).congr_of_eventuallyEq
      ((hImEventually _ z (hγ' z)).mono fun w hw => hf _ w hw)
  have hfi : ∀ (δ : SL(2, ℤ)) z, g (γ (δ • z) • δ • z) = g (γ z • z) := fun δ z => by
    rw [hf (γ (δ • z) * δ) z (by simpa [mul_smul] using hγ' (δ • z)), mul_smul]
  have hgNeZero : ∀ z, g (γ z • z) ≠ 0 := fun z => hg.ne_zero _ (hγ' z)
  obtain ⟨k, hk⟩ := hg.tendsto
  have hk' : Tendsto (fun z : ℍ => g (γ z • z) * qParam p z ^ k) atImInfty (𝓝 L) := by
    refine hk.congr' ((atImInfty_mem _).2 ⟨1, fun z hz => ?_⟩)
    simp only [Set.mem_ofPred_eq]
    rw [hf 1 z (by rw [one_smul]; linarith), one_smul]
  rw [← one_smul SL(2, ℤ) τ, ← hf 1 τ (by rwa [one_smul])]
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · refine inv_injective (eq_const_of_invariant_nonvanishing (p := p) (n := n) (hfd.inv hgNeZero)
      (fun δ z => by simp only [Pi.inv_apply, hfi]) (fun z => inv_ne_zero (hgNeZero z))
      (hk'.inv₀ hg.neZero2) (fun z => ?_) τ)
    simp [mul_comm, qParam_ne_zero]
  · refine eq_const_of_invariant_nonvanishing (p := p) (n := n) hfd hfi hgNeZero hk' (fun z => ?_) τ
    simp [qParam_ne_zero]

private noncomputable def seriesTerm (x : ℕ × ZMod p × ℕ) (z₁ z₂ : ℂ) : ℂ :=
  ZMod.stdAddChar x.2.1 * qParam p z₁ ^ (x.1 + 1) * qParam p z₂ ^ (x.2.2 + 1)

private noncomputable def weightedLogTerm (c : CoeffFamily p) (ψ : ModMatrix p) (x : ℕ × ZMod p × ℕ)
    (z₁ z₂ : ℂ) : ℂ :=
  (triangularCoeff c ψ (x.1 + 1 : ℕ) x.2.1 (-((x.2.2 + 1 : ℕ) : ℤ)) : ℂ) *
    Complex.log (1 - seriesTerm x z₁ z₂)

private theorem logTail_eq_tsum (τ₁ τ₂ : ℍ) :
    logTail c ψ τ₁ τ₂ = ∑' x, weightedLogTerm c ψ x τ₁ τ₂ := rfl

private theorem exists_coeff_growth_bound (H : IsAdmissibleData t N₀ m₀ c F) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ ψ : ModMatrix p, ψ.det = t → ∀ (m : ℤ) (X : ModMatrix p),
      |(c ψ m X : ℝ)| ≤ C * exp (K * √(m : ℝ)) := by
  obtain ⟨C, K, h⟩ := H.coeff_abs_le_exp_sqrt
  refine ⟨max C 0, max K 0, le_max_right _ _, le_max_right _ _, fun ψ hψ m X =>
    (h ψ hψ m X).trans ?_⟩
  have hK : K * √(m : ℝ) ≤ max K 0 * √(m : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr hK) (exp_pos _).le (le_max_right _ _)

private theorem sqrt_mul_le_linear {a d s₁ s₂ : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (h₁ : 0 ≤ s₁)
    (h₂ : 0 ≤ s₂) (hs : 1 ≤ 4 * s₁ * s₂) : √(a * d) ≤ s₁ * a + s₂ * d := by
  rw [Real.sqrt_le_left (by positivity)]
  have hadNonneg : 0 ≤ a * d := mul_nonneg ha hd
  nlinarith [sq_nonneg (s₁ * a - s₂ * d), mul_le_mul_of_nonneg_right hs hadNonneg]

private theorem exists_im_bound_qParam_half (A : ℝ) :
    ∃ Y : ℝ, 0 ≤ Y ∧ ∀ z : ℂ, Y < z.im → exp A * ‖qParam p z‖ ≤ 1 / 2 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨max 0 (p * (A + 1) / (2 * π)), le_max_left _ _, fun z hz => ?_⟩
  have h1 : p * (A + 1) / (2 * π) < z.im := lt_of_le_of_lt (le_max_right _ _) hz
  rw [div_lt_iff₀ (by positivity)] at h1
  have h2 : A + 1 ≤ 2 * π * z.im / p := by
    rw [le_div_iff₀ hp]; linarith
  have h3 : -2 * π * z.im / p = -(2 * π * z.im / p) := by ring
  calc exp A * ‖qParam p z‖ = exp (A + -2 * π * z.im / p) := by
        rw [norm_qParam, Real.exp_add]
    _ ≤ exp (-1) := Real.exp_le_exp.mpr (by rw [h3]; linarith)
    _ ≤ 1 / 2 := Real.exp_neg_one_lt_half.le

private theorem exists_radius_qParam_lt_one {K : ℝ} (hK : 0 ≤ K) {w : ℂ} (hw : 0 < w.im) :
    ∃ r : ℝ, 0 < r ∧ exp (K * r) * ‖qParam p w‖ < 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨π * w.im / (p * (K + 1)), by positivity, ?_⟩
  have e : K * (π * w.im / (p * (K + 1))) = K / (K + 1) * (π * w.im / p) := by
    field_simp
  have hRatioLe : K / (K + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have hpos : 0 < π * w.im / p := by positivity
  have h4 : K * (π * w.im / (p * (K + 1))) ≤ π * w.im / p := by
    rw [e]; exact mul_le_of_le_one_left hpos.le hRatioLe
  have h3 : -2 * π * w.im / p = -2 * (π * w.im / p) := by ring
  rw [norm_qParam, ← Real.exp_add]
  exact lt_of_lt_of_eq (Real.exp_lt_exp.mpr (by rw [h3]; linarith)) Real.exp_zero

private theorem summable_geometric_majorant {ρ₁ ρ₂ : ℝ} (hRhoOneNonneg : 0 ≤ ρ₁) (h₁ : ρ₁ < 1) (hRhoTwoNonneg2 : 0 ≤ ρ₂)
    (h₂ : ρ₂ < 1) (C : ℝ) :
    Summable fun x : ℕ × ZMod p × ℕ => 3 / 2 * C * (ρ₁ ^ (x.1 + 1) * (1 * ρ₂ ^ (x.2.2 + 1))) := by
  have g₁ : Summable fun i : ℕ => ρ₁ ^ (i + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hRhoOneNonneg h₁)
  have g₂ : Summable fun j : ℕ => ρ₂ ^ (j + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hRhoTwoNonneg2 h₂)
  have g₃ : Summable fun y : ZMod p × ℕ => (1 : ℝ) * ρ₂ ^ (y.2 + 1) :=
    Summable.mul_of_nonneg (f := fun _ : ZMod p => (1 : ℝ)) (g := fun j : ℕ => ρ₂ ^ (j + 1))
      Summable.of_finite g₂ (fun _ => zero_le_one) (fun j => by positivity)
  exact (Summable.mul_of_nonneg (f := fun i : ℕ => ρ₁ ^ (i + 1))
    (g := fun y : ZMod p × ℕ => (1 : ℝ) * ρ₂ ^ (y.2 + 1)) g₁ g₃ (fun i => by positivity)
    (fun y => by positivity)).mul_left _

private theorem norm_term_bounds {C K s₁ s₂ ρ₁ ρ₂ : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hc : ∀ (m : ℤ) (X : ModMatrix p), |(c ψ m X : ℝ)| ≤ C * exp (K * √(m : ℝ)))
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs : 1 ≤ 4 * s₁ * s₂) {z₁ z₂ : ℂ}
    (h₁ : exp (K * s₁) * ‖qParam p z₁‖ ≤ ρ₁) (h₂ : exp (K * s₂) * ‖qParam p z₂‖ ≤ ρ₂)
    (hRhoOneLe : ρ₁ ≤ 1) (hRhoTwoLe : ρ₂ ≤ 1) (hρ : ρ₁ * ρ₂ ≤ 1 / 2) (x : ℕ × ZMod p × ℕ) :
    ‖seriesTerm x z₁ z₂‖ ≤ 1 / 2 ∧
      ‖weightedLogTerm c ψ x z₁ z₂‖ ≤ 3 / 2 * C * (ρ₁ ^ (x.1 + 1) * (1 * ρ₂ ^ (x.2.2 + 1))) := by
  obtain ⟨i, b, j⟩ := x
  have hq₁ : ‖qParam p z₁‖ ≤ ρ₁ :=
    (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))).trans h₁
  have hq₂ : ‖qParam p z₂‖ ≤ ρ₂ :=
    (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))).trans h₂
  have hRho1Nonneg : 0 ≤ ρ₁ := (norm_nonneg _).trans hq₁
  have hRho2Nonneg : 0 ≤ ρ₂ := (norm_nonneg _).trans hq₂
  have hTermNorm : ‖seriesTerm (i, b, j) z₁ z₂‖ = ‖qParam p z₁‖ ^ (i + 1) * ‖qParam p z₂‖ ^ (j + 1) := by
    simp [seriesTerm, ZMod.stdAddChar_apply]
  have hTermLeHalf : ‖seriesTerm (i, b, j) z₁ z₂‖ ≤ 1 / 2 := by
    rw [hTermNorm]
    calc ‖qParam p z₁‖ ^ (i + 1) * ‖qParam p z₂‖ ^ (j + 1) ≤ ρ₁ ^ (i + 1) * ρ₂ ^ (j + 1) := by
          gcongr
      _ ≤ ρ₁ * ρ₂ := mul_le_mul (pow_le_of_le_one hRho1Nonneg hRhoOneLe (by omega))
          (pow_le_of_le_one hRho2Nonneg hRhoTwoLe (by omega)) (by positivity) hRho1Nonneg
      _ ≤ 1 / 2 := hρ
  refine ⟨hTermLeHalf, ?_⟩
  have hLogBound : ‖Complex.log (1 - seriesTerm (i, b, j) z₁ z₂)‖ ≤
      3 / 2 * (‖qParam p z₁‖ ^ (i + 1) * ‖qParam p z₂‖ ^ (j + 1)) := by
    have h := Complex.norm_log_one_add_half_le_self (z := -seriesTerm (i, b, j) z₁ z₂)
      (by rwa [norm_neg])
    rwa [norm_neg, ← sub_eq_add_neg, hTermNorm] at h
  have hsq : √((((-(((i + 1 : ℕ) : ℤ) * -(((j + 1 : ℕ) : ℤ)))) : ℤ) : ℝ)) ≤
      s₁ * ((i + 1 : ℕ) : ℝ) + s₂ * ((j + 1 : ℕ) : ℝ) := by
    have h := sqrt_mul_le_linear (a := ((i + 1 : ℕ) : ℝ)) (d := ((j + 1 : ℕ) : ℝ)) (by positivity)
      (by positivity) hs₁ hs₂ hs
    convert h using 2
    push_cast; ring
  have hCoeffBound : ‖(triangularCoeff c ψ (i + 1 : ℕ) b (-((j + 1 : ℕ) : ℤ)) : ℂ)‖ ≤
      C * (exp (K * s₁) ^ (i + 1) * exp (K * s₂) ^ (j + 1)) := by
    rw [Complex.norm_intCast]
    refine (hc _ _).trans ?_
    calc C * exp (K * √((((-(((i + 1 : ℕ) : ℤ) * -(((j + 1 : ℕ) : ℤ)))) : ℤ) : ℝ))) ≤
          C * exp (K * (s₁ * ((i + 1 : ℕ) : ℝ) + s₂ * ((j + 1 : ℕ) : ℝ))) := by
          gcongr
      _ = C * (exp (K * s₁) ^ (i + 1) * exp (K * s₂) ^ (j + 1)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 2
          push_cast; ring
  calc ‖weightedLogTerm c ψ (i, b, j) z₁ z₂‖ =
        ‖(triangularCoeff c ψ (i + 1 : ℕ) b (-((j + 1 : ℕ) : ℤ)) : ℂ)‖ *
          ‖Complex.log (1 - seriesTerm (i, b, j) z₁ z₂)‖ := norm_mul _ _
    _ ≤ C * (exp (K * s₁) ^ (i + 1) * exp (K * s₂) ^ (j + 1)) *
          (3 / 2 * (‖qParam p z₁‖ ^ (i + 1) * ‖qParam p z₂‖ ^ (j + 1))) :=
        mul_le_mul hCoeffBound hLogBound (norm_nonneg _) (by positivity)
    _ = 3 / 2 * C * ((exp (K * s₁) * ‖qParam p z₁‖) ^ (i + 1) *
          (1 * (exp (K * s₂) * ‖qParam p z₂‖) ^ (j + 1))) := by ring
    _ ≤ 3 / 2 * C * (ρ₁ ^ (i + 1) * (1 * ρ₂ ^ (j + 1))) := by gcongr

private theorem one_sub_mem_slitPlane {y : ℂ} (h : ‖y‖ < 1) : 1 - y ∈ Complex.slitPlane := by
  have h' := Complex.mem_slitPlane_of_norm_lt_one (z := -y) (by rwa [norm_neg])
  rwa [← sub_eq_add_neg] at h'

private theorem differentiableAt_weightedLogTerm (x : ℕ × ZMod p × ℕ) {z w : ℂ}
    (h : ‖seriesTerm x z w‖ < 1) : DifferentiableAt ℂ (fun z => weightedLogTerm c ψ x z w) z := by
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  have hd : DifferentiableAt ℂ (fun z => seriesTerm x z w) z := by
    unfold seriesTerm; fun_prop
  exact (differentiableAt_const _).mul
    (((differentiableAt_const _).sub hd).clog (one_sub_mem_slitPlane h))

theorem ofComplex_affine_spec {a d : ℕ} (b : ℕ) (ha : 0 < a) (hd : 0 < d) (τ : ℍ) :
    (ofComplex ((a * (τ : ℂ) + b) / d) : ℂ) = (a * (τ : ℂ) + b) / d ∧
      (ofComplex ((a * (τ : ℂ) + b) / d)).im = a * τ.im / d := by
  have hImEq : ((a * (τ : ℂ) + b) / d).im = a * τ.im / d := by
    rw [← Complex.ofReal_natCast d, Complex.div_ofReal_im]
    simp
  have hpos : 0 < ((a * (τ : ℂ) + b) / d).im := by
    rw [hImEq]
    have := τ.im_pos
    positivity
  rw [ofComplex_apply_of_im_pos hpos]
  exact ⟨rfl, hImEq⟩

theorem mdiff_ofComplex_affine {a d : ℕ} (b : ℕ) (ha : 0 < a) (hd : 0 < d) :
    MDiff fun τ : ℍ => ofComplex ((a * (τ : ℂ) + b) / d) := fun τ => by
  have h : MDiff fun τ : ℍ => (a * (τ : ℂ) + b) / d :=
    (show Differentiable ℂ fun z : ℂ => (a * z + b) / d by fun_prop).mdifferentiable.comp
      mdifferentiable_coe
  refine (mdifferentiableAt_ofComplex ?_).comp τ (h τ)
  rw [← (ofComplex_affine_spec b ha hd τ).1]
  exact im_pos _

omit [Fact p.Prime] in
private theorem discriminant_affine_nonvanishing {a d : ℕ} (b : ℕ) (ha : 0 < a) (hd : 0 < d) {ω : ℂ} {k : ℕ}
    (hω : ω ≠ 0) (h : ∀ τ : ℍ, qParam 1 ((a * (τ : ℂ) + b) / d) = ω * qParam p τ ^ k) :
    NonvanishingNearCusp p (fun τ => ModularForm.discriminant (ofComplex ((a * (τ : ℂ) + b) / d))) ω := by
  have hs : Tendsto (fun τ : ℍ => ofComplex ((a * (τ : ℂ) + b) / d)) atImInfty atImInfty := by
    refine tendsto_comap_iff.2 ?_
    have h1 : Tendsto (fun τ : ℍ => a * τ.im / d) atImInfty atTop :=
      (tendsto_comap.const_mul_atTop (by exact_mod_cast ha)).atTop_div_const (by exact_mod_cast hd)
    exact h1.congr fun τ => (ofComplex_affine_spec b ha hd τ).2.symm
  refine ⟨fun τ _ => (CuspForm.discriminant.holo'.comp (mdiff_ofComplex_affine b ha hd)) τ,
    fun τ _ => ModularForm.discriminant_ne_zero _, hω, -k, ?_⟩
  have h2 := (ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow.comp hs).const_mul ω
  rw [mul_one] at h2
  refine h2.congr fun τ => ?_
  have := qParam_ne_zero (h := p) τ
  rw [ModularForm.discriminant_eq_q_prod, (ofComplex_affine_spec b ha hd τ).1, h, Function.comp_apply,
    (ofComplex_affine_spec b ha hd τ).1, _root_.zpow_neg, zpow_natCast]
  field_simp

private theorem qParam_pow_prime (z : ℂ) : qParam p z ^ p = qParam 1 z := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem discriminant_ratio_pow_nonvanishing (k : Fin 2) (ψ : ModMatrix p) {N : ℕ} (hN : p ∣ N) :
    NonvanishingNearCusp p (fun τ => (discriminantTwist k ψ τ / ModularForm.discriminant τ) ^ N) 1 := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have hΔ : NonvanishingNearCusp p (fun τ => ModularForm.discriminant τ) 1 := by
    simpa using discriminant_affine_nonvanishing (p := p) (k := p) 0 one_pos one_pos one_ne_zero fun τ => by
      simp [qParam_pow_prime]
  obtain ⟨a, b, d, ha, hd, ω, hω, he, hD⟩ : ∃ a b d : ℕ, 0 < a ∧ 0 < d ∧ ∃ ω : ℂ, ω ^ p = 1 ∧
      (discriminantTwist k ψ = fun τ : ℍ => ModularForm.discriminant (ofComplex ((a * (τ : ℂ) + b) / d))) ∧
      ∃ k : ℕ, ∀ τ : ℍ, qParam 1 ((a * (τ : ℂ) + b) / d) = ω * qParam p τ ^ k := by
    by_cases h : ψ 1 0 = 0
    · refine ⟨p, 0, 1, hp0, one_pos, 1, one_pow _, by funext τ; simp [discriminantTwist, h], p * p,
        fun τ => ?_⟩
      rw [pow_mul, qParam_pow_prime]
      simp only [qParam, ← Complex.exp_nat_mul, one_mul]
      congr 1
      push_cast
      ring
    · set b := (if k = 0 then ψ 1 1 / ψ 1 0 else -ψ 0 0 / ψ 1 0).val with hb
      refine ⟨1, b, p, one_pos, hp0, Complex.exp (2 * π * Complex.I * b / p), ?_,
        by funext τ; simp [discriminantTwist, h, hb], 1, fun τ => ?_⟩
      · rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul_two_pi_mul_I b]
        congr 1
        field_simp
      · simp only [qParam, pow_one, ← Complex.exp_add]
        congr 1
        push_cast
        ring
  obtain ⟨l, hl⟩ := hD
  obtain ⟨N, rfl⟩ := hN
  have hOmegaNeZero : ω ≠ 0 := by
    rintro rfl
    simp [hp0.ne'] at hω
  rw [he]
  simpa [pow_mul, hω, div_eq_mul_inv] using
    ((discriminant_affine_nonvanishing b ha hd hOmegaNeZero hl).mul hΔ.inv2).pow (p * N)

theorem exp_logTail_nonvanishing (H : IsAdmissibleData t N₀ m₀ c F) :
    ∃ Y : ℝ, ∀ σ : ℍ, Y < σ.im → ∀ ψ : ModMatrix p, ψ.det = t →
      NonvanishingNearCusp p (fun τ => Complex.exp (logTail c ψ τ σ)) 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨C, K, hC, hK, hc⟩ := exists_coeff_growth_bound H
  have hw : ((1 / 3 : ℝ) * Complex.I : ℂ).im = 1 / 3 := by simp
  obtain ⟨r, hr, hr1⟩ := exists_radius_qParam_lt_one (p := p) hK (w := (1 / 3 : ℝ) * Complex.I)
    (by rw [hw]; norm_num)
  obtain ⟨Y, hYPos, hY⟩ := exists_im_bound_qParam_half (p := p) (K * (1 / (4 * r)))
  refine ⟨Y, fun σ hσ ψ hψ => ?_⟩
  set ρ := exp (K * r) * ‖qParam p ((1 / 3 : ℝ) * Complex.I)‖ with hρ
  have hU : IsOpen {z : ℂ | 1 / 3 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hb : ∀ x, ∀ z ∈ {z : ℂ | 1 / 3 < z.im}, ‖seriesTerm x z σ‖ ≤ 1 / 2 ∧ ‖weightedLogTerm c ψ x z σ‖ ≤
      3 / 2 * C * (ρ ^ (x.1 + 1) * (1 * (1 / 2) ^ (x.2.2 + 1))) := fun x z hz => by
    refine norm_term_bounds hC hK (hc ψ hψ) hr.le (by positivity) (by field_simp; rfl) ?_
      (hY σ hσ) hr1.le (by norm_num) (mul_le_of_le_one_left (by norm_num) hr1.le) x
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    rw [norm_qParam, norm_qParam, hw, Real.exp_le_exp, div_le_div_iff_of_pos_right hp]
    nlinarith [Real.pi_pos, show 1 / 3 < z.im from hz]
  have hs := summable_geometric_majorant (p := p) (by positivity) hr1 (by norm_num)
    (by norm_num : (1 / 2 : ℝ) < 1) C
  have hDiffTsum : DifferentiableOn ℂ (fun z => ∑' x, weightedLogTerm c ψ x z σ) {z | 1 / 3 < z.im} :=
    Complex.differentiableOn_tsum_of_summable_norm hs (fun x z hz =>
      (differentiableAt_weightedLogTerm x (((hb x z hz).1).trans_lt
        (by norm_num))).differentiableWithinAt) hU fun x z hz => (hb x z hz).2
  have hlim : Tendsto (fun τ : ℍ => ∑' x, weightedLogTerm c ψ x τ σ) atImInfty
      (𝓝 (∑' _ : ℕ × ZMod p × ℕ, 0)) := by
    refine tendsto_tsum_of_dominated_convergence hs (fun x => ?_)
      ((atImInfty_mem _).2 ⟨1, fun z hz x => (hb x z (show 1 / 3 < z.im by linarith)).2⟩)
    have h1 : Tendsto (fun τ : ℍ => 1 - seriesTerm x τ σ) atImInfty (𝓝 1) := by
      simpa [seriesTerm] using ((((qParam_tendsto_atImInfty hp).pow (x.1 + 1)).const_mul
        (ZMod.stdAddChar x.2.1)).mul_const (qParam p σ ^ (x.2.2 + 1))).const_sub 1
    simpa [weightedLogTerm] using (h1.clog Complex.one_mem_slitPlane).const_mul _
  refine ⟨fun τ hτ => (hDiffTsum.cexp.differentiableAt (hU.mem_nhds hτ)).mdifferentiableAt.comp τ
    (mdifferentiable_coe τ), fun _ _ => Complex.exp_ne_zero _, one_ne_zero, 0, ?_⟩
  simpa [logTail_eq_tsum] using hlim.cexp

theorem exists_factor_qParam_sub_j (hIndexJ : jSurjectiveOrbits) : ∃ Y : ℝ, ∀ ρ : ℍ, Y < ρ.im → ∃ u : ℍ → ℂ,
    NonvanishingNearCusp p u (0 - qParam 1 ρ) ∧ ∀ τ : ℍ, 1 / 3 < τ.im →
      qParam p τ ^ p - qParam 1 ρ = u τ * (modularJ τ - modularJ ρ) := by
  obtain ⟨a, ha0, -, ha⟩ := ModularForm.exists_integral_q_times_j_expansion
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, Summable fun n => (a n : ℂ) * z ^ n := fun z hz => by
    rcases eq_or_ne z 0 with rfl | hzZero12
    · exact summable_mul_zero_pow _
    · simpa [qParam_right_inv one_ne_zero hzZero12] using
        (ha ⟨_, im_invQParam_pos_of_norm_lt_one one_pos (mem_ball_zero_iff.1 hz) hzZero12⟩).summable
  set J : ℂ → ℂ := fun z => ∑' n, (a n : ℂ) * z ^ n with hJDef2
  have hJAnalytic : AnalyticOnNhd ℂ J (Metric.ball 0 1) := by
    simpa only [Metric.eball_ofReal] using
      (has_fpower_series_of_summable one_pos hsum).analyticOnNhd
  have hJZero : J 0 = 1 := (tsum_eq_single 0 fun n hn => by simp [hn]).trans (by simp [ha0])
  have hJEq : ∀ τ : ℍ, J (qParam 1 τ) = qParam 1 τ * modularJ τ := fun τ => (ha τ).tsum_eq
  have hq : ∀ τ : ℍ, qParam 1 τ ∈ Metric.ball (0 : ℂ) 1 := fun τ => by
    simpa using (norm_qParam_lt_iff zero_lt_one 0 τ.1).mpr τ.2
  have h0 := hJAnalytic 0 (Metric.mem_ball_self one_pos)
  have hc : ContinuousAt (fun z => z * deriv J z - J z) 0 :=
    (continuousAt_id.mul h0.deriv.continuousAt).sub h0.continuousAt
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).1 ((qParam_tendsto_atImInfty one_pos).eventually
    (hc.eventually_ne (y := 0) (by simp [hJZero])))
  refine ⟨max Y 3, fun ρ hρ => ?_⟩
  set w := qParam 1 ρ with hw
  have hw0 : w ≠ 0 := qParam_ne_zero _
  set φ : ℂ → ℂ := fun z => w * J z - z * J w with hφ
  have hPhiDiff : DifferentiableOn ℂ φ (Metric.ball 0 1) :=
    (hJAnalytic.differentiableOn.const_mul _).sub (differentiableOn_id.mul_const _)
  have hDslopeDiff : DifferentiableOn ℂ (dslope φ w) (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (hq ρ))).2 hPhiDiff
  have hFactor : ∀ τ : ℍ, (qParam 1 τ - w) * dslope φ w (qParam 1 τ) =
      qParam 1 τ * w * (modularJ τ - modularJ ρ) := fun τ => by
    rw [← smul_eq_mul, sub_smul_dslope]
    simp only [hφ, hw, hJEq]
    ring
  have hDslopeNe : ∀ τ : ℍ, 1 / 3 < τ.im → dslope φ w (qParam 1 τ) ≠ 0 := fun τ hτ => by
    by_cases hqEq5 : qParam 1 τ = w
    · have hd := (((hJAnalytic w (hq ρ)).differentiableAt.hasDerivAt.const_mul w).sub
        ((hasDerivAt_id w).mul_const (J w))).deriv
      rw [hqEq5, dslope_same, show deriv φ w = _ from hd, one_mul]
      exact hY ρ (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hρ))
    · intro hz
      have hj := hFactor τ
      rw [hz, mul_zero, eq_comm, mul_eq_zero, sub_eq_zero] at hj
      obtain ⟨g, rfl⟩ := (hIndexJ.2 ρ τ).1 (hj.resolve_left (mul_ne_zero (qParam_ne_zero _) hw0)).symm
      by_cases hg : g 1 0 = 0
      · obtain ⟨n, hn⟩ := ModularGroup.exists_eq_T_zpow_of_c_eq_zero hg
        apply hqEq5
        rw [hn ρ, ModularGroup.coe_T_zpow_smul_eq, hw]
        simp [qParam, mul_add, Complex.exp_add, mul_comm (2 * π * Complex.I : ℂ) (n : ℂ)]
      · have h1 := ModularGroup.im_smul_eq_div_normSq g ρ
        have h2 : ((g 1 0 : ℝ) * ρ.im) ^ 2 ≤ _ := c_mul_im_sq_le_normSq_denom g ρ
        have h3 : (1 : ℝ) ≤ (g 1 0 : ℝ) ^ 2 := by
          exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs hg)
        have h4 : 3 < ρ.im := lt_of_le_of_lt (le_max_right _ _) hρ
        rw [h1, lt_div_iff₀ (normSq_denom_pos _ ρ.im_ne_zero)] at hτ
        nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg ρ.im)]
  have hvt : NonvanishingNearCusp p (fun τ => dslope φ w (qParam 1 τ)) (-1) := by
    refine ⟨fun τ _ => ((hDslopeDiff.differentiableAt (Metric.isOpen_ball.mem_nhds (hq τ))).comp (τ : ℂ)
      (differentiable_qParam _)).mdifferentiableAt.comp τ (mdifferentiable_coe τ), hDslopeNe,
      by norm_num, 0, ?_⟩
    have h1 := (hDslopeDiff.continuousOn.continuousAt (Metric.ball_mem_nhds 0 one_pos)).tendsto.comp
      (qParam_tendsto_atImInfty one_pos)
    have h2 : dslope φ w 0 = -1 := by
      rw [dslope_of_ne _ hw0.symm, slope_def_field]
      simp [hφ, hJZero, hw0]
    simpa [h2, Function.comp_def] using h1
  refine ⟨_, by simpa using ((nonvanishingNearCusp_qParam_zpow (p := p) p).mul (NonvanishingNearCusp.const hw0)).mul hvt.inv2,
    fun τ hτ => ?_⟩
  have := hDslopeNe τ hτ
  rw [qParam_pow_prime]
  field_simp
  linear_combination hFactor τ

end ArithmeticResults
