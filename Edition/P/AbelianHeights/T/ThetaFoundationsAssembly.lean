/- Reading edition
Proves the quasi-periodicity of theta series under lattice translations with a continuous
exponential factor, then combines this with symplectic congruence and continuity inputs to
assemble the foundations result.
-/

module

public import P.AbelianHeights.T.ThetaTransformationFormulaStatement
public import P.AbelianHeights.T.ThetaLatticeTranslation
public import P.AbelianHeights.S.SymplecticActionPreservesSiegel

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex Filter Topology

variable {g : ℕ}

private def quasiPeriodFactor2 (M : ℕ) (a : Fin g → ℤ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (w : Fin g → ℂ) : ℂ :=
  exp (-(Real.pi * I * ((fun j => (M : ℂ) * a j) ⬝ᵥ τ *ᵥ fun j => (M : ℂ) * a j)) -
    2 * Real.pi * I * ((fun j => (M : ℂ) * a j) ⬝ᵥ w))

private theorem thetaSeries_add_lattice {M : ℕ} (hM : M ≠ 0)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (w : Fin g → ℂ) (a b : Fin g → ℤ)
    (c : ThetaCharacteristic g M) :
    thetaSeries M τ (w + (M : ℂ) • periodVector2 τ a b) c =
      quasiPeriodFactor2 M a τ w * thetaSeries M τ w c := by
  have hcast : ∀ v : Fin g → ℤ, (fun j => (((M • v) j : ℤ) : ℂ)) = fun j => (M : ℂ) * v j := by
    intro v
    ext j
    simp
  have hl : (M : ℂ) • periodVector2 τ a b = periodVector2 τ (M • a) (M • b) := by
    simp only [periodVector2, hcast]
    ext j
    simp [mulVec, dotProduct]
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hl, theta_translation_formula g M τ w _ _ c hτ, quasiPeriodFactor2, hcast a, hcast b]
  congr 1
  rw [exp_eq_exp_iff_exists_int]
  refine ⟨∑ j, (((c.1 j : ℕ) : ℤ) * b j - a j * ((c.2 j : ℕ) : ℤ)), ?_⟩
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  simp only [dotProduct]
  push_cast
  rw [Finset.sum_mul, ← sub_eq_zero]
  have e₁ : ∑ j, (M : ℂ) * a j * (w j + ((c.2 j : ℕ) : ℂ) / M) =
      ∑ j, (M : ℂ) * a j * w j + ∑ j, (a j : ℂ) * ((c.2 j : ℕ) : ℂ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have e₂ : ∑ j, ((c.1 j : ℕ) : ℂ) / M * ((M : ℂ) * b j) = ∑ j, ((c.1 j : ℕ) : ℂ) * b j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [e₁, e₂]
  simp only [Finset.sum_sub_distrib, sub_mul]
  have s₁ : ∑ x, (Real.pi : ℂ) * I * ((c.1 x : ℕ) : ℂ) * (b x : ℂ) * 2 =
      (Real.pi * I * ∑ x, ((c.1 x : ℕ) : ℂ) * (b x : ℂ)) * 2 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have s₂ : ∑ x, (Real.pi : ℂ) * I * (a x : ℂ) * ((c.2 x : ℕ) : ℂ) * 2 =
      (Real.pi * I * ∑ x, (a x : ℂ) * ((c.2 x : ℕ) : ℂ)) * 2 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  ring_nf
  ring_nf at s₁ s₂
  linear_combination -s₁ + s₂

private theorem continuousAt_symplecticAction {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) :
    ContinuousAt (siegelAction γ) τ := by
  have hden : Continuous (siegelDenominator γ) :=
    (continuous_const.matrix_mul continuous_id).add continuous_const
  have hinv : ContinuousAt Inv.inv (siegelDenominator γ τ) := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (symplectic_action_well_defined2 g γ τ hγ hτ).1
  show ContinuousAt (fun σ => ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * σ +
    (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) * (siegelDenominator γ σ)⁻¹) τ
  exact ((continuous_const.matrix_mul continuous_id).add continuous_const).continuousAt.mul
    (hinv.comp hden.continuousAt)

private theorem continuous_quasiPeriodFactor (M : ℕ) (a : Fin g → ℤ) :
    Continuous fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      quasiPeriodFactor2 M a x.1 x.2 := by
  unfold quasiPeriodFactor2
  exact continuous_exp.comp ((continuous_const.mul (continuous_const.dotProduct
    (continuous_fst.matrix_mulVec continuous_const))).neg.sub
    (continuous_const.mul (continuous_const.dotProduct continuous_snd)))

theorem theta_foundations_assembly : thetaFoundationsAssembly := by
  intro hB hE hLift hCurveAux hCover hInj hBound hX hC g
  obtain ⟨K, hK, hKSpec⟩ := exists_symplectic_congruence2 hB hE hLift hCurveAux hCover hInj hBound g
  obtain ⟨K₂, hK₂, hT⟩ := hX g 2 le_rfl
  refine ⟨2 * K * K₂, by positivity, fun M hM hMDvd τ z₀ hτ hz₀ p hp hfp ε hε => ?_⟩
  obtain ⟨autShift, zShift, s, r⟩ := p
  change sourceSiegel autShift at hp
  have hTwoDvdM : 2 ∣ M := dvd_trans ⟨K * K₂, by ring⟩ hMDvd
  have hKM : 2 * K ∣ M := dvd_trans ⟨K₂, rfl⟩ hMDvd
  have hK2Dvd : K₂ ∣ M := dvd_trans ⟨2 * K, by ring⟩ hMDvd
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM hTwoDvdM
  have hMNeZero : M ≠ 0 := hM.ne'
  have hThetaZero : ∀ c, s * thetaSeries M autShift 0 c = thetaSeries M τ 0 c := fun c => by
    have := congrFun hfp (Sum.inl c)
    simpa [scaledThetaConstantsAndValues, thetaConstantsAndValues, thetaConstantVector, thetaConstant] using this
  have hThetaShift : ∀ c, r * thetaSeries M autShift zShift c = thetaSeries M τ z₀ c := fun c => by
    have := congrFun hfp (Sum.inr c)
    simpa [scaledThetaConstantsAndValues, thetaConstantsAndValues] using this
  let c₀ : ThetaCharacteristic g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  obtain ⟨c₁, -, hc₁⟩ := hC g 2 M τ c₀ le_rfl hM hTwoDvdM hτ
  have hs : s ≠ 0 := by
    rintro rfl
    apply hc₁
    simp only [thetaConstant]
    rw [← hThetaZero c₁, zero_mul]
  obtain ⟨c₂, hc₂⟩ := hz₀
  have hr : r ≠ 0 := by
    rintro rfl
    apply hc₂
    rw [← hThetaShift c₂, zero_mul]
  obtain ⟨γ, hγ, hcong, hGammaSpec⟩ := hKSpec M hM hKM autShift τ hp hτ
    ⟨s, hs, funext fun c => by
      simp only [Pi.smul_apply, smul_eq_mul, thetaConstant]
      rw [hThetaZero c]⟩
  obtain ⟨witness, A, h, hASpec, hA, hh, hθ⟩ := hT M hM hK2Dvd hTwoDvdM γ hγ hcong
  have hHNeZero : ∀ τ', sourceSiegel τ' → ∀ z, h (τ', z) ≠ 0 := fun τ' h' z => (hθ τ' h' z).1
  obtain ⟨e, he⟩ : ∃ e, e = s / h (autShift, 0) := ⟨_, rfl⟩
  have he0 : e ≠ 0 := he ▸ div_ne_zero hs (hHNeZero autShift hp 0)
  have key : ∀ c, witness c = e := by
    intro c
    obtain ⟨c', hcBound, hcSpec⟩ := hC g 2 M autShift c le_rfl hM hTwoDvdM hp
    rw [hASpec c c' hcBound, he, eq_div_iff (hHNeZero autShift hp 0)]
    simp only [thetaConstant] at hcSpec
    apply mul_right_cancel₀ hcSpec
    have := (hθ autShift hp 0).2 c'
    rw [mulVec_zero, ← hGammaSpec] at this
    rw [hThetaZero c', this]
    ring
  have hθs : ∀ c, thetaSeries M τ (A autShift *ᵥ zShift) c =
      h (autShift, zShift) * e / r * thetaSeries M τ z₀ c := by
    intro c
    have := (hθ autShift hp zShift).2 c
    rw [← hGammaSpec, key c] at this
    rw [this, ← hThetaShift c]
    field_simp
  obtain ⟨a, b, hab⟩ := hInj g M τ z₀ (A autShift *ᵥ zShift) hM2 hτ
    ⟨h (autShift, zShift) * e / r, div_ne_zero (mul_ne_zero (hHNeZero autShift hp zShift) he0) hr,
      funext fun c => by
        simp only [thetaVector, Pi.smul_apply, smul_eq_mul]
        exact hθs c⟩
  have hEvalEq : quasiPeriodFactor2 M a τ z₀ = h (autShift, zShift) * e / r := by
    have h₁ := hθs c₂
    rw [hab, thetaSeries_add_lattice hMNeZero hτ.1] at h₁
    exact mul_right_cancel₀ hc₂ h₁
  obtain ⟨tauMap, hfτ⟩ : ∃ f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ →
      Matrix (Fin g) (Fin g) ℂ, f = fun q => siegelAction γ q.1 := ⟨_, rfl⟩
  obtain ⟨zMap, hfz⟩ : ∃ f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → Fin g → ℂ,
      f = fun q => A q.1 *ᵥ q.2.1 - (M : ℂ) • periodVector2 (tauMap q) a b := ⟨_, rfl⟩
  obtain ⟨fs, hfs⟩ : ∃ f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → ℂ,
      f = fun q => q.2.2.1 / (h (q.1, 0) * e) := ⟨_, rfl⟩
  obtain ⟨fr, hfr⟩ : ∃ f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → ℂ,
      f = fun q => q.2.2.2 * quasiPeriodFactor2 M a (tauMap q) (zMap q) / (h (q.1, q.2.1) * e) :=
    ⟨_, rfl⟩
  set S : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ) := {q | sourceSiegel q.1} with hS4
  have hpS : (autShift, zShift, s, r) ∈ S := hp
  have hTauMapAt : tauMap (autShift, zShift, s, r) = τ := by rw [hfτ, hGammaSpec]
  have hZMapAt : zMap (autShift, zShift, s, r) = z₀ := by
    rw [hfz]
    simp only
    rw [hfτ]
    simp only
    rw [← hGammaSpec, hab, add_sub_cancel_right]
  have hFsAt : fs (autShift, zShift, s, r) = 1 := by
    rw [hfs]
    simp only
    rw [he]
    field_simp [hHNeZero autShift hp 0]
  have vr : fr (autShift, zShift, s, r) = 1 := by
    rw [hfr]
    simp only
    rw [hTauMapAt, hZMapAt, hEvalEq]
    field_simp [hHNeZero autShift hp zShift]
  have hTauCont : ContinuousWithinAt tauMap S (autShift, zShift, s, r) := by
    rw [hfτ]
    exact (ContinuousAt.comp (f := Prod.fst) (x := (autShift, zShift, s, r)) (continuousAt_symplecticAction hγ hp)
      continuous_fst.continuousAt).continuousWithinAt
  have hFunCont : ContinuousWithinAt (fun q : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
      A q.1) S (autShift, zShift, s, r) :=
    (hA autShift hp).comp continuous_fst.continuousWithinAt fun q hq => hq
  have hZCont : ContinuousWithinAt zMap S (autShift, zShift, s, r) := by
    rw [hfz]
    have hmul : ContinuousWithinAt (fun q : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
        A q.1 *ᵥ q.2.1) S (autShift, zShift, s, r) :=
      (continuous_fst.matrix_mulVec continuous_snd).continuousAt.comp_continuousWithinAt
        (hFunCont.prodMk continuous_snd.fst.continuousWithinAt)
    have hEntryCont : Continuous fun σ : Matrix (Fin g) (Fin g) ℂ => periodVector2 σ a b :=
      (continuous_id.matrix_mulVec continuous_const).add continuous_const
    have hEntryContWithin : ContinuousWithinAt (fun q => periodVector2 (tauMap q) a b) S (autShift, zShift, s, r) :=
      hEntryCont.continuousAt.comp_continuousWithinAt hTauCont
    exact hmul.sub (hEntryContWithin.const_smul (M : ℂ))
  have ch : ∀ w : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → Fin g → ℂ,
      ContinuousWithinAt w S (autShift, zShift, s, r) →
      ContinuousWithinAt (fun q => h (q.1, w q)) S (autShift, zShift, s, r) := fun w hw =>
    ContinuousWithinAt.comp
      (f := fun q : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => (q.1, w q))
      (x := (autShift, zShift, s, r))
      (hh (autShift, w (autShift, zShift, s, r)) hp) (continuous_fst.continuousWithinAt.prodMk hw) fun q hq => hq
  have cs : ContinuousWithinAt fs S (autShift, zShift, s, r) := by
    rw [hfs]
    exact continuous_snd.snd.fst.continuousWithinAt.div
      ((ch (fun _ => 0) continuousWithinAt_const).mul continuousWithinAt_const)
      (mul_ne_zero (hHNeZero autShift hp 0) he0)
  have cr : ContinuousWithinAt fr S (autShift, zShift, s, r) := by
    rw [hfr]
    exact (continuous_snd.snd.snd.continuousWithinAt.mul
      ((continuous_quasiPeriodFactor M a).continuousAt.comp_continuousWithinAt
        (hTauCont.prodMk hZCont))).div
      ((ch (fun q => q.2.1) continuous_snd.fst.continuousWithinAt).mul continuousWithinAt_const)
      (mul_ne_zero (hHNeZero autShift hp zShift) he0)
  have hball : ∀ {x y : ℂ} {f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → ℂ},
      Tendsto f (𝓝[S] (autShift, zShift, s, r)) (𝓝 y) → y = x →
      ∀ᶠ q in 𝓝[S] (autShift, zShift, s, r), ‖f q - x‖ < ε := by
    intro x y f hf hy
    subst hy
    exact (hf.eventually (Metric.ball_mem_nhds _ hε)).mono fun q hq => by
      rwa [dist_eq_norm] at hq
  have hEventuallyNear : ∀ᶠ q in 𝓝[S] (autShift, zShift, s, r), (∀ i j, ‖tauMap q i j - τ i j‖ < ε) ∧
      (∀ j, ‖zMap q j - z₀ j‖ < ε) ∧ ‖fs q - 1‖ < ε ∧ ‖fr q - 1‖ < ε := by
    refine (eventually_all.2 fun i => eventually_all.2 fun j => ?_).and
      ((eventually_all.2 fun j => ?_).and ((hball cs hFsAt).and (hball cr vr)))
    · have t₁ : Tendsto tauMap (𝓝[S] (autShift, zShift, s, r)) (𝓝 τ) := hTauMapAt ▸ hTauCont.tendsto
      exact hball (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t₁ i) j) rfl
    · exact hball ((continuous_apply j).continuousAt.tendsto.comp hZCont) (by rw [hZMapAt])
  rw [eventually_nhdsWithin_iff] at hEventuallyNear
  filter_upwards [hEventuallyNear] with q hq hq2
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hq hq2
  have hsq := symplectic_action_well_defined2 g γ q.1 hγ hq2
  have hTauMapEq : tauMap q = siegelAction γ q.1 := by rw [hfτ]
  refine ⟨tauMap q, zMap q, fs q, fr q, hTauMapEq ▸ hsq.2, ?_, h₁, h₂, h₃, h₄⟩
  funext x
  rcases x with c | c
  · have hc := (hθ q.1 hq2 0).2 c
    rw [mulVec_zero, key c] at hc
    simp only [scaledThetaConstantsAndValues, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, thetaConstantVector,
      thetaConstant]
    rw [hTauMapEq, hc, hfs]
    field_simp [hHNeZero q.1 hq2 0]
  · have hc := (hθ q.1 hq2 q.2.1).2 c
    rw [key c] at hc
    have hshift : A q.1 *ᵥ q.2.1 = zMap q + (M : ℂ) • periodVector2 (tauMap q) a b := by
      rw [hfz]
      simp only
      rw [sub_add_cancel]
    rw [hshift, ← hTauMapEq, thetaSeries_add_lattice hMNeZero (hTauMapEq ▸ hsq.2).1] at hc
    simp only [scaledThetaConstantsAndValues, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    calc fr q * thetaSeries M (tauMap q) (zMap q) c
        = q.2.2.2 / (h (q.1, q.2.1) * e) *
            (quasiPeriodFactor2 M a (tauMap q) (zMap q) * thetaSeries M (tauMap q) (zMap q) c) := by
          rw [hfr]
          ring
      _ = q.2.2.2 / (h (q.1, q.2.1) * e) * (h (q.1, q.2.1) * e * thetaSeries M q.1 q.2.1 c) :=
          by rw [hc]
      _ = q.2.2.2 * thetaSeries M q.1 q.2.1 c := by
          field_simp [hHNeZero q.1 hq2 q.2.1]

end ArithmeticCore.AbelianHeights2
