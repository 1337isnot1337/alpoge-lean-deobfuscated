/- Reading edition
Uses lower unipotent invariance, countability of exceptional fibres and reciprocal
elliptic coordinates to bound the number of distinct modular periods modulo a lattice.
-/

module
public import P.Consequences.M.ModularTranslateAndPeriodClassBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace PeriodClassCountOfTranslateBounds

lemma gamma1_mem_gamma0_of_dvd {M N : ℕ} (hMN : M ∣ N) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) :
    γ ∈ Gamma0 M := by
  have h0 := Gamma1_in_Gamma0 N hγ
  rw [Gamma0_mem, CharP.intCast_eq_zero_iff (ZMod N) N] at h0
  rw [Gamma0_mem, CharP.intCast_eq_zero_iff (ZMod M) M]
  exact (Int.natCast_dvd_natCast.mpr hMN).trans h0

lemma lower_unipotent_mem_gamma1 (N : ℕ) : lowerUnipotent3 N ∈ Gamma1 N := by
  rw [Gamma1_mem]
  simp [lowerUnipotent3]

lemma lower_unipotent_mul_S (N : ℕ) :
    lowerUnipotent3 N * ModularGroup.S = ModularGroup.S * ModularGroup.T ^ (-(N : ℤ)) := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S,
    ModularGroup.coe_T_zpow]
  simp only [lowerUnipotent3, Matrix.SpecialLinearGroup.coe_mk]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma primitive_lower_unipotent_invariant (hE : EichlerPeriodStatement) {M N : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hM : 1 ≤ M) (hMN : M ∣ N) (hf : hasIntegralQCoefficients f a) (τ : ℍ) :
    eichlerIntegral a (lowerUnipotent3 N • τ) = eichlerIntegral a τ := by
  obtain ⟨-, -, hper, hlim⟩ := hE M f a hM hf
  have hg : lowerUnipotent3 N ∈ Gamma0 M := gamma1_mem_gamma0_of_dvd hMN (lower_unipotent_mem_gamma1 N)
  obtain ⟨l, hl⟩ := hlim ModularGroup.S
  have hT : Filter.Tendsto (fun τ' : ℍ => ModularGroup.T ^ (-(N : ℤ)) • τ') atImInfty atImInfty := by
    have hMapAux4 : (UpperHalfPlane.im ∘ fun τ' : ℍ => ModularGroup.T ^ (-(N : ℤ)) • τ') =
        UpperHalfPlane.im := by
      funext τ'
      rw [Function.comp_apply, modular_T_zpow_smul]
      simp
    rw [atImInfty, Filter.tendsto_comap_iff, hMapAux4]
    exact Filter.tendsto_comap
  have hcomp : (fun τ' : ℍ => eichlerIntegral a (lowerUnipotent3 N • ModularGroup.S • τ')) =
      (fun τ' : ℍ => eichlerIntegral a (ModularGroup.S • τ')) ∘
        fun τ' : ℍ => ModularGroup.T ^ (-(N : ℤ)) • τ' := by
    funext τ'
    rw [Function.comp_apply, ← mul_smul, lower_unipotent_mul_S, mul_smul]
  have h1 : Filter.Tendsto (fun τ' : ℍ => eichlerIntegral a (lowerUnipotent3 N • ModularGroup.S • τ') -
      eichlerIntegral a (ModularGroup.S • τ')) atImInfty (nhds (l - l)) := by
    refine Filter.Tendsto.sub ?_ hl
    rw [hcomp]
    exact hl.comp hT
  have hconst : ∀ τ' : ℍ, eichlerIntegral a (lowerUnipotent3 N • ModularGroup.S • τ') -
      eichlerIntegral a (ModularGroup.S • τ') = eichlerIntegral a (lowerUnipotent3 N • τ) - eichlerIntegral a τ :=
    fun τ' => hper _ hg _ _
  simp only [hconst, sub_self] at h1
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h1)

lemma q_param_mem_unit_ball (τ : ℍ) : Function.Periodic.qParam 1 (τ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  simpa using UpperHalfPlane.norm_qParam_lt_one 1 τ

lemma primitive_disk_fibre_countable (hE : EichlerPeriodStatement) {M : ℕ} {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hf : hasIntegralQCoefficients f a) (ha : a 1 = 1) (c : ℂ) :
    ({q | eichlerQSeries a q = c} ∩ Metric.ball 0 1).Countable := by
  obtain ⟨han, hDerivative, -, -⟩ := hE M f a hM hf
  rcases han.eqOn_or_eventually_ne_of_preconnected analyticOnNhd_const
    (convex_ball (0 : ℂ) 1).isPreconnected with h | h
  · exfalso
    have hZeroTerm : (f : ℍ → ℂ) = 0 := by
      funext τ
      have hd := hDerivative 1 τ
      have hc : (fun z : ℂ => eichlerIntegral a ((1 : SL(2, ℤ)) • ofComplex z)) = fun _ => c := by
        funext z
        exact h (q_param_mem_unit_ball _)
      rw [hc] at hd
      have h0 := hd.unique (hasDerivAt_const _ c)
      simpa [Real.pi_ne_zero, Complex.I_ne_zero] using h0
    have h1 := hf 1
    rw [hZeroTerm, qExpansion_zero] at h1
    simp [ha] at h1
  · exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
      (isDiscrete_of_codiscreteWithin (s := {q | eichlerQSeries a q = c}) h)

lemma primitive_translate_preimage_countable (hE : EichlerPeriodStatement) {M : ℕ} {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hf : hasIntegralQCoefficients f a) (ha : a 1 = 1) (σ : SL(2, ℤ)) {Z : Set ℂ}
    (hDataZ : Z.Countable) : {τ : ℍ | eichlerIntegral a (σ • τ) ∈ Z}.Countable := by
  have hS : ({q | eichlerQSeries a q ∈ Z} ∩ Metric.ball 0 1).Countable := by
    have hU : {q | eichlerQSeries a q ∈ Z} ∩ Metric.ball 0 1 =
        ⋃ c ∈ Z, ({q | eichlerQSeries a q = c} ∩ Metric.ball 0 1) := by
      ext q
      simp
    rw [hU]
    exact hDataZ.biUnion fun c _ => primitive_disk_fibre_countable hE hM hf ha c
  have hinj : Function.Injective fun z : ℂ => 2 * π * Complex.I * z / 1 := by
    intro z w h
    simpa [Real.pi_ne_zero, Complex.I_ne_zero] using h
  have hC : ((fun τ : ℍ => Function.Periodic.qParam 1 (τ : ℂ)) ⁻¹'
      ({q | eichlerQSeries a q ∈ Z} ∩ Metric.ball 0 1)).Countable :=
    ((hS.preimage_cexp).preimage hinj).preimage UpperHalfPlane.coe_injective
  have hsub : {τ : ℍ | eichlerIntegral a τ ∈ Z} ⊆ (fun τ : ℍ => Function.Periodic.qParam 1 (τ : ℂ)) ⁻¹'
      ({q | eichlerQSeries a q ∈ Z} ∩ Metric.ball 0 1) := fun τ hτ => ⟨hτ, q_param_mem_unit_ball τ⟩
  exact (hC.mono hsub).preimage (MulAction.injective σ)

lemma reciprocal_y_coincidence_countable (hE : EichlerPeriodStatement) (hY : ReciprocalYTranslationProperties) {W : WeierstrassCurve ℂ}
    {L : PeriodPair} {M : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ} (hM : 1 ≤ M)
    (hf : hasIntegralQCoefficients f a) (ha : a 1 = 1) {γ γ' : SL(2, ℤ)} (hγ : γ ∈ Gamma0 M)
    (hγ' : γ' ∈ Gamma0 M) (hl : eichlerIntegral a (γ • I) - eichlerIntegral a (γ' • I) ∉ L.lattice)
    (ρ : SL(2, ℤ)) :
    {τ : ℍ | uniformizedNegInverseY W L (eichlerIntegral a ((γ * ρ) • τ)) =
      uniformizedNegInverseY W L (eichlerIntegral a ((γ' * ρ) • τ))}.Countable := by
  obtain ⟨-, -, hper, -⟩ := hE M f a hM hf
  refine (primitive_translate_preimage_countable hE hM hf ha (γ' * ρ) ((hY W L).2.2 _ hl)).mono ?_
  intro τ hτ
  simp only [Set.mem_ofPred_eq] at hτ ⊢
  have key : eichlerIntegral a ((γ * ρ) • τ) =
      eichlerIntegral a ((γ' * ρ) • τ) + (eichlerIntegral a (γ • I) - eichlerIntegral a (γ' • I)) := by
    have h1 := hper γ hγ (ρ • τ) I
    have h2 := hper γ' hγ' (ρ • τ) I
    rw [mul_smul, mul_smul]
    linear_combination h1 - h2
  rwa [key] at hτ

lemma reciprocal_y_primitive_admissible (hE : EichlerPeriodStatement) (hY : ReciprocalYTranslationProperties) (hH : eichlerNegInverseYIntegralExpansion)
    {W : WeierstrassCurve ℤ} {L : PeriodPair} {M : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hΔ : W.Δ ≠ 0) (hL : IsCompatiblePeriodPair (W.map (Int.castRingHom ℂ)) L) (hM : 1 ≤ M)
    (hf : hasIntegralQCoefficients f a) (hCoeffRel : satisfiesWeierstrassRecurrence W a) :
    hasIntegralMeromorphicQExpansion fun τ => uniformizedNegInverseY (W.map (Int.castRingHom ℂ)) L (eichlerIntegral a τ) := by
  obtain ⟨han, -, -, -⟩ := hE M f a hM hf
  obtain ⟨b, hb⟩ := hH W L a hΔ hL hCoeffRel
  exact ⟨uniformizedNegInverseY (W.map (Int.castRingHom ℂ)) L ∘ eichlerQSeries a, b,
    (hY _ L).1.comp_analyticOnNhd han, fun τ => rfl, hb⟩

end PeriodClassCountOfTranslateBounds

open PeriodClassCountOfTranslateBounds in
theorem period_class_count_of_translate_bounds : PeriodClassCountOfTranslateBounds := by
  intro hPairing2 hLevel4 hErrorCard hY hH hE
  obtain ⟨C, hC⟩ := hPairing2
  refine ⟨16 * |C|, ?_⟩
  intro W L M N f a hΔ hL hN hMN hCoeffRel hf t δ hδ hinj
  have hM : 1 ≤ M := Nat.pos_of_dvd_of_pos hMN hN
  have ha : a 1 = 1 := hCoeffRel.2.1
  have hDeltaNonneg : ∀ i, δ i ∈ Gamma0 M := fun i => gamma1_mem_gamma0_of_dvd hMN (hδ i)
  have hAdmissible32 := reciprocal_y_primitive_admissible hE hY hH hΔ hL hM hf hCoeffRel
  have hPeriodInvariant : ∀ τ : ℍ, uniformizedNegInverseY (W.map (Int.castRingHom ℂ)) L (eichlerIntegral a (lowerUnipotent3 N • τ)) =
      uniformizedNegInverseY (W.map (Int.castRingHom ℂ)) L (eichlerIntegral a τ) := fun τ => by
    rw [primitive_lower_unipotent_invariant hE hM hMN hf τ]
  have hCoincidenceSet : ∀ i j, i ≠ j → ∀ ρ : SL(2, ℤ),
      {τ : ℍ | uniformizedNegInverseY (W.map (Int.castRingHom ℂ)) L (eichlerIntegral a ((δ i * ρ) • τ)) =
        uniformizedNegInverseY (W.map (Int.castRingHom ℂ)) L (eichlerIntegral a ((δ j * ρ) • τ))}.Countable :=
    fun i j hij ρ => reciprocal_y_coincidence_countable hE hY hM hf ha (hDeltaNonneg i) (hDeltaNonneg j)
      (fun h => hij (hinj i j h)) ρ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hLogTwoNNonneg : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  have hAbsBound10 : C * (N : ℝ) ^ 2 * Real.log (2 * N) ≤ |C| * (N : ℝ) ^ 2 * Real.log (2 * N) := by
    have hpos : 0 ≤ (N : ℝ) ^ 2 * Real.log (2 * N) := by positivity
    have := mul_le_mul_of_nonneg_right (le_abs_self C) hpos
    linarith
  by_cases hPowerBound2 : 5 ≤ N
  · obtain ⟨w, hIntegral11, hwInvMem, hwSpec6⟩ := hLevel4 N hPowerBound2
    obtain ⟨s, hs, hsError⟩ := hErrorCard N hN
    have hbound := hC N w _ hN hIntegral11 hAdmissible32 (fun τ => hwInvMem _ (lower_unipotent_mem_gamma1 N) τ)
      hPeriodInvariant (Fin t × s) (fun p => δ p.1 * p.2) ?_
    · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul] at hbound
      have hs' : (N : ℝ) ^ 2 ≤ 8 * s.card := by exact_mod_cast hs
      have e1 : (t : ℝ) * N ^ 2 ≤ 8 * ((t : ℝ) * s.card) := by
        have := mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg t : (0 : ℝ) ≤ t)
        linarith
      have key : (t : ℝ) * N ^ 2 ≤ (8 * |C| * Real.log (2 * N)) * N ^ 2 := by linarith
      have ht := le_of_mul_le_mul_right key (by positivity)
      have := mul_nonneg (abs_nonneg C) hLogTwoNNonneg
      linarith
    · rintro ⟨i, σ⟩ ⟨j, σ'⟩ hNonzero
      by_cases hσ : σ = σ'
      · subst hσ
        have hij : i ≠ j := fun h => hNonzero (by rw [h])
        exact (hCoincidenceSet i j hij σ).mono fun τ hτ => hτ.2
      · have hρ : σ.1 * (σ'.1)⁻¹ ∉ Gamma1 N ∧ -(σ.1 * (σ'.1)⁻¹) ∉ Gamma1 N := by
          constructor
          · exact fun h => hσ (Subtype.ext (hsError _ σ.2 _ σ'.2 (Or.inl h)))
          · exact fun h => hσ (Subtype.ext (hsError _ σ.2 _ σ'.2 (Or.inr h)))
        refine ((hwSpec6 _ hρ.1 hρ.2).preimage (MulAction.injective σ'.1)).mono fun τ hτ => ?_
        have h1 := hτ.1
        simp only [mul_smul, hwInvMem _ (hδ i), hwInvMem _ (hδ j)] at h1
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        rw [mul_smul, inv_smul_smul]
        exact h1
  · have hNFourth : (N : ℝ) ≤ 4 := by exact_mod_cast (by omega : N ≤ 4)
    have hbound := hC N _ _ hN hAdmissible32 hAdmissible32 hPeriodInvariant hPeriodInvariant (Fin t) δ ?_
    · rw [Fintype.card_fin] at hbound
      have hsq : (N : ℝ) ^ 2 ≤ 16     := by nlinarith
      have := mul_le_mul_of_nonneg_right hsq (mul_nonneg (abs_nonneg C) hLogTwoNNonneg)
      linarith
    · intro i j hij
      exact (hCoincidenceSet i j hij 1).mono  fun τ hτ => by simpa using hτ.1

end ArithmeticResults
