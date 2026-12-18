/- Reading edition
Shows that functions locally given as analytic expressions in exponential parameters
contain constants and coordinates, and are closed under scalar multiples, products, sums
and directional derivatives, via joined parameter data.
-/

import P.AdditionalResults.T.TowerArgumentStatementInterfaces

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.F.RepresentableClosure

noncomputable section

open Filter Topology ModularFiniteness.F

theorem exists_tendsto_of_eventually_norm_le_one (ρ : ℕ → ℂ) (h : ∀ᶠ m in PointCountHypotheses, ‖ρ m‖ ≤ 1) : ∃ st : ℂ, Tendsto ρ PointCountHypotheses (𝓝 st) := by
  obtain ⟨st, -, hst⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds
    (Ultrafilter.map ρ (Filter.hyperfilter ℕ)) (by
      rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
      filter_upwards [h] with m hm
      simpa [Metric.mem_closedBall, dist_zero_right] using hm)
  refine ⟨st, ?_⟩
  rw [Ultrafilter.coe_map] at hst
  exact hst

def trivialValue3 (ℓ : ℕ) : PointFamilyParameters ℓ where
  r := 0
  p := 0
  lam := fun _ => 0
  c := fun _ => Fin.elim0
  κ := Fin.elim0
  neZero3 := fun _ j => j.elim0
  tendsto2 := tendsto_const_nhds

theorem admissible_trivial {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T PointCountHypotheses atTop) (S : SetSequence N ℓ) :
    IsAdmissibleExtension T (trivialValue3 ℓ) S := by
  intro C
  filter_upwards [hT.eventually_ge_atTop 0] with m hm x _
  exact (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hm _)).2 fun j => j.elim0

def coordProj {ℓ : ℕ} (π : PointFamilyParameters ℓ) (N : ℕ) (i : Fin N) : π.W N →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => w.2.2 i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def hJT {ℓ : ℕ} (π₁ π₂ : PointFamilyParameters ℓ) (μ : ℕ → ℂ) (hμ : Tendsto μ PointCountHypotheses (𝓝 0)) : PointFamilyParameters ℓ where
  r := π₁.r + π₂.r + 1
  p := π₁.p + π₂.p
  lam m := Fin.append (Fin.append (π₁.lam m) (π₂.lam m)) (fun _ => μ m)
  c m := Fin.append (π₁.c m) (π₂.c m)
  κ := Fin.append π₁.κ π₂.κ
  neZero3 m j := by
    induction j using Fin.addCases with
    | left i => simpa [Fin.append_left] using π₁.neZero3 m i
    | right i => simpa [Fin.append_right] using π₂.neZero3 m i
  tendsto2 := by
    rw [tendsto_pi_nhds]
    intro i
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i => simpa [Fin.append_left] using tendsto_pi_nhds.1 π₁.tendsto2 i
      | right i => simpa [Fin.append_left, Fin.append_right] using tendsto_pi_nhds.1 π₂.tendsto2 i
    | right i => simpa [Fin.append_right] using hμ

section join

variable {N ℓ : ℕ} (π₁ π₂ : PointFamilyParameters ℓ) (μ : ℕ → ℂ) (hμ : Tendsto μ PointCountHypotheses (𝓝 0))

theorem join_nu_left (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π₁.p) :
    (hJT π₁ π₂ μ hμ).nu2 m E (Fin.castAdd π₂.p j) = π₁.nu2 m E j := by
  simp [PointFamilyParameters.nu2, hJT, Fin.append_left]

theorem join_nu_right (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π₂.p) :
    (hJT π₁ π₂ μ hμ).nu2 m E (Fin.natAdd π₁.p j) = π₂.nu2 m E j := by
  simp [PointFamilyParameters.nu2, hJT, Fin.append_right]

theorem admissible_join (T : ℕ → ℝ) (S : SetSequence N ℓ) (h₁ : IsAdmissibleExtension T π₁ S) (h₂ : IsAdmissibleExtension T π₂ S) :
    IsAdmissibleExtension T (hJT π₁ π₂ μ hμ) S := by
  intro C
  filter_upwards [h₁ C, h₂ C] with m hm₁ hm₂ x hx
  have a := hm₁ x hx
  have b := hm₂ x hx
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans a)).2 fun j => ?_
  induction j using Fin.addCases with
  | left j => rw [join_nu_left]; exact (norm_le_pi_norm _ j).trans a
  | right j => rw [join_nu_right]; exact (norm_le_pi_norm _ j).trans b

def joinProjLeft : (hJT π₁ π₂ μ hμ).W N →L[ℂ] π₁.W N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (fun i => w.1 (Fin.castAdd 1 (Fin.castAdd π₂.r i)),
        fun j => w.2.1 (Fin.castAdd π₂.p j), w.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def joinProjRight : (hJT π₁ π₂ μ hμ).W N →L[ℂ] π₂.W N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (fun i => w.1 (Fin.castAdd 1 (Fin.natAdd π₁.r i)),
        fun j => w.2.1 (Fin.natAdd π₁.p j), w.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def joinProjExtra : (hJT π₁ π₂ μ hμ).W N →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => w.1 (Fin.natAdd (π₁.r + π₂.r) (0 : Fin 1))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem joinProjLeft_arg (m : ℕ) (y : X N ℓ) :
    joinProjLeft π₁ π₂ μ hμ ((hJT π₁ π₂ μ hμ).arg m y) = π₁.arg m y := by
  simp only [joinProjLeft, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, PointFamilyParameters.arg]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    simp [hJT, Fin.append_left]
  · funext j
    exact join_nu_left π₁ π₂ μ hμ m y.2 j

theorem joinProjRight_arg (m : ℕ) (y : X N ℓ) :
    joinProjRight π₁ π₂ μ hμ ((hJT π₁ π₂ μ hμ).arg m y) = π₂.arg m y := by
  simp only [joinProjRight, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, PointFamilyParameters.arg]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    simp [hJT, Fin.append_left, Fin.append_right]
  · funext j
    exact join_nu_right π₁ π₂ μ hμ m y.2 j

theorem joinProjExtra_arg (m : ℕ) (y : X N ℓ) :
    joinProjExtra π₁ π₂ μ hμ ((hJT π₁ π₂ μ hμ).arg m y) = μ m := by
  simp only [joinProjExtra, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, PointFamilyParameters.arg]
  simp [hJT, Fin.append_right]

theorem analyticAt_comp_left_proj {Φ : π₁.W N → ℂ} (hΦ : AnalyticAt ℂ Φ 0) (L : (hJT π₁ π₂ μ hμ).W N →L[ℂ] π₁.W N) :
    AnalyticAt ℂ (fun w => Φ (L w)) 0 :=
  AnalyticAt.comp (g := Φ) (f := L) (by rw [map_zero]; exact hΦ) (L.analyticAt 0)

theorem analyticAt_comp_right_proj {Φ : π₂.W N → ℂ} (hΦ : AnalyticAt ℂ Φ 0) (L : (hJT π₁ π₂ μ hμ).W N →L[ℂ] π₂.W N) :
    AnalyticAt ℂ (fun w => Φ (L w)) 0 :=
  AnalyticAt.comp (g := Φ) (f := L) (by rw [map_zero]; exact hΦ) (L.analyticAt 0)

end join

theorem representable_const_and_coords : ModularFiniteness.F.constCoordClosed := by
  intro N ℓ T hT S
  refine ⟨⟨trivialValue3 ℓ, fun _ => 1, admissible_trivial T hT S, analyticAt_const, fun _ => 1, fun _ => one_ne_zero,
    ?_⟩, fun i => ⟨trivialValue3 ℓ, coordProj (trivialValue3 ℓ) N i, admissible_trivial T hT S, (coordProj (trivialValue3 ℓ) N i).analyticAt 0,
    fun _ => 1, fun _ => one_ne_zero, ?_⟩⟩
  · exact Eventually.of_forall fun m x _ => Eventually.of_forall fun y => by simp
  · exact Eventually.of_forall fun m x _ => Eventually.of_forall fun y => by
      simp [coordProj, PointFamilyParameters.arg]

theorem representable_smul_seq : ModularFiniteness.F.scalarMulClosed := by
  intro N ℓ T _ S a f ⟨π, Φ, hA, hΦ, γ, hγ, hEventually27⟩
  by_cases h0 : ∀ᶠ m in PointCountHypotheses, a m = 0
  · refine ⟨π, fun _ => 0, hA, analyticAt_const, fun _ => 1, fun _ => one_ne_zero, ?_⟩
    filter_upwards [h0] with m hm x _
    exact Eventually.of_forall fun y => by simp [hm]
  · have hEventuallyNeZero : ∀ᶠ m in PointCountHypotheses, a m ≠ 0 := (Filter.hyperfilter ℕ).eventually_not.2 h0
    refine ⟨π, Φ, hA, hΦ, fun m => if a m = 0 then 1 else a m * γ m, fun m => ?_, ?_⟩
    · dsimp only
      split_ifs with h
      · exact one_ne_zero
      · exact mul_ne_zero h (hγ m)
    · filter_upwards [hEventuallyNeZero, hEventually27] with m ham hm x hx
      refine (hm x hx).mono fun y hy => ?_
      simp only [if_neg ham] at hy ⊢
      rw [hy, mul_assoc]

theorem closedUnderMul_holds : ModularFiniteness.F.ClosedUnderMul := by
  intro N ℓ T _ S f g ⟨π₁, Φ₁, hA₁, hΦ₁, γ₁, hGammaNe9, hf⟩ ⟨π₂, Φ₂, hA₂, hΦ₂, γ₂, hGammaTwoNe, hg⟩
  have hμ : Tendsto (fun _ : ℕ => (0 : ℂ)) PointCountHypotheses (𝓝 0) := tendsto_const_nhds
  refine ⟨hJT π₁ π₂ _ hμ, fun w => Φ₁ (joinProjLeft π₁ π₂ _ hμ w) * Φ₂ (joinProjRight π₁ π₂ _ hμ w),
    admissible_join π₁ π₂ _ hμ T S hA₁ hA₂,
    (analyticAt_comp_left_proj π₁ π₂ _ hμ hΦ₁ _).mul (analyticAt_comp_right_proj π₁ π₂ _ hμ hΦ₂ _),
    fun m => γ₁ m * γ₂ m, fun m => mul_ne_zero (hGammaNe9 m) (hGammaTwoNe m), ?_⟩
  filter_upwards [hf, hg] with m hfm hgm x hx
  filter_upwards [hfm x hx, hgm x hx] with y h1 h2
  simp only [joinProjLeft_arg, joinProjRight_arg] at h1 h2 ⊢
  rw [h1, h2]
  ring

theorem representable_add_of_ratio_le {N ℓ : ℕ} (T : ℕ → ℝ) (S : SetSequence N ℓ) (f g : ℕ → X N ℓ → ℂ)
    (π₁ : PointFamilyParameters ℓ) (Φ₁ : π₁.W N → ℂ) (γ₁ : ℕ → ℂ) (π₂ : PointFamilyParameters ℓ) (Φ₂ : π₂.W N → ℂ) (γ₂ : ℕ → ℂ)
    (hA₁ : IsAdmissibleExtension T π₁ S) (hA₂ : IsAdmissibleExtension T π₂ S) (hΦ₁ : AnalyticAt ℂ Φ₁ 0) (hΦ₂ : AnalyticAt ℂ Φ₂ 0)
    (hGammaNe9 : ∀ m, γ₁ m ≠ 0)
    (hf : On2 S (fun m x => f m =ᶠ[𝓝 x] fun y => γ₁ m * Φ₁ (π₁.arg m y)))
    (hg : On2 S (fun m x => g m =ᶠ[𝓝 x] fun y => γ₂ m * Φ₂ (π₂.arg m y)))
    (hle : ∀ᶠ m in PointCountHypotheses, ‖γ₂ m / γ₁ m‖ ≤ 1) :
    isModelledFunction T S (fun m x => f m x + g m x) := by
  obtain ⟨st, hst⟩ := exists_tendsto_of_eventually_norm_le_one _ hle
  have hμ : Tendsto (fun m => γ₂ m / γ₁ m - st) PointCountHypotheses (𝓝 0) := by
    simpa using hst.sub_const st
  refine ⟨hJT π₁ π₂ _ hμ, fun w => Φ₁ (joinProjLeft π₁ π₂ _ hμ w) +
      (st + joinProjExtra π₁ π₂ _ hμ w) * Φ₂ (joinProjRight π₁ π₂ _ hμ w),
    admissible_join π₁ π₂ _ hμ T S hA₁ hA₂,
    (analyticAt_comp_left_proj π₁ π₂ _ hμ hΦ₁ _).add ((analyticAt_const.add ((joinProjExtra π₁ π₂ _ hμ).analyticAt 0)).mul
      (analyticAt_comp_right_proj π₁ π₂ _ hμ hΦ₂ _)),
    γ₁, hGammaNe9, ?_⟩
  filter_upwards [hf, hg] with m hfm hgm x hx
  filter_upwards [hfm x hx, hgm x hx] with y h1 h2
  simp only [joinProjLeft_arg, joinProjRight_arg, joinProjExtra_arg] at h1 h2 ⊢
  rw [h1, h2]
  have e : γ₁ m * (γ₂ m / γ₁ m) = γ₂ m := by field_simp [hGammaNe9 m]
  linear_combination (-Φ₂ (π₂.arg m y)) * e

theorem closedUnderAdd_holds : ModularFiniteness.F.ClosedUnderAdd := by
  intro N ℓ T _ S f g ⟨π₁, Φ₁, hA₁, hΦ₁, γ₁, hGammaNe9, hf⟩ ⟨π₂, Φ₂, hA₂, hΦ₂, γ₂, hGammaTwoNe, hg⟩
  by_cases hle : ∀ᶠ m in PointCountHypotheses, ‖γ₂ m / γ₁ m‖ ≤ 1
  · exact representable_add_of_ratio_le T S f g π₁ Φ₁ γ₁ π₂ Φ₂ γ₂ hA₁ hA₂ hΦ₁ hΦ₂ hGammaNe9 hf hg hle
  · have hgt : ∀ᶠ m in PointCountHypotheses, ¬ ‖γ₂ m / γ₁ m‖ ≤ 1 := (Filter.hyperfilter ℕ).eventually_not.2 hle
    have hle' : ∀ᶠ m in PointCountHypotheses, ‖γ₁ m / γ₂ m‖ ≤ 1 := by
      filter_upwards [hgt] with m hm
      rw [not_le] at hm
      rw [← inv_div, norm_inv]
      exact inv_le_one_of_one_le₀ hm.le
    have e : (fun m x => f m x + g m x) = fun m x => g m x + f m x := by
      funext m x
      ring
    rw [e]
    exact representable_add_of_ratio_le T S g f π₂ Φ₂ γ₂ π₁ Φ₁ γ₁ hA₂ hA₁ hΦ₂ hΦ₁ hGammaTwoNe hg hf hle'

def frequencyCoefficient {ℓ : ℕ} (π : PointFamilyParameters ℓ) (v₂ : Fin ℓ → ℂ) (j : Fin π.p) : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I * ∑ i, ((π.κ j i : ℚ) : ℂ) * v₂ i

def phaseDerivOp {ℓ : ℕ} (π : PointFamilyParameters ℓ) (N : ℕ) (v₂ : Fin ℓ → ℂ) : π.W N →L[ℂ] π.W N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (0, fun j => w.2.1 j * frequencyCoefficient π v₂ j, 0)
      map_add' := fun a b => by ext <;> simp [add_mul]
      map_smul' := fun c w => by ext <;> simp [mul_assoc] }

theorem hasFDerivAt_phase_coord {ℓ : ℕ} (π : PointFamilyParameters ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π.p) :
    HasFDerivAt (fun E : Fin ℓ → ℂ => π.c m j * Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ∑ i, ((π.κ j i : ℚ) : ℂ) * E i))
      (π.c m j • (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          ∑ i, ((π.κ j i : ℚ) : ℂ) * E i) •
        ((2 * (Real.pi : ℂ) * Complex.I) • ∑ i, ((π.κ j i : ℚ) : ℂ) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin ℓ => ℂ) i))) E := by
  have h1 : HasFDerivAt (fun E : Fin ℓ → ℂ => ∑ i, ((π.κ j i : ℚ) : ℂ) * E i)
      (∑ i, ((π.κ j i : ℚ) : ℂ) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin ℓ => ℂ) i) E :=
    HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply (𝕜 := ℂ) i E).const_mul ((π.κ j i : ℚ) : ℂ)
  exact ((h1.const_mul (2 * (Real.pi : ℂ) * Complex.I)).cexp).const_mul (π.c m j)

theorem exists_hasFDerivAt_arg {N ℓ : ℕ} (π : PointFamilyParameters ℓ) (m : ℕ) (y v : X N ℓ) :
    ∃ L : X N ℓ →L[ℂ] π.W N, HasFDerivAt (π.arg m) L y ∧
      L v = (0, fun j => π.nu2 m y.2 j * frequencyCoefficient π v.2 j, v.1) := by
  have hPiFDeriv := hasFDerivAt_pi.2 (hasFDerivAt_phase_coord π m y.2)
  have hMapFDeriv : HasFDerivAt (π.nu2 m) _ y.2 :=
    hPiFDeriv.congr_of_eventuallyEq (Eventually.of_forall fun E => by funext j; rfl)
  have hL := (hasFDerivAt_const (π.lam m) y).prodMk
    ((hMapFDeriv.comp y hasFDerivAt_snd).prodMk hasFDerivAt_fst)
  have hL' : HasFDerivAt (π.arg m) _ y :=
    hL.congr_of_eventuallyEq (Eventually.of_forall fun z => rfl)
  refine ⟨_, hL', ?_⟩
  refine Prod.ext (by simp) (Prod.ext (funext fun j => ?_) (by simp))
  simp [PointFamilyParameters.nu2, hIdem4, frequencyCoefficient]
  ring

theorem continuous_arg {N ℓ : ℕ} (π : PointFamilyParameters ℓ) (m : ℕ) : Continuous (π.arg (N := N) m) :=
  continuous_iff_continuousAt.2 fun y => by
    obtain ⟨L, hL, -⟩ := exists_hasFDerivAt_arg π m y 0
    exact hL.continuousAt

theorem eventually_norm_arg_lt {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T PointCountHypotheses atTop) (S : SetSequence N ℓ) (π : PointFamilyParameters ℓ)
    (hB : Base T S) (hA : IsAdmissibleExtension T π S) (ε : ℝ) (hε : 0 < ε) :
    On2 S (fun m x => ‖π.arg m x‖ < ε) := by
  obtain ⟨η, hη, hB⟩ := hB
  have h1 : ∀ᶠ m in PointCountHypotheses, T m ^ (-η) < ε :=
    ((tendsto_rpow_neg_atTop hη).comp hT).eventually (gt_mem_nhds hε)
  have h2 : ∀ᶠ m in PointCountHypotheses, T m ^ (-(1 : ℝ)) < ε :=
    ((tendsto_rpow_neg_atTop one_pos).comp hT).eventually (gt_mem_nhds hε)
  have h3 : ∀ᶠ m in PointCountHypotheses, ‖π.lam m‖ < ε := by
    have := (Metric.tendsto_nhds.1 π.tendsto2) ε hε
    simpa [dist_zero_right] using this
  filter_upwards [h1, h2, h3, hB, hA 1] with m a b c d e x hx
  simp only [PointFamilyParameters.arg, Prod.norm_mk]
  exact max_lt c (max_lt (lt_of_le_of_lt (e x hx) b) (lt_of_le_of_lt (d x hx) a))

theorem deriv_direction_eq {N ℓ : ℕ} (π : PointFamilyParameters ℓ) (m : ℕ) (y v : X N ℓ) :
    ((0, 0, v.1) : π.W N) + phaseDerivOp π N v.2 (π.arg m y) =
      (0, fun j => π.nu2 m y.2 j * frequencyCoefficient π v.2 j, v.1) := by
  ext <;> simp [phaseDerivOp, PointFamilyParameters.arg]

theorem analyticAt_fderiv_along_op {N ℓ : ℕ} (π : PointFamilyParameters ℓ) (Φ : π.W N → ℂ) (hΦ : AnalyticAt ℂ Φ 0) (v : X N ℓ) :
    AnalyticAt ℂ (fun w => fderiv ℂ Φ w (((0, 0, v.1) : π.W N) + phaseDerivOp π N v.2 w)) 0 :=
  (ContinuousLinearMap.analyticAt_bilinear (ContinuousLinearMap.id ℂ (π.W N →L[ℂ] ℂ)) _).comp
    (hΦ.fderiv.prod (analyticAt_const.add ((phaseDerivOp π N v.2).analyticAt 0)))

theorem representable_fderiv : ModularFiniteness.F.derivClosed := by
  intro N ℓ T hT S f hB ⟨π, Φ, hA, hΦ, γ, hγ, hEventually27⟩ v
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_analyticAt ℂ Φ) 0 hΦ
  refine ⟨π, fun w => fderiv ℂ Φ w (((0, 0, v.1) : π.W N) + phaseDerivOp π N v.2 w), hA,
    analyticAt_fderiv_along_op π Φ hΦ v, γ, hγ, ?_⟩
  filter_upwards [hEventually27, eventually_norm_arg_lt T hT S π hB hA ε hε] with m hm hs x hx
  have hxV : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ Φ (π.arg m y) :=
    (continuous_arg π m).continuousAt.preimage_mem_nhds
      ((isOpen_analyticAt ℂ Φ).mem_nhds (hball (by simpa using hs x hx)))
  filter_upwards [(hm x hx).fderiv (𝕜 := ℂ), hxV] with y h1 h2
  obtain ⟨L, hL, hLAction⟩ := exists_hasFDerivAt_arg π m y v
  have hg : HasFDerivAt (fun y => γ m * Φ (π.arg m y))
      (γ m • (fderiv ℂ Φ (π.arg m y)).comp L) y :=
    (h2.differentiableAt.hasFDerivAt.comp y hL).const_mul (γ m)
  rw [h1, hg.fderiv, deriv_direction_eq, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    hLAction, smul_eq_mul]

end

end ModularFiniteness.F.RepresentableClosure
