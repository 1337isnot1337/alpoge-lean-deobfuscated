/- Reading edition
Proves the tower toolkit lemmas by appending character towers, rescaling coefficients,
transferring models through analytic reparametrizations, and establishing pigeonhole and
covering principles for families of size at least a power of T.
-/

import P.AdditionalResults.T.TowerArgumentStatementInterfaces

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.F.CharacterToolkit

noncomputable section

open Filter Topology

theorem analyticAt_of_map_add_map_smul {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F)
    (hAdd2 : ∀ x y, f (x + y) = f x + f y) (hSmul10 : ∀ (c : ℂ) x, f (c • x) = c • f x) (x : E) :
    AnalyticAt ℂ f x :=
  (LinearMap.toContinuousLinearMap
    ({ toFun := f, map_add' := hAdd2, map_smul' := fun c y => hSmul10 c y } : E →ₗ[ℂ] F)).analyticAt x

theorem fderiv_apply_eq_deriv_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : E → ℂ}
    {w : E} (h : DifferentiableAt ℂ F w) (v : E) :
    fderiv ℂ F w v = deriv (fun u : ℂ => F (w + u • v)) 0 := by
  have hl : HasDerivAt (fun u : ℂ => w + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add w
  have hF := h.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hl (by simp)
  exact hF.deriv.symm

theorem eventually_rpow_neg_lt {T : ℕ → ℝ} (hT : Tendsto T PointCountHypotheses atTop) {η : ℝ} (hη : 0 < η) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ m in PointCountHypotheses, T m ^ (-η) < ε :=
  ((tendsto_rpow_neg_atTop hη).comp hT).eventually (gt_mem_nhds hε)

theorem eventually_norm_lam_lt {ℓ : ℕ} (π : PointFamilyParameters ℓ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m in PointCountHypotheses, ‖π.lam m‖ < ε := by
  have := π.tendsto2.eventually (Metric.ball_mem_nhds (0 : Fin π.r → ℂ) hε)
  simpa using this

theorem eventually_norm_characters_lt {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T PointCountHypotheses atTop) {S : SetSequence N ℓ} {π : PointFamilyParameters ℓ}
    (hA : IsAdmissibleExtension T π S) {ε : ℝ} (hε : 0 < ε) : On2 S (fun m x => ‖π.nu2 m x.2‖ < ε) := by
  filter_upwards [hA 1, eventually_rpow_neg_lt hT one_pos hε] with m h1 h2 x hx
  exact (h1 x hx).trans_lt h2

theorem continuous_arg {N ℓ : ℕ} (π : PointFamilyParameters ℓ) (m : ℕ) : Continuous (π.arg (N := N) m) := by
  unfold PointFamilyParameters.arg PointFamilyParameters.nu2 hIdem4
  fun_prop

def reparamFirst {a b a' b' N : ℕ} (R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ))
    (w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ)) : (Fin a → ℂ) × (Fin b → ℂ) × (Fin N → ℂ) :=
  ((R (w.1, w.2.1)).1, (R (w.1, w.2.1)).2, w.2.2)

theorem analyticAt_extendedGenerators {a b a' b' N : ℕ}
    {R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ)}
    {w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ)} (hR : AnalyticAt ℂ R (w.1, w.2.1)) :
    AnalyticAt ℂ (reparamFirst R) w := by
  have hp : AnalyticAt ℂ (fun w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ) => (w.1, w.2.1)) w :=
    analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)
  have h : AnalyticAt ℂ (fun w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ) => R (w.1, w.2.1)) w :=
    hR.comp_of_eq hp rfl
  exact (analyticAt_fst.comp h).prod ((analyticAt_snd.comp h).prod
    (analyticAt_snd.comp analyticAt_snd))

theorem extendedGenerators_zero_zero {a b a' b' N : ℕ}
    {R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ)} (hZero31 : R 0 = 0)
    (v : Fin N → ℂ) : reparamFirst R ((0 : Fin a' → ℂ), (0 : Fin b' → ℂ), v) = (0, 0, v) := by
  have hR00 : R (0, 0) = 0 := hZero31
  simp [reparamFirst, hR00]

theorem extendedGenerators_zero_eq {a b a' b' N : ℕ}
    {R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ)} (hZero31 : R 0 = 0) :
    reparamFirst (N := N) R 0 = 0 := by
  exact extendedGenerators_zero_zero (N := N) hZero31 0

theorem extendedGenerators_add_smul_tail {a b a' b' N : ℕ}
    (R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ))
    (w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ)) (u : ℂ) (v : Fin N → ℂ) :
    reparamFirst R (w + u • ((0 : Fin a' → ℂ), (0 : Fin b' → ℂ), v)) =
      reparamFirst R w + u • ((0 : Fin a → ℂ), (0 : Fin b → ℂ), v) := by
  simp [reparamFirst]

theorem extendedGenerators_arg {N ℓ : ℕ} {π' π : PointFamilyParameters ℓ}
    {R : (Fin π'.r → ℂ) × (Fin π'.p → ℂ) → (Fin π.r → ℂ) × (Fin π.p → ℂ)} {m : ℕ}
    (hm : ∀ E : Fin ℓ → ℂ, (π.lam m, π.nu2 m E) = R (π'.lam m, π'.nu2 m E)) (y : X N ℓ) :
    reparamFirst R (π'.arg m y) = π.arg m y := by
  simp only [reparamFirst, PointFamilyParameters.arg]
  rw [← hm y.2]

def append3 {ℓ : ℕ} (π₁ π₂ : PointFamilyParameters ℓ) : PointFamilyParameters ℓ where
  r := π₁.r + π₂.r
  p := π₁.p + π₂.p
  lam m := Fin.append (π₁.lam m) (π₂.lam m)
  c m := Fin.append (π₁.c m) (π₂.c m)
  κ := Fin.append π₁.κ π₂.κ
  neZero3 m j := by
    refine Fin.addCases (motive := fun j => Fin.append (π₁.c m) (π₂.c m) j ≠ 0)
      (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]; exact π₁.neZero3 m i
    · rw [Fin.append_right]; exact π₂.neZero3 m i
  tendsto2 := by
    refine tendsto_pi_nhds.2 fun j => ?_
    refine Fin.addCases
      (motive := fun j => Tendsto (fun m => Fin.append (π₁.lam m) (π₂.lam m) j) PointCountHypotheses (𝓝 0))
      (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]; exact tendsto_pi_nhds.1 π₁.tendsto2 i
    · simp only [Fin.append_right]; exact tendsto_pi_nhds.1 π₂.tendsto2 i

variable {ℓ : ℕ}

theorem append_lam_castAdd (π₁ π₂ : PointFamilyParameters ℓ) (m : ℕ) (i : Fin π₁.r) :
    (append3 π₁ π₂).lam m (Fin.castAdd π₂.r i) = π₁.lam m i := Fin.append_left _ _ _

theorem append_lam_natAdd (π₁ π₂ : PointFamilyParameters ℓ) (m : ℕ) (i : Fin π₂.r) :
    (append3 π₁ π₂).lam m (Fin.natAdd π₁.r i) = π₂.lam m i := Fin.append_right _ _ _

theorem append_c_natAdd (π₁ π₂ : PointFamilyParameters ℓ) (m : ℕ) (i : Fin π₂.p) :
    (append3 π₁ π₂).c m (Fin.natAdd π₁.p i) = π₂.c m i := Fin.append_right _ _ _

theorem append_kappa_natAdd (π₁ π₂ : PointFamilyParameters ℓ) (i : Fin π₂.p) :
    (append3 π₁ π₂).κ (Fin.natAdd π₁.p i) = π₂.κ i := Fin.append_right _ _ _

theorem append_nu_castAdd (π₁ π₂ : PointFamilyParameters ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π₁.p) :
    (append3 π₁ π₂).nu2 m E (Fin.castAdd π₂.p j) = π₁.nu2 m E j := by
  show Fin.append (π₁.c m) (π₂.c m) (Fin.castAdd π₂.p j) *
      hIdem4 (∑ i, ((Fin.append π₁.κ π₂.κ (Fin.castAdd π₂.p j) i : ℚ) : ℂ) * E i) = _
  rw [Fin.append_left, Fin.append_left]; rfl

theorem append_nu_natAdd (π₁ π₂ : PointFamilyParameters ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π₂.p) :
    (append3 π₁ π₂).nu2 m E (Fin.natAdd π₁.p j) = π₂.nu2 m E j := by
  show Fin.append (π₁.c m) (π₂.c m) (Fin.natAdd π₁.p j) *
      hIdem4 (∑ i, ((Fin.append π₁.κ π₂.κ (Fin.natAdd π₁.p j) i : ℚ) : ℂ) * E i) = _
  rw [Fin.append_right, Fin.append_right]; rfl

theorem append_expands_left (π₁ π₂ : PointFamilyParameters ℓ) : AnalyticallyDetermines (append3 π₁ π₂) π₁ := by
  refine ⟨fun w => (fun i => w.1 (Fin.castAdd π₂.r i), fun j => w.2 (Fin.castAdd π₂.p j)),
    analyticAt_of_map_add_map_smul _ (fun _ _ => rfl) (fun _ _ => rfl) 0, rfl, Eventually.of_forall fun m E => ?_⟩
  exact Prod.ext (funext fun i => (append_lam_castAdd π₁ π₂ m i).symm)
    (funext fun j => (append_nu_castAdd π₁ π₂ m E j).symm)

theorem append_expands_right (π₁ π₂ : PointFamilyParameters ℓ) : AnalyticallyDetermines (append3 π₁ π₂) π₂ := by
  refine ⟨fun w => (fun i => w.1 (Fin.natAdd π₁.r i), fun j => w.2 (Fin.natAdd π₁.p j)),
    analyticAt_of_map_add_map_smul _ (fun _ _ => rfl) (fun _ _ => rfl) 0, rfl, Eventually.of_forall fun m E => ?_⟩
  exact Prod.ext (funext fun i => (append_lam_natAdd π₁ π₂ m i).symm)
    (funext fun j => (append_nu_natAdd π₁ π₂ m E j).symm)

theorem admissible_append {N : ℕ} {T : ℕ → ℝ} {S : SetSequence N ℓ} {π₁ π₂ : PointFamilyParameters ℓ} (h₁ : IsAdmissibleExtension T π₁ S)
    (h₂ : ∀ C : ℝ, On2 S (fun m x => ∀ j, ‖π₂.nu2 m x.2 j‖ ≤ T m ^ (-C))) :
    IsAdmissibleExtension T (append3 π₁ π₂) S := by
  intro C
  filter_upwards [h₁ C, h₂ C] with m hm₁ hm₂ x hx
  have h0 : 0 ≤ T m ^ (-C) := (norm_nonneg _).trans (hm₁ x hx)
  refine (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
  refine Fin.addCases (motive := fun j => ‖(append3 π₁ π₂).nu2 m x.2 j‖ ≤ T m ^ (-C))
    (fun i => ?_) (fun i => ?_) j
  · rw [append_nu_castAdd]; exact (norm_le_pi_norm _ i).trans (hm₁ x hx)
  · rw [append_nu_natAdd]; exact hm₂ x hx i

theorem eventuallyNearOrigin_holds : ModularFiniteness.F.eventuallyNearOrigin := by
  intro N ℓ T hT S π Q hB hA hQ
  obtain ⟨ε, hε, hBall⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  obtain ⟨η, hη, hBallB⟩ := hB
  filter_upwards [eventually_norm_lam_lt π hε, eventually_norm_characters_lt hT hA hε, eventually_rpow_neg_lt hT hη hε, hBallB]
    with m h1 h2 h3 h4 x hx
  have hw : π.arg m x ∈ Metric.ball (0 : π.W N) ε := by
    rw [mem_ball_zero_iff]
    show ‖(π.lam m, π.nu2 m x.2, x.1)‖ < ε
    simp only [Prod.norm_mk]
    exact max_lt h1 (max_lt (h2 x hx) ((h4 x hx).trans_lt h3))
  exact ((continuous_arg π m).continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds hw)).mono
    fun y hy => hBall _ hy

theorem dominatesTrans_holds : ModularFiniteness.F.dominatesTrans := ModularFiniteness.F.dominates_trans

theorem commonRefinement_holds : ModularFiniteness.F.commonRefinement := by
  intro N ℓ T S π₁ π₂
  refine ⟨append3 π₁ π₂, append_expands_left π₁ π₂, append_expands_right π₁ π₂, fun h₁ h₂ => admissible_append h₁ ?_⟩
  intro C
  filter_upwards [h₂ C] with m hm x hx j
  exact (norm_le_pi_norm _ j).trans (hm x hx)

theorem modelTransfer_holds : ModularFiniteness.F.modelTransfer := by
  intro N ℓ S π' π Φ f ⟨R, hR, hZero31, hAnalytic39⟩ ⟨hΦ, γ, hγ, hGammaSpec⟩
  refine ⟨fun w => Φ (reparamFirst R w), ?_, γ, hγ, ?_⟩
  · exact hΦ.comp_of_eq (analyticAt_extendedGenerators hR) (extendedGenerators_zero_eq hZero31)
  · filter_upwards [hGammaSpec, hAnalytic39] with m hm hNorm12 x hx
    filter_upwards [hm x hx] with y hy
    rw [hy, extendedGenerators_arg hNorm12 y]

theorem towerTransfer_holds : ModularFiniteness.F.towerTransfer := by
  intro N ℓ T hT S s π' π A P ⟨hsN, hSPi, hP⟩ ⟨R, hR, hZero31, hAnalytic39⟩ hA'
  have hAnalyticR : ∀ᶠ z in 𝓝 (0 : (Fin π'.r → ℂ) × (Fin π'.p → ℂ)), AnalyticAt ℂ R z :=
    hR.eventually_analyticAt
  obtain ⟨ε, hε, hBall2⟩ := Metric.eventually_nhds_iff_ball.1 hAnalyticR
  have hAnalyticS : On2 S (fun m x => AnalyticAt ℂ R (π'.lam m, π'.nu2 m x.2)) := by
    filter_upwards [eventually_norm_lam_lt π' hε, eventually_norm_characters_lt hT hA' hε] with m h1 h2 x hx
    apply hBall2
    rw [mem_ball_zero_iff]
    simp only [Prod.norm_mk]
    exact max_lt h1 (h2 x hx)
  have hgt : Tendsto (reparamFirst (N := N) R) (𝓝 0) (𝓝 0) := by
    have := (analyticAt_extendedGenerators (N := N) (w := 0) hR).continuousAt.tendsto
    rwa [extendedGenerators_zero_eq hZero31] at this
  refine ⟨fun j w => P j (reparamFirst R w), ⟨hsN, hA', fun j => ?_⟩, ?_⟩
  · obtain ⟨hPa, hPZero, hnd, hPExtra2⟩ := hP j
    refine ⟨hPa.comp_of_eq (analyticAt_extendedGenerators hR) (extendedGenerators_zero_eq hZero31),
      ?_, ?_, ?_⟩
    · exact (hgt.eventually hPZero).mono fun w hw => hw
    · have hFun : (fun u : ℂ => P j (reparamFirst R ((0 : Fin π'.r → ℂ), (0 : Fin π'.p → ℂ),
          u • A.symm (basisVec2 N j)))) = fun u : ℂ => P j (0, 0, u • A.symm (basisVec2 N j)) :=
        funext fun u => by rw [extendedGenerators_zero_zero hZero31]
      show ¬ ((fun u : ℂ => P j (reparamFirst R ((0 : Fin π'.r → ℂ), (0 : Fin π'.p → ℂ),
          u • A.symm (basisVec2 N j)))) =ᶠ[𝓝 0] fun _ => 0)
      rw [hFun]; exact hnd
    · filter_upwards [hPExtra2, hAnalytic39, hAnalyticS] with m hm hNorm12 hMassAux x hx
      obtain ⟨hz, hNonzero⟩ := hm x hx
      have hEq := extendedGenerators_arg (N := N) hNorm12 x
      refine ⟨by show P j (reparamFirst R (π'.arg m x)) = 0; rw [hEq]; exact hz, ?_⟩
      have hDiffP : DifferentiableAt ℂ (P j) (reparamFirst R (π'.arg m x)) := by
        rw [hEq]
        by_contra hd
        exact hNonzero (by rw [fderiv_zero_of_not_differentiableAt hd]; rfl)
      have hgd : DifferentiableAt ℂ (reparamFirst (N := N) R) (π'.arg m x) :=
        (analyticAt_extendedGenerators (hMassAux x hx)).differentiableAt
      have hd : DifferentiableAt ℂ (fun w => P j (reparamFirst R w)) (π'.arg m x) := hDiffP.comp _ hgd
      rw [fderiv_apply_eq_deriv_line hd]
      have hl : (fun u : ℂ => P j (reparamFirst R (π'.arg m x + u •
          ((0 : Fin π'.r → ℂ), (0 : Fin π'.p → ℂ), A.symm (basisVec2 N j))))) =
          fun u : ℂ => P j (π.arg m x + u • ((0 : Fin π.r → ℂ), (0 : Fin π.p → ℂ),
            A.symm (basisVec2 N j))) :=
        funext fun u => by rw [extendedGenerators_add_smul_tail, hEq]
      rw [hl, ← fderiv_apply_eq_deriv_line (by rw [← hEq]; exact hDiffP)]
      exact hNonzero
  · filter_upwards [hAnalytic39] with m hNorm12
    ext y
    simp only [scaledOrbitSet, Set.mem_ofPred_eq]
    exact forall_congr' fun j => by rw [extendedGenerators_arg hNorm12 y]

theorem adjoinLambdaParams_holds : ModularFiniteness.F.adjoinLambdaParams := by
  intro N ℓ T S π k μ hμ
  let π₂ : PointFamilyParameters ℓ := ⟨k, 0, μ, fun _ => Fin.elim0, fun j => Fin.elim0 j, fun _ j => Fin.elim0 j, hμ⟩
  refine ⟨append3 π π₂, append_expands_left π π₂, ⟨fun i => Fin.natAdd π.r i, fun m i => append_lam_natAdd π π₂ m i⟩,
    fun h => admissible_append h fun C => Eventually.of_forall fun m x _ j => Fin.elim0 j⟩

theorem adjoinCharacters_holds : ModularFiniteness.F.adjoinCharacters := by
  intro N ℓ T hT S π k c' κ' hc'
  let π₂ : PointFamilyParameters ℓ := ⟨0, k, fun _ => 0, c', κ', hc', tendsto_const_nhds⟩
  refine ⟨append3 π π₂, append_expands_left π π₂,
    ⟨fun i => Fin.natAdd π.p i, fun i => ⟨append_kappa_natAdd π π₂ i, fun m => append_c_natAdd π π₂ m i⟩⟩,
    fun h hnew => admissible_append h fun C => ?_⟩
  filter_upwards [hnew C] with m hm x hx j
  exact hm x hx j

theorem rescaleCharacter_holds : ModularFiniteness.F.rescaleCharacter := by
  intro ℓ π j b hb hbt
  let π₂ : PointFamilyParameters ℓ := ⟨1, 1, fun m _ => b m, fun m _ => π.c m j / b m, fun _ => π.κ j,
    fun m _ => div_ne_zero (π.neZero3 m j) (hb m), tendsto_pi_nhds.2 fun _ => hbt⟩
  exact ⟨append3 π π₂, append_expands_left π π₂, ⟨Fin.natAdd π.r 0, fun m => append_lam_natAdd π π₂ m 0⟩,
    Fin.natAdd π.p 0, append_kappa_natAdd π π₂ 0, fun m => append_c_natAdd π π₂ m 0⟩


theorem extend_lam (π : PointFamilyParameters ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (hTendstoZero4 : Tendsto (fun m => Fin.append (π.lam m) (b m)) PointCountHypotheses (𝓝 0)) (m : ℕ) :
    (π.rescaleCoeffs b hb hTendstoZero4).lam m = Fin.append (π.lam m) (b m) := rfl

theorem rescaleCoeffs_nu_apply (π : PointFamilyParameters ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (hTendstoZero4 : Tendsto (fun m => Fin.append (π.lam m) (b m)) PointCountHypotheses (𝓝 0)) (m : ℕ) (E : Fin ℓ → ℂ)
    (j : Fin π.p) : (π.rescaleCoeffs b hb hTendstoZero4).nu2 m E j = π.nu2 m E j / b m j := by
  show π.c m j / b m j * hIdem4 (∑ i, ((π.κ j i : ℚ) : ℂ) * E i) =
    π.c m j * hIdem4 (∑ i, ((π.κ j i : ℚ) : ℂ) * E i) / b m j
  ring

theorem tendsto_append_lam (π : PointFamilyParameters ℓ) (b : ℕ → Fin π.p → ℂ) (hbt : Tendsto b PointCountHypotheses (𝓝 0)) :
    Tendsto (fun m => Fin.append (π.lam m) (b m)) PointCountHypotheses (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun j => ?_
  refine Fin.addCases
    (motive := fun j => Tendsto (fun m => Fin.append (π.lam m) (b m) j) PointCountHypotheses (𝓝 0))
    (fun i => ?_) (fun i => ?_) j
  · simp only [Fin.append_left]; exact tendsto_pi_nhds.1 π.tendsto2 i
  · simp only [Fin.append_right]; exact tendsto_pi_nhds.1 hbt i

def mergeCoords (r p : ℕ) (w : (Fin (r + p) → ℂ) × (Fin p → ℂ)) : (Fin r → ℂ) × (Fin p → ℂ) :=
  (fun i => w.1 (Fin.castAdd p i), fun j => w.1 (Fin.natAdd r j) * w.2 j)

theorem analyticAt_scaledProductMap (r p : ℕ) : AnalyticAt ℂ (mergeCoords r p) 0 := by
  have h1 : AnalyticAt ℂ (fun w : (Fin (r + p) → ℂ) × (Fin p → ℂ) =>
      fun i : Fin r => w.1 (Fin.castAdd p i)) 0 :=
    analyticAt_of_map_add_map_smul _ (fun _ _ => rfl) (fun _ _ => rfl) 0
  have h2 : AnalyticAt ℂ (fun w : (Fin (r + p) → ℂ) × (Fin p → ℂ) =>
      fun j : Fin p => w.1 (Fin.natAdd r j) * w.2 j) 0 := by
    refine analyticAt_pi_iff.2 fun j => ?_
    have ha : AnalyticAt ℂ (fun w : (Fin (r + p) → ℂ) × (Fin p → ℂ) => w.1 (Fin.natAdd r j)) 0 :=
      analyticAt_of_map_add_map_smul _ (fun _ _ => rfl) (fun _ _ => rfl) 0
    have hc : AnalyticAt ℂ (fun w : (Fin (r + p) → ℂ) × (Fin p → ℂ) => w.2 j) 0 :=
      analyticAt_of_map_add_map_smul _ (fun _ _ => rfl) (fun _ _ => rfl) 0
    exact ha.mul hc
  exact h1.prod h2

theorem scaledProductMap_zero (r p : ℕ) : mergeCoords r p 0 = 0 := by
  ext i <;> simp [mergeCoords]

theorem rescaleCoeffsAdmissible_holds : ModularFiniteness.F.rescaleCoeffsAdmissible := by
  intro N ℓ T hT S π b hb hbt hCover
  have hTendstoZero4 := tendsto_append_lam π b hbt
  refine ⟨hTendstoZero4, ⟨mergeCoords π.r π.p, analyticAt_scaledProductMap π.r π.p, scaledProductMap_zero π.r π.p,
    Eventually.of_forall fun m E => ?_⟩, fun hA C => ?_⟩
  · refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · show π.lam m i = (π.rescaleCoeffs b hb hTendstoZero4).lam m (Fin.castAdd π.p i)
      rw [extend_lam, Fin.append_left]
    · show π.nu2 m E j = (π.rescaleCoeffs b hb hTendstoZero4).lam m (Fin.natAdd π.r j) * (π.rescaleCoeffs b hb hTendstoZero4).nu2 m E j
      rw [extend_lam, Fin.append_right, rescaleCoeffs_nu_apply, mul_div_assoc']
      exact (mul_div_cancel_left₀ _ (hb m j)).symm
  · filter_upwards [hA (C + 1), hCover, hT.eventually_gt_atTop 0] with m hm hmb hTm x hx
    have h0 : 0 ≤ T m ^ (-C) := (Real.rpow_pos_of_pos hTm _).le
    have hsplit : T m ^ (-C) = T m ^ (-(C + 1)) * T m := by
      rw [← Real.rpow_add_one hTm.ne']; ring_nf
    refine (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
    rw [show (π.rescaleCoeffs b hb hTendstoZero4).nu2 m x.2 j = π.nu2 m x.2 j / b m j from rescaleCoeffs_nu_apply π b hb hTendstoZero4 m x.2 j,
      div_eq_mul_inv, norm_mul, hsplit]
    exact mul_le_mul ((norm_le_pi_norm _ j).trans (hm x hx)) (hmb j) (norm_nonneg _)
      (Real.rpow_pos_of_pos hTm _).le

end

open Filter Topology

namespace Instances2

theorem exists_large_intersection {α : Type} [DecidableEq α] (s : Finset α) (c : Finset (Finset α))
    (hc : ∀ x ∈ s, ∃ B ∈ c, x ∈ B) (hs : s.Nonempty) :
    ∃ B ∈ c, s.card ≤ c.card * (s ∩ B).card := by
  obtain ⟨x, hx⟩ := hs
  obtain ⟨coverSet, hB0, -⟩ := hc x hx
  obtain ⟨B, hB, hmax⟩ := c.exists_max_image (fun B => (s ∩ B).card) ⟨coverSet, hB0⟩
  refine ⟨B, hB, ?_⟩
  have h1 : s ⊆ c.biUnion (fun B => s ∩ B) := by
    intro y hy
    obtain ⟨B', hB', hYMem⟩ := hc y hy
    exact Finset.mem_biUnion.2 ⟨B', hB', Finset.mem_inter.2 ⟨hy, hYMem⟩⟩
  calc s.card ≤ (c.biUnion (fun B => s ∩ B)).card := Finset.card_le_card h1
    _ ≤ ∑ B' ∈ c, (s ∩ B').card := Finset.card_biUnion_le
    _ ≤ ∑ _B' ∈ c, (s ∩ B).card := Finset.sum_le_sum fun B' hB' => hmax B' hB'
    _ = c.card * (s ∩ B).card := by rw [Finset.sum_const, smul_eq_mul]

theorem rpow_half_le_of_le_mul {t η a n : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hn : n ≤ t ^ (η / 2))
    (h : t ^ η ≤ n * a) : t ^ (η / 2) ≤ a := by
  have hp : 0 < t ^ (η / 2) := Real.rpow_pos_of_pos ht _
  have he : t ^ η = t ^ (η / 2) * t ^ (η / 2) := by rw [← Real.rpow_add ht, add_halves]
  have h2 : t ^ (η / 2) * t ^ (η / 2) ≤ t ^ (η / 2) * a :=
    calc t ^ (η / 2) * t ^ (η / 2) = t ^ η := he.symm
      _ ≤ n * a := h
      _ ≤ t ^ (η / 2) * a := mul_le_mul_of_nonneg_right hn ha
  exact le_of_mul_le_mul_left h2 hp

theorem nonempty_of_rpow_le_card {α : Type} {s : Finset α} {t η : ℝ} (ht : 0 < t)
    (h : t ^ η ≤ (s.card : ℝ)) : s.Nonempty := by
  rw [← Finset.card_pos]
  exact_mod_cast (Real.rpow_pos_of_pos ht η).trans_le h

end Instances2

theorem pigeonholeLargeSubfamily_holds : ModularFiniteness.F.pigeonholeLargeSubfamily := by
  classical
  intro α T hT S ι hι F hS hcov
  obtain ⟨η, hη, hCount⟩ := hS
  have hTendsto : Tendsto (fun m => T m ^ (η / 2)) PointCountHypotheses atTop :=
    (tendsto_rpow_atTop (half_pos hη)).comp hT
  have hEventuallyLarge : ∀ᶠ m in PointCountHypotheses, ∃ i, T m ^ (η / 2) ≤ ((S m ∩ F i m).card : ℝ) := by
    filter_upwards [hT.eventually_gt_atTop 0, hTendsto.eventually_ge_atTop (Fintype.card ι : ℝ),
      hCount, hcov] with m hm hn hTPos20 hCover42
    have hNonzero : (S m).Nonempty := Instances2.nonempty_of_rpow_le_card hm hTPos20
    obtain ⟨B, hB, hc⟩ := Instances2.exists_large_intersection (S m) (Finset.univ.image fun i => F i m)
      (fun x hx => by
        obtain ⟨i, hi⟩ := hCover42 x hx
        exact ⟨F i m, Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩) hNonzero
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hB
    refine ⟨i, Instances2.rpow_half_le_of_le_mul hm (Nat.cast_nonneg _) hn ?_⟩
    have hcard : (Finset.univ.image fun i => F i m).card ≤ Fintype.card ι :=
      Finset.card_image_le.trans_eq Finset.card_univ
    calc T m ^ η ≤ ((S m).card : ℝ) := hTPos20
      _ ≤ ((Fintype.card ι * (S m ∩ F i m).card : ℕ) : ℝ) := by
          exact_mod_cast hc.trans (Nat.mul_le_mul_right _ hcard)
      _ = (Fintype.card ι : ℝ) * ((S m ∩ F i m).card : ℝ) := by push_cast; ring
  have h1 : (⋃ i ∈ (Set.univ : Set ι), {m | T m ^ (η / 2) ≤ ((S m ∩ F i m).card : ℝ)}) ∈
      (Filter.hyperfilter ℕ : Filter ℕ) := by
    refine Filter.mem_of_superset hEventuallyLarge ?_
    intro m hm
    obtain ⟨i, hi⟩ := hm
    exact Set.mem_biUnion (Set.mem_univ i) hi
  obtain ⟨i, -, hi⟩ := (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).1 h1
  exact ⟨i, fun m => S m ∩ F i m, fun m => Finset.inter_subset_left,
    ⟨η / 2, half_pos hη, hi⟩, fun m => Finset.inter_subset_right⟩

theorem coveringLargeSubfamily_holds : ModularFiniteness.F.coveringLargeSubfamily := by
  classical
  intro α T hT S η hη hS coverFamily hcov
  have hex : ∀ m, ∃ B : Finset α, (∀ x ∈ S m, ∃ B' ∈ coverFamily m, x ∈ B') → (S m).Nonempty →
      B ∈ coverFamily m ∧ (S m).card ≤ (coverFamily m).card * (S m ∩ B).card := by
    intro m
    by_cases h1 : ∀ x ∈ S m, ∃ B' ∈ coverFamily m, x ∈ B'
    · by_cases h2 : (S m).Nonempty
      · obtain ⟨B, hB, hc⟩ := Instances2.exists_large_intersection (S m) (coverFamily m) h1 h2
        exact ⟨B, fun _ _ => ⟨hB, hc⟩⟩
      · exact ⟨∅, fun _ h => absurd h h2⟩
    · exact ⟨∅, fun h => absurd h h1⟩
  choose subsetChoice hBf using hex
  have key : ∀ᶠ m in PointCountHypotheses, subsetChoice m ∈ coverFamily m ∧ T m ^ (η / 2) ≤ ((S m ∩ subsetChoice m).card : ℝ) := by
    filter_upwards [hT.eventually_gt_atTop 0, hS, hcov] with m hm hTPos20 hCover42
    obtain ⟨hB, hc⟩ := hBf m hCover42.2 (Instances2.nonempty_of_rpow_le_card hm hTPos20)
    refine ⟨hB, Instances2.rpow_half_le_of_le_mul hm (Nat.cast_nonneg _) hCover42.1 ?_⟩
    calc T m ^ η ≤ ((S m).card : ℝ) := hTPos20
      _ ≤ (((coverFamily m).card * (S m ∩ subsetChoice m).card : ℕ) : ℝ) := by exact_mod_cast hc
      _ = ((coverFamily m).card : ℝ) * ((S m ∩ subsetChoice m).card : ℝ) := by push_cast; ring
  exact ⟨fun m => S m ∩ subsetChoice m, fun m => Finset.inter_subset_left,
    ⟨η / 2, half_pos hη, key.mono fun m hm => hm.2⟩,
    key.mono fun m hm => ⟨subsetChoice m, hm.1, Finset.inter_subset_right⟩⟩

end ModularFiniteness.F.CharacterToolkit
