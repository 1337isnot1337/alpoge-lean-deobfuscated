/- Reading edition
Uses compactness of preimages under finite coverings and boundedness near cusps to show
continuous potentials on a curve are bounded above, yielding root control of monodromy.
-/

import P.GeometricBounds.O.OrderedLevelStageInterfaces

noncomputable section

open Set Filter Topology Metric

namespace ArithmeticCore.MilnorWood2.OrderedLevels
open Hyperbolic2 (ComplexVec normSq2)

private lemma isCompact_preimage_covering {E B : Type} [TopologicalSpace E]
    [TopologicalSpace B] [T2Space B] [LocallyCompactSpace B] {f : E → B} {s : Set B}
    (hf : IsCoveringMapOn f s) (hc : Continuous f) (hfin : ∀ x ∈ s, (f ⁻¹' {x}).Finite) {D : Set B}
    (hD : IsCompact D) (hDs : D ⊆ s) : IsCompact (f ⁻¹' D) := by
  have key : ∀ x ∈ D, ∃ N ∈ 𝓝 x, IsCompact (f ⁻¹' N) := by
    intro x hx
    obtain ⟨-, U, hxU, hUo, -, H, hH⟩ := hf x (hDs hx)
    obtain ⟨N, hN, hNSubU, hNCompact⟩ := local_compact_nhds (hUo.mem_nhds hxU)
    refine ⟨N, hN, ?_⟩
    have : Finite (f ⁻¹' {x}) := (hfin x (hDs hx)).to_subtype
    have hPreCompact : IsCompact (Subtype.val ⁻¹' N : Set U) := by
      rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hNSubU]
      exact hNCompact
    have hcomp : IsCompact (Subtype.val '' (H.symm '' ((Subtype.val ⁻¹' N : Set U) ×ˢ univ))) :=
      ((hPreCompact.prod isCompact_univ).image H.symm.continuous).image continuous_subtype_val
    convert hcomp using 1
    ext e
    constructor
    · intro he
      have heU : e ∈ f ⁻¹' U := hNSubU he
      refine ⟨⟨e, heU⟩, ⟨H ⟨e, heU⟩, ⟨?_, mem_univ _⟩, H.symm_apply_apply _⟩, rfl⟩
      show ((H ⟨e, heU⟩).1 : B) ∈ N
      rw [hH]
      exact he
    · rintro ⟨e', ⟨q, ⟨hq, -⟩, rfl⟩, rfl⟩
      have h := hH (H.symm q)
      rw [H.apply_symm_apply] at h
      show f (H.symm q : E) ∈ N
      rw [← h]
      exact hq
  choose! N hN hNCompact using key
  obtain ⟨t, hTSubD, hcover⟩ := hD.elim_nhds_subcover N hN
  have hc' : IsCompact (⋃ x ∈ t, f ⁻¹' N x) := t.isCompact_biUnion fun x hx => hNCompact x (hTSubD x hx)
  refine hc'.of_isClosed_subset (hD.isClosed.preimage hc) ?_
  intro e he
  simpa using hcover he

private lemma bddAbove_of_cusp_bounds {Y : Type} [TopologicalSpace Y] {C : BranchedDomain Y 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → Y} {r : ℝ} (hC : C.IsFiniteCover)
    (hp : ContinuousOn C.p C.Ω) (hCuspCharts : C.HasCuspCharts β e σ r) {φ : Y → ℝ} (hφ : ContinuousOn φ C.Ω)
    (hb : ∀ i, ∃ c, ∀ᶠ s in 𝓝[≠] (0 : ℂ), |φ (σ i s)| ≤ c) : ∃ M, ∀ y ∈ C.Ω, φ y ≤ M := by
  unfold BranchedDomain.HasCuspCharts at hCuspCharts
  obtain ⟨hr, hroots, hσ, hcov⟩ := hCuspCharts
  have hδ : ∀ i, ∃ δ > (0 : ℝ), ∃ c, ∀ s : ℂ, s ≠ 0 → ‖s‖ < δ → |φ (σ i s)| ≤ c := by
    intro i
    obtain ⟨c, hc⟩ := hb i
    obtain ⟨δ, hδ, h⟩ := Metric.mem_nhdsWithin_iff.1 hc
    exact ⟨δ, hδ, c, fun s hs hsδ => h ⟨mem_ball_zero_iff.2 hsδ, hs⟩⟩
  choose δ hPosBase c hc using hδ
  have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < r := eventually_of_mem (Ioo_mem_nhdsGT hr) fun _ h => h.2
  have h2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, ρ < δ i ^ e i :=
    Filter.eventually_all.2 fun i =>
      eventually_of_mem (Ioo_mem_nhdsGT (pow_pos (hPosBase i) _)) fun _ h => h.2
  obtain ⟨ρ, hRhoPos, hρr, hRhoSpec⟩ := ((eventually_mem_nhdsWithin).and (h1.and h2)).exists
  have hRhoPos : (0 : ℝ) < ρ := hRhoPos
  set D : Set (ComplexVec 1) :=
    {ξ | ‖ξ 0‖ ≤ ρ⁻¹ ∧ ∀ b : ℂ, MvPolynomial.eval (fun _ => b) C.Δ = 0 → ρ ≤ ‖ξ 0 - b‖} with hD
  have hDCompact : IsCompact D := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · show IsClosed ({ξ : ComplexVec 1 | ‖ξ 0‖ ≤ ρ⁻¹} ∩
        {ξ | ∀ b : ℂ, MvPolynomial.eval (fun _ => b) C.Δ = 0 → ρ ≤ ‖ξ 0 - b‖})
      refine (isClosed_le (continuous_norm.comp (continuous_apply 0)) continuous_const).inter ?_
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun b => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_norm.comp ((continuous_apply 0).sub continuous_const))
    · refine (Metric.isBounded_closedBall (x := (0 : ComplexVec 1)) (r := ρ⁻¹)).subset fun ξ hξ => ?_
      rw [mem_closedBall_zero_iff]
      refine (pi_norm_le_iff_of_nonneg (inv_nonneg.2 hRhoPos.le)).2 fun j => ?_
      rw [Subsingleton.elim j 0]
      exact hξ.1
  have hDs : D ⊆ {ξ | MvPolynomial.eval ξ C.Δ ≠ 0} := by
    intro ξ hξ h0
    have hXiConst : ξ = fun _ => ξ 0 := funext fun j => by rw [Subsingleton.elim j 0]
    have := hξ.2 (ξ 0) (by rwa [← hXiConst])
    simp only [sub_self, norm_zero] at this
    linarith
  have hfin : ∀ ξ ∈ {ξ | MvPolynomial.eval ξ C.Δ ≠ 0}, (C.Ω.domRestrict C.p ⁻¹' {ξ}).Finite :=
    fun ξ _ => (Set.Finite.preimage Subtype.val_injective.injOn (hC.2.2.2 ξ)).subset
      fun y hy => ⟨y.2, hy⟩
  have hKc := (isCompact_preimage_covering hC.2.2.1
    (continuousOn_iff_continuous_domRestrict.1 hp) hfin hDCompact hDs).image continuous_subtype_val
  have hImageSub : Subtype.val '' (C.Ω.domRestrict C.p ⁻¹' D) ⊆ C.Ω := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  obtain ⟨M₀, hM0Bound⟩ := hKc.bddAbove_image (hφ.mono hImageSub)
  refine ⟨|M₀| + ∑ i, |c i|, fun y hy => ?_⟩
  have hsum : 0 ≤ ∑ i, |c i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  by_cases hPMem17 : C.p y ∈ D
  · have := hM0Bound ⟨y, ⟨⟨y, hy⟩, hPMem17, rfl⟩, rfl⟩
    linarith [le_abs_self M₀]
  have hFarOrNear : ρ⁻¹ < ‖C.p y 0‖ ∨
      ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖C.p y 0 - b‖ < ρ := by
    by_contra hcon
    push Not at hcon
    exact hPMem17 ⟨hcon.1, fun b hb => hcon.2 b hb⟩
  have hinv : r⁻¹ ≤ ρ⁻¹ := inv_anti₀ hRhoPos hρr.le
  have hr' : r⁻¹ < ‖C.p y 0‖ ∨
      ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖C.p y 0 - b‖ < r := by
    rcases hFarOrNear with h | ⟨b, hb, h⟩
    · exact Or.inl (hinv.trans_lt h)
    · exact Or.inr ⟨b, hb, h.trans hρr⟩
  obtain ⟨⟨i, s⟩, ⟨hs, hSDist⟩, -⟩ := hcov y hy hr'
  obtain ⟨-, hDistinct2, -, hParam⟩ := hσ i
  have hpy : C.p y 0 = puiseuxCoord (β i) (e i) s := hSDist ▸ (hParam s hs).2
  have ht : 0 < ‖s‖ ^ e i := pow_pos (norm_pos_iff.2 hs.1) _
  have hPowLt5 : ‖s‖ ^ e i < ρ := by
    cases hβ : β i with
    | none =>
      have hn : ‖C.p y 0‖ = (‖s‖ ^ e i)⁻¹ := by
        rw [hpy, hβ]
        simp [puiseuxCoord, norm_inv, norm_pow]
      rcases hFarOrNear with h | ⟨b, hb, h⟩
      · rw [hn] at h
        exact (inv_lt_inv₀ hRhoPos ht).1 h
      · exfalso
        have h1 := (hroots b hb).1
        have h2 := norm_sub_norm_le (C.p y 0) b
        have h3 : r⁻¹ < (‖s‖ ^ e i)⁻¹ := inv_strictAnti₀ ht hs.2
        rw [hn] at h2
        linarith
    | some b' =>
      have hb' := hDistinct2 b' hβ
      have hn : ‖C.p y 0 - b'‖ = ‖s‖ ^ e i := by
        rw [hpy, hβ]
        simp [puiseuxCoord, norm_pow]
      rcases hFarOrNear with h | ⟨b, hb, h⟩
      · exfalso
        have h1 := (hroots b' hb').1
        have h2 := norm_sub_norm_le (C.p y 0) b'
        rw [hn] at h2
        linarith [hs.2]
      · by_cases hBEq12 : b = b'
        · rw [hBEq12, hn] at h
          exact h
        · exfalso
          have h1 := (hroots b' hb').2 b hb hBEq12
          have h2 : ‖b - b'‖ ≤ ‖C.p y 0 - b'‖ + ‖C.p y 0 - b‖ := by
            calc ‖b - b'‖ = ‖(C.p y 0 - b') - (C.p y 0 - b)‖ := by congr 1; ring
              _ ≤ ‖C.p y 0 - b'‖ + ‖C.p y 0 - b‖ := norm_sub_le _ _
          rw [hn] at h2
          linarith [hs.2]
  have hsδ : ‖s‖ < δ i := by
    by_contra hLe57
    push Not at hLe57
    have := pow_le_pow_left₀ (hPosBase i).le hLe57 (e i)
    linarith [hRhoSpec i]
  have hcBound := hc i s hs.1 hsδ
  rw [hSDist] at hcBound
  have := (abs_le.1 hcBound).2
  linarith [Finset.single_le_sum (f := fun j => |c j|) (fun j _ => abs_nonneg (c j)) (Finset.mem_univ i),
    le_abs_self (c i), abs_nonneg M₀]

private lemma continuousOn_of_cusp_regular (regularityData : BranchedDomainBasicProperties) {n : ℕ} {X : Type} [TopologicalSpace X]
    {U : BranchedDomain X n} (hU : U.IsFiniteCover) {φ : X → ℝ} (hφ : U.IsAdmissibleFunction φ) : ContinuousOn φ U.Ω := by
  have hcont := (regularityData n X U hU).2.2.2.2.2.1
  induction hφ using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨r, W, hW, hpos⟩ := hB
    have hsq : ContinuousOn (fun x => ∑ i, ‖W i x‖ ^ 2) U.Ω :=
      continuousOn_finsetSum _ fun i _ => ((hcont _ (hW i).1).norm).pow 2
    exact (hsq.log fun x hx => (hpos x hx).1.ne').congr fun x hx => (hpos x hx).2
  | zero => exact continuousOn_const
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | smul a _ _ h => exact h.const_smul a

private lemma is_adapted_lift_of_branch {Y : Type} [TopologicalSpace Y] {C : BranchedDomain Y 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → Y} {r : ℝ} (hCuspCharts : C.HasCuspCharts β e σ r)
    (i : Fin k) : C.IsMeromorphicPuncturedDisk (σ i) := by
  obtain ⟨hr, -, hσ, -⟩ := hCuspCharts
  obtain ⟨he, -, hcont, hmem⟩ := hσ i
  have hlt : IsOpen {s : ℂ | ‖s‖ ^ e i < r} := isOpen_lt (continuous_norm.pow _) continuous_const
  have hopen : IsOpen (puncturedRootDisc (e i) r) := isOpen_ne.inter hlt
  have hEvMemDisc : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ puncturedRootDisc (e i) r := by
    have h0 : {s : ℂ | ‖s‖ ^ e i < r} ∈ 𝓝 (0 : ℂ) :=
      hlt.mem_nhds (by simp [zero_pow he.ne', hr])
    filter_upwards [nhdsWithin_le_nhds h0, self_mem_nhdsWithin] with s h1 h2 using ⟨h2, h1⟩
  refine ⟨hEvMemDisc.mono fun s hs => ⟨hcont.continuousAt (hopen.mem_nhds hs), (hmem s hs).1⟩, fun j => ?_⟩
  rw [Subsingleton.elim j 0]
  have heq : (fun s => puiseuxCoord (β i) (e i) s) =ᶠ[𝓝[≠] 0] fun s => C.p (σ i s) 0 :=
    hEvMemDisc.mono fun s hs => (hmem s hs).2.symm
  refine MeromorphicAt.congr ?_ heq
  have hPowAnalytic : AnalyticAt ℂ (fun s : ℂ => s ^ e i) 0 := by fun_prop
  cases β i with
  | none => exact hPowAnalytic.meromorphicAt.inv
  | some b => exact (analyticAt_const.add hPowAnalytic).meromorphicAt

theorem root_control_step : RootControlStep := by
  intro hAddLaws hGenus n X _ U A θ hU hθ hDetLe hGenAux Y _ C ι hC hMapC hmaps hMinHeight
  have hcov : IsCoveringMap A.π := isCoveringMap_iff_isCoveringMapOn_univ.mpr A.principal.covering
  have hPiCompContinuous : ContinuousOn (A.π ∘ ι) C.Ω := hcov.continuous.comp_continuousOn hMapC
  refine hGenAux Y C (A.π ∘ ι) hC hPiCompContinuous hmaps hMinHeight ?_
  obtain ⟨k, β, e, σ, r, hCuspCharts⟩ := hAddLaws.top_and_neg_decomposition Y C hC.1
  have hGenusOne := ((hGenus n X U hU).2 1 Y C (A.π ∘ ι) hC.1 hPiCompContinuous hmaps hMinHeight).1
  have hφc : ContinuousOn (θ ∘ (A.π ∘ ι)) C.Ω :=
    (continuousOn_of_cusp_regular hAddLaws.hAddition3 hU hθ).comp hPiCompContinuous hmaps
  have hb : ∀ i, ∃ c, ∀ᶠ s in 𝓝[≠] (0 : ℂ), |(θ ∘ (A.π ∘ ι)) (σ i s)| ≤ c := by
    intro i
    have hAlongSigma := hGenusOne (σ i) (is_adapted_lift_of_branch hCuspCharts i)
    obtain ⟨a, c, hc⟩ := ((hGenus n X U hU).1 _ hAlongSigma).2.2 θ hθ
    have hmono := hDetLe _ a hAlongSigma ⟨c, hc⟩
    have ha : a = 0 := by
      obtain ⟨-, -, hσ, -⟩ := id hCuspCharts
      obtain ⟨he, -, hcont, hmem⟩ := hσ i
      have hPowLt5 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ^ e i < r := by
        have h0 : {ρ : ℝ | ρ ^ e i < r} ∈ 𝓝 (0 : ℝ) :=
          (isOpen_lt (continuous_pow _) continuous_const).mem_nhds (by simp [zero_pow he.ne', hCuspCharts.1])
        exact nhdsWithin_le_nhds h0
      obtain ⟨ρ, hρ, hρr, hRhoPos⟩ := (hmono.and (hPowLt5.and self_mem_nhdsWithin)).exists
      have hCircleMem : ∀ t, circleMap 0 ρ t ∈ puncturedRootDisc (e i) r := fun t =>
        ⟨circleMap_ne_center (ne_of_gt hRhoPos), by rwa [norm_circleMap_zero, abs_of_pos hRhoPos]⟩
      have hγ : ContinuousOn (fun t => ι (σ i (circleMap 0 ρ t))) (Icc 0 (2 * Real.pi)) :=
        hMapC.comp (hcont.comp (continuous_circleMap 0 ρ).continuousOn fun t _ => hCircleMem t)
          fun t _ => (hmem _ (hCircleMem t)).1
      have hper : circleMap 0 ρ (2 * Real.pi) = circleMap 0 ρ 0 := by
        simpa using periodic_circleMap 0 ρ 0
      exact (hρ _ hγ (fun t _ => rfl) 1 (by simp only [one_smul, hper])).mp rfl
    refine ⟨c, hc.mono fun s hs => ?_⟩
    simpa [ha] using hs
  obtain ⟨M, hM⟩ := bddAbove_of_cusp_bounds hC.1 (hAddLaws.hAddition3 1 Y C hC.1).1 hCuspCharts hφc hb
  exact ⟨M, fun y hy => by simpa using hM y hy⟩

end ArithmeticCore.MilnorWood2.OrderedLevels
