/- Reading edition
Tracks curve roots inside a small box around a critical value. Separated root clusters
persist under continuous motion, so sheets and their monodromy images stay near the same
cluster as at the box corner.
-/

import P.GeometricBounds.M.MarkedMonodromyProofDependencies
import P.GeometricBounds.F.FiniteNonSeparableCurveLocus

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding.RootClusters
open ArithmeticCore.MilnorWood2.Order ArithmeticCore.MilnorWood2.Monodromy ArithmeticCore.MilnorWood2.RootMonodromy Complex

variable {k d n : ℕ}

private lemma monic_splits_fin {m : ℕ} {p : ℂ[X]} (hMonic90 : p.Monic) (hDegEq29 : p.natDegree = m) :
    ∃ y : Fin m → ℂ, p = ∏ i, (X - C (y i)) := by
  have hcard : p.roots.toList.length = m := by
    rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree, hDegEq29]
  refine ⟨fun i => p.roots.toList[(i : ℕ)]'(by rw [hcard]; exact i.2), ?_⟩
  have h1 := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hMonic90
    IsAlgClosed.card_roots_eq_natDegree
  conv_lhs => rw [← h1, ← Multiset.coe_toList p.roots, Multiset.map_coe, Multiset.prod_coe,
    ← Fin.prod_univ_getElem]
  rw [← Fin.prod_congr' _ (by simp [hcard] : m = _)]
  simp [List.getElem_map]

theorem exists_pos_triple_le_dist_of_finite {P : ℂ → Prop} (hP : {z | P z}.Finite) :
    ∃ ρ > 0, ∀ z z', P z → P z' → z ≠ z' → 3 * ρ ≤ dist z z' := by
  have hE : {q : ℂ × ℂ | P q.1 ∧ P q.2 ∧ q.1 ≠ q.2}.Finite :=
    (hP.prod hP).subset fun q hq => ⟨hq.1, hq.2.1⟩
  have hEventuallyPairs : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ q ∈ {q : ℂ × ℂ | P q.1 ∧ P q.2 ∧ q.1 ≠ q.2},
      3 * ρ ≤ dist q.1 q.2 := by
    refine (Filter.eventually_all_finite hE).2 fun q hq => ?_
    have hpos : 0 < dist q.1 q.2 / 3 := by
      have := dist_pos.2 hq.2.2
      positivity
    filter_upwards [Ioo_mem_nhdsGT hpos] with ρ hρ
    linarith [hρ.2]
  obtain ⟨ρ, hρ, hRhoPos⟩ := (hEventuallyPairs.and self_mem_nhdsWithin).exists
  exact ⟨ρ, hRhoPos, fun z z' hz hz' hNonzero => hρ (z, z') ⟨hz, hz', hNonzero⟩⟩

private lemma dist_lt_of_preconnected {X : Type*} [TopologicalSpace X] {P : ℂ → Prop} {ρ : ℝ}
    (hsep : ∀ z z', P z → P z' → z ≠ z' → 3 * ρ ≤ dist z z') {s : Set X} (hs : IsPreconnected s)
    {γ : X → ℂ} (hγ : ContinuousOn γ s) (hRootsNear : ∀ x ∈ s, ∃ z, P z ∧ dist (γ x) z < ρ)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) {z : ℂ} (hz : P z) (h : dist (γ x) z < ρ) :
    dist (γ y) z < ρ := by
  set V : Set ℂ := ⋃ z' ∈ {z' | P z' ∧ z' ≠ z}, ball z' ρ with hVDef
  have hV : IsOpen V := isOpen_biUnion fun _ _ => isOpen_ball
  have hUV : Disjoint (ball z ρ) V := by
    rw [Set.disjoint_left]
    intro Y hY2 hYMem
    rw [hVDef, mem_iUnion₂] at hYMem
    obtain ⟨z', ⟨hz', hNonzero⟩, hY'⟩ := hYMem
    have h1 := hsep z' z hz' hz hNonzero
    have h2 : dist z' z ≤ dist Y z' + dist Y z := dist_triangle_left z' z Y
    rw [mem_ball] at hY2 hY'
    linarith [dist_nonneg (x := Y) (y := z)]
  have hcover : γ '' s ⊆ ball z ρ ∪ V := by
    rintro _ ⟨x', hx', rfl⟩
    obtain ⟨z', hz', hd⟩ := hRootsNear x' hx'
    by_cases he : z' = z
    · exact Or.inl (mem_ball.2 (he ▸ hd))
    · exact Or.inr (mem_biUnion (x := z') ⟨hz', he⟩ (mem_ball.2 hd))
  rcases (hs.image γ hγ).subset_or_subset isOpen_ball hV hUV hcover with hsub | hsub
  · exact mem_ball.1 (hsub ⟨y, hy, rfl⟩)
  · exact absurd (hsub ⟨x, hx, rfl⟩) (Set.disjoint_left.1 hUV (mem_ball.2 h))

theorem eventually_roots_near (hApprox69 : monicPolynomialRootFacts) (hk : 0 < k) (p₀ : WeightedPlaneAndMonicCoefficients k d) (β₀ : ℂ) {ρ : ℝ}
    (hρ : 0 < ρ) : ∀ᶠ w : WeightedPlaneAndMonicCoefficients k d × ℂ in 𝓝 (p₀, β₀), ∀ Y, (w.1.F w.2).IsRoot Y →
      ∃ z, (p₀.F β₀).IsRoot z ∧ dist Y z < ρ := by
  set cf : WeightedPlaneAndMonicCoefficients k d × ℂ → Fin k → ℂ := fun w i => (w.1.F w.2).coeff i with hcf
  have hF : ∀ w : WeightedPlaneAndMonicCoefficients k d × ℂ, w.1.F w.2 = monicPolyOfCoeffs (cf w) := by
    intro w
    obtain ⟨hm, hd⟩ := CurveDiscriminantLocus.curvePoly_monic_and_natDegree hk w.1 w.2
    conv_lhs => rw [hm.as_sum, hd]
    simp only [monicPolyOfCoeffs, hcf]
    rw [Fin.sum_univ_eq_sum_range (fun i => C ((w.1.F w.2).coeff i) * X ^ i)]
  have hcont : Continuous cf := by
    refine continuous_pi fun i => ?_
    simp only [hcf, WeightedPlaneAndMonicCoefficients.F, coeff_add, coeff_sub, coeff_X_pow, coeff_C, finsetSum_coeff,
      coeff_C_mul_X_pow]
    refine (continuous_const.sub (Continuous.if_const _ (by fun_prop) continuous_const)).add
      (continuous_finsetSum _ fun p _ => Continuous.if_const _ (by fun_prop) continuous_const)
  obtain ⟨hMonic90, hDegEq29, -, -, hRootsNear⟩ := hApprox69 k (cf (p₀, β₀))
  obtain ⟨y, hy⟩ := monic_splits_fin hMonic90 hDegEq29
  filter_upwards [(hcont.tendsto (p₀, β₀)).eventually (hRootsNear y hy ρ hρ)] with w ⟨y', hy', hdist⟩ Y hY
  rw [hF w, hy', IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hY
  obtain ⟨j, -, hj⟩ := hY
  have hYEq : Y = y' j := by simpa [sub_eq_zero] using hj
  refine ⟨y j, ?_, ?_⟩
  · have h0 := hF (p₀, β₀)
    simp only at h0
    rw [h0, hy, IsRoot, eval_prod, Finset.prod_eq_zero_iff]
    exact ⟨j, Finset.mem_univ _, by simp⟩
  · rw [hYEq, dist_eq_norm]
    exact (norm_le_pi_norm (y' - y) j).trans_lt hdist

private lemma mem_ball_of_box {β₀ : ℂ} {r x h : ℝ} (hr : 0 < r) (hx : x ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2))
    (hh : h ∈ Icc (β₀.im - r / 2) (β₀.im + r / 2)) : (⟨x, h⟩ : ℂ) ∈ ball β₀ r := by
  rw [mem_ball, Complex.dist_eq]
  have h2 : ‖(⟨x, h⟩ : ℂ) - β₀‖ ^ 2 < r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    nlinarith [mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hx.2),
      mul_nonneg (sub_nonneg.2 hh.1) (sub_nonneg.2 hh.2)]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero).1 h2

private lemma not_mem_quarter_ball_of_re {β₀ T : ℂ} {r : ℝ} (hr : 0 < r) (h : r / 2 ≤ |T.re - β₀.re|) :
    T ∉ ball β₀ (r / 4) := by
  rw [mem_ball, Complex.dist_eq, not_lt]
  calc r / 4 ≤ |T.re - β₀.re| := by linarith
    _ = |(T - β₀).re| := by rw [Complex.sub_re]
    _ ≤ ‖T - β₀‖ := Complex.abs_re_le_norm _

private lemma not_mem_quarter_ball_of_im {β₀ T : ℂ} {r : ℝ} (hr : 0 < r) (h : r / 2 ≤ |T.im - β₀.im|) :
    T ∉ ball β₀ (r / 4) := by
  rw [mem_ball, Complex.dist_eq, not_lt]
  calc r / 4 ≤ |T.im - β₀.im| := by linarith
    _ = |(T - β₀).im| := by rw [Complex.sub_im]
    _ ≤ ‖T - β₀‖ := Complex.abs_im_le_norm _

private lemma sheet_isRoot (S : Frame k d) (w : WeightedPlaneAndMonicCoefficients k d) {x : ℝ} (hxl : ∀ τ, IsSeparableAt w x τ) (τ : ℝ)
    (j : Fin k) : (w.F ⟨x, τ⟩).IsRoot (S.Y j (w, x, τ)) := by
  have hy := (S.line w x τ hxl).1.mapsTo (mem_univ j)
  have := (Polynomial.mem_rootSet.mp hy).2
  simpa [Polynomial.aeval_def, Polynomial.IsRoot] using this

private lemma dist_lt_iff_of_preconnected {X : Type*} [TopologicalSpace X] {P : ℂ → Prop} {ρ : ℝ}
    (hsep : ∀ z z', P z → P z' → z ≠ z' → 3 * ρ ≤ dist z z') {s : Set X} (hs : IsPreconnected s)
    {γ : X → ℂ} (hγ : ContinuousOn γ s) (hRootsNear : ∀ x ∈ s, ∃ z, P z ∧ dist (γ x) z < ρ)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) {z : ℂ} (hz : P z) : dist (γ x) z < ρ ↔ dist (γ y) z < ρ :=
  ⟨dist_lt_of_preconnected hsep hs hγ hRootsNear hx hy hz, dist_lt_of_preconnected hsep hs hγ hRootsNear hy hx hz⟩

theorem eventually_separable_off_ball (hP : RootCoveringProps) (hk : 0 < k) {p₀ : WeightedPlaneAndMonicCoefficients k d} {L : ℕ} {a : ℕ → ℝ}
    {β : ℕ → ℂ} (hSplit29 : IsExceptionalStripPartition p₀ L a β) (t : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ w in 𝓝 p₀, ∀ T : ℂ, T.re ∈ Icc (a t) (a (t + 1)) → T ∉ ball (β t) r → (w.F T).Separable := by
  obtain ⟨-, hopen, hu⟩ := hP k d hk
  obtain ⟨-, -, ⟨ρ, hρ⟩, -, -⟩ := hu p₀
  set K : Set ℂ := closedBall 0 ρ ∩ ({T : ℂ | T.re ∈ Icc (a t) (a (t + 1))} ∩ (ball (β t) r)ᶜ) with hK
  have hKc : IsCompact K :=
    (isCompact_closedBall 0 ρ).inter_right ((isClosed_Icc.preimage Complex.continuous_re).inter
      isOpen_ball.isClosed_compl)
  have hsep : ∀ T ∈ K, (p₀.F T).Separable := by
    rintro T ⟨-, hT, hTAux⟩
    by_contra hns
    obtain ⟨s, hs, rfl⟩ := hSplit29.2.2 T (Or.inl hns)
    have hReClose := hSplit29.2.1 s hs
    have hst : s = t := by
      rcases lt_trichotomy s t with h | h | h
      · have : a (s + 1) ≤ a t := hSplit29.1.monotone h
        linarith [hReClose.2, hT.1]
      · exact h
      · have : a (t + 1) ≤ a s := hSplit29.1.monotone h
        linarith [hReClose.1, hT.2]
    subst hst
    exact hTAux (mem_ball_self hr)
  have hEventuallySeparable : ∀ᶠ w in 𝓝 p₀, ∀ T ∈ K, (w.F T).Separable :=
    hKc.eventually_forall_of_forall_eventually fun T hT => hopen.mem_nhds (hsep T hT)
  filter_upwards [hEventuallySeparable, hρ] with w h1 h2 T hT hTAux
  by_cases hn : ρ < ‖T‖
  · exact h2 T hn
  · exact h1 T ⟨mem_closedBall_zero_iff.2 (not_lt.1 hn), hT, hTAux⟩

section Frame

variable (S : Frame k d) (w : WeightedPlaneAndMonicCoefficients k d) {β₀ : ℂ} {r ρ : ℝ} {P : ℂ → Prop}

private lemma sheet_near_iff_corner (hr : 0 < r)
    (hsep : ∀ z z', P z → P z' → z ≠ z' → 3 * ρ ≤ dist z z')
    (hreg : ∀ T : ℂ, T.re ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) → T ∉ ball β₀ (r / 4) → (w.F T).Separable)
    (hRootsNear : ∀ T ∈ ball β₀ r, ∀ Y, (w.F T).IsRoot Y → ∃ z, P z ∧ dist Y z < ρ)
    (hMassOne2 : ∀ x, β₀.re - r / 2 ≤ x → x ≤ β₀.re + r / 2 → (∀ τ, IsSeparableAt w x τ) →
      S.M w (β₀.re - r / 2) x (β₀.im - r / 2) = 1)
    {x h : ℝ} (hx : x ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2)) (hxl : ∀ τ, IsSeparableAt w x τ)
    (hh : h ∈ Icc (β₀.im - r / 2) (β₀.im + r / 2)) (j : Fin k) {z : ℂ} (hz : P z) :
    dist (S.Y j (w, x, h)) z < ρ ↔ dist (S.Y j (w, β₀.re - r / 2, β₀.im - r / 2)) z < ρ := by
  set A := β₀.re - r / 2 with hA
  set hl := β₀.im - r / 2 with hRewrite13
  have hLowerMem : hl ∈ Icc (β₀.im - r / 2) (β₀.im + r / 2) := ⟨le_rfl, by linarith⟩
  have hWitness : dist (S.Y j (w, x, h)) z < ρ ↔ dist (S.Y j (w, x, hl)) z < ρ := by
    refine dist_lt_iff_of_preconnected hsep isPreconnected_Icc (γ := fun τ => S.Y j (w, x, τ)) ?_ ?_ hh hLowerMem hz
    · refine fun τ _ => ContinuousAt.continuousWithinAt ?_
      exact ContinuousAt.comp (g := S.Y j) (f := fun τ : ℝ => (w, x, τ)) ((S.line w x τ hxl).2.1 j)
        (by fun_prop)
    · exact fun τ hτ => hRootsNear _ (mem_ball_of_box hr hx hτ) _ (sheet_isRoot S w hxl τ j)
  have hRegular : ∀ τ, IsSeparableAt w A τ := fun τ => hreg _ ⟨le_rfl, by simp only [hA]; linarith⟩
    (not_mem_quarter_ball_of_re hr (by simp only [hA]; rw [show β₀.re - r / 2 - β₀.re = -(r / 2) by ring, abs_neg,
      abs_of_pos (by linarith)]))
  have hadm : IsSeparableRectangle w A x hl := by
    refine ⟨hx.1, fun τ => ⟨hRegular τ, hxl τ⟩, fun x' hx' => hreg _ ⟨hx'.1, hx'.2.trans hx.2⟩ ?_⟩
    exact not_mem_quarter_ball_of_im hr (by simp only [hRewrite13]; rw [show β₀.im - r / 2 - β₀.im = -(r / 2) by ring, abs_neg,
      abs_of_pos (by linarith)])
  obtain ⟨η, hη, hEtaCont3, hCrossAux, hEtaMonodromy⟩ := S.cross w A x hl j hadm
  rw [hMassOne2 x hx.1 hx.2 hxl, Equiv.Perm.one_apply] at hEtaMonodromy
  have hc : dist (η x) z < ρ ↔ dist (η A) z < ρ := by
    refine dist_lt_iff_of_preconnected hsep isPreconnected_Icc hη ?_ ⟨hx.1, le_rfl⟩ ⟨le_rfl, hx.1⟩ hz
    exact fun x' hx' => hRootsNear _ (mem_ball_of_box hr ⟨hx'.1, hx'.2.trans hx.2⟩ hLowerMem) _ (hEtaCont3 x' hx')
  rw [hWitness, ← hEtaMonodromy, hc, hCrossAux]

theorem monodromy_sheet_near_iff (hr : 0 < r)
    (hsep : ∀ z z', P z → P z' → z ≠ z' → 3 * ρ ≤ dist z z')
    (hreg : ∀ T : ℂ, T.re ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) → T ∉ ball β₀ (r / 4) → (w.F T).Separable)
    (hRootsNear : ∀ T ∈ ball β₀ r, ∀ Y, (w.F T).IsRoot Y → ∃ z, P z ∧ dist Y z < ρ)
    (hMassOne2 : ∀ x, β₀.re - r / 2 ≤ x → x ≤ β₀.re + r / 2 → (∀ τ, IsSeparableAt w x τ) →
      S.M w (β₀.re - r / 2) x (β₀.im - r / 2) = 1)
    {x x' h : ℝ} (hx : β₀.re - r / 2 ≤ x) (hx' : x' ≤ β₀.re + r / 2) (hadm : IsSeparableRectangle w x x' h)
    (hh : h ∈ Icc (β₀.im - r / 2) (β₀.im + r / 2)) (j : Fin k) {z : ℂ} (hz : P z) :
    dist (S.Y (S.M w x x' h j) (w, β₀.re - r / 2, β₀.im - r / 2)) z < ρ ↔
      dist (S.Y j (w, β₀.re - r / 2, β₀.im - r / 2)) z < ρ := by
  have hxI : x ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) := ⟨hx, hadm.1.trans hx'⟩
  have hNextMem : x' ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) := ⟨hx.trans hadm.1, hx'⟩
  obtain ⟨η, hη, hEtaCont3, hEtaMonodromy, hCrossSpec⟩ := S.cross w x x' h j hadm
  have hc : dist (η x') z < ρ ↔ dist (η x) z < ρ := by
    refine dist_lt_iff_of_preconnected hsep isPreconnected_Icc hη ?_ ⟨hadm.1, le_rfl⟩ ⟨le_rfl, hadm.1⟩ hz
    exact fun y hy => hRootsNear _ (mem_ball_of_box hr ⟨hx.trans hy.1, hy.2.trans hx'⟩ hh) _ (hEtaCont3 y hy)
  rw [← sheet_near_iff_corner S w hr hsep hreg hRootsNear hMassOne2 hNextMem (fun τ => (hadm.2.1 τ).2) hh _ hz, ← hCrossSpec, hc, hEtaMonodromy,
    sheet_near_iff_corner S w hr hsep hreg hRootsNear hMassOne2 hxI (fun τ => (hadm.2.1 τ).1) hh _ hz]

theorem limit_sheet_near_corner (hk : 0 < k) (hr : 0 < r) (hP : RootCoveringProps)
    (hsep : ∀ z z', P z → P z' → z ≠ z' → 3 * ρ ≤ dist z z')
    (hreg : ∀ T : ℂ, T.re ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) → T ∉ ball β₀ (r / 4) → (w.F T).Separable)
    (hRootsNear : ∀ T ∈ ball β₀ r, ∀ Y, (w.F T).IsRoot Y → ∃ z, P z ∧ dist Y z < ρ)
    (hMassOne2 : ∀ x, β₀.re - r / 2 ≤ x → x ≤ β₀.re + r / 2 → (∀ τ, IsSeparableAt w x τ) →
      S.M w (β₀.re - r / 2) x (β₀.im - r / 2) = 1)
    {q : ℂ × ℂ} (hq : q.1 ∈ ball β₀ (r / 4)) {v : Fin k} (hWitness : IsRightLimitSheet S w q v) {z : ℂ} (hz : P z)
    (hqz : dist q.2 z < ρ) : dist (S.Y v (w, β₀.re - r / 2, β₀.im - r / 2)) z < ρ := by
  have hNormLtQuarter : ‖q.1 - β₀‖ < r / 4 := by rw [← Complex.dist_eq]; exact hq
  have hReClose : |q.1.re - β₀.re| < r / 4 :=
    lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (q.1 - β₀)) hNormLtQuarter
  have hImDiffLtQuarter : |q.1.im - β₀.im| < r / 4 :=
    lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (q.1 - β₀)) hNormLtQuarter
  rw [abs_lt] at hReClose hImDiffLtQuarter
  have hfin : (Complex.re '' {T : ℂ | ¬(w.F T).Separable}).Finite :=
    (((hP k d hk).2.2 w).2.1).image _
  have hEventuallyDistLt : ∀ᶠ b in 𝓝[>] q.1.re, dist (S.Y v (w, b, q.1.im)) z < ρ :=
    hWitness.eventually (isOpen_ball.mem_nhds (mem_ball.2 hqz))
  have E2 : ∀ᶠ b in 𝓝[>] q.1.re, b < β₀.re + r / 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
  have hEventuallyReLt : ∀ᶠ b in 𝓝[>] q.1.re, q.1.re < b := self_mem_nhdsWithin
  have hEventuallyAvoidBadRe : ∀ᶠ b in 𝓝[>] q.1.re, ∀ c ∈ Complex.re '' {T : ℂ | ¬(w.F T).Separable}, b ≠ c := by
    refine (Filter.eventually_all_finite hfin).2 fun c _ => ?_
    by_cases hc : c ≤ q.1.re
    · filter_upwards [hEventuallyReLt] with b hb
      exact (lt_of_le_of_lt hc hb).ne'
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (lt_of_not_ge hc))] with b hb
      exact (show b < c from hb).ne
  obtain ⟨b, h1, h2, h3, h4⟩ := (hEventuallyDistLt.and (E2.and (hEventuallyReLt.and hEventuallyAvoidBadRe))).exists
  have hbl : ∀ τ, IsSeparableAt w b τ := by
    intro τ
    by_contra hns
    exact h4 _ ⟨⟨b, τ⟩, hns, rfl⟩ rfl
  have hx : b ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) := ⟨by linarith, h2.le⟩
  have hh : q.1.im ∈ Icc (β₀.im - r / 2) (β₀.im + r / 2) := ⟨by linarith, by linarith⟩
  exact (sheet_near_iff_corner S w hr hsep hreg hRootsNear hMassOne2 hx hbl hh v hz).1 h1

end Frame

end ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding.RootClusters
