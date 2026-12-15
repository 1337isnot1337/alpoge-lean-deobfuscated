/- Reading edition
Shows that closed pair cones stable under scaling, box sums and fibre limits are preserved
by pullback and averaging. Propagates membership from basis vectors to all F and H values
of realizations.
-/

module

public import P.PrimeCoordinates.P.ProfileRealizationClosedConeInvariance

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]

variable {M N M' N' : FiniteRankModel.{0} K}

variable (p) in
structure IsPairCone (𝒦 : Set (M.F × N.F)) : Prop where
  closed : IsClosed 𝒦
  smul : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦
  box : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (x.1 ⊞₂ y.1, x.2 ⊞₂ y.2) ∈ 𝒦
  fib : ∀ (z : OnePoint (ZMod p) → M.F) (z' : OnePoint (ZMod p) → N.F) s, (∀ v, (z v, z' v) ∈ 𝒦) →
    (projectiveStar z (embed2 p s), projectiveStar z' (embed2 p s)) ∈ 𝒦

theorem fibreInterp_map (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (h : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A)
    (z : OnePoint (ZMod p) → M.F) (t : OnePoint K) :
    projectiveStar (fun v => FiniteRankModel.mapFiltration φ h (z v)) t = FiniteRankModel.mapFiltration φ h (projectiveStar z t) :=
  supportFiberLimit_map (N := Finset.univ.map (embed2 p)) (z := fun v => z (Function.invFun (embed2 p) v))
      (s := t) p φ h

private theorem not_support_subset_range {v : CoordSpace p} {i l : ℕ} (hWitness : v l ≠ 0) (hl : i ≤ l) :
    ¬ v.support ⊆ Finset.range i := fun h =>
  absurd hl (Nat.not_le.2 (Finset.mem_range.1 (h (Finsupp.mem_support_iff.2 hWitness))))

private theorem basis_apply_eq_ite (m l : ℕ) : e p m l = if m = l then 1 else 0 := by
  simp [e, Finsupp.single_apply]

private theorem coordForm_eq_zero_of_support_subset {d : CoordSpace p} {i : ℕ} (hi : d.support ⊆ Finset.range i) :
    coordForm2 p i d = 0 := by
  by_contra h
  exact not_support_subset_range (i := i) (l := i) (by simpa [coordForm2] using h) le_rfl hi

private theorem linearIndependent_pair_basis {d : CoordSpace p} {i : ℕ} (h₀ : d ≠ 0) (hd : coordForm2 p i d = 0) :
    LinearIndependent (ZMod p) ![d, e p i] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have ht : t = 0 := by simpa [hd, coordForm_e] using congrArg (coordForm2 p i) hst
  subst ht
  exact ⟨(smul_eq_zero.1 (by simpa using hst)).resolve_right h₀, rfl⟩

private theorem support_basis_add_smul_ge {i m : ℕ} (hm : i ≤ m) (s : ZMod p) :
    ∀ l ∈ (e p i + s • e p m).support, i ≤ l := fun l hl => by
  by_contra h
  simp [basis_apply_eq_ite, show i ≠ l by omega, show m ≠ l by omega] at hl

namespace IsPairCone

variable {𝒦 : Set (M.F × N.F)} (hCone5 : IsPairCone p 𝒦)

include hCone5

theorem comap2 (φ : M'.toSubmoduleModel.Hom M.toSubmoduleModel)
    (h : ∀ A : M'.Sub Unit, FiniteRankModel.size2 (M := M) (φ.app Unit A) = FiniteRankModel.size2 A)
    (ψ : N'.toSubmoduleModel.Hom N.toSubmoduleModel) (k : ∀ A : N'.Sub Unit, FiniteRankModel.size2 (M := N) (ψ.app Unit A) = FiniteRankModel.size2 A) :
    IsPairCone p {x : M'.F × N'.F | (FiniteRankModel.mapFiltration φ h x.1, FiniteRankModel.mapFiltration ψ k x.2) ∈ 𝒦} := by
  refine ⟨hCone5.closed.preimage (((FiniteRankModel.isometry_isoTransfer φ h).continuous.comp continuous_fst).prodMk
    ((FiniteRankModel.isometry_isoTransfer ψ k).continuous.comp continuous_snd)), fun c x hx => ?_,
    fun x hx y hy => ?_, fun z z' s hz => ?_⟩
  · simpa only [Set.mem_ofPred_eq, FiniteRankModel.isoTransfer_smul] using hCone5.smul c _ hx
  · simpa only [Set.mem_ofPred_eq, FiniteRankModel.isoTransfer_add] using hCone5.box _ hx _ hy
  · simpa only [Set.mem_ofPred_eq, fibreInterp_map] using
      hCone5.fib (fun v => FiniteRankModel.mapFiltration φ h (z v)) (fun v => FiniteRankModel.mapFiltration ψ k (z' v)) s hz

theorem iterMean_mem_convex {x : ℕ → M.F} {y : ℕ → N.F} (h : ∀ i, (x i, y i) ∈ 𝒦) (n : ℕ) :
    (runningMean x n, runningMean y n) ∈ 𝒦 := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    have ht : (1 / ((n:ℝ) + 2)) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]⟩
    rw [runningMean, runningMean, MetricCone.geodesic_eq_smul_box _ _ ht, MetricCone.geodesic_eq_smul_box _ _ ht]
    exact hCone5.box (_ • runningMean x n, _ • runningMean y n) (hCone5.smul _ _ ih) (_ • x (n + 1), _ • y (n + 1))
      (hCone5.smul _ _ (h (n + 1)))

theorem mem_of_tendsto_halfMeans {x : ℕ → M.F} {y : ℕ → N.F} (h : ∀ i, (x i, y i) ∈ 𝒦) {u : M.F}
    {v : N.F} (hx : Tendsto (runningMean x) atTop (𝓝 ((1 / 2 : ℝ≥0) • u)))
    (hy : Tendsto (runningMean y) atTop (𝓝 ((1 / 2 : ℝ≥0) • v))) : (u, v) ∈ 𝒦 := by
  have h2 := hCone5.smul 2 _ (hCone5.closed.mem_of_tendsto (hx.prodMk_nhds hy)
    (Eventually.of_forall (iterMean_mem_convex hCone5 h)))
  norm_num [← mul_smul] at h2
  exact h2

variable {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}

theorem act2 (g g' : finitaryGL p) : IsPairCone p {x : M.F × N.F | (a.toFiltration3 g x.1, b.toFiltration3 g' x.2) ∈ 𝒦} :=
  hCone5.comap2 _ (a.size2 g Unit) _ (b.size2 g' Unit)

variable [IsAlgClosed K] (hM : M.mass2 = 1) (hN : N.mass2 = 1) {X : EquivariantFiltrationPair a} {X' : EquivariantFiltrationPair b}
  (B : ProfileRealization X) (B' : ProfileRealization X')

include hM hN

theorem pair_compatibility (g : finitaryGL p) (hF : ∀ s, (X.F (g.1 (projectiveVector s)), X'.F (g.1 (projectiveVector s))) ∈ 𝒦)
    (hH : ∀ s, (X.H (dualAction g (projectiveForm2 s)), X'.H (dualAction g (projectiveForm2 s))) ∈ 𝒦) (γ s) :
    (a.toFiltration3 g ((B.weight3 γ).coordinateSetoid s), b.toFiltration3 g ((B'.weight3 γ).coordinateSetoid s)) ∈ 𝒦 := by
  have hg := act2 hCone5 (a := a) (b := b) g g
  have hPairMemPreimage : ∀ s, (X.coordinateSetoid s, X'.coordinateSetoid s) ∈ {x : M.F × N.F | (a.toFiltration3 g x.1, b.toFiltration3 g x.2) ∈ 𝒦} :=
    fun s => hg.smul _ _ (hg.box (X.F (projectiveVector s), X'.F (projectiveVector s))
      (by change (a.toFiltration3 g _, b.toFiltration3 g _) ∈ 𝒦
          rw [X.F_equivariant2 g _ (projective_vector_ne_zero s), X'.F_equivariant2 g _ (projective_vector_ne_zero s)]; exact hF s)
      (X.H (projectiveForm2 s), X'.H (projectiveForm2 s))
      (by change (a.toFiltration3 g _, b.toFiltration3 g _) ∈ 𝒦
          rw [X.H_equivariant g _ (admissible_projectiveForm s), X'.H_equivariant g _ (admissible_projectiveForm s)]; exact hH s))
  exact ProfileRealization.pair_cone_extend hM hN B B' _ hg.closed hg.smul hg.box hPairMemPreimage
    (fun l t => hg.fib _ _ _ fun v => hg.smul l _ (hPairMemPreimage v)) γ s

theorem eventual_base_mem (g : finitaryGL p) (n : ℕ)
    (hF : ∀ m > n, ∀ s,
      (X.F ((g * swapCoords p 1 m).1 (projectiveVector s)), X'.F ((g * swapCoords p 1 m).1 (projectiveVector s))) ∈ 𝒦)
    (hH : ∀ m > n, ∀ s,
      (X.H (dualAction (g * swapCoords p 1 m) (projectiveForm2 s)), X'.H (dualAction (g * swapCoords p 1 m) (projectiveForm2 s))) ∈ 𝒦)
    (γ) : ((B.weight3 γ).F (g.1 (e p 0)), (B'.weight3 γ).F (g.1 (e p 0))) ∈ 𝒦 ∧
      ((B.weight3 γ).H (dualAction g (coordForm2 p 0)), (B'.weight3 γ).H (dualAction g (coordForm2 p 0))) ∈ 𝒦 := by
  have hg := act2 hCone5 (a := a) (b := b) g g
  obtain ⟨hf, hh⟩ := (B.weight3 γ).tendsto_swap_midpoint_averages n
  obtain ⟨hf', hh'⟩ := (B'.weight3 γ).tendsto_swap_midpoint_averages n
  have hFHalfMeansMem := mem_of_tendsto_halfMeans hg ?_ hf hf'
  have hHHalfMeansMem := mem_of_tendsto_halfMeans hg ?_ hh hh'
  · change (a.toFiltration3 g _, b.toFiltration3 g _) ∈ 𝒦 at hFHalfMeansMem hHHalfMeansMem
    rw [EquivariantFiltrationPair.F_equivariant2 _ g _ (e_ne_zero2 0), EquivariantFiltrationPair.F_equivariant2 _ g _ (e_ne_zero2 0)] at hFHalfMeansMem
    rw [EquivariantFiltrationPair.H_equivariant _ g _ (admissible_coordForm 0), EquivariantFiltrationPair.H_equivariant _ g _ (admissible_coordForm 0)] at hHHalfMeansMem
    exact ⟨hFHalfMeansMem, hHHalfMeansMem⟩
  all_goals
    intro l
    change (a.toFiltration3 g _, b.toFiltration3 g _) ∈ 𝒦
    rw [← GroupAction2.act_mul, ← GroupAction2.act_mul]
    exact pair_compatibility hCone5 hM hN B B' _ (hF _ (by omega)) (hH _ (by omega)) γ _

end IsPairCone

theorem IsPairCone.pair2 {𝒦 : Set (M.F × N.F)} (hCone5 : IsPairCone p 𝒦) {a : GroupAction2 (finitaryGL p) M}
    {b : GroupAction2 (finitaryGL p) N} [IsAlgClosed K] (hM : M.mass2 = 1) (hN : N.mass2 = 1) {X : EquivariantFiltrationPair a}
    {X' : EquivariantFiltrationPair b} (B : ProfileRealization X) (B' : ProfileRealization X') {d : CoordSpace p} {φ : CoordDual p}
    (hφ : IsAdmissibleForm p φ) (hd : φ d = 1)
    (hF : ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦)
    (hH : ∀ᶠ m in atTop, ∀ s : ZMod p, (X.H (s • φ - coordForm2 p m), X'.H (s • φ - coordForm2 p m)) ∈ 𝒦)
    (hHeightLe24 : (X.H φ, X'.H φ) ∈ 𝒦) (γ) :
    ((B.weight3 γ).F d, (B'.weight3 γ).F d) ∈ 𝒦 ∧ ((B.weight3 γ).H φ, (B'.weight3 γ).H φ) ∈ 𝒦 := by
  obtain ⟨g, hg⟩ := finitaryGL.exists_uniform_realization ![d] ![φ] (by simpa using hφ) (by simpa using hd)
  obtain ⟨hg₀, hActionEqPhi⟩ : g.1 (e p 0) = d ∧ dualAction g (coordForm2 p 0) = φ := by simpa using hg 0
  obtain ⟨n, hn⟩ := eventually_atTop.1 ((hF.and hH).and
    (((show ∀ᶠ m in atTop, g.1 (e p m) = e p m from g.2).and (finitaryGL.eventually_fix_coordForm g)).and
      (eventually_gt_atTop 1)))
  have key := IsPairCone.eventual_base_mem hCone5 hM hN B B' g n ?_ ?_ γ
  · rwa [hg₀, hActionEqPhi] at key
  · intro m hm s
    obtain ⟨⟨⟨hFm, hFs⟩, -⟩, ⟨hgm, -⟩, hm₁⟩ := hn m hm.le
    induction s using OnePoint.rec with
    | infty =>
      rwa [show (g * swapCoords p 1 m).1 (projectiveVector OnePoint.infty) = e p m by
        change g.1 ((swapCoords p 1 m).1 (e p 1)) = e p m
        rw [swapCoords, ofFinitaryPerm_e, Equiv.swap_apply_left, hgm]]
    | coe s =>
      have : (g * swapCoords p 1 m).1 (projectiveVector (s : OnePoint (ZMod p))) = d + s • e p m := by
        change g.1 ((swapCoords p 1 m).1 (e p 0 + s • e p 1)) = d + s • e p m
        rw [map_add, map_smul, swapCoords, ofFinitaryPerm_e, ofFinitaryPerm_e, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne (show (0:ℕ) ≠ 1 by omega) (show (0:ℕ) ≠ m by omega),
          map_add, map_smul, hg₀, hgm]
      exact this ▸ hFs s
  · intro m hm s
    obtain ⟨⟨-, hFCondition⟩, ⟨-, hGCondition⟩, hm₁⟩ := hn m hm.le
    have h₀ : dualAction (g * swapCoords p 1 m) (coordForm2 p 0) = φ := by
      change dualAction g (dualAction (swapCoords p 1 m) (coordForm2 p 0)) = φ
      rw [swapCoords, dualAction_ofFinitaryPerm_coordForm, Equiv.swap_apply_of_ne_of_ne (show (0:ℕ) ≠ 1 by omega)
          (show (0:ℕ) ≠ m by omega), hActionEqPhi]
    induction s using OnePoint.rec with
    | infty =>
      change (X.H (dualAction (g * swapCoords p 1 m) (coordForm2 p 0)),
        X'.H (dualAction (g * swapCoords p 1 m) (coordForm2 p 0))) ∈ 𝒦
      exact h₀ ▸ hHeightLe24
    | coe s =>
      have : dualAction (g * swapCoords p 1 m) (projectiveForm2 (s : OnePoint (ZMod p))) = s • φ - coordForm2 p m := by
        change (s • coordForm2 p 0 - coordForm2 p 1) ∘ₗ (g * swapCoords p 1 m).1.symm.toLinearMap =
          s • φ - coordForm2 p m
        rw [LinearMap.sub_comp, LinearMap.smul_comp]
        change s • dualAction (g * swapCoords p 1 m) (coordForm2 p 0) -
          dualAction g (dualAction (swapCoords p 1 m) (coordForm2 p 1)) = _
        rw [h₀, swapCoords, dualAction_ofFinitaryPerm_coordForm, Equiv.swap_apply_left, hGCondition]
      exact this ▸ hFCondition s

theorem IsAdmissibleForm.exists_witness2 {φ : CoordDual p} (h : IsAdmissibleForm p φ) : ∃ l, φ (e p l) ≠ 0 := by
  by_contra h'
  push Not at h'
  refine h.1 (Finsupp.lhom_ext fun l c => ?_)
  have : (Finsupp.single l c : CoordSpace p) = c • e p l := by simp [e]
  simp [this, h' l]

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem EquivariantFiltrationPair.F_add_box_indep {a : GroupAction2 (finitaryGL p) M} (X : EquivariantFiltrationPair a) {d d' : CoordSpace p}
    (h : LinearIndependent (ZMod p) ![d, d']) : X.F (d + d') ⊞₂ X.F d' = X.F d ⊞₂ X.F d' := by
  obtain ⟨φ, hφ, hPhiAux⟩ := exists_admissible_dual_forms ![d, d'] h
  obtain ⟨g, hg⟩ := finitaryGL.exists_uniform_realization ![d, d'] φ hφ hPhiAux
  obtain ⟨hg₀, -⟩ := hg 0
  obtain ⟨hg₁, -⟩ := hg 1
  simp at hg₀ hg₁
  have hFiltrationMapBox : ∀ x y, a.toFiltration3 g (x ⊞₂ y) = a.toFiltration3 g x ⊞₂ a.toFiltration3 g y := fun x y => FiniteRankModel.isoTransfer_add _ _ x y
  have hBasisSumNeZero : e p 0 + e p 1 ≠ 0 := fun h => by
    simpa [basis_apply_eq_ite] using congrArg (fun v : CoordSpace p => v 0) h
  have key := congrArg (a.toFiltration3 g) X.F_add_box_eq
  rw [hFiltrationMapBox, hFiltrationMapBox, X.F_equivariant2 g _ hBasisSumNeZero, X.F_equivariant2 g _ (e_ne_zero2 1), X.F_equivariant2 g _ (e_ne_zero2 0), map_add, hg₀,
    hg₁] at key
  exact key

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem F_eq_box_of_coord_form_eq_zero {a : GroupAction2 (finitaryGL p) M} (X : EquivariantFiltrationPair a) {d : CoordSpace p} {i : ℕ} (h₀ : d ≠ 0)
    (hd : coordForm2 p i d = 0) : X.F d = X.F (d + e p i) ⊞₂ X.F (e p i) ⊞₂ X.H (coordForm2 p i) := by
  rw [EquivariantFiltrationPair.F_add_box_indep X (linearIndependent_pair_basis h₀ hd)]
  exact ((X.filtration_compatible (admissible_coordForm i) (by simp [coordForm_e])).box_opposite_cancel
    (X.compatible_refl.cancelsOnSteps_F (admissible_coordForm i) (by simp [coordForm_e]) h₀ (Or.inl hd))).symm

namespace IsPairCone

variable {𝒦 : Set (M.F × N.F)} (hCone5 : IsPairCone p 𝒦) {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}
  [IsAlgClosed K] (hM : M.mass2 = 1) (hN : N.mass2 = 1) {X : EquivariantFiltrationPair a} {X' : EquivariantFiltrationPair b}
  (B : ProfileRealization X) (B' : ProfileRealization X') {i : ℕ}
  (hH : ∀ φ, IsAdmissibleForm p φ → (∀ l < i, φ (e p l) = 0) → (X.H φ, X'.H φ) ∈ 𝒦)

include hCone5 hM hN hH

theorem mem_of_eventually_tail {d : CoordSpace p} {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) (hi : ∀ l < i, φ (e p l) = 0)
    (hd : φ d = 1) (hF : ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦) (γ) :
    ((B.weight3 γ).F d, (B'.weight3 γ).F d) ∈ 𝒦 ∧ ((B.weight3 γ).H φ, (B'.weight3 γ).H φ) ∈ 𝒦 := by
  refine IsPairCone.pair2 hCone5 hM hN B B' hφ hd hF ?_ (hH φ hφ hi) γ
  filter_upwards [hφ.2, eventually_ge_atTop i] with m hMeasurable5 hIndexEq10 s
  refine hH _ ⟨fun h₀ => ?_, ?_⟩ fun l hl => ?_
  · have := LinearMap.congr_fun h₀ (e p m)
    simp [hMeasurable5, coordForm_e] at this
  · filter_upwards [hφ.2, eventually_gt_atTop m] with n hLeRN hmn
    simp [hLeRN, coordForm_e, hmn.ne]
  · rw [LinearMap.sub_apply, LinearMap.smul_apply, hi l hl, coordForm_e]
    simp [(hl.trans_le hIndexEq10).ne']

theorem joinedRays {d₀ : CoordSpace p} (h₀ : d₀ ≠ 0) (hi : d₀.support ⊆ Finset.range i)
    (hF : ∀ (c : ZMod p) (d : CoordSpace p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) →
      (X.F (c • d₀ + d), X'.F (c • d₀ + d)) ∈ 𝒦)
    (γ) : ((B.weight3 γ).F d₀, (B'.weight3 γ).F d₀) ∈ 𝒦 := by
  have hd₀ := coordForm_eq_zero_of_support_subset hi
  have hCoordZeroBelow : ∀ l < i, coordForm2 p i (e p l) = 0 := fun l hl => by simp [coordForm_e, hl.ne']
  have hShiftByScalar := fun c : ZMod p =>
    mem_of_eventually_tail hCone5 hM hN B B' hH (d := c • d₀ + e p i) (admissible_coordForm i) hCoordZeroBelow
      (by simp [hd₀, coordForm_e])
      (Filter.eventually_atTop.2 ⟨i + 1, fun m hm => ⟨by
        have h := hF 0 (e p m) (e_ne_zero2 m) fun l hl => by
          simp [e] at hl; omega
        rwa [zero_smul, zero_add] at h, fun s => by
        have hne' : e p i + s • e p m ≠ 0 := fun h => by
          simpa [coordForm_e, show i ≠ m by omega] using congrArg (coordForm2 p i) h
        have h := hF c _ hne' (support_basis_add_smul_ge (by omega) s)
        rwa [← add_assoc] at h⟩⟩) γ
  obtain ⟨h₁, h₂⟩ := hShiftByScalar 1
  have h₀' := (hShiftByScalar 0).1
  simp only [one_smul, zero_smul, zero_add] at h₁ h₀'
  rw [F_eq_box_of_coord_form_eq_zero (B.weight3 γ) h₀ hd₀, F_eq_box_of_coord_form_eq_zero (B'.weight3 γ) h₀ hd₀]
  have h3 := hCone5.box _ (hCone5.box _ h₁ _ h₀') _ h₂
  dsimp only at h3
  exact h3

theorem all (hF : ∀ d : CoordSpace p, ¬ d.support ⊆ Finset.range i → (X.F d, X'.F d) ∈ 𝒦) (γ) :
    (∀ d, d ≠ 0 → ((B.weight3 γ).F d, (B'.weight3 γ).F d) ∈ 𝒦) ∧
      ∀ φ, IsAdmissibleForm p φ → (∀ l < i, φ (e p l) = 0) → ((B.weight3 γ).H φ, (B'.weight3 γ).H φ) ∈ 𝒦 := by
  have hEventuallyOfCoordNeZero : ∀ {v : CoordSpace p} {l : ℕ}, i ≤ l → v l ≠ 0 → ∀ᶠ m in Filter.atTop,
      (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧ ∀ s : ZMod p,
          (X.F (v + s • e p m), X'.F (v + s • e p m)) ∈ 𝒦 :=
    fun {v l} hl hWitness => Filter.eventually_atTop.2 ⟨l + 1, fun m hm =>
      ⟨hF _ (not_support_subset_range (l := m) (by simp [basis_apply_eq_ite]) (by omega)),
        fun s => hF _ (not_support_subset_range (l := l)
          (by simpa [basis_apply_eq_ite, show m ≠ l by omega] using hWitness) hl)⟩⟩
  refine ⟨fun d h₀ => ?_, fun φ hφ hPhiCondition => ?_⟩
  · by_cases hsub : d.support ⊆ Finset.range i
    · refine joinedRays hCone5 hM hN B B' hH h₀ hsub (fun c d' hd' hsupp => hF _ ?_) γ
      obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd'
      have hdl : d l = 0 := by_contra fun h => not_support_subset_range h (hsupp l hl) hsub
      exact not_support_subset_range (l := l) (by simpa [hdl] using Finsupp.mem_support_iff.1 hl)
        (hsupp l hl)
    · obtain ⟨l, hl, hli⟩ := Finset.not_subset.1 hsub
      have hIL : i ≤ l := by simpa using hli
      have hWitness : d l ≠ 0 := Finsupp.mem_support_iff.1 hl
      exact (mem_of_eventually_tail hCone5 hM hN B B' hH ((admissible_coordForm l).smul (inv_ne_zero hWitness))
        (fun k hk => by simp [coordForm_e, show l ≠ k by omega]) (by simp [coordForm2, hWitness])
            (hEventuallyOfCoordNeZero hIL hWitness) γ).1
  · obtain ⟨l, hl⟩ := IsAdmissibleForm.exists_witness2 hφ
    have hIL : i ≤ l := by_contra fun h => hl (hPhiCondition l (by omega))
    exact (mem_of_eventually_tail hCone5 hM hN B B' hH (d := (φ (e p l))⁻¹ • e p l) hφ hPhiCondition
      (by simp [hl]) (hEventuallyOfCoordNeZero hIL (by simpa [basis_apply_eq_ite] using hl)) γ).2

end IsPairCone

end AuxiliaryTheory.PrimeCoordinates
