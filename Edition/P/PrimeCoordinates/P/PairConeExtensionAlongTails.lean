/- Reading edition
Defines IsPairCone closed under scaling, box sums and projectiveStar. For algebraically
closed K with mass2 = 1, IsPairCone.all lifts F outside range i and H zero below i to
all nonzero d and such forms under realize via swap means and F_split_next.
-/

module

public import P.PrimeCoordinates.W.WeightedFamiliesInClosedCones

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N M' N' : FiniteRankModel.{0} K}

variable (p) in
structure IsPairCone (𝒦 : Set (M.F × N.F)) : Prop where
  closed : IsClosed 𝒦
  smul : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦
  box : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (x.1 ⊞₂ y.1, x.2 ⊞₂ y.2) ∈ 𝒦
  fib : ∀ (z : OnePoint (ZMod p) → M.F) (z' : OnePoint (ZMod p) → N.F) s, (∀ v, (z v, z' v) ∈ 𝒦) →
    (projectiveStar z (embed2 p s), projectiveStar z' (embed2 p s)) ∈ 𝒦

theorem fibreInterp_map (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel) (h : ∀ A : M.Sub Unit, FiniteRankModel.relativeDimension (M := N) (φ.app Unit A) = FiniteRankModel.relativeDimension A)
    (z : OnePoint (ZMod p) → M.F) (t : OnePoint K) :
    projectiveStar (fun v => FiniteRankModel.mapFiltration φ h (z v)) t = FiniteRankModel.mapFiltration φ h (projectiveStar z t) :=
  supportFiberLimit_map p _ (fun v => z (Function.invFun (embed2 p) v)) t φ h

namespace IsPairCone
variable {𝒦 : Set (M.F × N.F)} (hPairCone : IsPairCone p 𝒦)
include hPairCone
theorem comap2 (φ : M'.toSubmoduleModel.Hom M.toSubmoduleModel) (h : ∀ A : M'.Sub Unit, FiniteRankModel.relativeDimension (M := M) (φ.app Unit A) = FiniteRankModel.relativeDimension A)
    (ψ : N'.toSubmoduleModel.Hom N.toSubmoduleModel) (k : ∀ A : N'.Sub Unit, FiniteRankModel.relativeDimension (M := N) (ψ.app Unit A) = FiniteRankModel.relativeDimension A) :
    IsPairCone p {x : M'.F × N'.F | (FiniteRankModel.mapFiltration φ h x.1, FiniteRankModel.mapFiltration ψ k x.2) ∈ 𝒦} where
  closed := hPairCone.closed.preimage ((isometry_mapFiltration φ h).continuous.prodMap (isometry_mapFiltration ψ k).continuous)
  smul c x hx := by simpa only [Set.mem_ofPred_eq, isoTransfer_smul] using hPairCone.smul c _ hx
  box x hx y hy := by simpa only [Set.mem_ofPred_eq, isoTransfer_add] using hPairCone.box _ hx _ hy
  fib z z' s hz := by simpa only [Set.mem_ofPred_eq, fibreInterp_map] using hPairCone.fib _ _ s hz

theorem iterMean_mem_convex {x : ℕ → M.F} {y : ℕ → N.F} (h : ∀ i, (x i, y i) ∈ 𝒦) (n : ℕ) :
    (runningMean x n, runningMean y n) ∈ 𝒦 := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    have ht : (1 / (n + 2) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩
    rw [runningMean, runningMean, geodesic_eq_smul_box _ _ ht, geodesic_eq_smul_box _ _ ht]
    exact hPairCone.box (_, _) (hPairCone.smul _ (runningMean x n, runningMean y n) ih) (_, _) (hPairCone.smul _ (x _, y _) (h (n + 1)))

theorem mem_of_tendsto_halfMeans {x : ℕ → M.F} {y : ℕ → N.F} (h : ∀ i, (x i, y i) ∈ 𝒦) {u : M.F} {v : N.F}
    (hx : Tendsto (runningMean x) atTop (𝓝 ((1 / 2 : ℝ≥0) • u)))
    (hy : Tendsto (runningMean y) atTop (𝓝 ((1 / 2 : ℝ≥0) • v))) : (u, v) ∈ 𝒦 := by
  have hLimitMem := hPairCone.closed.mem_of_tendsto (hx.prodMk_nhds hy) (Eventually.of_forall (hPairCone.iterMean_mem_convex h))
  simpa [← mul_smul] using hPairCone.smul 2 _ hLimitMem

variable {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}
theorem act2 (g g' : finitaryGL p) : IsPairCone p {x : M.F × N.F | (a.toFiltration3 g x.1, b.toFiltration3 g' x.2) ∈ 𝒦} :=
  hPairCone.comap2 _ (a.size2 g Unit) _ (b.size2 g' Unit)

variable [IsAlgClosed K] (hM : M.mass2 = 1) (hN : N.mass2 = 1) {X : EquivariantFiltrationPair a} {X' : EquivariantFiltrationPair b}
  (B : ProfileRealization X) (B' : ProfileRealization X')
include hM hN
theorem filtration_pair_mem_of_generators (g : finitaryGL p) (hF : ∀ s, (X.F (g.1 (projectiveVector s)), X'.F (g.1 (projectiveVector s))) ∈ 𝒦)
    (hH : ∀ s, (X.H (dualAction g (projectiveForm2 s)), X'.H (dualAction g (projectiveForm2 s))) ∈ 𝒦) (γ s) :
    (a.toFiltration3 g ((B.realize γ).projectiveHalfBoxSum s), b.toFiltration3 g ((B'.realize γ).projectiveHalfBoxSum s)) ∈ 𝒦 := by
  have h := hPairCone.act2 (a := a) (b := b) g g
  have projectiveHalfBoxSum : ∀ s, (X.projectiveHalfBoxSum s, X'.projectiveHalfBoxSum s) ∈ {x : M.F × N.F | (a.toFiltration3 g x.1, b.toFiltration3 g x.2) ∈ 𝒦} := fun s => by
    refine h.smul _ (_, _) (h.box (_, _) ?_ (_, _) ?_)
    · simpa only [Set.mem_ofPred_eq, EquivariantFiltrationPair.F_equivariant _ g _ (projectiveVector_ne_zero s)] using hF s
    · simpa only [Set.mem_ofPred_eq, EquivariantFiltrationPair.G_equivariant _ g _ (admissible_projectiveForm s)] using hH s
  exact B.pair_cone_extend hM hN B' _ h.closed h.smul h.box projectiveHalfBoxSum
    (fun l s => h.fib _ _ s fun v => h.smul l _ (projectiveHalfBoxSum v)) γ s

theorem eventual_base_mem (g : finitaryGL p) (n : ℕ)
    (hF : ∀ m > n, ∀ s, (X.F ((g * swapCoords p 1 m).1 (projectiveVector s)), X'.F ((g * swapCoords p 1 m).1 (projectiveVector s))) ∈ 𝒦)
    (hH : ∀ m > n, ∀ s, (X.H (dualAction (g * swapCoords p 1 m) (projectiveForm2 s)), X'.H (dualAction (g * swapCoords p 1 m) (projectiveForm2 s))) ∈ 𝒦)
    (γ) : ((B.realize γ).F (g.1 (e p 0)), (B'.realize γ).F (g.1 (e p 0))) ∈ 𝒦 ∧
      ((B.realize γ).H (dualAction g (coordForm2 p 0)), (B'.realize γ).H (dualAction g (coordForm2 p 0))) ∈ 𝒦 := by
  have h := hPairCone.act2 (a := a) (b := b) g g
  have projectiveHalfBoxSum : ∀ s l, (a.toFiltration3 (swapCoords p 1 (l + n + 1)) ((B.realize γ).projectiveHalfBoxSum s), b.toFiltration3 (swapCoords p 1 (l + n + 1))
      ((B'.realize γ).projectiveHalfBoxSum s)) ∈ {x : M.F × N.F | (a.toFiltration3 g x.1, b.toFiltration3 g x.2) ∈ 𝒦} := fun s l => by
    simpa only [Set.mem_ofPred_eq, ← GroupAction2.act_mul] using
      hPairCone.filtration_pair_mem_of_generators hM hN B B' _ (hF (l + n + 1) (by omega)) (hH (l + n + 1) (by omega)) γ s
  constructor
  · simpa only [Set.mem_ofPred_eq, EquivariantFiltrationPair.F_equivariant _ g _ (e_ne_zero2 0)] using
      h.mem_of_tendsto_halfMeans (projectiveHalfBoxSum _) ((B.realize γ).tendsto_swap_midpoint_averages n).1 ((B'.realize γ).tendsto_swap_midpoint_averages n).1
  · simpa only [Set.mem_ofPred_eq, EquivariantFiltrationPair.G_equivariant _ g _ (admissible_coordForm 0)] using
      h.mem_of_tendsto_halfMeans (projectiveHalfBoxSum _) ((B.realize γ).tendsto_swap_midpoint_averages n).2 ((B'.realize γ).tendsto_swap_midpoint_averages n).2
end IsPairCone

private theorem swap_line_formulas (g : finitaryGL p) {m : ℕ} (hm : 0 < m) (h : g.1 (e p m) = e p m)
    (h' : dualAction g (coordForm2 p m) = coordForm2 p m) :
    (∀ s : ZMod p, (g * swapCoords p 1 m).1 (projectiveVector s) = g.1 (e p 0) + s • e p m) ∧
    (g * swapCoords p 1 m).1 (projectiveVector OnePoint.infty) = e p m ∧
    (∀ s : ZMod p, dualAction (g * swapCoords p 1 m) (projectiveForm2 s) = s • dualAction g (coordForm2 p 0) - coordForm2 p m) ∧
    dualAction (g * swapCoords p 1 m) (projectiveForm2 OnePoint.infty) = dualAction g (coordForm2 p 0) := by
  have s0 : Equiv.swap 1 m 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have v : ∀ i, (g * swapCoords p 1 m).1 (e p i) = g.1 (e p (Equiv.swap 1 m i)) := fun i => by
    rw [← ofFinitaryPerm_e _ (eventually_swap_eq_self2 1 m)]; rfl
  have f : ∀ i, dualAction (g * swapCoords p 1 m) (coordForm2 p i) = dualAction g (coordForm2 p (Equiv.swap 1 m i)) := fun i => by
    rw [← dualAction_ofFinitaryPerm_coordForm _ (eventually_swap_eq_self2 1 m)]; rfl
  refine ⟨fun s => ?_, ?_, fun s => ?_, ?_⟩
  · change (g * swapCoords p 1 m).1 (e p 0 + s • e p 1) = _
    rw [map_add, _root_.map_smul, v, v, s0, Equiv.swap_apply_left, h]
  · change (g * swapCoords p 1 m).1 (e p 1) = _
    rw [v, Equiv.swap_apply_left, h]
  · change s • dualAction (g * swapCoords p 1 m) (coordForm2 p 0) - dualAction (g * swapCoords p 1 m) (coordForm2 p 1) = _
    rw [f, f, s0, Equiv.swap_apply_left, h']
  · change dualAction (g * swapCoords p 1 m) (coordForm2 p 0) = _
    rw [f, s0]

theorem IsPairCone.pair2 {𝒦 : Set (M.F × N.F)} (hPairCone : IsPairCone p 𝒦) {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}
    [IsAlgClosed K] (hM : M.mass2 = 1) (hN : N.mass2 = 1) {X : EquivariantFiltrationPair a} {X' : EquivariantFiltrationPair b}
    (B : ProfileRealization X) (B' : ProfileRealization X') {d : CoordSpace p} {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) (hd : φ d = 1)
    (hF : ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦)
    (hH : ∀ᶠ m in atTop, ∀ s : ZMod p, (X.H (s • φ - coordForm2 p m), X'.H (s • φ - coordForm2 p m)) ∈ 𝒦)
    (hHPhi : (X.H φ, X'.H φ) ∈ 𝒦) (γ) :
    ((B.realize γ).F d, (B'.realize γ).F d) ∈ 𝒦 ∧ ((B.realize γ).H φ, (B'.realize γ).H φ) ∈ 𝒦 := by
  obtain ⟨g, hg⟩ := finitaryGL.exists_map_dual_frame (n := 1) (fun _ => d) (fun _ => φ) (fun _ => hφ) fun i j => by
    rw [hd, Subsingleton.elim i j, ite_eq_left rfl]
  obtain ⟨rfl, rfl⟩ : g.1 (e p 0) = d ∧ dualAction g (coordForm2 p 0) = φ := hg 0
  have hFixBasis : ∀ᶠ m in atTop, g.1 (e p m) = e p m := g.2
  obtain ⟨n, hn⟩ := eventually_atTop.1 ((hFixBasis.and (finitaryGL.eventually_fix_coordForm g)).and (hF.and hH))
  refine hPairCone.eventual_base_mem hM hN B B' g n (fun m hm s => ?_) (fun m hm s => ?_) γ
  all_goals
    obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩ := hn m hm.le
    obtain ⟨p₁, p₂, p₃, p₄⟩ := swap_line_formulas g (Nat.zero_lt_of_lt hm) h₁ h₂
  · induction s using OnePoint.rec with
    | infty => rwa [p₂]
    | coe s => rw [p₁]; exact h₄ s
  · induction s using OnePoint.rec with
    | infty => rwa [p₄]
    | coe s => rw [p₃]; exact h₅ s

theorem IsAdmissibleForm.exists_basis_ne_zero {φ : CoordDual p} (h : IsAdmissibleForm p φ) : ∃ l, φ (e p l) ≠ 0 := by
  by_contra! h0
  exact h.1 (Finsupp.lhom_ext' fun l => LinearMap.ext_ring (h0 l))

private theorem eventually_shift_nondegenerate {i : ℕ} {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) (hi : ∀ l < i, φ (e p l) = 0) :
    ∀ᶠ m in atTop, ∀ s : ZMod p, IsAdmissibleForm p (s • φ - coordForm2 p m) ∧ ∀ l < i, (s • φ - coordForm2 p m) (e p l) = 0 := by
  filter_upwards [hφ.2, eventually_ge_atTop i] with m hm hILeM s
  refine ⟨⟨fun h => ?_, ?_⟩, fun l hl => ?_⟩
  · simpa [hm] using LinearMap.congr_fun h (e p m)
  · filter_upwards [hφ.2, eventually_gt_atTop m] with n hn hmn
    simp [hn, hmn.ne]
  · simp [hi l hl, (hl.trans_le hILeM).ne']

private theorem smul_coord_vanish_below {i l : ℕ} (h : i ≤ l) (c : ZMod p) : ∀ k < i, (c • coordForm2 p l) (e p k) = 0 :=
  fun k hk => by simp [(hk.trans_le h).ne']

private theorem basis_apply2 (l m : ℕ) : e p l m = if m = l then 1 else 0 := coordForm_e m l

private theorem basis_add_ne_zero_support {i m : ℕ} (h : i < m) (s : ZMod p) :
    e p i + s • e p m ≠ 0 ∧ ∀ l ∈ (e p i + s • e p m).support, i ≤ l := by
  refine ⟨fun h0 => ?_, fun l hl => ?_⟩
  · simpa [basis_apply2, h.ne] using DFunLike.congr_fun h0 i
  · by_contra hlt
    have hlt := not_le.1 hlt
    simp [basis_apply2, hlt.ne, (hlt.trans h).ne] at hl

private theorem basis_support_ge {i m : ℕ} (h : i ≤ m) : ∀ l ∈ (e p m).support, i ≤ l := fun l hl => by
  have : l = m := by simpa [basis_apply2] using hl
  omega

private theorem linearIndependent_basis_extend {i : ℕ} {d : CoordSpace p} (h₀ : d ≠ 0) (hi : d.support ⊆ Finset.range i) :
    LinearIndependent (ZMod p) ![d, e p i] := by
  have hd : d i = 0 := by
    by_contra h
    simpa using hi (Finsupp.mem_support_iff.2 h)
  refine LinearIndependent.pair_iff.2 fun s t h => ?_
  have ht : t = 0 := by simpa [basis_apply2, hd] using DFunLike.congr_fun h i
  exact ⟨by simpa [ht, h₀] using h, ht⟩

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem EquivariantFiltrationPair.F_add_box_indep {a : GroupAction2 (finitaryGL p) M} (X : EquivariantFiltrationPair a) {d d' : CoordSpace p}
    (h : LinearIndependent (ZMod p) ![d, d']) : X.F (d + d') ⊞₂ X.F d' = X.F d ⊞₂ X.F d' :=
  (X.box_F_eq_of_span_eq h <| Submodule.span_eq_span
    (Set.pair_subset (Submodule.mem_span_pair.2 ⟨1, -1, by simp⟩) (Submodule.mem_span_pair.2 ⟨0, 1, by simp⟩))
    (Set.pair_subset (Submodule.mem_span_pair.2 ⟨1, 1, by simp⟩) (Submodule.mem_span_pair.2 ⟨0, 1, by simp⟩))).symm

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem F_split_next {a : GroupAction2 (finitaryGL p) M} (X : EquivariantFiltrationPair a) {i : ℕ} {d : CoordSpace p} (h₀ : d ≠ 0)
    (hi : d.support ⊆ Finset.range i) : X.F d = X.F (d + e p i) ⊞₂ X.f i ⊞₂ X.h i := by
  have hd : coordForm2 p i d = 0 := by
    by_contra h
    simpa using hi (Finsupp.mem_support_iff.2 h)
  have hCoordNeZero : coordForm2 p i (e p i) ≠ 0 := by simp
  have hOrth := X.isOpposite_F_H (admissible_coordForm i) hCoordNeZero
  rw [X.F_add_box_indep (linearIndependent_basis_extend h₀ hi)]
  exact (PairingSumZero.box_add_cancel_of_orthogonal hOrth ((hOrth.compatible_iff_inner_add_eq_zero _).1 (X.compatible_refl.cancelsOnSteps_F (admissible_coordForm i) hCoordNeZero h₀ (.inl hd)))).symm

namespace IsPairCone
variable {𝒦 : Set (M.F × N.F)} (hPairCone : IsPairCone p 𝒦) {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}
  [IsAlgClosed K] (hM : M.mass2 = 1) (hN : N.mass2 = 1) {X : EquivariantFiltrationPair a} {X' : EquivariantFiltrationPair b}
  (B : ProfileRealization X) (B' : ProfileRealization X') {i : ℕ}
  (hH : ∀ φ, IsAdmissibleForm p φ → (∀ l < i, φ (e p l) = 0) → (X.H φ, X'.H φ) ∈ 𝒦)
include hPairCone hM hN hH

theorem mem_of_eventually_tail {d : CoordSpace p} {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) (hi : ∀ l < i, φ (e p l) = 0) (hd : φ d = 1)
    (hF : ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦) (γ) :
    ((B.realize γ).F d, (B'.realize γ).F d) ∈ 𝒦 ∧ ((B.realize γ).H φ, (B'.realize γ).H φ) ∈ 𝒦 :=
  hPairCone.pair2 hM hN B B' hφ hd hF ((eventually_shift_nondegenerate hφ hi).mono fun _ h s => hH _ (h s).1 (h s).2) (hH φ hφ hi) γ

theorem joinedRays {d₀ : CoordSpace p} (h₀ : d₀ ≠ 0) (hi : d₀.support ⊆ Finset.range i)
    (hF : ∀ (c : ZMod p) (d : CoordSpace p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) → (X.F (c • d₀ + d), X'.F (c • d₀ + d)) ∈ 𝒦)
    (γ) : ((B.realize γ).F d₀, (B'.realize γ).F d₀) ∈ 𝒦 := by
  have hd : coordForm2 p i d₀ = 0 := by
    by_contra h
    simpa using hi (Finsupp.mem_support_iff.2 h)
  have main : ∀ c : ZMod p, ((B.realize γ).F (c • d₀ + e p i), (B'.realize γ).F (c • d₀ + e p i)) ∈ 𝒦 ∧
      ((B.realize γ).h i, (B'.realize γ).h i) ∈ 𝒦 := fun c => by
    refine hPairCone.mem_of_eventually_tail hM hN B B' hH (admissible_coordForm i) (by simpa using smul_coord_vanish_below (p := p) (le_refl i) 1)
      (by simp [hd]) ?_ γ
    filter_upwards [eventually_gt_atTop i] with m hm
    refine ⟨by simpa using hF 0 _ (e_ne_zero2 m) (basis_support_ge hm.le), fun s => ?_⟩
    rw [add_assoc]
    exact hF c _ (basis_add_ne_zero_support hm s).1 (basis_add_ne_zero_support hm s).2
  have m₀ := main 0
  have m₁ := main 1
  simp only [_root_.zero_smul, zero_add, one_smul] at m₀ m₁
  rw [F_split_next (B.realize γ) h₀ hi, F_split_next (B'.realize γ) h₀ hi]
  exact hPairCone.box (_, _) (hPairCone.box (_, _) m₁.1 (_, _) m₀.1) (_, _) m₀.2

theorem all (hF : ∀ d : CoordSpace p, ¬ d.support ⊆ Finset.range i → (X.F d, X'.F d) ∈ 𝒦) (γ) :
    (∀ d, d ≠ 0 → ((B.realize γ).F d, (B'.realize γ).F d) ∈ 𝒦) ∧
      ∀ φ, IsAdmissibleForm p φ → (∀ l < i, φ (e p l) = 0) → ((B.realize γ).H φ, (B'.realize γ).H φ) ∈ 𝒦 := by
  have out : ∀ (d : CoordSpace p) (l : ℕ), i ≤ l → d l ≠ 0 → (X.F d, X'.F d) ∈ 𝒦 := fun d l hl h => hF d fun hs => by
    have := Finset.mem_range.1 (hs (Finsupp.mem_support_iff.2 h))
    omega
  have hTailLines : ∀ (d : CoordSpace p) (l : ℕ), i ≤ l → d l ≠ 0 → ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦 := fun d l hl h => by
    filter_upwards [eventually_gt_atTop l] with m hm
    exact ⟨out _ m (by omega) (by simp [basis_apply2]), fun s => out _ l hl (by simpa [basis_apply2, hm.ne] using h)⟩
  refine ⟨fun d hd => ?_, fun φ hφ hi => ?_⟩
  · by_cases hi : d.support ⊆ Finset.range i
    · refine hPairCone.joinedRays hM hN B B' hH hd hi (fun c v hv2 hv' => ?_) γ
      obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hv2
      have hdl : d l = 0 := by
        by_contra h
        exact (Finset.mem_range.1 (hi (Finsupp.mem_support_iff.2 h))).not_ge (hv' l hl)
      exact out _ l (hv' l hl) (by simpa [hdl] using hl)
    · obtain ⟨l, hl, hIL⟩ := Finset.not_subset.1 hi
      have hl := Finsupp.mem_support_iff.1 hl
      have hIL : i ≤ l := by simpa using hIL
      exact (hPairCone.mem_of_eventually_tail hM hN B B' hH ((admissible_coordForm l).smul (inv_ne_zero hl)) (smul_coord_vanish_below hIL _)
        (inv_mul_cancel₀ hl) (hTailLines d l hIL hl) γ).1
  · obtain ⟨l, hl⟩ := hφ.exists_basis_ne_zero
    have hIL : i ≤ l := not_lt.1 fun h => hl (hi l h)
    exact (hPairCone.mem_of_eventually_tail hM hN B B' hH hφ hi (d := (φ (e p l))⁻¹ • e p l) (by simp [hl])
      (hTailLines _ l hIL (by simp [basis_apply2, hl])) γ).2
end IsPairCone

end AuxiliaryTheory.PrimeCoordinates
