/- Reading edition
Characterizes points defined over the image field via coordinates and Weierstrass values,
then shows torsion points are algebraic and an algebraic lattice multiplication preserves
algebraic points.
-/

module
public import P.Consequences.S.ScaledLatticeWeierstrassCosetSumsPart2
public import P.Consequences.A.AffinePointMapToEqualCurvePart2
public import P.Consequences.L.LatticeScalarWeierstrassHomomorphismPart2
public import P.Consequences.A.AlgebraicityOfEllipticTorsionCoordinatesPart2
public import P.Consequences.A.AlgebraicNumbersInEmbeddingRangePart2
public import P.Consequences.F.FinitePeriodLatticeCosetRepresentativesPart2
public import P.Consequences.I.IntermediateLatticeIsPeriodLatticePart2

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve WeierstrassCurve.Affine

section Range

variable {K : Type} [Field K] (ι : K →+* ℂ) {W : WeierstrassCurve K} {V : WeierstrassCurve ℂ}

open Classical in
private lemma point_mem_range_of_coords_mem (h : W.map ι = V) {x y : ℂ}
    (hxy : V.toAffine.Nonsingular x y) (hx : x ∈ ι.fieldRange) (hy : y ∈ ι.fieldRange) :
    Point.some x y hxy ∈ (mapAffinePointTo ι h).range := by
  obtain ⟨a, rfl⟩ := RingHom.mem_fieldRange.1 hx
  obtain ⟨b, rfl⟩ := RingHom.mem_fieldRange.1 hy
  subst h
  have hab : W.toAffine.Nonsingular a b := (W.toAffine.map_nonsingular ι.injective a b).1 hxy
  obtain ⟨_, e⟩ := map_affine_point_to_some ι rfl hab
  exact ⟨_, e⟩

open Classical in
private lemma coords_mem_of_point_mem_range (h : W.map ι = V) {x y : ℂ}
    (hxy : V.toAffine.Nonsingular x y) (hP : Point.some x y hxy ∈ (mapAffinePointTo ι h).range) :
    x ∈ ι.fieldRange ∧ y ∈ ι.fieldRange := by
  obtain ⟨P, hP⟩ := hP
  subst h
  cases P with
  | zero =>
    have h0 : mapAffinePointTo ι rfl (0 : W.toAffine.Point) = 0 := map_zero _
    exact (Point.some_ne_zero _ (hP.symm.trans h0)).elim
  | some a b hab =>
    obtain ⟨_, e⟩ := map_affine_point_to_some ι rfl hab
    obtain ⟨rfl, rfl⟩ := Point.some.inj (e.symm.trans hP)
    exact ⟨RingHom.mem_fieldRange_self ι a, RingHom.mem_fieldRange_self ι b⟩

private lemma coeffs_mem_fieldRange (h : W.map ι = V) :
    V.a₁ ∈ ι.fieldRange ∧ V.a₃ ∈ ι.fieldRange ∧ V.b₂ ∈ ι.fieldRange := by
  subst h
  exact ⟨RingHom.mem_fieldRange_self ι _, RingHom.mem_fieldRange_self ι _,
    (map_b₂ W ι).symm ▸ RingHom.mem_fieldRange_self ι _⟩

private lemma uniformization_mem_of_weierstrassP_mem (h : W.map ι = V) {L : PeriodPair} {w : ℂ}
    (hp : L.weierstrassP w ∈ ι.fieldRange) (hd : L.derivWeierstrassP w ∈ ι.fieldRange) :
    uniformizationX V L w ∈ ι.fieldRange ∧ uniformizationY V L w ∈ ι.fieldRange := by
  obtain ⟨h₁, h₃, h₂⟩ := coeffs_mem_fieldRange ι h
  have hX : uniformizationX V L w ∈ ι.fieldRange := sub_mem hp (div_mem h₂ (ofNat_mem _ 12))
  exact ⟨hX, div_mem (sub_mem (sub_mem hd (mul_mem h₁ hX)) h₃) (ofNat_mem _ 2)⟩

open Classical in
private lemma weierstrassP_mem_of_point_mem_range (hF : WeierstrassPFiberDescription) (h : W.map ι = V)
    {L : PeriodPair} (hL : IsCompatiblePeriodPair V L) {w : ℂ} (hw : w ∉ L.lattice)
    (hP : weierstrassPoint V L w ∈ (mapAffinePointTo ι h).range) :
    L.weierstrassP w ∈ ι.fieldRange ∧ L.derivWeierstrassP w ∈ ι.fieldRange := by
  obtain ⟨hns, e⟩ := weierstrassPoint_exists_some hF hL hw
  rw [e] at hP
  obtain ⟨hx, hy⟩ := coords_mem_of_point_mem_range ι h hns hP
  obtain ⟨h₁, h₃, h₂⟩ := coeffs_mem_fieldRange ι h
  have hWp2 : L.weierstrassP w = uniformizationX V L w + V.b₂ / 12 := by
    rw [uniformizationX, sub_add_cancel]
  have hDerivWp : L.derivWeierstrassP w = 2 * uniformizationY V L w + V.a₁ * uniformizationX V L w + V.a₃ := by
    rw [uniformizationY]
    ring
  refine ⟨hWp2 ▸ add_mem hx (div_mem h₂ (ofNat_mem _ 12)), hDerivWp ▸ ?_⟩
  exact add_mem (add_mem (mul_mem (ofNat_mem _ 2) hy) (mul_mem h₁ hx)) h₃

end Range

open Classical in
private lemma torsion_point_mem_range (hU : CompatiblePeriodPairExists) (hF : WeierstrassPFiberDescription)
    {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (h : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ)
    {L : PeriodPair} (hL : IsCompatiblePeriodPair (W.map σ) L) {n : ℕ} (hn : 0 < n) {t : ℂ}
    (ht : (n : ℂ) * t ∈ L.lattice) : weierstrassPoint _ L t ∈ (mapAffinePointTo ι h).range := by
  by_cases hMemLattice4 : t ∈ L.lattice
  · rw [(weierstrassPoint_eq_zero_iff hF hL t).2 hMemLattice4]
    exact zero_mem _
  obtain ⟨hns, e⟩ := weierstrassPoint_exists_some hF hL hMemLattice4
  rw [← nsmul_eq_mul] at ht
  have hNTorsion : n • weierstrassPoint (W.map σ) L t = 0 :=
    (map_nsmul (weierstrassUniformizationHom hF hL) n t).symm.trans
      ((weierstrassPoint_eq_zero_iff hF hL _).2 ht)
  rw [e] at hNTorsion ⊢
  obtain ⟨hx, hy⟩ := torsion_coords_algebraic_over_rat hU hF W σ hΔ hn hns hNTorsion
  obtain ⟨a, ha⟩ := RingHom.mem_range.1 (mem_range_of_is_algebraic_rat ι hx)
  obtain ⟨b, hb⟩ := RingHom.mem_range.1 (mem_range_of_is_algebraic_rat ι hy)
  exact point_mem_range_of_coords_mem ι h hns (ha ▸ RingHom.mem_fieldRange_self ι a)
    (hb ▸ RingHom.mem_fieldRange_self ι b)

open Classical in
theorem isogeny_maps_algebraic_points (hU : CompatiblePeriodPairExists) (hF : WeierstrassPFiberDescription) {F : Type}
    [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (hΔ₁ : W₁.Δ ≠ 0)
    (σ : F →+* ℂ) (ι : AlgebraicClosure F →+* ℂ)
    (h₁ : (W₁.baseChange (AlgebraicClosure F)).map ι = W₁.map σ)
    (h₂ : (W₂.baseChange (AlgebraicClosure F)).map ι = W₂.map σ) {L₁ L₂ : PeriodPair}
    (hL₁ : IsCompatiblePeriodPair (W₁.map σ) L₁) (hL₂ : IsCompatiblePeriodPair (W₂.map σ) L₂) {β : ℂ}
    (hβ : IsAlgebraic ℚ β) (hmul : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice)
    {Ψ : (W₁.map σ).toAffine.Point →+ (W₂.map σ).toAffine.Point}
    (hΨ : ∀ z, Ψ (weierstrassPoint _ L₁ z) = weierstrassPoint _ L₂ (β * z)) (P : GeometricPoints W₁) :
    Ψ (mapAffinePointTo ι h₁ P) ∈ (mapAffinePointTo ι h₂).range := by
  obtain ⟨z, hz⟩ := weierstrassPoint_surjective hF hL₁ (mapAffinePointTo ι h₁ P)
  rw [← hz, hΨ]
  by_cases hzNotMem14 : β * z ∈ L₂.lattice
  · rw [(weierstrassPoint_eq_zero_iff hF hL₂ _).2 hzNotMem14]
    exact zero_mem _
  have hBetaNeZero : β ≠ 0 := by
    rintro rfl
    exact hzNotMem14 (by simp)
  obtain ⟨L', hL', -, -, -⟩ := exists_rescaled_period_pair L₂ hBetaNeZero
  have hle : L₁.lattice ≤ L'.lattice := fun ω hω ↦ (hL' ω).2 (hmul ω hω)
  obtain ⟨s, hs⟩ := exists_nonzero_lattice_coset_reps hle
  obtain ⟨n, hn, hnMem⟩ := exists_pos_mul_mem_of_lattice_le hle
  have hNotMem91 : z ∉ L'.lattice := fun h ↦ hzNotMem14 ((hL' z).1 h)
  obtain ⟨hWp2, hDerivWp⟩ := scaled_wp_and_deriv_coset_sums hBetaNeZero hL' hs z
  have hPz : weierstrassPoint _ L₁ z ∈ (mapAffinePointTo ι h₁).range := hz ▸ ⟨P, rfl⟩
  have hPointRange : ∀ t ∈ s, weierstrassPoint _ L₁ t ∈ (mapAffinePointTo ι h₁).range := fun t ht ↦
    torsion_point_mem_range hU hF W₁ hΔ₁ σ ι h₁ hL₁ hn (hnMem t (hs.2.1 t ht).1)
  have hTranslateMemRange : ∀ t ∈ s, weierstrassPoint _ L₁ (z - t) ∈ (mapAffinePointTo ι h₁).range := by
    intro t ht
    have e := weierstrass_point_add hF hL₁ (z - t) t
    rw [sub_add_cancel] at e
    rw [eq_sub_of_add_eq e.symm]
    exact sub_mem hPz (hPointRange t ht)
  have hz₁ : z ∉ L₁.lattice := fun h ↦ hNotMem91 (hle h)
  have hzt : ∀ t ∈ s, z - t ∉ L₁.lattice := fun t ht h ↦
    hNotMem91 (by simpa using add_mem (hle h) (hs.2.1 t ht).1)
  have hR := fun w hw hP ↦ weierstrassP_mem_of_point_mem_range ι hF h₁ hL₁ (w := w) hw hP
  have hBetaRange : β ∈ ι.fieldRange := by
    obtain ⟨b, hb⟩ := RingHom.mem_range.1 (mem_range_of_is_algebraic_rat ι hβ)
    exact hb ▸ RingHom.mem_fieldRange_self ι b
  have hp : L₂.weierstrassP (β * z) ∈ ι.fieldRange := by
    rw [hWp2]
    refine mul_mem (pow_mem (inv_mem hBetaRange) 2) (add_mem (hR z hz₁ hPz).1 (sum_mem fun t ht ↦ ?_))
    exact sub_mem (hR _ (hzt t ht) (hTranslateMemRange t ht)).1 (hR t (hs.2.1 t ht).2 (hPointRange t ht)).1
  have hd : L₂.derivWeierstrassP (β * z) ∈ ι.fieldRange := by
    rw [hDerivWp]
    refine mul_mem (pow_mem (inv_mem hBetaRange) 3) (add_mem (hR z hz₁ hPz).2 (sum_mem fun t ht ↦ ?_))
    exact (hR _ (hzt t ht) (hTranslateMemRange t ht)).2
  obtain ⟨hns, e⟩ := weierstrassPoint_exists_some hF hL₂ hzNotMem14
  obtain ⟨hX, hY⟩ := uniformization_mem_of_weierstrassP_mem ι h₂ hp hd
  rw [e]
  exact point_mem_range_of_coords_mem ι h₂ hns hX hY

end ArithmeticResults
