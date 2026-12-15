/- Reading edition
Transports superlattice representatives under complex field automorphisms to prove that
conjugated multipliers preserve the corresponding lattices and induce commuting maps on
elliptic curve points.
-/

module
public import P.Consequences.T.TransportOfLatticeCosetRepresentatives
public import P.Consequences.O.OverlatticeInvariantsByCosetSums
public import P.Consequences.P.PeriodLatticeRescalingLaws
public import P.Consequences.S.ScaledLatticeWeierstrassCosetSums
public import P.Consequences.F.FinitePeriodLatticeCosetRepresentatives
public import P.Consequences.A.AffinePointMapToEqualCurve
public import P.Consequences.P.PeriodLatticeUniquenessFromInvariants

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open WeierstrassCurve WeierstrassCurve.Affine

private lemma eisenstein_eq_of_lattice_eq2 {P Q : PeriodPair} (h : P.lattice = Q.lattice) (n : ℕ) :
    P.G n = Q.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq]
  rfl

private lemma compatible_invariants_map {τ : ℂ →+* ℂ} {W : WeierstrassCurve ℂ} {L M : PeriodPair}
    (hL : IsCompatiblePeriodPair W L) (hM : IsCompatiblePeriodPair (W.map τ) M) :
    M.g₂ = τ L.g₂ ∧ M.g₃ = τ L.g₃ := by
  rw [hM.1, hM.2, hL.1, hL.2, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, map_div₀, map_div₀,
    map_ofNat, map_ofNat]
  exact ⟨rfl, rfl⟩

private lemma map_sublattice_invariants_of_wp_equiv (τ : ℂ →+* ℂ) {L L' M M' : PeriodPair}
    {s s'' : Finset ℂ} (hs : NonzeroLatticeCosetRepresentatives L L' s) (hs'' : NonzeroLatticeCosetRepresentatives M M' s'') (e : s ≃ s'')
    (he : ∀ t : s, M.weierstrassP (e t) = τ (L.weierstrassP t)) (h₂ : M.g₂ = τ L.g₂)
    (h₃ : M.g₃ = τ L.g₃) : M'.g₂ = τ L'.g₂ ∧ M'.g₃ = τ L'.g₃ := by
  constructor
  · rw [g2_eq_add_coset_sum hs'', g2_eq_add_coset_sum hs, ← Finset.sum_coe_sort s'',
      ← e.sum_comp, ← Finset.sum_coe_sort s, map_add, map_sum]
    simp only [he, h₂, map_sub, map_mul, map_pow, map_ofNat]
  · rw [g3_eq_add_coset_sum hs'', g3_eq_add_coset_sum hs, ← Finset.sum_coe_sort s'',
      ← e.sum_comp, ← Finset.sum_coe_sort s, map_add, map_sum]
    simp only [he, h₂, h₃, map_sub, map_mul, map_pow, map_ofNat]

private lemma exists_conjugate_superlattice_reps (hF : WeierstrassPFiberDescription) (τ : ℂ ≃+* ℂ)
    {W₁ W₂ : WeierstrassCurve ℂ} {L₁ L₂ M₁ M₂ L' : PeriodPair} (hL₁ : IsCompatiblePeriodPair W₁ L₁)
    (hL₂ : IsCompatiblePeriodPair W₂ L₂) (hM₁ : IsCompatiblePeriodPair (W₁.map (τ : ℂ →+* ℂ)) M₁)
    (hM₂ : IsCompatiblePeriodPair (W₂.map (τ : ℂ →+* ℂ)) M₂) {β : ℂ} (hβ : β ≠ 0)
    (hL' : ∀ z, z ∈ L'.lattice ↔ β * z ∈ L₂.lattice) {s : Finset ℂ} (hs : NonzeroLatticeCosetRepresentatives L₁ L' s) :
    ∃ (L'' : PeriodPair) (s'' : Finset ℂ), (∀ z, z ∈ L''.lattice ↔ τ β * z ∈ M₂.lattice) ∧
      NonzeroLatticeCosetRepresentatives M₁ L'' s'' ∧ ∃ e : s ≃ s'', ∀ t : s,
        M₁.weierstrassP (e t) = τ (L₁.weierstrassP t) ∧
          weierstrassPoint (W₁.map (τ : ℂ →+* ℂ)) M₁ (e t) =
            mapAffinePoint (τ : ℂ →+* ℂ) (weierstrassPoint W₁ L₁ t) := by
  obtain ⟨L'', s'', hs'', e, he⟩ := exists_mapped_coset_representatives hF (τ : ℂ →+* ℂ) hL₁ hM₁ hs
  obtain ⟨hg₂, hg₃⟩ := compatible_invariants_map hL₁ hM₁
  obtain ⟨hm₂, hMTwoSpec⟩ := compatible_invariants_map hL₂ hM₂
  obtain ⟨h₂, h₃⟩ := map_sublattice_invariants_of_wp_equiv (τ : ℂ →+* ℂ) hs hs'' e (fun t ↦ (he t).1) hg₂ hg₃
  obtain ⟨L₀, hLZeroSpec, hGTwoScale, hGThreeScale, -⟩ := exists_rescaled_period_pair L₂ hβ
  have hLatticeEq : L'.lattice = L₀.lattice := by
    ext z
    rw [hL', hLZeroSpec]
  have hTauBeta : τ β ≠ 0 := (map_ne_zero τ).mpr hβ
  obtain ⟨L₃, hLThreeSpec, hGTwoRescale, hGThreeRescale, -⟩ := exists_rescaled_period_pair M₂ hTauBeta
  have hLatticeEqLThree : L''.lattice = L₃.lattice := by
    have hGTwoEq : L'.g₂ = L₀.g₂ := by rw [PeriodPair.g₂, PeriodPair.g₂, eisenstein_eq_of_lattice_eq2 hLatticeEq]
    have hGThreeEq : L'.g₃ = L₀.g₃ := by rw [PeriodPair.g₃, PeriodPair.g₃, eisenstein_eq_of_lattice_eq2 hLatticeEq]
    refine lattice_eq_of_invariants_eq ?_ ?_
    · rw [h₂, hGTwoEq, hGTwoScale, hGTwoRescale, hm₂, map_mul, map_pow]
      rfl
    · rw [h₃, hGThreeEq, hGThreeScale, hGThreeRescale, hMTwoSpec, map_mul, map_pow]
      rfl
  exact ⟨L'', s'', fun z ↦ by rw [hLatticeEqLThree, hLThreeSpec], hs'', e, he⟩

private lemma uniformization_map_iff_wp_map (τ : ℂ →+* ℂ) (W : WeierstrassCurve ℂ) (L M : PeriodPair)
    (u v : ℂ) :
    uniformizationX (W.map τ) M u = τ (uniformizationX W L v) ∧ uniformizationY (W.map τ) M u = τ (uniformizationY W L v) ↔
      M.weierstrassP u = τ (L.weierstrassP v) ∧
        M.derivWeierstrassP u = τ (L.derivWeierstrassP v) := by
  simp only [uniformizationY, uniformizationX, map_sub, map_div₀, map_mul, map_ofNat, WeierstrassCurve.map_b₂,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃]
  constructor
  · rintro ⟨hx, hy⟩
    have hP : M.weierstrassP u = τ (L.weierstrassP v) := by linear_combination hx
    exact ⟨hP, by linear_combination 2 * hy + τ W.a₁ * hP⟩
  · rintro ⟨hP, hD⟩
    rw [hP, hD]
    exact ⟨rfl, rfl⟩

private lemma wp_map_of_point_map (hF : WeierstrassPFiberDescription) (τ : ℂ →+* ℂ)
    {W : WeierstrassCurve ℂ} {L M : PeriodPair} (hL : IsCompatiblePeriodPair W L)
    (hM : IsCompatiblePeriodPair (W.map τ) M) {u v : ℂ} (hWitness : v ∉ L.lattice)
    (h : weierstrassPoint (W.map τ) M u = mapAffinePoint τ (weierstrassPoint W L v)) :
    u ∉ M.lattice ∧ M.weierstrassP u = τ (L.weierstrassP v) ∧
      M.derivWeierstrassP u = τ (L.derivWeierstrassP v) := by
  obtain ⟨h₁, e₁⟩ := weierstrassPoint_exists_some hF hL hWitness
  rw [e₁] at h
  simp only [mapAffinePoint] at h
  have hu : u ∉ M.lattice := fun hu ↦ by
    rw [(weierstrassPoint_eq_zero_iff hF hM u).2 hu] at h
    exact Point.some_ne_zero _ h.symm
  obtain ⟨h₂, e₂⟩ := weierstrassPoint_exists_some hF hM hu
  rw [e₂, Point.some.injEq] at h
  exact ⟨hu, (uniformization_map_iff_wp_map τ W L M u v).1 h⟩

private lemma point_map_of_wp_map (hF : WeierstrassPFiberDescription) (τ : ℂ →+* ℂ)
    {W : WeierstrassCurve ℂ} {L M : PeriodPair} (hL : IsCompatiblePeriodPair W L)
    (hM : IsCompatiblePeriodPair (W.map τ) M) {u v : ℂ} (hu : u ∉ M.lattice) (hWitness : v ∉ L.lattice)
    (hP : M.weierstrassP u = τ (L.weierstrassP v))
    (hD : M.derivWeierstrassP u = τ (L.derivWeierstrassP v)) :
    weierstrassPoint (W.map τ) M u = mapAffinePoint τ (weierstrassPoint W L v) := by
  obtain ⟨h₁, e₁⟩ := weierstrassPoint_exists_some hF hL hWitness
  obtain ⟨h₂, e₂⟩ := weierstrassPoint_exists_some hF hM hu
  rw [e₁, e₂]
  simp only [mapAffinePoint, Point.some.injEq]
  exact (uniformization_map_iff_wp_map τ W L M u v).2 ⟨hP, hD⟩

theorem conjugate_multiplier_and_point_map (hF : WeierstrassPFiberDescription) (τ : ℂ ≃+* ℂ)
    {W₁ W₂ W₁' W₂' : WeierstrassCurve ℂ} (h₁ : W₁.map (τ : ℂ →+* ℂ) = W₁')
    (h₂ : W₂.map (τ : ℂ →+* ℂ) = W₂') {L₁ L₂ M₁ M₂ : PeriodPair} (hL₁ : IsCompatiblePeriodPair W₁ L₁)
    (hL₂ : IsCompatiblePeriodPair W₂ L₂) (hM₁ : IsCompatiblePeriodPair W₁' M₁) (hM₂ : IsCompatiblePeriodPair W₂' M₂)
    {β : ℂ} (hBetaNeZero2 : β ≠ 0) (hβ : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice) :
    (∀ ω ∈ M₁.lattice, τ β * ω ∈ M₂.lattice) ∧
      ∀ (Ψ : W₁.toAffine.Point →+ W₂.toAffine.Point) (hMapSecond2 : W₁'.toAffine.Point →+ W₂'.toAffine.Point),
        (∀ z, Ψ (weierstrassPoint W₁ L₁ z) = weierstrassPoint W₂ L₂ (β * z)) →
        (∀ z, hMapSecond2 (weierstrassPoint W₁' M₁ z) = weierstrassPoint W₂' M₂ (τ β * z)) →
        ∀ P, mapAffinePointTo (τ : ℂ →+* ℂ) h₂ (Ψ P) = hMapSecond2 (mapAffinePointTo (τ : ℂ →+* ℂ) h₁ P) := by
  subst h₁ h₂
  obtain ⟨L', hL', -⟩ := exists_rescaled_period_pair L₂ hBetaNeZero2
  obtain ⟨s, hs⟩ := exists_nonzero_lattice_coset_reps (L := L₁) (L' := L') fun ω hω ↦ (hL' ω).mpr (hβ ω hω)
  obtain ⟨L'', s'', hLppSpec, hs'', e, he⟩ :=
    exists_conjugate_superlattice_reps hF τ hL₁ hL₂ hM₁ hM₂ hBetaNeZero2 hL' hs
  refine ⟨fun ω hω ↦ (hLppSpec ω).mp (hs''.1 hω), fun Ψ hMapSecond2 hΨ hPsiSpec P ↦ ?_⟩
  change mapAffinePoint (τ : ℂ →+* ℂ) (Ψ P) = hMapSecond2 (mapAffinePoint (τ : ℂ →+* ℂ) P)
  have hTauBeta : τ β ≠ 0 := (map_ne_zero τ).2 hBetaNeZero2
  have h0 : ∀ {W : WeierstrassCurve ℂ} {L : PeriodPair}, IsCompatiblePeriodPair W L →
      ∀ w ∈ L.lattice, weierstrassPoint W L w = 0 := fun hL w hw ↦
    (weierstrassPoint_eq_zero_iff hF hL w).2 hw
  have hsub : ∀ {W : WeierstrassCurve ℂ} {L : PeriodPair}, IsCompatiblePeriodPair W L → ∀ z w,
      weierstrassPoint W L (z - w) = weierstrassPoint W L z - weierstrassPoint W L w := fun hL z w ↦
    map_sub (weierstrassUniformizationHom hF hL) z w
  have hMapZero : ∀ {W : WeierstrassCurve ℂ},
      mapAffinePoint (τ : ℂ →+* ℂ) (0 : W.toAffine.Point) = 0 := fun {_} ↦ rfl
  have hMapSub : ∀ P Q : W₁.toAffine.Point, mapAffinePoint (τ : ℂ →+* ℂ) (P - Q) =
      mapAffinePoint (τ : ℂ →+* ℂ) P - mapAffinePoint (τ : ℂ →+* ℂ) Q :=
    map_sub (mapAffinePointHom (τ : ℂ →+* ℂ))
  have hinj := mapAffinePoint_injective (τ : ℂ →+* ℂ) (W := W₁)
  obtain ⟨z, rfl⟩ := weierstrassPoint_surjective hF hL₁ P
  obtain ⟨z', hzPrimeEq⟩ := weierstrassPoint_surjective hF hM₁
    (mapAffinePoint (τ : ℂ →+* ℂ) (weierstrassPoint W₁ L₁ z))
  rw [← hzPrimeEq, hΨ, hPsiSpec]
  have hPointShift : ∀ t : s, weierstrassPoint (W₁.map (τ : ℂ →+* ℂ)) M₁ (z' - e t) =
      mapAffinePoint (τ : ℂ →+* ℂ) (weierstrassPoint W₁ L₁ (z - t)) := fun t ↦ by
    rw [hsub hM₁, hsub hL₁, hMapSub, hzPrimeEq, (he t).2]
  have hLatticeIff : z ∈ L'.lattice ↔ z' ∈ L''.lattice := by
    constructor
    · intro hz
      rcases hs.2.2.2 z hz with hNotInLattice | ⟨t, ht, hzt⟩
      · have h1 : weierstrassPoint (W₁.map (τ : ℂ →+* ℂ)) M₁ z' = 0 := by
          rw [hzPrimeEq, h0 hL₁ z hNotInLattice, hMapZero]
        exact hs''.1 ((weierstrassPoint_eq_zero_iff hF hM₁ z').1 h1)
      · have h1 : weierstrassPoint (W₁.map (τ : ℂ →+* ℂ)) M₁ (z' - e ⟨t, ht⟩) = 0 := by
          rw [hPointShift, h0 hL₁ _ hzt, hMapZero]
        have h2 := hs''.1 ((weierstrassPoint_eq_zero_iff hF hM₁ _).1 h1)
        simpa using add_mem h2 (hs''.2.1 _ (e ⟨t, ht⟩).2).1
    · intro hz
      rcases hs''.2.2.2 z' hz with hNotInLattice | ⟨t'', ht'', hzt⟩
      · have h1 : weierstrassPoint W₁ L₁ z = 0 := hinj (by rw [← hzPrimeEq, h0 hM₁ _ hNotInLattice, hMapZero])
        exact hs.1 ((weierstrassPoint_eq_zero_iff hF hL₁ z).1 h1)
      · obtain ⟨t, ht⟩ : ∃ t : s, e t = ⟨t'', ht''⟩ := e.surjective _
        have h1 : weierstrassPoint W₁ L₁ (z - t) = 0 := by
          apply hinj
          rw [← hPointShift, ht, hMapZero]
          exact h0 hM₁ _ hzt
        have h2 := hs.1 ((weierstrassPoint_eq_zero_iff hF hL₁ _).1 h1)
        simpa using add_mem h2 (hs.2.1 _ t.2).1
  by_cases hz : z ∈ L'.lattice
  · rw [h0 hL₂ _ ((hL' z).1 hz), h0 hM₂ _ ((hLppSpec z').1 (hLatticeIff.1 hz)), hMapZero]
  have hNotInLattice : z ∉ L₁.lattice := fun h ↦ hz (hs.1 h)
  have hzt : ∀ t : s, z - t ∉ L₁.lattice := fun t h ↦
    hz (by simpa using add_mem (hs.1 h) (hs.2.1 _ t.2).1)
  obtain ⟨-, hP0, hD0⟩ := wp_map_of_point_map hF _ hL₁ hM₁ hNotInLattice hzPrimeEq
  have hWpEq : ∀ t : s, M₁.weierstrassP (z' - e t) = τ (L₁.weierstrassP (z - t)) := fun t ↦
    (wp_map_of_point_map hF _ hL₁ hM₁ (hzt t) (hPointShift t)).2.1
  have hDerivWpEq : ∀ t : s, M₁.derivWeierstrassP (z' - e t) = τ (L₁.derivWeierstrassP (z - t)) :=
    fun t ↦ (wp_map_of_point_map hF _ hL₁ hM₁ (hzt t) (hPointShift t)).2.2
  have hPe : ∀ t : s, M₁.weierstrassP (e t) = τ (L₁.weierstrassP t) := fun t ↦ (he t).1
  obtain ⟨A₁, A₂⟩ := scaled_wp_and_deriv_coset_sums hBetaNeZero2 hL' hs z
  obtain ⟨B₁, B₂⟩ := scaled_wp_and_deriv_coset_sums hTauBeta hLppSpec hs'' z'
  refine (point_map_of_wp_map hF _ hL₂ hM₂ (fun h ↦ hLatticeIff.not.mp hz
    ((hLppSpec z').2 h)) (fun h ↦ hz ((hL' z).2 h)) ?_ ?_).symm
  · rw [B₁, A₁, ← Finset.sum_coe_sort s'', ← e.sum_comp, ← Finset.sum_coe_sort s]
    simp only [RingHom.coe_coe, map_mul, map_pow, map_inv₀, map_add, map_sum, map_sub, hP0, hWpEq,
      hPe]
  · rw [B₂, A₂, ← Finset.sum_coe_sort s'', ← e.sum_comp, ← Finset.sum_coe_sort s]
    simp only [RingHom.coe_coe, map_mul, map_pow, map_inv₀, map_add, map_sum, hD0, hDerivWpEq]

end ArithmeticResults.DegreeTheory
