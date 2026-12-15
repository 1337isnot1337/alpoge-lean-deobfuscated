/- Reading edition
Shows that complex uniformization of Weierstrass curves commutes with field automorphisms
fixing the curves, so an isogeny given by multiplication by β is conjugated into the one
given by τ(β).
-/

module
public import P.Consequences.G.GaloisStabilityOfLatticeMultipliersPart2
public import P.Consequences.S.ScaledLatticeWeierstrassCosetSumsPart2
public import P.Consequences.L.LatticeScalarWeierstrassHomomorphismPart2
public import P.Consequences.F.FinitePeriodLatticeCosetRepresentativesPart2

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve WeierstrassCurve.Affine

private lemma weierstrassPoint_sub (hF : WeierstrassPFiberDescription) {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : IsCompatiblePeriodPair W L) (z w : ℂ) :
    weierstrassPoint W L (z - w) = weierstrassPoint W L z - weierstrassPoint W L w :=
  map_sub (weierstrassUniformizationHom hF hL) z w

private lemma uniformization_conj_iff_weierstrassP (τ : ℂ ≃+* ℂ) {W : WeierstrassCurve ℂ}
    (hτ : W.map (τ : ℂ →+* ℂ) = W) (L : PeriodPair) (u v : ℂ) :
    uniformizationX W L u = τ (uniformizationX W L v) ∧ uniformizationY W L u = τ (uniformizationY W L v) ↔
      L.weierstrassP u = τ (L.weierstrassP v) ∧
        L.derivWeierstrassP u = τ (L.derivWeierstrassP v) := by
  have hb₂ : τ W.b₂ = W.b₂ := by
    have h := congrArg WeierstrassCurve.b₂ hτ
    rwa [WeierstrassCurve.map_b₂] at h
  have ha₁ : τ W.a₁ = W.a₁ := congrArg WeierstrassCurve.a₁ hτ
  have ha₃ : τ W.a₃ = W.a₃ := congrArg WeierstrassCurve.a₃ hτ
  simp only [uniformizationY, uniformizationX, map_sub, map_div₀, map_mul, map_ofNat, hb₂, ha₁, ha₃]
  constructor
  · rintro ⟨hx, hy⟩
    have hP : L.weierstrassP u = τ (L.weierstrassP v) := by linear_combination hx
    exact ⟨hP, by linear_combination 2 * hy + W.a₁ * hP⟩
  · rintro ⟨hP, hD⟩
    rw [hP, hD]
    exact ⟨rfl, rfl⟩

private lemma values_conj_of_point_conj (hF : WeierstrassPFiberDescription) (τ : ℂ ≃+* ℂ)
    {W : WeierstrassCurve ℂ} (hτ : W.map (τ : ℂ →+* ℂ) = W) {L : PeriodPair}
    (hL : IsCompatiblePeriodPair W L) {u v : ℂ} (hWitness : v ∉ L.lattice)
    (h : weierstrassPoint W L u = mapAffinePointTo (τ : ℂ →+* ℂ) hτ (weierstrassPoint W L v)) :
    u ∉ L.lattice ∧ L.weierstrassP u = τ (L.weierstrassP v) ∧
      L.derivWeierstrassP u = τ (L.derivWeierstrassP v) := by
  obtain ⟨h₁, e₁⟩ := weierstrassPoint_exists_some hF hL hWitness
  obtain ⟨h₁', e₁'⟩ := map_affine_point_to_some (τ : ℂ →+* ℂ) hτ h₁
  rw [e₁, e₁'] at h
  have hu : u ∉ L.lattice := fun hu ↦ by
    rw [(weierstrassPoint_eq_zero_iff hF hL u).2 hu] at h
    exact Point.some_ne_zero _ h.symm
  obtain ⟨h₂, e₂⟩ := weierstrassPoint_exists_some hF hL hu
  rw [e₂, Point.some.injEq] at h
  exact ⟨hu, (uniformization_conj_iff_weierstrassP τ hτ L u v).1 h⟩

private lemma point_conj_of_values_conj (hF : WeierstrassPFiberDescription) (τ : ℂ ≃+* ℂ)
    {W : WeierstrassCurve ℂ} (hτ : W.map (τ : ℂ →+* ℂ) = W) {L : PeriodPair}
    (hL : IsCompatiblePeriodPair W L) {u v : ℂ} (hu : u ∉ L.lattice) (hWitness : v ∉ L.lattice)
    (hP : L.weierstrassP u = τ (L.weierstrassP v))
    (hD : L.derivWeierstrassP u = τ (L.derivWeierstrassP v)) :
    weierstrassPoint W L u = mapAffinePointTo (τ : ℂ →+* ℂ) hτ (weierstrassPoint W L v) := by
  obtain ⟨h₁, e₁⟩ := weierstrassPoint_exists_some hF hL hWitness
  obtain ⟨h₁', e₁'⟩ := map_affine_point_to_some (τ : ℂ →+* ℂ) hτ h₁
  obtain ⟨h₂, e₂⟩ := weierstrassPoint_exists_some hF hL hu
  rw [e₁, e₁', e₂, Point.some.injEq]
  exact (uniformization_conj_iff_weierstrassP τ hτ L u v).2 ⟨hP, hD⟩

theorem isogeny_commutes_with_conj (hF : WeierstrassPFiberDescription) {W₁ W₂ : WeierstrassCurve ℂ}
    (τ : ℂ ≃+* ℂ) (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁) (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂)
    {L₁ L₂ : PeriodPair} (hL₁ : IsCompatiblePeriodPair W₁ L₁) (hL₂ : IsCompatiblePeriodPair W₂ L₂) {β : ℂ}
    (hβ : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice) {Ψ endoPhi : W₁.toAffine.Point →+ W₂.toAffine.Point}
    (hΨ : ∀ z, Ψ (weierstrassPoint W₁ L₁ z) = weierstrassPoint W₂ L₂ (β * z))
    (hPsiPoint : ∀ z, endoPhi (weierstrassPoint W₁ L₁ z) = weierstrassPoint W₂ L₂ (τ β * z))
    (P : W₁.toAffine.Point) :
    mapAffinePointTo (τ : ℂ →+* ℂ) hτ₂ (Ψ P) = endoPhi (mapAffinePointTo (τ : ℂ →+* ℂ) hτ₁ P) := by
  have h0 : ∀ {W : WeierstrassCurve ℂ} {L : PeriodPair}, IsCompatiblePeriodPair W L →
      ∀ w ∈ L.lattice, weierstrassPoint W L w = 0 := fun hL w hw ↦
    (weierstrassPoint_eq_zero_iff hF hL w).2 hw
  obtain ⟨z, rfl⟩ := weierstrassPoint_surjective hF hL₁ P
  obtain ⟨z', hZImage⟩ := weierstrassPoint_surjective hF hL₁
    (mapAffinePointTo (τ : ℂ →+* ℂ) hτ₁ (weierstrassPoint W₁ L₁ z))
  rw [← hZImage, hΨ, hPsiPoint]
  rcases eq_or_ne β 0 with rfl | hBetaNe18
  · rw [map_zero, zero_mul, zero_mul, h0 hL₂ 0 (zero_mem _), map_zero]
  obtain ⟨L', hL', -⟩ := exists_rescaled_period_pair L₂ hBetaNe18
  obtain ⟨s, hs⟩ := exists_nonzero_lattice_coset_reps (L := L₁) (L' := L') fun ω hω ↦ (hL' ω).mpr (hβ ω hω)
  obtain ⟨L'', s'', hLatticeSpec, hs'', e, he⟩ := exists_conjugate_lattice_coset_reps τ hF hτ₁ hτ₂ hL₁ hL₂ hBetaNe18 hL' hs
  have hinj := map_affine_point_to_injective (τ : ℂ →+* ℂ) hτ₁
  have hsub : ∀ t : s, weierstrassPoint W₁ L₁ (z' - e t) =
      mapAffinePointTo (τ : ℂ →+* ℂ) hτ₁ (weierstrassPoint W₁ L₁ (z - t)) := fun t ↦ by
    rw [weierstrassPoint_sub hF hL₁, weierstrassPoint_sub hF hL₁, map_sub, hZImage, he]
  have hLatticeIff2 : z ∈ L'.lattice ↔ z' ∈ L''.lattice := by
    constructor
    · intro hz
      rcases hs.2.2.2 z hz with hzNotMem13 | ⟨t, ht, hzt⟩
      · have h1 : weierstrassPoint W₁ L₁ z' = 0 := by rw [hZImage, h0 hL₁ z hzNotMem13, map_zero]
        exact hs''.1 ((weierstrassPoint_eq_zero_iff hF             hL₁ z').1 h1)
      · have h1 : weierstrassPoint W₁ L₁ (z' - e ⟨t, ht⟩) = 0 := by
          rw [hsub, h0 hL₁ _ hzt, map_zero]
        have h2 := hs''.1 ((weierstrassPoint_eq_zero_iff hF hL₁ _).1 h1)
        simpa using add_mem h2 (hs''.2.1 _ (e ⟨t, ht⟩).2).1
    · intro hz
      rcases hs''.2.2.2 z' hz with hzNotMem13 | ⟨t'', ht'', hzt⟩
      · have h1 : weierstrassPoint W₁ L₁ z = 0 := hinj (by rw [← hZImage, h0 hL₁ _ hzNotMem13, map_zero])
        exact hs.1 ((weierstrassPoint_eq_zero_iff hF hL₁ z).1 h1)
      · obtain ⟨t, ht⟩ : ∃ t : s, e t = ⟨t'', ht''⟩ := e.surjective _
        have h1 : weierstrassPoint W₁ L₁ (z - t) = 0 := by
          apply hinj
          rw [← hsub, map_zero, ht]
          exact h0 hL₁ _ hzt
        have h2 := hs.1 ((weierstrassPoint_eq_zero_iff hF hL₁ _).1 h1)
        simpa using add_mem h2 (hs.2.1 _ t.2).1
  by_cases hz : z ∈ L'.lattice
  · rw [h0 hL₂ _ ((hL' z).1 hz), h0 hL₂ _ ((hLatticeSpec z').1 (hLatticeIff2.1 hz)), map_zero]
  have hzNotMem13 : z ∉ L₁.lattice := fun h ↦ hz (hs.1 h)
  have hzt : ∀ t : s, z - t ∉ L₁.lattice := fun t h ↦
    hz (by simpa using add_mem (hs.1 h) (hs.2.1 _ t.2).1)
  obtain ⟨-, hP0, hD0⟩ := values_conj_of_point_conj hF τ hτ₁ hL₁ hzNotMem13 hZImage
  have hWeierstrassPImage : ∀ t : s, L₁.weierstrassP (z' - e t) = τ (L₁.weierstrassP (z - t)) := fun t ↦
    (values_conj_of_point_conj hF τ hτ₁ hL₁ (hzt t) (hsub t)).2.1
  have hDerivWeierstrassPImage : ∀ t : s, L₁.derivWeierstrassP (z' - e t) = τ (L₁.derivWeierstrassP (z - t)) :=
    fun t ↦ (values_conj_of_point_conj hF τ hτ₁ hL₁ (hzt t) (hsub t)).2.2
  have hPe : ∀ t : s, L₁.weierstrassP (e t) = τ (L₁.weierstrassP t) := fun t ↦
    (values_conj_of_point_conj hF τ hτ₁ hL₁ (hs.2.1 _ t.2).2 (he t)).2.1
  obtain ⟨A₁, A₂⟩ := scaled_wp_and_deriv_coset_sums hBetaNe18 hL' hs z
  obtain ⟨B₁, B₂⟩ := scaled_wp_and_deriv_coset_sums ((map_ne_zero τ).2 hBetaNe18) hLatticeSpec hs'' z'
  refine (point_conj_of_values_conj hF τ hτ₂ hL₂ (fun h ↦ hLatticeIff2.not.mp hz
    ((hLatticeSpec z').2 h)) (fun h ↦ hz ((hL' z).2 h)) ?_ ?_).symm
  · rw [B₁, A₁, ← Finset.sum_coe_sort s'', ← e.sum_comp, ← Finset.sum_coe_sort s]
    simp only [map_mul, map_pow, map_inv₀, map_add, map_sum, map_sub, hP0, hWeierstrassPImage, hPe]
  · rw [B₂, A₂, ← Finset.sum_coe_sort s'', ← e.sum_comp, ← Finset.sum_coe_sort s]
    simp only [map_mul, map_pow, map_inv₀, map_add, map_sum, hD0, hDerivWeierstrassPImage]

end ArithmeticResults
