/- Reading edition
When multiplication by σ(α) maps one period lattice into another, constructs a
Galois-equivariant isogeny over the algebraic closure with finite kernel and an explicit
Vélu-type x-coordinate formula.
-/

module
public import P.Consequences.G.GaloisConjugateIsogenyUniformizationPart3
public import P.Consequences.I.IsogeniesPreserveAlgebraicPointsPart3
public import P.Consequences.C.ComplexEmbeddingsAreConjugatePart3
public import P.Consequences.W.WeierstrassTranslationSumPolynomialsPart3
public import P.Consequences.A.AlgebraicityOfPeriodMultipliersPart3

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve WeierstrassCurve.Affine

private lemma exists_lift_through_injective {A B C : Type} [AddGroup A] [AddGroup B] [AddGroup C]
    (f : A →+ C) (g : B →+ C) (hg : Function.Injective g) (h : ∀ a, f a ∈ g.range) :
    ∃ φ : A →+ B, ∀ a, g (φ a) = f a := by
  choose φ hφ using fun a ↦ AddMonoidHom.mem_range.1 (h a)
  refine ⟨{ toFun := φ, map_zero' := hg ?_, map_add' := fun a b ↦ hg ?_ }, hφ⟩
  · rw [hφ, map_zero, map_zero]
  · rw [hφ, map_add f, map_add g, hφ, hφ]

open Classical in
private lemma exists_point_map_eq_of_coords_mem_range {K : Type} [Field K] (f : K →+* ℂ)
    {W : WeierstrassCurve K} {V : WeierstrassCurve ℂ} (h : W.map f = V) {x y : ℂ}
    (hxy : V.toAffine.Nonsingular x y) (hx : x ∈ f.range) (hy : y ∈ f.range) :
    ∃ T, mapAffinePointTo f h T = .some x y hxy := by
  obtain ⟨a, rfl⟩ := RingHom.mem_range.1 hx
  obtain ⟨b, rfl⟩ := RingHom.mem_range.1 hy
  subst h
  obtain ⟨_, e⟩ := map_affine_point_to_some f rfl ((W.toAffine.map_nonsingular f.injective a b).1 hxy)
  exact ⟨_, e⟩

open Classical in
private lemma affineX_map_eq_weierstrassP {K : Type} [Field K] (f : K →+* ℂ)
    {W : WeierstrassCurve K} {V : WeierstrassCurve ℂ} (h : W.map f = V)
    (hF : WeierstrassPFiberDescription) {L : PeriodPair} (hL : IsCompatiblePeriodPair V L) {Q : W.toAffine.Point}
    {w : ℂ} (hw : w ∉ L.lattice) (hQ : mapAffinePointTo f h Q = weierstrassPoint V L w) :
    f (pointX Q) = uniformizationX V L w := by
  obtain ⟨hns, e⟩ := weierstrassPoint_exists_some hF hL hw
  rw [e] at hQ
  cases Q with
  | zero =>
    have h0 : mapAffinePointTo f h (0 : W.toAffine.Point) = 0 := map_zero _
    exact (Point.some_ne_zero _ (hQ.symm.trans h0)).elim
  | some x y hxy =>
    obtain ⟨_, e'⟩ := map_affine_point_to_some f h hxy
    exact (Point.some.inj (e'.symm.trans hQ)).1

open Classical in
private lemma exists_algebraic_torsion_preimage (hU : CompatiblePeriodPairExists) (hF : WeierstrassPFiberDescription)
    {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (h : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ)
    {L : PeriodPair} (hL : IsCompatiblePeriodPair (W.map σ) L) {n : ℕ} (hn : 0 < n) {t : ℂ}
    (ht : (n : ℂ) * t ∈ L.lattice) : ∃ T, mapAffinePointTo ι h T = weierstrassPoint _ L t := by
  by_cases hMemLattice4 : t ∈ L.lattice
  · exact ⟨0, (map_zero _).trans ((weierstrassPoint_eq_zero_iff hF hL t).2 hMemLattice4).symm⟩
  obtain ⟨hns, e⟩ := weierstrassPoint_exists_some hF hL hMemLattice4
  rw [← nsmul_eq_mul] at ht
  have hNsmulZero : n • weierstrassPoint (W.map σ) L t = 0 :=
    (map_nsmul (weierstrassUniformizationHom hF hL) n t).symm.trans ((weierstrassPoint_eq_zero_iff hF hL _).2 ht)
  rw [e] at hNsmulZero ⊢
  obtain ⟨hx, hy⟩ := torsion_coords_algebraic_over_rat hU hF W σ hΔ hn hns hNsmulZero
  exact exists_point_map_eq_of_coords_mem_range ι h hns (mem_range_of_is_algebraic_rat ι hx)
    (mem_range_of_is_algebraic_rat ι hy)

open Classical in
private lemma embed_galois_action_comm {F : Type} [Field F] (W : WeierstrassCurve F)
    (σ : F →+* ℂ) (ι : AlgebraicClosure F →+* ℂ)
    (h : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ) (τ : ℂ ≃+* ℂ)
    (hτ : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ) (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (hg : ∀ x, τ (ι x) = ι (g x)) (P : GeometricPoints W) :
    mapAffinePointTo ι h (galoisAction W g P) = mapAffinePointTo (τ : ℂ →+* ℂ) hτ (mapAffinePointTo ι h P) := by
  cases P with
  | zero =>
    change mapAffinePointTo ι h (galoisAction W g 0) = mapAffinePointTo (τ : ℂ →+* ℂ) hτ (mapAffinePointTo ι h 0)
    simp only [map_zero]
  | some x y hxy =>
    obtain ⟨hQ, hMapSome⟩ : ∃ hQ, galoisAction W g (.some x y hxy) = .some (g x) (g y) hQ :=
      ⟨_, Point.map_some _ hxy⟩
    obtain ⟨h₁, e₁⟩ := map_affine_point_to_some ι h hxy
    obtain ⟨h₂, e₂⟩ := map_affine_point_to_some (τ : ℂ →+* ℂ) hτ h₁
    obtain ⟨h₃, e₃⟩ := map_affine_point_to_some ι h hQ
    rw [hMapSome, e₁, e₂, e₃]
    simp only [RingEquiv.coe_toRingHom, hg]

open Classical in
theorem exists_velu_isogeny_of_lattice_mul (hU : CompatiblePeriodPairExists) (hF : WeierstrassPFiberDescription) {F : Type}
    [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (hΔ₁ : W₁.Δ ≠ 0)
    (σ : F →+* ℂ) {L₁ L₂ : PeriodPair} (hL₁ : IsCompatiblePeriodPair (W₁.map σ) L₁)
    (hL₂ : IsCompatiblePeriodPair (W₂.map σ) L₂) {α : F} (hα : α ≠ 0)
    (hmul : ∀ ω ∈ L₁.lattice, σ α * ω ∈ L₂.lattice) :
    ∃ (φ : GeometricPoints W₁ →+ GeometricPoints W₂) (S : Finset (GeometricPoints W₁)),
      (∀ T, T ∈ S ↔ T ≠ 0 ∧ φ T = 0) ∧
      (∀ g P, φ (galoisAction W₁ g P) = galoisAction W₂ g (φ P)) ∧
      ∀ P, φ P ≠ 0 → (∀ T ∈ S, pointX P ≠ pointX T) ∧
        pointX (φ P) = (algebraMap F (AlgebraicClosure F) α)⁻¹ ^ 2 *
          (pointX P + algebraMap F (AlgebraicClosure F) W₁.b₂ / 12 +
            ∑ T ∈ S, (pointX (P + T) - pointX T)) -
          algebraMap F (AlgebraicClosure F) W₂.b₂ / 12 := by
  obtain ⟨ι, hι⟩ : ∃ ι : AlgebraicClosure F →+* ℂ, ι.comp (algebraMap F _) = σ := by
    let : Algebra F ℂ := σ.toAlgebra
    exact ⟨_, (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).comp_algebraMap⟩
  have hIotaAlgebraMap : ∀ a, ι (algebraMap F _ a) = σ a := fun a ↦ RingHom.congr_fun hι a
  have hW : ∀ W : WeierstrassCurve F, (W.baseChange (AlgebraicClosure F)).map ι = W.map σ :=
    fun W ↦ by rw [WeierstrassCurve.baseChange, map_map, hι]
  have h₁ := hW W₁
  have h₂ := hW W₂
  have hInjOne := map_affine_point_to_injective ι h₁
  have hInjTwo := map_affine_point_to_injective ι h₂
  obtain ⟨Ψ, hΨ⟩ := exists_weierstrass_point_hom_of_mul hF hL₁ hL₂ hmul
  have hβ : IsAlgebraic ℚ (σ α) := (Algebra.IsAlgebraic.isAlgebraic α).algHom σ.toRatAlgHom
  obtain ⟨φ, hφ⟩ := exists_lift_through_injective (Ψ.comp (mapAffinePointTo ι h₁)) (mapAffinePointTo ι h₂) hInjTwo
    (isogeny_maps_algebraic_points hU hF W₁ W₂ hΔ₁ σ ι h₁ h₂ hL₁ hL₂ hβ hmul hΨ)
  simp only [AddMonoidHom.comp_apply] at hφ
  have hSigmaAlphaNe : σ α ≠ 0 := (map_ne_zero σ).2 hα
  obtain ⟨L', hL', -, -, -⟩ := exists_rescaled_period_pair L₂ hSigmaAlphaNe
  have hle : L₁.lattice ≤ L'.lattice := fun ω hω ↦ (hL' ω).2 (hmul ω hω)
  obtain ⟨s, hs⟩ := exists_nonzero_lattice_coset_reps hle
  obtain ⟨n, hn, hnSpec⟩ := exists_pos_mul_mem_of_lattice_le hle
  have hKernelIff : ∀ P z, mapAffinePointTo ι h₁ P = weierstrassPoint _ L₁ z → (φ P = 0 ↔ z ∈ L'.lattice) := by
    intro P z hz
    rw [← map_eq_zero_iff _ hInjTwo, hφ, hz, hΨ, weierstrassPoint_eq_zero_iff hF hL₂, hL']
  have hPeriodic : ∀ z t, z - t ∈ L₁.lattice →
      weierstrassPoint (W₁.map σ) L₁ z = weierstrassPoint _ L₁ t := by
    intro z t h
    have e := weierstrass_point_add hF hL₁ (z - t) t
    rwa [sub_add_cancel, (weierstrassPoint_eq_zero_iff hF hL₁ _).2 h, zero_add] at e
  have : Nonempty (GeometricPoints W₁) := ⟨0⟩
  choose! T hT using fun t (ht : t ∈ s) ↦
    exists_algebraic_torsion_preimage hU hF W₁ hΔ₁ σ ι h₁ hL₁ hn (hnSpec t (hs.2.1 t ht).1)
  have hInjOn : Set.InjOn T s := by
    intro t ht t' ht' e
    apply hs.2.2.1 t ht t' ht'
    have e₂ : weierstrassPoint (W₁.map σ) L₁ t = weierstrassPoint _ L₁ t' := by
      rw [← hT t ht, ← hT t' ht', e]
    rw [← weierstrassPoint_eq_zero_iff hF hL₁]
    have e₃ := weierstrass_point_add hF hL₁ (t - t') t'
    rw [sub_add_cancel, e₂] at e₃
    exact add_right_cancel (e₃.symm.trans (zero_add _).symm)
  have hS : ∀ Q, Q ∈ s.image T ↔ Q ≠ 0 ∧ φ Q = 0 := by
    intro Q
    constructor
    · intro hQ
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hQ
      refine ⟨fun h0 ↦ (hs.2.1 t ht).2 ?_, (hKernelIff _ t (hT t ht)).2 (hs.2.1 t ht).1⟩
      rw [← weierstrassPoint_eq_zero_iff hF hL₁, ← hT t ht, h0, map_zero]
    · rintro ⟨h0, hQSpec⟩
      obtain ⟨z, hz⟩ := weierstrassPoint_surjective hF hL₁ (mapAffinePointTo ι h₁ Q)
      have hNotMem91 := (hKernelIff Q z hz.symm).1 hQSpec
      rcases hs.2.2.2 z hNotMem91 with hz₁ | ⟨t, ht, hzt⟩
      · exact absurd (hInjOne (by rw [← hz, (weierstrassPoint_eq_zero_iff hF hL₁ z).2 hz₁, map_zero]))
          h0
      · exact Finset.mem_image.2 ⟨t, ht, hInjOne (by rw [hT t ht, ← hz, hPeriodic z t hzt])⟩
  have hNegMem : ∀ Q ∈ s.image T, -Q ∈ s.image T := by
    intro Q hQ
    rw [hS] at hQ ⊢
    exact ⟨neg_ne_zero.2 hQ.1, by rw [map_neg, hQ.2, neg_zero]⟩
  refine ⟨φ, s.image T, hS, ?_, ?_⟩
  ·
    intro g P
    have : CharZero (AlgebraicClosure F) := ι.charZero
    have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
    obtain ⟨τ, hτ⟩ := complex_embeddings_conjugate ι (ι.comp (g : AlgebraicClosure F →+* _))
    have hTauFixSigma : ∀ a, τ (σ a) = σ a := fun a ↦ by
      rw [← hIotaAlgebraMap, hτ, RingHom.comp_apply]
      exact congrArg ι (g.commutes a)
    have hMapTauFix : ∀ W : WeierstrassCurve F, (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := fun W ↦ by
      rw [map_map]
      congr 1
      ext a
      simp [hTauFixSigma]
    have hPsiWp : ∀ z, Ψ (weierstrassPoint _ L₁ z) = weierstrassPoint _ L₂ (τ (σ α) * z) := by
      rw [hTauFixSigma]
      exact hΨ
    have key := isogeny_commutes_with_conj hF τ (hMapTauFix W₁) (hMapTauFix W₂) hL₁ hL₂ hmul hΨ hPsiWp
    have hg : ∀ x, τ (ι x) = ι (g x) := fun x ↦ hτ x
    apply hInjTwo
    rw [hφ, embed_galois_action_comm W₁ σ ι h₁ τ (hMapTauFix W₁) g hg, ← key, ← hφ,
      embed_galois_action_comm W₂ σ ι h₂ τ (hMapTauFix W₂) g hg]
  ·
    intro P hP
    obtain ⟨z, hz⟩ := weierstrassPoint_surjective hF hL₁ (mapAffinePointTo ι h₁ P)
    have hNotMem91 : z ∉ L'.lattice := fun h ↦ hP ((hKernelIff P z hz.symm).2 h)
    have hz₁ : z ∉ L₁.lattice := fun h ↦ hNotMem91 (hle h)
    have hxP := affineX_map_eq_weierstrassP ι h₁ hF hL₁ hz₁ hz.symm
    have hXCoord : ∀ t ∈ s, ι (pointX (T t)) = uniformizationX (W₁.map σ) L₁ t := fun t ht ↦
      affineX_map_eq_weierstrassP ι h₁ hF hL₁ (hs.2.1 t ht).2 (hT t ht)
    have hzt : ∀ t ∈ s, z - t ∉ L₁.lattice := fun t ht h ↦
      hNotMem91 (by simpa using add_mem (hle h) (hs.2.1 t ht).1)
    have hMapSubPoint : ∀ t ∈ s, ι (pointX (P - T t)) = uniformizationX (W₁.map σ) L₁ (z - t) := by
      intro t ht
      refine affineX_map_eq_weierstrassP ι h₁ hF hL₁ (hzt t ht) ?_
      rw [map_sub, hT t ht, ← hz, sub_eq_iff_eq_add, ← weierstrass_point_add hF hL₁, sub_add_cancel]
    refine ⟨fun Q hQ hx ↦ ?_, ?_⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hQ
      have e : L₁.weierstrassP z = L₁.weierstrassP t := by
        have e' := congrArg ι hx
        rw [hxP, hXCoord t ht, uniformizationX, uniformizationX] at e'
        exact sub_left_injective e'
      rcases (hF L₁).2 z hz₁ t (hs.2.1 t ht).2 e with h | h
      · exact hNotMem91 (by simpa using add_mem (hle h) (hs.2.1 t ht).1)
      · exact hNotMem91 (by simpa using sub_mem (hle h) (hs.2.1 t ht).1)
    · apply ι.injective
      have hNotMem : σ α * z ∉ L₂.lattice := fun h ↦ hNotMem91 ((hL' z).2 h)
      have hx₂ : ι (pointX (φ P)) = uniformizationX (W₂.map σ) L₂ (σ α * z) :=
        affineX_map_eq_weierstrassP ι h₂ hF hL₂ hNotMem (by rw [hφ, ← hz, hΨ])
      have hsym : ∑ Q ∈ s.image T, pointX (P + Q) = ∑ Q ∈ s.image T, pointX (P - Q) :=
        Finset.sum_nbij' (fun Q ↦ -Q) (fun Q ↦ -Q) hNegMem hNegMem (fun Q _ ↦ neg_neg Q)
          (fun Q _ ↦ neg_neg Q) (fun Q _ ↦ by rw [sub_neg_eq_add])
      have hsum : ∑ t ∈ s, (ι (pointX (P - T t)) - ι (pointX (T t))) =
          ∑ t ∈ s, (L₁.weierstrassP (z - t) - L₁.weierstrassP t) :=
        Finset.sum_congr rfl fun t ht ↦ by rw [hMapSubPoint t ht, hXCoord t ht, uniformizationX, uniformizationX]; ring
      rw [Finset.sum_sub_distrib, hsym, ← Finset.sum_sub_distrib, Finset.sum_image hInjOn, hx₂]
      simp only [map_sub, map_mul, map_pow, map_inv₀, map_add, map_div₀, map_sum, map_ofNat, hIotaAlgebraMap,
        hxP, hsum]
      obtain ⟨hMapEq, -⟩ := scaled_wp_and_deriv_coset_sums hSigmaAlphaNe hL' hs z
      rw [uniformizationX, uniformizationX, hMapEq, map_b₂, map_b₂]
      ring

end ArithmeticResults
