/- Reading edition
Transports nonzero lattice coset representatives under a complex field endomorphism while
preserving the corresponding Weierstrass points and transformed ℘ values.
-/

module
public import P.Consequences.I.IntermediateLatticeIsPeriodLatticePart3
public import P.Consequences.W.WeierstrassUniformizationHomPart3
public import P.Consequences.A.AffinePointMapAddMonoidHomPart3

@[expose] public section

namespace ArithmeticResults

private theorem weierstrass_p_eq_of_point_map (hF : WeierstrassPFiberDescription) (τ : ℂ →+* ℂ)
    {W : WeierstrassCurve ℂ} {L L₁ : PeriodPair} (hL : IsCompatiblePeriodPair W L)
    (hL₁ : IsCompatiblePeriodPair (W.map τ) L₁) {t u : ℂ} (ht : t ∉ L.lattice) (hu : u ∉ L₁.lattice)
    (h : weierstrassPoint (W.map τ) L₁ u = mapAffinePoint τ (weierstrassPoint W L t)) :
    L₁.weierstrassP u = τ (L.weierstrassP t) := by
  obtain ⟨h₁, e₁⟩ := weierstrassPoint_exists_some hF hL ht
  obtain ⟨h₂, e₂⟩ := weierstrassPoint_exists_some hF hL₁ hu
  rw [e₁, e₂] at h
  simp only [mapAffinePoint] at h
  injection h with hx
  simp only [uniformizationX, map_sub, map_div₀, WeierstrassCurve.map_b₂, map_ofNat] at hx
  linear_combination hx

theorem exists_mapped_coset_representatives (hF : WeierstrassPFiberDescription) (τ : ℂ →+* ℂ)
    {W : WeierstrassCurve ℂ} {L L₁ L' : PeriodPair} {s : Finset ℂ} (hL : IsCompatiblePeriodPair W L)
    (hL₁ : IsCompatiblePeriodPair (W.map τ) L₁) (hs : NonzeroLatticeCosetRepresentatives L L' s) :
    ∃ (L'' : PeriodPair) (s'' : Finset ℂ), NonzeroLatticeCosetRepresentatives L₁ L'' s'' ∧
      ∃ e : s ≃ s'', ∀ t : s, L₁.weierstrassP (e t) = τ (L.weierstrassP t) ∧
        weierstrassPoint (W.map τ) L₁ (e t) = mapAffinePoint τ (weierstrassPoint W L t) := by
  obtain ⟨hLLe2, hsMem2, hsInj, hSSpec9⟩ := hs
  obtain ⟨n, hn, hMulAux8⟩ := exists_pos_mul_mem_of_lattice_le hLLe2
  let P := weierstrassUniformizationHom hF hL
  let P₁ := weierstrassUniformizationHom hF hL₁
  let Φ : W.toAffine.Point →+ (W.map τ).toAffine.Point := mapAffinePointHom τ
  have hP0 : ∀ z, P z = 0 ↔ z ∈ L.lattice := weierstrassPoint_eq_zero_iff hF hL
  have hP1NeZero : ∀ z, P₁ z = 0 ↔ z ∈ L₁.lattice := weierstrassPoint_eq_zero_iff hF hL₁
  have hΦ : Function.Injective Φ := mapAffinePoint_injective τ
  let M : AddSubgroup ℂ := ((L'.lattice.toAddSubgroup.map P).map Φ).comap P₁
  have hMemM2 : ∀ z, z ∈ M ↔ ∃ y ∈ L'.lattice, Φ (P y) = P₁ z := by
    intro z
    simp only [M, AddSubgroup.mem_comap, AddSubgroup.mem_map, Submodule.mem_toAddSubgroup]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, h⟩
      exact ⟨y, hy, h⟩
    · rintro ⟨y, hy, h⟩
      exact ⟨_, ⟨y, hy, rfl⟩, h⟩
  have hLocAux : ∀ x ∈ L₁.lattice, x ∈ M := fun x hx =>
    (hMemM2 x).2 ⟨0, zero_mem _, by rw [map_zero, map_zero, (hP1NeZero x).2 hx]⟩
  have hM : ∀ x ∈ M, (n : ℂ) * x ∈ L₁.lattice := by
    intro x hx
    obtain ⟨y, hy, h⟩ := (hMemM2 x).1 hx
    rw [← hP1NeZero, ← nsmul_eq_mul, map_nsmul, ← h, ← map_nsmul, ← map_nsmul, nsmul_eq_mul,
      (hP0 _).2 (hMulAux8 y hy), map_zero]
  obtain ⟨L'', hCompression⟩ := exists_periodPair_of_intermediate_subgroup L₁ M hn hLocAux hM
  choose e he using fun t : ℂ =>
    weierstrassPoint_surjective hF hL₁ (mapAffinePoint τ (weierstrassPoint W L t))
  have heBound2 : ∀ t, P₁ (e t) = Φ (P t) := he
  have hAux : ∀ t t', P₁ (e t) = P₁ (e t') → t - t' ∈ L.lattice := by
    intro t t' h
    rw [heBound2, heBound2] at h
    rw [← hP0, map_sub, hΦ h, sub_self]
  have hnot : ∀ t ∈ s, e t ∉ L₁.lattice := by
    intro t ht h
    apply (hsMem2 t ht).2
    rw [← hP0]
    apply hΦ
    rw [map_zero, ← heBound2, (hP1NeZero _).2 h]
  have heInj : ∀ t ∈ s, ∀ t' ∈ s, e t = e t' → t = t' := fun t ht t' ht' h =>
    hsInj t ht t' ht' (hAux t t' (by rw [h]))
  refine ⟨L'', s.image e, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun x hx => (hCompression x).2 (hLocAux x hx)
  · simp only [Finset.mem_image]
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨(hCompression _).2 ((hMemM2 _).2 ⟨t, (hsMem2 t ht).1, (heBound2 t).symm⟩), hnot t ht⟩
  · simp only [Finset.mem_image]
    rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ h
    rw [hsInj t ht t' ht' (hAux t t' ?_)]
    rw [← sub_eq_zero, ← map_sub, (hP1NeZero _).2 h]
  · intro z hz
    obtain ⟨y, hy, h⟩ := (hMemM2 z).1 ((hCompression z).1 hz)
    rcases hSSpec9 y hy with hyL | ⟨t, ht, hDenom2⟩
    · left
      rw [← hP1NeZero, ← h, (hP0 y).2 hyL, map_zero]
    · right
      refine ⟨e t, Finset.mem_image_of_mem e ht, ?_⟩
      rw [← hP1NeZero, map_sub, ← h, heBound2, ← map_sub, ← map_sub, (hP0 _).2 hDenom2, map_zero]
  · refine ⟨Equiv.ofBijective (fun t : s => ⟨e t, Finset.mem_image_of_mem e t.2⟩) ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨t, ht⟩ ⟨t', ht'⟩ h
      exact Subtype.ext (heInj t ht t' ht' (congrArg Subtype.val h))
    · rintro ⟨_, h⟩
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h
      exact ⟨⟨t, ht⟩, rfl⟩
    · rintro ⟨t, ht⟩
      exact ⟨weierstrass_p_eq_of_point_map hF τ hL hL₁ (hsMem2 t ht).2 (hnot t ht) (he t),
        he t⟩

end ArithmeticResults
