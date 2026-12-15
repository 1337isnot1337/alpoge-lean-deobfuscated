/- Reading edition
Expresses every top exterior form as a scalar multiple of a wedge of spanning vectors and
combines size estimates to obtain bounded presentation data.
-/

module
public import P.Vojta.T.TranscendenceCoordinatesOfVariety
public import P.Vojta.L.LocalDifferentialFrames

@[expose] public section

noncomputable section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry NumberField Module MvPolynomial ArithmeticCore.V.Vojta SmoothProjModel

private theorem bounded_mono35 {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : Bounded2 g P)
    (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem quot_of_size_mono {g g' : ℕ} {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (h : QuotOfSize2 g w x) (hg : g ≤ g') : QuotOfSize2 g' w x := by
  obtain ⟨a, b, ha, hb, hNonzero, hab⟩ := h
  exact ⟨a, b, bounded_mono35 ha hg, bounded_mono35 hb hg, hNonzero, hab⟩

private theorem alg_of_size_mono2 {g g' : ℕ} {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (h : AlgOfSize2 g w x) (hg : g ≤ g') : AlgOfSize2 g' w x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, bounded_mono35 hb hg, hz⟩

private theorem exists_bounded {σ : Type} (P : MvPolynomial σ ℤ) : ∃ g, Bounded2 g P := by
  refine ⟨P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs, by omega, ?_⟩
  calc ∑ a ∈ P.support, (P.coeff a).natAbs ≤ P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs :=
        Nat.le_add_left _ _
    _ ≤ 2 ^ (P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs) := Nat.lt_two_pow_self.le


private theorem exists_smul_wedge_of_span_eq_top {K Ω : Type*} [Field K] [AddCommGroup Ω] [Module K Ω]
    {n : ℕ} (v : Fin n → Ω) (hWitness : Submodule.span K (Set.range v) = ⊤) (ω : ⋀[K]^n Ω) :
    ∃ f : K, ω = f • exteriorPower.ιMulti K n v := by
  have hSpan := exteriorPower.ιMulti_family_span_of_span (n := n) K hWitness
  have hsub : Set.range (exteriorPower.ιMulti_family K n v) ⊆
      {exteriorPower.ιMulti K n v} := by
    rintro x ⟨s, rfl⟩
    rw [Set.mem_singleton_iff, exteriorPower.ιMulti_family]
    congr 1
    have auxiliaryBlockCompatibility := (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono.eq_id
    rw [auxiliaryBlockCompatibility]
    rfl
  have hmem : ω ∈ Submodule.span K {exteriorPower.ιMulti K n v} := by
    have := Submodule.span_mono (R := K) hsub
    rw [hSpan, top_le_iff] at this
    rw [this]
    exact Submodule.mem_top
  obtain ⟨f, hf⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨f, hf.symm⟩


theorem bounded_presentation_of_geometric_data : BoundedSchemeDataReduction := by
  intro hPD hCastEq _ hCP hAction k _ _ V D hD N ω
  obtain ⟨d⟩ := hPD k V D hD
  obtain ⟨T, hind, halg, hSpan⟩ := exists_transcendence_coords_spanning hCastEq V d.θ d.hCoordsGenerate
  obtain ⟨t, u, hu⟩ := exists_divisor_coordinates hCP hAction V D hD
  choose gb hgb using halg
  choose hEq10 hgu using fun l => exists_quot_of_size_of_adjoin_eq_top d.hCoordsGenerate (u l)
  choose f hf using fun i => exists_smul_wedge_of_span_eq_top _ hSpan (ω i)
  choose restrictToGenericFiber hgf using fun i => exists_quot_of_size_of_adjoin_eq_top d.hCoordsGenerate (f i)
  choose gp hgp using fun j => exists_bounded (d.g j)
  have abs_sum_le_of_nonarch {n : ℕ} (c : Fin n → ℕ) (i : Fin n) : c i ≤ ∑ j, c j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  refine ⟨(2 * V.M + 1) + d.r + N + t + ∑ b, gb b + ∑ l, hEq10 l + ∑ i, restrictToGenericFiber i + ∑ j, gp j, d, T,
    ⟨⟨?_, hind, fun b => alg_of_size_mono2 (hgb b) ?_, fun j => bounded_mono35 (hgp j) ?_⟩, ?_,
      ⟨t, ?_, u, fun l => quot_of_size_mono (hgu l) ?_, hu⟩,
      fun i => ⟨f i, quot_of_size_mono (hgf i) ?_, hf i⟩⟩⟩
  · change 2 * V.M + 1 + d.r ≤ _
    omega
  · have := abs_sum_le_of_nonarch gb b
    omega
  · have := abs_sum_le_of_nonarch gp j
    omega
  · omega
  · omega
  · have := abs_sum_le_of_nonarch hEq10 l
    omega
  · have := abs_sum_le_of_nonarch restrictToGenericFiber i
    omega

end ArithmeticCore.V.SchemeSetting2
