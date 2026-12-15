/- Reading edition
Uses projections onto closed convex sets to compare norms, defines finite stabiliser
subgroups of renamings, and shows projections onto fixed points preserve membership in
invariant convex sets and polar inequalities.
-/

module

public import P.PrimeCoordinates.I.IndependenceAndDeterminacy

@[expose] public section

open Filter Topology

open scoped NNReal

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates.EquivariantIndependence

open MetricCone CompleteCATZeroSpace

section Cone

variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {𝒦 : Set X}

theorem norm_proj_le (h : IsBoxCone 𝒦) (hc : IsClosed 𝒦) {z z' : X} (e : ∀ u ∈ 𝒦, pairing2 z u ≤ pairing2 z' u) :
    norm2 (proj 𝒦 z) ≤ norm2 (proj 𝒦 z') := by
  obtain ⟨hp, h₁, -⟩ := subcone_projection_estimates h hc z
  obtain ⟨-, -, h₂', -⟩ := subcone_projection_estimates h hc z'
  nlinarith [e _ hp, h₂' _ hp, normOf_nonneg (proj 𝒦 z'),
    (le_abs_self _).trans (abs_inner_le_norm_mul_norm (proj 𝒦 z') (proj 𝒦 z))]

theorem proj_eq_of_gram_bounds (h : IsBoxCone 𝒦) (hc : IsClosed 𝒦) {z u : X} (hu : u ∈ 𝒦)
    (e : ∀ v ∈ 𝒦, pairing2 z v ≤ pairing2 u v) (e' : norm2 u ^ 2 ≤ pairing2 z u) : proj 𝒦 z = u := by
  obtain ⟨hp, h₁, h₂, -⟩ := subcone_projection_estimates h hc z
  have hsq : dist (proj 𝒦 z) u ^ 2 ≤ 0 := by
    rw [dist_sq_eq_norm_sq_sub_inner]; linarith [e _ hp, h₂ u hu, inner_comm (proj 𝒦 z) u]
  exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := proj 𝒦 z) (y := u)])

theorem norm_sq_eq_proj_sq_add_dist_sq (h : IsBoxCone 𝒦) (hc : IsClosed 𝒦) (z : X) :
    norm2 z ^ 2 = norm2 (proj 𝒦 z) ^ 2 + dist z (proj 𝒦 z) ^ 2 := by
  rw [dist_sq_eq_norm_sq_sub_inner]; linarith [(subcone_projection_estimates h hc z).2.1]

end Cone

section Hull

variable {X : Type} [MulAction RenamingGroup X] [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] [IsIsometricSMul RenamingGroup X]
  [SMulCommClass RenamingGroup ℝ≥0 X] {Δ : Type}

def finiteStabilizer (Z : SampleDomain → Δ) (J : Finset CoordSlot) : Subgroup RenamingGroup :=
  diagonal_equalizer_stable (Setoid.ker Z) ⊓ (renamingSubgroup J).subgroupOf (finiteRenamingGroup CoordSlot)

theorem mem_finiteStabilizer_iff {Z : SampleDomain → Δ} {J : Finset CoordSlot} {g : RenamingGroup} :
    g ∈ finiteStabilizer Z J ↔ rename2 g Z = Z ∧ Renaming g.1 J := by
  rw [finiteStabilizer, Subgroup.mem_inf, Subgroup.mem_subgroupOf, ← rename_eq_self_iff]; rfl

theorem finite_finiteStabilizer (Z : SampleDomain → Δ) (J : Finset CoordSlot) : Finite (finiteStabilizer Z J) := by
  have := finite_renamingSubgroup J
  exact Finite.of_injective (fun g : finiteStabilizer Z J => (⟨g.1.1, (mem_finiteStabilizer_iff.1 g.2).2⟩ : renamingSubgroup J))
    fun a b e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))

private def stabilizerDisjointRenaming (Z : SampleDomain → Δ) (I₀ : Finset CoordSlot) : Subgroup RenamingGroup where
  carrier := {g | ∃ J : Finset CoordSlot, rename2 g Z = Z ∧ Renaming g.1 J ∧ Disjoint J I₀}
  mul_mem' := fun {g h} ⟨J, hGSpec18, hSupport30, hgd⟩ ⟨J', hh2, hSupportRight, hDisjointRight⟩ =>
    ⟨J ∪ J', show rename2 g (rename2 h Z) = Z by rw [hh2, hGSpec18],
      (hSupport30.mono Finset.subset_union_left).mul (hSupportRight.mono Finset.subset_union_right),
      Finset.disjoint_union_left.2 ⟨hgd, hDisjointRight⟩⟩
  one_mem' := ⟨∅, rfl, Renaming.one2 ∅, Finset.disjoint_empty_left _⟩
  inv_mem' := fun {g} ⟨J, hGSpec18, hSupport30, hgd⟩ => ⟨J,
    (congrArg (rename2 g⁻¹) hGSpec18).symm.trans (congrArg (rename2 · Z) (inv_mul_cancel g)), hSupport30.inv2, hgd⟩

private theorem proj_fixedPoints_mem_of_orbit_mem (H : Subgroup RenamingGroup) {C : Set X} (hC : ClosedConvexSet C) {u : X}
    (hu : ∀ h ∈ H, h • u ∈ C) : proj {y : X | ∀ h ∈ H, h • y = y} u ∈ C := by
  set F := {y : X | ∀ h ∈ H, h • y = y}
  set D := {z : X | ∀ h ∈ H, h • z ∈ C}
  have hF : ClosedConvexSet F := (fixed_set_closed_subcone (H : Set RenamingGroup)).1.closed_convex_nonempty (fixed_set_closed_subcone (H : Set RenamingGroup)).2
  have hD : ClosedConvexSet D := by
    refine ⟨?_, fun x hx y hy t ht h hH => ?_, ⟨u, hu⟩⟩
    · simp only [D, Set.ofPred_forall]; exact isClosed_iInter fun h => isClosed_iInter fun _ =>
        hC.closed.preimage (isometry_smul X h).continuous
    · rw [smul_geodesic h x y ht]; exact hC.convex _ (hx h hH) _ (hy h hH) t ht
  have hfix : proj D (proj F u) ∈ F := fun h hH => by
    rw [isometry_proj (isometry_smul X h) hD, show (fun z => h • z) '' D = D from Set.ext fun z =>
      ⟨fun ⟨w, hw, e⟩ k hk => e ▸ (smul_smul k h w).symm ▸ hw _ (H.mul_mem hk hH),
        fun hz => ⟨h⁻¹ • z, fun k hk => (smul_smul k h⁻¹ z) ▸ hz _ (H.mul_mem hk (H.inv_mem hH)),
          smul_inv_smul h z⟩⟩, (proj_mem hF u) h hH]
  rw [← eq_proj_of_dist_le hF hfix
    (by simpa [proj_eq_self hD hu] using (lipschitz_proj hD).dist_le_mul u (proj F u))]
  simpa using proj_mem hD (proj F u) 1 H.one_mem

theorem stabilizerProj_mem_of_orbit_subset {I I₀ : Finset CoordSlot} (hd : Disjoint I I₀) {Z : SampleDomain → Δ}
    (hDataZ : DependsOn Z (I : Set CoordSlot)) {y : X} (hy : SupportedOn I y) {A : Set X} (hA : ClosedConvexSet A)
    (h : ∀ (g : RenamingGroup) (J : Finset CoordSlot), rename2 g Z = Z → Renaming g.1 J → Disjoint J I₀ → g • y ∈ A) :
    stabilizerProj Z y ∈ A := by
  rw [← restricted_stabilizer_proj_eq hd hDataZ hy]
  convert proj_fixedPoints_mem_of_orbit_mem (stabilizerDisjointRenaming Z I₀) hA fun g ⟨J, hGSpec18, hSupport30, hgd⟩ => h g J hGSpec18 hSupport30 hgd using 2
  exact Set.ext fun z => ⟨fun hz g ⟨J, hGSpec18, hSupport30, hgd⟩ => hz g J hGSpec18 hSupport30 hgd,
    fun hz g J hGSpec18 hSupport30 hgd => hz g ⟨J, hGSpec18, hSupport30, hgd⟩⟩

end Hull

variable {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense] {Γ Δ : Type} {I I' : Finset CoordSlot}

theorem dist_box_left_of_disjoint_steps {x y y' : W.M.F} (hN : InFixedPolar x) (hx : SupportedOn I x) (hy : StepsDisjointGenerated W I y)
    (hy' : StepsDisjointGenerated W I y') : dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' :=
  (dist_box_and_assoc_of_adapted (B := ⟨1, I⟩) hN (by simpa [SignedDigitExpansion.On2] using hx) (by simpa [SignedDigitExpansion.IsAdapted] using hy)
    (by simpa [SignedDigitExpansion.IsAdapted] using hy')).1

theorem closed_convex_box_gram_superlevel {x y : W.M.F} (hN : InFixedPolar x) (hx : SupportedOn I x) (hy : StepsDisjointGenerated W I y)
    (u : W.M.F) : ClosedConvexSet {w | StepsDisjointGenerated W I w ∧ pairing2 (x ⊞₂ y) u ≤ pairing2 (x ⊞₂ w) u} := by
  have hK := (steps_disjoint_generated_closed_cone (W := W) I).1.closed_convex_nonempty (steps_disjoint_generated_closed_cone I).2
  refine ⟨(steps_disjoint_generated_closed_cone I).2.inter (isClosed_le continuous_const (continuous_inner2.comp
    ((continuous_box.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const))),
    fun w hw w' hw' t ht => ?_, ⟨y, hy, le_rfl⟩⟩
  have hg := hK.convex w hw.1 w' hw'.1 t ht
  refine ⟨hg, ?_⟩
  have e : x ⊞₂ interp w w' t = interp (x ⊞₂ w) (x ⊞₂ w') t := eq_geodesic_of_dist_le ht
    (by rw [dist_box_left_of_disjoint_steps hN hx hw.1 hg, dist_box_left_of_disjoint_steps hN hx hw.1 hw'.1, dist_left_geodesic w w' ht])
    (by rw [dist_box_left_of_disjoint_steps hN hx hg hw'.1, dist_box_left_of_disjoint_steps hN hx hw.1 hw'.1, dist_geodesic_right w w' ht])
  have := geodesic_concave_inner u (x ⊞₂ w) (x ⊞₂ w') t ht
  rw [inner_comm u (x ⊞₂ w), inner_comm u (x ⊞₂ w'), inner_comm u] at this; rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hw.2 (sub_nonneg.2 ht.2),
    mul_le_mul_of_nonneg_left hw'.2 ht.1]

theorem gram_box_le_stabilizerProj (hd : Disjoint I I') {Z' : SampleDomain → Δ} (hZ' : DependsOn Z' (I' : Set CoordSlot))
    {x y u : W.M.F} (hN : InFixedPolar x) (hx : SupportedOn I x) (hy : SupportedOn I' y)
    (hu : ∀ (g : RenamingGroup) (J : Finset CoordSlot), rename2 g Z' = Z' → Renaming g.1 J → Disjoint J I →
      g • u = u) :
    pairing2 (x ⊞₂ y) u ≤ pairing2 (x ⊞₂ stabilizerProj Z' y) u := by
  have hy' : StepsDisjointGenerated W I y := hy.agreeOff hd
  refine (stabilizerProj_mem_of_orbit_subset hd.symm hZ' hy (closed_convex_box_gram_superlevel hN hx hy' u) fun g J hg hIndexJ hJI =>
    ⟨hy'.g hIndexJ hJI.symm, le_of_eq ?_⟩).2
  conv_rhs => rw [← hx g J hIndexJ hJI.symm, ← hu g J hg hIndexJ hJI, ← smul_box2, inner_smul_smul2]

theorem supportProj_box_eq_box_fixedProj (hd : Disjoint I I') {x y : W.M.F} (hN : InFixedPolar x) (hx : SupportedOn I x)
    (hy : SupportedOn I' y) : supportProj I (x ⊞₂ y) = x ⊞₂ fixedProj y := by
  obtain ⟨hp, hyp, -⟩ := subcone_projection_estimates (globally_fixed_closed_subcone (X := W.M.F)).1 globally_fixed_closed_subcone.2 y
  have hp' : SupportedOn ∅ (fixedProj y) := fun g _ _ _ => hp g
  have h0 := gram_eq_zero_of_disjoint_support (Finset.disjoint_empty_right I) hN hx hp'
  refine proj_eq_of_gram_bounds (supported_on_closed_subcone I).1 (supported_on_closed_subcone I).2
    ((supported_on_closed_subcone I).1.box _ hx _ fun g J hIndexJ _ => hp g) (fun v hv => ?_) ?_
  · simpa [stabilizer_proj_const] using gram_box_le_stabilizerProj (Z' := fun _ : SampleDomain => ()) hd (fun _ _ _ => rfl) hN hx hy
      fun g J _ hIndexJ hJI => hv g J hIndexJ hJI.symm
  · have := inner_box_left_of_compatible (x ⊞₂ fixedProj y) x y; have := inner_box_left_of_compatible x x (fixedProj y); have := inner_box_left_of_compatible y x (fixedProj y)
    rw [normOf_box_sq, h0, inner_comm (x ⊞₂ fixedProj y) x, inner_comm (x ⊞₂ fixedProj y) y,
      inner_comm (x ⊞₂ y)] at *
    rw [inner_self, h0] at *
    linarith [gram_eq_zero_of_disjoint_support hd hN hx hy, inner_comm y x, show pairing2 y (fixedProj y) = norm2 (fixedProj y) ^ 2 from hyp]

end AuxiliaryTheory.PrimeCoordinates.EquivariantIndependence
