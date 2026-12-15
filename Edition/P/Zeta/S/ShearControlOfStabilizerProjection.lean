/- Reading edition
Uses displacement under a renaming that translates an auxiliary variable to bound
stabilizer displacement and distance to the stabilizer projection by four times that
displacement.
-/

module
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.Auxiliary.C.CatZeroProjectionProperties
public import P.Zeta.F.FreshCoordinateCommutatorConstruction

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.TransferCertificate
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace

section AuxLemmas5

variable {X : Type} [MetricSpace X] [MulAction RenamingGroup X] [IsIsometricSMul RenamingGroup X]
  {Γ G : Type} [Fintype Γ] [AddCommGroup G] [Fintype G]

theorem stabilizer_dist_le_four_mul {I J : Finset CoordSlot} (hIJ : Disjoint I J) {T : SampleDomain → Γ}
    (hT : (SignedDigitExpansion.copySupport I).Is T) {A : SampleDomain → G} (hA : Uniform2 A) (hDependsA : DependsOn A (J : Set CoordSlot))
    {ι : Γ → G} (hι : Function.Injective ι) {ς : RenamingGroup} (hRenamingUnion2 : Renaming ς.1 (I ∪ J)) (hRenameAux : rename2 ς T = T)
    (hRenameA : rename2 ς A = fun ω => A ω + ι (T ω)) {u : X} (hu : SupportedOn I u) {δ : ℝ} (hδ : dist (ς • u) u ≤ δ)
    {g : RenamingGroup} (hg : rename2 g T = T) : dist (g • u) u ≤ 4 * δ := by
  obtain ⟨I₁, hIndexSet, hg₁⟩ := RenamingCommutators.exists_controlled_renaming_of_fix hT hg
  obtain ⟨e, I₂, hd, he⟩ := exists_involutive_swap_disjoint I₁ (I ∪ J)
  have hI₂ : Disjoint I₂ (I ∪ I₁) := Finset.disjoint_left.2 fun x hx h =>
    Finset.disjoint_left.1 hd hx (by simp only [Finset.mem_union] at h ⊢; tauto)
  have hDisjointITwo : Disjoint I I₂ := Finset.disjoint_left.2 fun x hx h =>
    Finset.disjoint_left.1 hd h (by simp [hx])
  have hDisjointJITwo : Disjoint J I₂ := Finset.disjoint_left.2 fun x hx h =>
    Finset.disjoint_left.1 hd h (by simp [hx])
  have heR := he.renaming
  have hFixed : e • u = u := hu e (I₁ ∪ I₂) heR.1 (Finset.disjoint_union_right.2 ⟨hIndexSet, hDisjointITwo⟩)
  have key := RenamingCommutators.controlled_renaming_dist_le_four_mul hIJ hDisjointITwo hDisjointJITwo hT hDependsA hι hRenamingUnion2 hRenameA hu hδ (hg₁.conj hIndexSet he hI₂)
  have e1 : dist ((e * g * e) • u) u = dist (g • u) u := by
    rw [mul_smul, mul_smul, hFixed]
    have h := dist_smul e (g • u) u
    rwa [hFixed] at h
  rw [← e1]
  exact key

theorem fixed_by_stabilizer_of_shear_fixed {I J : Finset CoordSlot} (hIJ : Disjoint I J) {T : SampleDomain → Γ}
    (hT : (SignedDigitExpansion.copySupport I).Is T) {A : SampleDomain → G} (hA : Uniform2 A) (hDependsA : DependsOn A (J : Set CoordSlot))
    {ι : Γ → G} (hι : Function.Injective ι) {ς : RenamingGroup} (hRenamingUnion2 : Renaming ς.1 (I ∪ J)) (hRenameAux : rename2 ς T = T)
    (hRenameA : rename2 ς A = fun ω => A ω + ι (T ω)) {u : X} (hu : SupportedOn I u) (h : ς • u = u) : Invariant2 T u := by
  intro g hg
  have h0 := stabilizer_dist_le_four_mul hIJ hT hA hDependsA hι hRenamingUnion2 hRenameAux hRenameA hu (δ := 0) (by simp [h]) hg
  exact dist_le_zero.mp (by simpa using h0)

end AuxLemmas5

section ControlledApprox

variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] [MulAction RenamingGroup X] [IsIsometricSMul RenamingGroup X]
  [SMulCommClass RenamingGroup ℝ≥0 X] {Γ G : Type} [Fintype Γ] [AddCommGroup G] [Fintype G]

theorem dist_stabilizer_proj_le_four_mul {I J : Finset CoordSlot} (hIJ : Disjoint I J) {T : SampleDomain → Γ}
    (hT : (SignedDigitExpansion.copySupport I).Is T) {A : SampleDomain → G} (hA : Uniform2 A) (hDependsA : DependsOn A (J : Set CoordSlot))
    {ι : Γ → G} (hι : Function.Injective ι) {ς : RenamingGroup} (hRenamingUnion2 : Renaming ς.1 (I ∪ J)) (hRenameAux : rename2 ς T = T)
    (hRenameA : rename2 ς A = fun ω => A ω + ι (T ω)) {u : X} (hu : SupportedOn I u) {δ : ℝ} (hδ : dist (ς • u) u ≤ δ) :
    dist u (stabilizerProj T u) ≤ 4 * δ := by
  let S : Subgroup RenamingGroup :=
    { carrier := {g | rename2 g T = T}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        funext ω
        exact (congrFun hb (a.1.symm ω)).trans (congrFun ha ω)
      one_mem' := by
        simp only [Set.mem_setOf_eq]
        funext ω
        rfl
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_setOf_eq] at ha ⊢
        funext ω
        have h := congrFun ha (a.1 ω)
        simp only [rename2, Function.comp_apply, Equiv.symm_apply_apply] at h
        exact h.symm }
  haveI : IsIsometricSMul S X := ⟨fun g => isometry_smul X (g : RenamingGroup)⟩
  obtain ⟨p, hp, hpu⟩ := CompleteCATZeroSpace.exists_fixedPoint_of_bounded_orbit (G := S) u (4 * δ) fun g =>
    stabilizer_dist_le_four_mul hIJ hT hA hDependsA hι hRenamingUnion2 hRenameAux hRenameA hu hδ g.2
  have hMemFixed : p ∈ {y : X | Invariant2 T y} := fun g hg => hp ⟨g, hg⟩
  have hc := stabilizer_fixed_closed_subcone (X := X) T
  calc dist u (stabilizerProj T u) ≤ dist u p := CompleteCATZeroSpace.dist_proj_le (hc.1.closed_convex_nonempty hc.2) u hMemFixed
    _ = dist p u := dist_comm _ _
    _ ≤ 4 * δ := hpu

end ControlledApprox

end ZetaTheory.TransferCertificate
