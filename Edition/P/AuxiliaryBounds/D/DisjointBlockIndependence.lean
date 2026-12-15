/- Reading edition
Shows variables determined by disjoint blocks of an independent family are independent,
with locality, renamed dependence on unions of index sets, and disjointness of unions
under pairwise disjoint indices.
-/

module
public import P.AuxiliaryBounds.S.SphereCapRectangleAndRowUpdates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.DisjointBlockIndependence
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

theorem loc_of_determinedBy_finset {ν : Type} {G : ν → Type} {X : ∀ γ, SampleDomain → G γ} (hX : Loc fun o γ => X γ o)
    {Γ : Type} {Z : SampleDomain → Γ} (S : Finset ν) (hDataZ : determinedBy Z (fun o (γ : S) => X γ o)) : Loc Z := by
  obtain ⟨J, hIndexJ⟩ := hX
  exact ⟨J, fun ω ω' h => hDataZ ω ω' (funext fun γ => congrFun (hIndexJ h) γ.1)⟩

theorem dependsOn_rename_biUnion [DecidableEq CoordSlot] {ν : Type} {G : ν → Type} {X : ∀ γ, SampleDomain → G γ} (g : RenamingGroup)
    (I : ν → Finset CoordSlot) (hI : ∀ γ, DependsOn (rename2 g (X γ)) (I γ : Set CoordSlot)) {Γ : Type} {Z : SampleDomain → Γ}
    (S : Finset ν) (hDataZ : determinedBy Z (fun o (γ : S) => X γ o)) :
    DependsOn (rename2 g Z) ((S.biUnion I : Finset CoordSlot) : Set CoordSlot) := by
  intro ω ω' h
  apply hDataZ
  funext γ
  apply hI γ.1
  intro n hn
  exact h n (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨γ.1, γ.2, hn⟩))

theorem disjoint_biUnion_of_pairwise [DecidableEq CoordSlot] {ν : Type} {I : ν → Finset CoordSlot}
    (hIp : Pairwise fun a b => Disjoint (I a) (I b)) {S S' : Finset ν} (hS : Disjoint S S') :
    Disjoint (S.biUnion I) (S'.biUnion I) := by
  rw [Finset.disjoint_biUnion_left]
  intro γ hγ
  rw [Finset.disjoint_biUnion_right]
  intro δ hδ
  exact hIp fun e => Finset.disjoint_left.mp hS hγ (e ▸ hδ)

theorem mutuallyIndep_of_disjoint_blocks {ν : Type} [Fintype ν] [DecidableEq ν] {G : ν → Type} [∀ γ, Fintype (G γ)]
    {X : ∀ γ, SampleDomain → G γ} (hX : Uniform2 fun o γ => X γ o) {κ : Type} [Fintype κ] {Γ : κ → Type}
    (Z : ∀ α, SampleDomain → Γ α) (S : κ → Finset ν) (hS : Pairwise fun α β => Disjoint (S α) (S β))
    (hDataZ : ∀ α, determinedBy (Z α) (fun o (γ : S α) => X γ o)) : mutuallyIndep Z := by
  classical
  obtain ⟨g, I, hIp, hI⟩ := (nondegenerate_family_iff.mp hX).2.exists_injective_variable_code
  have hloc : ∀ α, Loc (Z α) := fun α => loc_of_determinedBy_finset hX.1 (S α) (hDataZ α)
  have hg : mutuallyIndep fun α => rename2 g (Z α) :=
    Locality.joint_indep_of_disjoint_supports (I := fun α => (S α).biUnion I)
      (fun α => dependsOn_rename_biUnion g I hI (S α) (hDataZ α))
      (fun a b hab => disjoint_biUnion_of_pairwise hIp (hS hab))
  have ht : Loc (fun o α => Z α o) := by
    obtain ⟨J, hIndexJ⟩ := hX.1
    exact ⟨J, fun ω ω' h => funext fun α => hDataZ α _ _ (funext fun γ => congrFun (hIndexJ h) γ.1)⟩
  refine ⟨hloc, fun c => ?_⟩
  have e1 := Locality.same_law_of_action ht g c
  have h1 : (fun ω => ∀ α, Z α ω = c α) = fun ω => (fun o α => Z α o) ω = c :=
    funext fun ω => propext ⟨fun h => funext h, fun h α => congrFun h α⟩
  have h2 : (fun ω => ∀ α, rename2 g (Z α) ω = c α) = fun ω => rename2 g (fun o α => Z α o) ω = c :=
    funext fun ω => propext ⟨fun h => funext h, fun h α => congrFun h α⟩
  rw [h1, ← e1, ← h2, hg.2 c]
  exact Finset.prod_congr rfl fun α _ => Locality.same_law_of_action (hloc α) g (c α)

theorem indep_of_disjoint_determinedBy {ν : Type} [Fintype ν] [DecidableEq ν] {G : ν → Type} [∀ γ, Fintype (G γ)]
    {X : ∀ γ, SampleDomain → G γ} (hX : Uniform2 fun o γ => X γ o) {Γ Δ : Type} {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ}
    {S S' : Finset ν} (hS : Disjoint S S') (hDataZ : determinedBy Z (fun o (γ : S) => X γ o))
    (hZ' : determinedBy Z' (fun o (γ : S') => X γ o)) : Indep Z Z' := by
  classical
  obtain ⟨g, I, hIp, hI⟩ := (nondegenerate_family_iff.mp hX).2.exists_injective_variable_code
  have h := (indep_of_disjoint_supports (dependsOn_rename_biUnion g I hI S hDataZ) (dependsOn_rename_biUnion g I hI S' hZ')
    (disjoint_biUnion_of_pairwise hIp hS)).rename2 g⁻¹
  have hinv : ∀ {T : Type} (Y : SampleDomain → T), rename2 g⁻¹ (rename2 g Y) = Y := fun Y => by
    funext ω
    show Y (g.1.symm ((g⁻¹).1.symm ω)) = Y ω
    congr 1
    simp [Equiv.Perm.inv_def]
  rwa [hinv, hinv] at h

end ZeroEstimates.Field.Quantitative2.LowerBound.DisjointBlockIndependence
