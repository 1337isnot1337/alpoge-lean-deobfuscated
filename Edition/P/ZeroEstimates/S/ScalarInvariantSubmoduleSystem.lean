/- Reading edition
Constructs the submodule system of scalar-invariant submodules over an integral basis and
embeds it into the ambient system, proving order, lattice, map, comap, block-sum, and
range-characterization properties.
-/

module
public import P.ZeroEstimates.C.CoordinateFlatteningActionCompatibility

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace ZeroEstimates.Field
open AuxiliaryTheory

attribute [local instance 2000] Pi.Function.module SubmoduleModel.mod

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O) (T : Closed2)
  {κ κ' : Type} [Fintype κ] [Fintype κ']

def scalarInvariantSubmodules (κ : Type) : Set (Submodule ℤ (κ → BasisCoords ω T.W)) :=
  {A | A.map (uncurryLinearEquiv ω T.W κ : (κ → BasisCoords ω T.W) →ₗ[ℤ] (κ × D → T.W)) ∈ T.D (κ × D) ∧
    ∀ a : O, ∀ x ∈ A, a • x ∈ A}

theorem isSubmoduleSystem_scalarInvariant : IsSubmoduleSystem ℤ (BasisCoords ω T.W) (scalarInvariantSubmodules ω T) where
  bot_mem ι _ := by
    refine ⟨?_, fun a x hx => ?_⟩
    · rw [Submodule.map_bot]
      exact T.bot_mem (ι × D)
    · rw [(Submodule.mem_bot ℤ).mp hx, smul_zero]
      exact Submodule.zero_mem _
  inf_mem hA hB := by
    refine ⟨?_, fun a x hx => ⟨hA.2 a x hx.1, hB.2 a x hx.2⟩⟩
    rw [Submodule.map_inf _ (uncurryLinearEquiv ω T.W _).injective]
    exact T.inf_mem hA.1 hB.1
  sup_mem hA hB := by
    refine ⟨?_, fun a x hx => ?_⟩
    · rw [Submodule.map_sup]
      exact T.sup_mem hA.1 hB.1
    · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      rw [smul_add]
      exact Submodule.add_mem_sup (hA.2 a y hy) (hB.2 a z hz)
  map_mem t A hA := by
    refine ⟨?_, fun a x hx => ?_⟩
    · rw [flatten_map_int_action]
      exact T.map_mem _ hA.1
    · obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
      rw [smul_arithmeticAction_comm]
      exact Submodule.mem_map_of_mem (hA.2 a y hy)
  closedUnderReindexing t B hB := by
    refine ⟨?_, fun a x hx => ?_⟩
    · rw [flatten_comap_int_action]
      exact T.closedUnderReindexing _ hB.1
    · rw [Submodule.mem_comap, ← smul_arithmeticAction_comm]
      exact hB.2 a _ hx

def scalarInvariantSystem : SubmoduleModel ℤ := SubmoduleModel.of_dist_le2 (BasisCoords ω T.W) (scalarInvariantSubmodules ω T) (isSubmoduleSystem_scalarInvariant ω T)

def embedScalarInvariant (κ : Type) [Fintype κ] (A : (scalarInvariantSystem ω T).Sub κ) : T.Sub (κ × D) :=
  ⟨A.1.map (uncurryLinearEquiv ω T.W κ : (κ → BasisCoords ω T.W) →ₗ[ℤ] (κ × D → T.W)), A.2.1⟩

theorem embedScalarInvariant_le_iff {A B : (scalarInvariantSystem ω T).Sub κ} : embedScalarInvariant ω T κ A ≤ embedScalarInvariant ω T κ B ↔ A ≤ B :=
  Submodule.map_le_map_iff_of_injective (uncurryLinearEquiv ω T.W κ).injective _ _

theorem embedScalarInvariant_inf (A B : (scalarInvariantSystem ω T).Sub κ) : embedScalarInvariant ω T κ (A ⊓ B) = embedScalarInvariant ω T κ A ⊓ embedScalarInvariant ω T κ B :=
  Subtype.ext (Submodule.map_inf _ (uncurryLinearEquiv ω T.W κ).injective)

theorem embedScalarInvariant_sup (A B : (scalarInvariantSystem ω T).Sub κ) : embedScalarInvariant ω T κ (A ⊔ B) = embedScalarInvariant ω T κ A ⊔ embedScalarInvariant ω T κ B :=
  Subtype.ext (Submodule.map_sup _ _ _)

theorem embedScalarInvariant_map (t : Matrix κ' κ ℤ) (A : (scalarInvariantSystem ω T).Sub κ) :
    embedScalarInvariant ω T κ' (A.map t) = regMap T ω (toCoordPolynomial t) (embedScalarInvariant ω T κ A) :=
  Subtype.ext (flatten_map_int_action ω T.W t A.1)

theorem embedScalarInvariant_comap (t : Matrix κ' κ ℤ) (B : (scalarInvariantSystem ω T).Sub κ') :
    embedScalarInvariant ω T κ (B.comap2 t) = regComap T ω (toCoordPolynomial t) (embedScalarInvariant ω T κ' B) :=
  Subtype.ext (flatten_comap_int_action ω T.W t B.1)

theorem embedScalarInvariant_blockSum [DecidableEq ((κ ⊕ κ') × D)] (A : (scalarInvariantSystem ω T).Sub κ) (B : (scalarInvariantSystem ω T).Sub κ') :
    embedScalarInvariant ω T (κ ⊕ κ') (A.blockSum B) =
      ((embedScalarInvariant ω T κ A).blockSum (embedScalarInvariant ω T κ' B)).map (equivMatrixInt (Equiv.sumProdDistrib κ κ' D).symm) :=
  Subtype.ext (flatten_blockSum ω T.W A.1 B.1)

theorem mem_range_embedScalarInvariant_iff [DecidableEq κ] (S : T.Sub (κ × D)) : S ∈ Set.range (embedScalarInvariant ω T κ) ↔ IsScalarInvariant T ω S := by
  constructor
  · rintro ⟨A, rfl⟩ a y hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
    exact Submodule.mem_map.mpr ⟨a • x, A.2.2 a x hx, flatten_smul ω T.W a x⟩
  · intro hS
    have hA : (S.1.map ((uncurryLinearEquiv ω T.W κ).symm : (κ × D → T.W) →ₗ[ℤ] (κ → BasisCoords ω T.W))).map
        (uncurryLinearEquiv ω T.W κ : (κ → BasisCoords ω T.W) →ₗ[ℤ] (κ × D → T.W)) = S.1 := by
      ext y
      rw [Submodule.mem_map_equiv, Submodule.mem_map_equiv, LinearEquiv.symm_symm,
        LinearEquiv.apply_symm_apply]
    refine ⟨⟨S.1.map ((uncurryLinearEquiv ω T.W κ).symm : (κ × D → T.W) →ₗ[ℤ] (κ → BasisCoords ω T.W)), ⟨?_, fun a x hx => ?_⟩⟩,
      Subtype.ext hA⟩
    · have h2 := S.2
      rw [← hA] at h2
      exact h2
    · obtain ⟨y, hy, rfl⟩ :=
        (Submodule.mem_map (f := ((uncurryLinearEquiv ω T.W κ).symm : (κ × D → T.W) →ₗ[ℤ] (κ → BasisCoords ω T.W)))).mp hx
      refine (Submodule.mem_map (f := ((uncurryLinearEquiv ω T.W κ).symm : (κ × D → T.W) →ₗ[ℤ] (κ → BasisCoords ω T.W)))).mpr
        ⟨act2 T.W (reg2 ω (a • (1 : Matrix κ κ O))) y, hS a (Submodule.mem_map_of_mem hy), ?_⟩
      apply (uncurryLinearEquiv ω T.W κ).injective
      rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, flatten_smul, LinearEquiv.apply_symm_apply]

end ZeroEstimates.Field
