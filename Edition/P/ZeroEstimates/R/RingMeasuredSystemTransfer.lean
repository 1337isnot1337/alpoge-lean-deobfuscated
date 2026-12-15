/- Reading edition
Lifts scalar-invariant integer submodules to a measured system over an integral ring
extension via an order isomorphism and verifies compatibility with matrix maps, comaps,
and block sums.
-/

module
public import P.ZeroEstimates.S.ScalarInvariantStrictSystem

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory

attribute [local instance 2000] Pi.Function.module SubmoduleModel.mod

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O) (T : Closed2)
  {κ κ' : Type} [Fintype κ] [Fintype κ']

def ringSubmodules (κ : Type) : Set (Submodule O (κ → BasisCoords ω T.W)) :=
  {S | S.restrictScalars ℤ ∈ scalarInvariantSubmodules ω T κ}

theorem mem_ringSubmodules_iff {S : Submodule O (κ → BasisCoords ω T.W)} :
    S ∈ ringSubmodules ω T κ ↔
      (S.restrictScalars ℤ).map (uncurryLinearEquiv ω T.W κ : (κ → BasisCoords ω T.W) →ₗ[ℤ] (κ × D → T.W)) ∈ T.D (κ × D) :=
  ⟨fun h => h.1, fun h => ⟨h, fun a _ hx => S.smul_mem a hx⟩⟩

theorem isSubmoduleSystem_ringSubmodules : IsSubmoduleSystem O (BasisCoords ω T.W) (ringSubmodules ω T) where
  bot_mem ι _ := by
    change (⊥ : Submodule O (ι → BasisCoords ω T.W)).restrictScalars ℤ ∈ scalarInvariantSubmodules ω T ι
    rw [Submodule.restrictScalars_bot]
    exact (isSubmoduleSystem_scalarInvariant ω T).bot_mem ι
  inf_mem {ι} _ S S' hS hS' := by
    change (S ⊓ S').restrictScalars ℤ ∈ scalarInvariantSubmodules ω T ι
    have e : (S ⊓ S').restrictScalars ℤ = S.restrictScalars ℤ ⊓ S'.restrictScalars ℤ :=
      Submodule.ext fun _ => Iff.rfl
    rw [e]
    exact (isSubmoduleSystem_scalarInvariant ω T).inf_mem hS hS'
  sup_mem {ι} _ S S' hS hS' := by
    change (S ⊔ S').restrictScalars ℤ ∈ scalarInvariantSubmodules ω T ι
    have e : (S ⊔ S').restrictScalars ℤ = S.restrictScalars ℤ ⊔ S'.restrictScalars ℤ := by
      ext x
      simp only [Submodule.restrictScalars_mem, Submodule.mem_sup]
    rw [e]
    exact (isSubmoduleSystem_scalarInvariant ω T).sup_mem hS hS'
  map_mem t S hS := by
    rw [mem_ringSubmodules_iff, flatten_map_action]
    exact T.map_mem _ ((mem_ringSubmodules_iff ω T).mp hS)
  closedUnderReindexing t S hS := by
    rw [mem_ringSubmodules_iff, flatten_comap_action]
    exact T.closedUnderReindexing _ ((mem_ringSubmodules_iff ω T).mp hS)

def ringSubmoduleSystem : SubmoduleModel O := SubmoduleModel.of_dist_le2 (BasisCoords ω T.W) (ringSubmodules ω T) (isSubmoduleSystem_ringSubmodules ω T)

def toRingSubmodule (A : (scalarInvariantSystem ω T).Sub κ) : Submodule O (κ → BasisCoords ω T.W) where
  carrier := ((A.1 : Submodule ℤ (κ → (scalarInvariantSystem ω T).W)) : Set (κ → (scalarInvariantSystem ω T).W))
  add_mem' hx hy := A.1.add_mem hx hy
  zero_mem' := A.1.zero_mem
  smul_mem' a x hx := A.2.2 a x hx

def ringSubmoduleEquiv (κ : Type) [Fintype κ] : (ringSubmoduleSystem ω T).Sub κ ≃o (scalarInvariantSystem ω T).Sub κ where
  toFun S := ⟨S.1.restrictScalars ℤ, S.2⟩
  invFun A := ⟨toRingSubmodule ω T A, by
    change (toRingSubmodule ω T A).restrictScalars ℤ ∈ scalarInvariantSubmodules ω T κ
    have e : (toRingSubmodule ω T A).restrictScalars ℤ = A.1 := Submodule.ext fun _ => Iff.rfl
    rw [e]
    exact A.2⟩
  left_inv _ := Subtype.ext (Submodule.ext fun _ => Iff.rfl)
  right_inv _ := Subtype.ext (Submodule.ext fun _ => Iff.rfl)
  map_rel_iff' := Iff.rfl

def ringRel (f : ℕ) {κ : Type} [Fintype κ] (A B : (ringSubmoduleSystem ω T).Sub κ) : ℝ≥0∞ :=
  scalarInvariantRel ω T f (ringSubmoduleEquiv ω T κ A) (ringSubmoduleEquiv ω T κ B)

theorem embed_ringEquiv_map (t : Matrix κ' κ O) (A : (ringSubmoduleSystem ω T).Sub κ) :
    embedScalarInvariant ω T κ' (ringSubmoduleEquiv ω T κ' (A.map t)) = regMap T ω t (embedScalarInvariant ω T κ (ringSubmoduleEquiv ω T κ A)) :=
  Subtype.ext (flatten_map_action ω T.W t A.1)

theorem embed_ringEquiv_comap (t : Matrix κ' κ O) (B : (ringSubmoduleSystem ω T).Sub κ') :
    embedScalarInvariant ω T κ (ringSubmoduleEquiv ω T κ (B.comap2 t)) = regComap T ω t (embedScalarInvariant ω T κ' (ringSubmoduleEquiv ω T κ' B)) :=
  Subtype.ext (flatten_comap_action ω T.W t B.1)

theorem isMeasuredSystem_ringRel (f : ℕ) : IsMeasuredSystem (ringSubmoduleSystem ω T) (ringRel ω T f) where
  rel_eq_zero_of_le h := (isMeasuredSystem_scalarInvariant ω T f).rel_eq_zero_of_le ((ringSubmoduleEquiv ω T _).monotone h)
  rel_refl A B := by
    rw [ringRel, ringRel, map_inf]
    exact (isMeasuredSystem_scalarInvariant ω T f).rel_refl _ _
  rel_add hCB hBA := (isMeasuredSystem_scalarInvariant ω T f).rel_add ((ringSubmoduleEquiv ω T _).monotone hCB) ((ringSubmoduleEquiv ω T _).monotone hBA)
  rel_map t A B := by
    rw [ringRel, ringRel, scalarInvariantRel, scalarInvariantRel, map_sup, embedScalarInvariant_sup, embed_ringEquiv_map, embed_ringEquiv_comap, regMap, regComap, T.rel_map]

def ringMeasuredSystem (f : ℕ) : MeasuredSystem O := MeasuredSystem.of_dist_le2 (ringSubmoduleSystem ω T) (ringRel ω T f) (isMeasuredSystem_ringRel ω T f)

theorem restrictScalars_map_intMatrix (t : Matrix κ' κ ℤ) (S : Submodule O (κ → BasisCoords ω T.W)) :
    (S.map (act2 (BasisCoords ω T.W) (toCoordPolynomial t : Matrix κ' κ O))).restrictScalars ℤ =
      (S.restrictScalars ℤ).map (act2 (BasisCoords ω T.W) t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_map, arithmeticAction_intCast]

theorem restrictScalars_comap_intMatrix (t : Matrix κ' κ ℤ) (S : Submodule O (κ' → BasisCoords ω T.W)) :
    (S.comap (act2 (BasisCoords ω T.W) (toCoordPolynomial t : Matrix κ' κ O))).restrictScalars ℤ =
      (S.restrictScalars ℤ).comap (act2 (BasisCoords ω T.W) t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_comap, arithmeticAction_intCast]

theorem ringSubmoduleEquiv_map_intMatrix (t : Matrix κ' κ ℤ) (A : (ringSubmoduleSystem ω T).Sub κ) :
    ringSubmoduleEquiv ω T κ' (A.map (toCoordPolynomial t)) = (ringSubmoduleEquiv ω T κ A).map t :=
  Subtype.ext (restrictScalars_map_intMatrix ω T t A.1)

theorem ringSubmoduleEquiv_comap_intMatrix (t : Matrix κ' κ ℤ) (B : (ringSubmoduleSystem ω T).Sub κ') :
    ringSubmoduleEquiv ω T κ (B.comap2 (toCoordPolynomial t)) = (ringSubmoduleEquiv ω T κ' B).comap2 t :=
  Subtype.ext (restrictScalars_comap_intMatrix ω T t B.1)

theorem ringSubmoduleEquiv_blockSum (A : (ringSubmoduleSystem ω T).Sub κ) (B : (ringSubmoduleSystem ω T).Sub κ') :
    ringSubmoduleEquiv ω T (κ ⊕ κ') (A.blockSum B) = (ringSubmoduleEquiv ω T κ A).blockSum (ringSubmoduleEquiv ω T κ' B) :=
  Subtype.ext (Submodule.ext fun _ => Iff.rfl)

end ZeroEstimates.Field
