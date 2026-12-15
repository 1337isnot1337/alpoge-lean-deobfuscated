/- Reading edition
Defines the scalar-invariant transfer structure linking integer and extension-ring
measured systems via an order embedding into a closed ambient system and constructs an
instance for positive scaling factors.
-/

module
public import P.ZeroEstimates.R.RingMeasuredSystemTransfer

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

open Classical in
structure ScalarInvariantTransfer (T : Closed2) (ω : Module.Basis D ℤ O) (f : ℕ) where
  Q : StrictMeasuredSystem.{0} ℤ
  embed6 : MeasuredSystem.{0} O
  J : ∀ (κ : Type) [Fintype κ], Q.toSubmoduleModel.Sub κ ↪o T.Sub (κ × D)
  iso : ∀ (κ : Type) [Fintype κ], embed6.toSubmoduleModel.Sub κ ≃o Q.toSubmoduleModel.Sub κ
  transfer6 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : T.Sub (κ × D)),
    S ∈ Set.range (J κ) ↔ IsScalarInvariant T ω S
  mapInter : ∀ {κ : Type} [Fintype κ] (A B : Q.toSubmoduleModel.Sub κ), T.rel (J κ A) (J κ B) = (f : ℝ≥0∞) * Q.rel A B
  mapRefl : ∀ {κ : Type} [Fintype κ] (A B : embed6.toSubmoduleModel.Sub κ), Q.rel (iso κ A) (iso κ B) = embed6.rel A B
  actOn2 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (A : Q.toSubmoduleModel.Sub κ),
    J κ' (A.map t) = regMap T ω (toCoordPolynomial t) (J κ A)
  mapAct : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (B : Q.toSubmoduleModel.Sub κ'),
    J κ (B.comap2 t) = regComap T ω (toCoordPolynomial t) (J κ' B)
  mapUnion : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (A : Q.toSubmoduleModel.Sub κ) (B : Q.toSubmoduleModel.Sub κ'),
    J (κ ⊕ κ') (A.blockSum B) = ((J κ A).blockSum (J κ' B)).map (equivMatrixInt (Equiv.sumProdDistrib κ κ' D).symm)
  mapActLeft : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (A : embed6.toSubmoduleModel.Sub κ),
    J κ' (iso κ' (A.map t)) = regMap T ω t (J κ (iso κ A))
  invMap : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (B : embed6.toSubmoduleModel.Sub κ'),
    J κ (iso κ (B.comap2 t)) = regComap T ω t (J κ' (iso κ' B))
  iso_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (A : embed6.toSubmoduleModel.Sub κ),
    iso κ' (A.map (toCoordPolynomial t)) = (iso κ A).map t
  invIso : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (B : embed6.toSubmoduleModel.Sub κ'),
    iso κ (B.comap2 (toCoordPolynomial t)) = (iso κ' B).comap2 t
  mapPair2 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (A : embed6.toSubmoduleModel.Sub κ) (B : embed6.toSubmoduleModel.Sub κ'),
    iso (κ ⊕ κ') (A.blockSum B) = (iso κ A).blockSum (iso κ' B)

theorem nonempty_of_pos (T : Closed2) (ω : Module.Basis D ℤ O) (f : ℕ) (hf : 0 < f) :
    Nonempty (ScalarInvariantTransfer T ω f) := by
  classical
  exact ⟨{
    Q := scalarInvariantStrictSystem ω T f hf
    embed6 := ringMeasuredSystem ω T f
    J := fun κ _ => OrderEmbedding.ofMapLEIff (embedScalarInvariant ω T κ) (fun _ _ => embedScalarInvariant_le_iff ω T)
    iso := fun κ _ => ringSubmoduleEquiv ω T κ
    transfer6 := fun S => by
      convert mem_range_embedScalarInvariant_iff ω T S using 1
      exact ⟨fun ⟨A, h⟩ => ⟨A, h⟩, fun ⟨A, h⟩ => ⟨A, h⟩⟩
    mapInter := fun A B => rel_embedScalarInvariant_eq_mul ω T hf A B
    mapRefl := fun _ _ => rfl
    actOn2 := fun t A => embedScalarInvariant_map ω T t A
    mapAct := fun t B => embedScalarInvariant_comap ω T t B
    mapUnion := fun A B => embedScalarInvariant_blockSum ω T A B
    mapActLeft := fun t A => embed_ringEquiv_map ω T t A
    invMap := fun t B => embed_ringEquiv_comap ω T t B
    iso_map := fun t A => ringSubmoduleEquiv_map_intMatrix ω T t A
    invIso := fun t B => ringSubmoduleEquiv_comap_intMatrix ω T t B
    mapPair2 := fun A B => ringSubmoduleEquiv_blockSum ω T A B }⟩

end ZeroEstimates.Field
