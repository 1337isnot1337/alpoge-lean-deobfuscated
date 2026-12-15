/- Reading edition
Shows a group action compatible with the place embedding commutes with transporting matrix
images through the place isomorphism.
-/

module
public import P.ZeroEstimates.P.PrimePlaceFactorSystem

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field
open AuxiliaryTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem ScalarStableDescent.act_iso_map_comm {T : Closed2} {ω : Module.Basis D ℤ O} {P : Nat.Primes} {𝔓 : Ideal O}
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} {f : ℕ} (placeData : ScalarStableDescent T ω P 𝔓 u f) {Γ : Type} [Group Γ]
    (a : T.GroupAction2 Γ) (a' : placeData.T'.GroupAction2 Γ)
    (ha : ∀ (g : Γ) {κ : Type} [Fintype κ], ∀ S ∈ placeData.T'.C κ, placeData.J κ (a'.app g S) = a.app g (placeData.J κ S))
    (g : Γ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : placeData.T'.Sub κ) (hS : S ∈ placeData.T'.C κ) :
    a'.app g (placeData.iso κ' (((placeData.iso κ).symm S).map t)) = placeData.iso κ' (((placeData.iso κ).symm (a'.app g S)).map t) := by
  apply (placeData.J κ').injective
  rw [ha g _ (placeData.weight5 t S hS), placeData.mapActLeft, placeData.mapActLeft, ha g S hS, regMap, regMap,
    a.map g _ _ ((placeData.mem_iff7 S).1 hS).1]

end ZeroEstimates.Field
