/- Reading edition
Constructs from a full limit model a cone input whose local place embeddings at every
prime preserve suprema of pairs of basic unit submodules.
-/

module

public import P.Auxiliary.P.PlaceConstructionAndConeInput
import P.Auxiliary.P.PlaceEmbeddingJoinAndPowerInvariance

@[expose] public section

noncomputable section
namespace AuxiliaryTheory

theorem Full2.exists_cone_input_sup_basic (Z : Full2) : ∃ A : ArithmeticModel, ∀ ℓ : Nat.Primes, ∀ U ∈ A.basicSubs, ∀ U' ∈ A.basicSubs,
    A.placeImage ℓ (U ⊔ U') = A.placeImage ℓ U ⊔ A.placeImage ℓ U' := by
  have D : ∀ ℓ : Nat.Primes, Z.Local2 ℓ := fun ℓ => (Z.nonempty_local_of_prime ℓ.2).some
  have r : ∀ P : Nat.Primes, FrobeniusPointReduction Z.toEquivariantModel2 (D P).placeEmbedding (algClosureZMod P) :=
    fun P => ((D P).frobeniusPointReduction_nonempty P).some
  refine ⟨{
    toEquivariantModel := Z.toEquivariantModel2
    prod := Z.prod
    dense := fun ι _ S => (Z.gen ι).ge (Set.mem_univ S)
    pl := fun ℓ => (D ℓ).placeEmbedding.stageFactor Z.rep.mass
    shiftEq := fun _ => rfl
    shiftOverlap := fun ℓ => (D ℓ).place_tree_compatible ℓ.2
    placeImage := fun ℓ => (D ℓ).placeEmbedding.placeImage
    embeddingEq := fun _ _ => rfl
    pure2 := fun ℓ => (D ℓ).placeEmbedding.pure
    blockSum3 := fun ℓ => (D ℓ).placeEmbedding.blockSum
    frobeniusLift_comap := fun ℓ => (D ℓ).placeEmbedding.comap
    map_frobenius_lift2 := fun ℓ => (D ℓ).placeEmbedding.map
    localAction := fun ℓ => (D ℓ).act
    actionCompat := fun ℓ g _ _ S => (D ℓ).action_frobenius_lift_comm ℓ.2 g S
    transportBound := Z.exists_transport_entropy_bound D
    res := fun P => (r P).res
    red := fun P => (r P).red
    dim_red := fun P => (r P).dim_red
    redStep := fun P => (r P).redStep
    map_renaming_eq_action := fun P => (r P).map_renaming_eq_action
    red_add := fun P => (r P).red_add
    red_shift_bounds := fun P => (r P).red_shift_bounds }, ?_⟩
  rintro ℓ U ⟨x, a, hx, rfl⟩ U' ⟨x', a', hx', rfl⟩
  exact Full2.Local2.frobeniusLift_sup_eq ℓ.2 (D ℓ) hx hx' a a'

end AuxiliaryTheory
