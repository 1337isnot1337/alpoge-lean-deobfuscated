/- Reading edition
Shows that a uniform multiple of every generator in a subgroup forces the same multiple
for the whole closure, including after applying an additive map. Also turns monoid
homomorphisms of group objects into additive maps. The names `mul` and `hom` are
generic. Despite its name, `commutant_bound_of_pow_sub` involves no commutant, power,
or subtraction: it pushes a closure membership through an additive map.
-/

import Mathlib
set_option autoImplicit false

namespace CanonicalHeights2.P.ClosureMultipleTransfer
open CategoryTheory Additive MonObj

theorem mul {G : Type} [AddCommGroup G] {T : Set G} {M : AddSubgroup G} {N : ℕ} (h : ∀ Q ∈ T, N • Q ∈ M) {Q : G} (m : Q ∈ AddSubgroup.closure T) : N • Q ∈ M :=
  AddSubgroup.closure_induction (p := fun Q _ => N • Q ∈ M) h (by rw [nsmul_zero]; exact zero_mem M) (fun _ _ _ _ a b => by rw [nsmul_add]; exact add_mem a b)
    (fun _ _ a => by rw [neg_nsmul]; exact neg_mem a) m
theorem commutant_bound_of_pow_sub {G : Type} [AddGroup G] {S : Set G} {M : AddSubgroup G} {N : ℕ} (φ : G →+ G) (h : ∀ P ∈ S, φ P ∈ M) {P : G} (m : N • P ∈ AddSubgroup.closure S) : N • φ P ∈ M :=
  map_nsmul φ N P ▸ (AddSubgroup.closure_le (M.comap φ)).2 h m
theorem hom {C : Type 1} [Category.{0} C] [CartesianMonoidalCategory C] {X Y : C} [MonObj Y] (f : Y ⟶ Y) (h : IsMonHom f) :
    ∃ φ : Additive (X ⟶ Y) →+ Additive (X ⟶ Y), ∀ P, φ P = ofMul (toMul P ≫ f) := ⟨(IsMonHom.monoidHom f X).toAdditive, fun _ => rfl⟩

end CanonicalHeights2.P.ClosureMultipleTransfer
