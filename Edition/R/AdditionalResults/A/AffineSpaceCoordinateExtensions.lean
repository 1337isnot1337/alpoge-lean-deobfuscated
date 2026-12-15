/- Reading edition
Defines coordinates pulled back from affine space over a field and extends either block of
a combined coordinate family by zero.
-/

import Mathlib

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

abbrev affineSpaceOverField (k : Type u) [Field k] (n : Type u) : Scheme.{u} :=
  AlgebraicGeometry.AffineSpace n (Spec (CommRingCat.of k))

abbrev affineSpaceProjection (k : Type u) [Field k] (n : Type u) :
    affineSpaceOverField k n ⟶ Spec (CommRingCat.of k) :=
  affineSpaceOverField k n ↘ Spec (CommRingCat.of k)

def pullbackCoord {k : Type u} [Field k] {Y : Scheme.{u}} {n : Type u}
    (f : Y ⟶ affineSpaceOverField k n) (i : n) : Γ(Y, ⊤) :=
  f.appTop (AffineSpace.coord (Spec (CommRingCat.of k)) i)

@[simp]
theorem pullbackCoord_eq {k : Type u} [Field k] {Y : Scheme.{u}} {n : Type u}
    (f : Y ⟶ affineSpaceOverField k n) (i : n) :
    pullbackCoord f i = f.appTop (AffineSpace.coord (Spec (CommRingCat.of k)) i) := rfl

def leftBlockCoords {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ affineSpaceOverField k (ULift.{u} (Fin n))) :
    ULift.{u} (Fin n ⊕ Fin m) → Γ(Y, ⊤) :=
  fun i => Sum.elim (fun a => pullbackCoord f (ULift.up a)) (fun _ => 0) i.down

@[simp]
theorem leftBlockCoords_inl {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ affineSpaceOverField k (ULift.{u} (Fin n))) (a : Fin n) :
    leftBlockCoords n m f (ULift.up (Sum.inl a)) = pullbackCoord f (ULift.up a) := rfl

@[simp]
theorem leftBlockCoords_inr {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ affineSpaceOverField k (ULift.{u} (Fin n))) (b : Fin m) :
    leftBlockCoords n m f (ULift.up (Sum.inr b)) = 0 := rfl

def rightBlockCoords {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ affineSpaceOverField k (ULift.{u} (Fin m))) :
    ULift.{u} (Fin n ⊕ Fin m) → Γ(Y, ⊤) :=
  fun i => Sum.elim (fun _ => 0) (fun b => pullbackCoord f (ULift.up b)) i.down

@[simp]
theorem rightBlockCoords_inl {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ affineSpaceOverField k (ULift.{u} (Fin m))) (a : Fin n) :
    rightBlockCoords n m f (ULift.up (Sum.inl a)) = 0 := rfl

@[simp]
theorem rightBlockCoords_inr {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ affineSpaceOverField k (ULift.{u} (Fin m))) (b : Fin m) :
    rightBlockCoords n m f (ULift.up (Sum.inr b)) = pullbackCoord f (ULift.up b) := rfl

end SchemeGeometry
