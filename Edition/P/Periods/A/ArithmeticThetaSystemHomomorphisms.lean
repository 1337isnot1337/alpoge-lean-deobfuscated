/- Reading edition
Characterizes period lattice membership, shows homomorphisms map period lattices into
period lattices, and defines composition and identity homomorphisms preserving isometric
embeddings.
-/

import P.Periods.A.ArithmeticThetaSystemsAndHeightGrowth

namespace PeriodLatticeRealization.ArithmeticThetaSystem

open Transcendence.K Torsion5 Matrix

variable {g k g' k' g'' k'' : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : ArithmeticThetaSystem g k Γ} {Y : ArithmeticThetaSystem g' k' Γ}
  {W : ArithmeticThetaSystem g'' k'' Γ}

theorem mem_periodLattice_iff5 {x : V (Fin g)} : x ∈ X.periodLattice3 ↔ ∃ a ∈ X.lattice, withTensor a = x := Iff.rfl

theorem Hom.real_mem_periodLattice (φ : Hom Y X) {x : V (Fin g')} (h : x ∈ Y.periodLattice3) : φ.real x ∈ X.periodLattice3 := by
  obtain ⟨a, ha, rfl⟩ := mem_periodLattice_iff5.1 h
  exact ⟨_, φ.lattice a ha, (φ.realTensor a).symm⟩

def Hom.comp (χ : Hom X W) (φ : Hom Y X) : Hom Y W where
  hLattice10 := χ.hLattice10 ∘ₗ φ.hLattice10
  real := χ.real ∘ₗ φ.real
  realTensor a := by simp [φ.realTensor, χ.realTensor]
  linear := by
    obtain ⟨M, hM⟩ := χ.linear
    obtain ⟨N, hN⟩ := φ.linear
    exact ⟨M * N, fun a => by rw [LinearMap.comp_apply, hM, hN, mulVec_mulVec]⟩
  lattice a h := χ.lattice _ (φ.lattice a h)
  action σ a a' h := χ.action σ _ _ (φ.action σ a a' h)

theorem Hom.IsIsometricEmbedding.comp {χ : Hom X W} {φ : Hom Y X} (h : χ.IsIsometricEmbedding) (h' : φ.IsIsometricEmbedding) :
    (χ.comp φ).IsIsometricEmbedding :=
  ⟨fun a b => (h.isometry _ _).trans (h'.isometry a b), fun a o => h'.reflects a (h.reflects _ o)⟩

variable (X) in
def Hom.refl5 : Hom X X := ⟨.id, .id, fun _ => rfl, ⟨1, fun _ => (one_mulVec _).symm⟩, fun _ h => h, fun _ _ _ h => h⟩

theorem Hom.id_isIsometricEmbedding : (Hom.refl5 X).IsIsometricEmbedding := ⟨fun _ _ => rfl, fun _ h => h⟩

end PeriodLatticeRealization.ArithmeticThetaSystem
