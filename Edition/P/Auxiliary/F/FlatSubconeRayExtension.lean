/- Reading edition
Combines box addition and Gram identities for nonnegative multiples of an orthogonal
direction to show that adjoining its ray preserves flatness.
-/

module

public import P.Auxiliary.O.OrthogonalBoxCancellation
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebra

@[expose] public section

open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.MetricCone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {n n' x y z : X} {𝒦 : Set X}

theorem Orthogonal2.box_smul_box_smul_same (h : n ⊞₂ n' = 0) (hx : Orthogonal2 n n' x) (hy : Orthogonal2 n n' y) (a b : ℝ≥0) :
    (x ⊞₂ a • n) ⊞₂ (y ⊞₂ b • n) = (x ⊞₂ y) ⊞₂ (a + b) • n := by
  rw [Orthogonal2.box_box_comm2 (smul_box_eq_zero h a) (smul_box_eq_zero h b) (hx.smul_left2 a) (hy.smul_left2 a) (hx.smul_left2 b)
    (hy.smul_left2 b) (((compatible_self_of_box_eq_zero h).smul a).smul_left2 b), smul_box_smul_same]

theorem Orthogonal2.gram_box_smul_of_orthogonal2 (h : n ⊞₂ n' = 0) (hx : Orthogonal2 n n' x) (hz : Orthogonal2 n n' z) (a : ℝ≥0) :
    pairing2 z (x ⊞₂ a • n) = pairing2 z x + a * pairing2 z n := by
  rw [Orthogonal2.inner_box_left_of_compatible (smul_box_eq_zero h a) (hx.smul_left2 a) (hz.smul_left2 a), inner_smul_right2]

theorem FlatSubcone.shift (flat : FlatSubcone 𝒦) (h : n ⊞₂ n' = 0) (admissibleMultiplicityFamilies : ∀ x ∈ 𝒦, Orthogonal2 n n' x) :
    FlatSubcone {y | ∃ x ∈ 𝒦, ∃ a : ℝ≥0, y = x ⊞₂ a • n} where
  zero := ⟨0, flat.zero, 0, by simp⟩
  smul c := by
    rintro _ ⟨x, hx, a, rfl⟩
    exact ⟨c • x, flat.smul c x hx, c * a, by rw [smul_box, smul_smul]⟩
  box := by
    rintro _ ⟨x, hx, a, rfl⟩ _ ⟨y, hy, b, rfl⟩
    exact ⟨x ⊞₂ y, flat.box x hx y hy, a + b, Orthogonal2.box_smul_box_smul_same h (admissibleMultiplicityFamilies x hx) (admissibleMultiplicityFamilies y hy) a b⟩
  add := by
    rintro _ ⟨x, hx, a, rfl⟩ _ ⟨y, hy, b, rfl⟩ _ ⟨z, hz, c, rfl⟩
    have hxy := flat.box x hx y hy
    have hBoxOrthogonal : Orthogonal2 n n' (z ⊞₂ c • n) := Orthogonal2.box h (admissibleMultiplicityFamilies z hz) ((compatible_self_of_box_eq_zero h).smul c)
    have inner : ∀ u ∈ 𝒦, pairing2 (z ⊞₂ c • n) u = pairing2 z u + c * pairing2 n u := fun u hu => by
      rw [inner_comm, Orthogonal2.gram_box_smul_of_orthogonal2 h (admissibleMultiplicityFamilies z hz) (admissibleMultiplicityFamilies u hu), inner_comm u, inner_comm u]
    rw [Orthogonal2.box_smul_box_smul_same h (admissibleMultiplicityFamilies x hx) (admissibleMultiplicityFamilies y hy), Orthogonal2.gram_box_smul_of_orthogonal2 h (admissibleMultiplicityFamilies _ hxy) hBoxOrthogonal, Orthogonal2.gram_box_smul_of_orthogonal2 h (admissibleMultiplicityFamilies x hx) hBoxOrthogonal,
      Orthogonal2.gram_box_smul_of_orthogonal2 h (admissibleMultiplicityFamilies y hy) hBoxOrthogonal, inner _ hxy, inner x hx, inner y hy, flat.add x hx y hy z hz,
      Orthogonal2.inner_box_of_compatible h (admissibleMultiplicityFamilies x hx) (admissibleMultiplicityFamilies y hy), NNReal.coe_add]
    ring

end AuxiliaryTheory.MetricCone
