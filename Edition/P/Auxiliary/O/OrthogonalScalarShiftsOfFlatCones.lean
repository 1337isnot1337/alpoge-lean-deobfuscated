/- Reading edition
Shows that adding nonnegative multiples of a vector with an opposite partner is additive
under box sums and splits the gram pairing linearly, and that shifting a flat subcone
along it keeps it flat.
-/

module

public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2

@[expose] public section

open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.MetricCone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {n n' x y z : X} {𝒦 : Set X}

theorem Orthogonal2.box_smul_box_smul_same (h : n ⊞₂ n' = 0) (hx : Orthogonal2 n n' x) (hy : Orthogonal2 n n' y) (a b : ℝ≥0) :
    (x ⊞₂ a • n) ⊞₂ (y ⊞₂ b • n) = (x ⊞₂ y) ⊞₂ (a + b) • n := by
  rw [Orthogonal2.box_box_comm2 (smul_box_eq_zero h a) (smul_box_eq_zero h b) (hx.smul_left2 a) (hy.smul_left2 a)
    (hx.smul_left2 b) (hy.smul_left2 b) (((compatible_self_of_box_eq_zero h).smul a).smul_left2 b), smul_box_smul_same]

theorem Orthogonal2.gram_box_smul_of_orthogonal2 (h : n ⊞₂ n' = 0) (hx : Orthogonal2 n n' x) (hz : Orthogonal2 n n' z) (a : ℝ≥0) :
    pairing2 z (x ⊞₂ a • n) = pairing2 z x + a * pairing2 z n := by
  rw [Orthogonal2.inner_box_left_of_compatible (smul_box_eq_zero h a) (hx.smul_left2 a) (hz.smul_left2 a), inner_smul_right2]

theorem FlatSubcone.shift (flat : FlatSubcone 𝒦) (h : n ⊞₂ n' = 0) (hShiftCompatible : ∀ x ∈ 𝒦, Orthogonal2 n n' x) :
    FlatSubcone {y | ∃ x ∈ 𝒦, ∃ a : ℝ≥0, y = x ⊞₂ a • n} := by
  have hNOrthogonal := compatible_self_of_box_eq_zero h
  have key : ∀ t s, Orthogonal2 n n' t → Orthogonal2 n n' s → ∀ a : ℝ≥0, pairing2 t (s ⊞₂ a • n) = pairing2 t s + a * pairing2 t n :=
    fun t s ht hs a => Orthogonal2.gram_box_smul_of_orthogonal2 h hs ht a
  refine ⟨⟨0, flat.zero, 0, by simp⟩, ?_, ?_, ?_⟩
  · rintro c _ ⟨x, hx, a, rfl⟩
    exact ⟨c • x, flat.smul c x hx, c * a, by rw [smul_box, mul_smul]⟩
  · rintro _ ⟨x, hx, a, rfl⟩ _ ⟨y, hy, b, rfl⟩
    exact ⟨x ⊞₂ y, flat.box x hx y hy, a + b, Orthogonal2.box_smul_box_smul_same h (hShiftCompatible x hx) (hShiftCompatible y hy) a b⟩
  · rintro _ ⟨x, hx, a, rfl⟩ _ ⟨y, hy, b, rfl⟩ _ ⟨z, hz, c, rfl⟩
    have hXOrthogonal := hShiftCompatible x hx
    have hYOrthogonal := hShiftCompatible y hy
    have hZOrthogonal := hShiftCompatible z hz
    have hBoxOrthogonal := Orthogonal2.box h hXOrthogonal hYOrthogonal
    have hZBoxSmulOrthogonal : Orthogonal2 n n' (z ⊞₂ c • n) := Orthogonal2.box h hZOrthogonal (hNOrthogonal.smul c)
    have e1 : pairing2 (z ⊞₂ c • n) (x ⊞₂ y) = pairing2 z x + pairing2 z y + c * (pairing2 n x + pairing2 n y) := by
      rw [inner_comm, key _ _ hBoxOrthogonal hZOrthogonal, inner_comm (x ⊞₂ y) z, flat.add x hx y hy z hz,
        inner_comm (x ⊞₂ y) n, Orthogonal2.inner_box_of_compatible h hXOrthogonal hYOrthogonal]
    have e2 : ∀ t, Orthogonal2 n n' t → pairing2 (z ⊞₂ c • n) t = pairing2 z t + c * pairing2 n t := by
      intro t pt
      rw [inner_comm, key _ _ pt hZOrthogonal, inner_comm t z, inner_comm t n]
    rw [Orthogonal2.box_smul_box_smul_same h hXOrthogonal hYOrthogonal, key _ _ hZBoxSmulOrthogonal hBoxOrthogonal, key _ _ hZBoxSmulOrthogonal hXOrthogonal, key _ _ hZBoxSmulOrthogonal hYOrthogonal, e1, e2 x hXOrthogonal, e2 y hYOrthogonal,
      e2 n hNOrthogonal]
    push_cast
    ring

end AuxiliaryTheory.MetricCone
