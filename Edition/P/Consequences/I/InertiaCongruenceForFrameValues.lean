/- Reading edition
Proves that inertia preserves frame values modulo the chosen prime after transforming
their indices, assuming integral j and a prime away from 6p.
-/

module
public import P.Consequences.F.FrameCoordinateIntegralityAwayFromSixP

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem frame_value_congr_of_inertia (f : Frame W p L)
    (w : HeightOneSpectrum (𝓞 L)) (hw : projectiveVanishingOrder w (6 * p : L) = 0) (s : L ≃ₐ[ℚ] L) (a : F →+* L)
    (hValLe35 : 0 ≤ projectiveVanishingOrder w (a (jInv2 W)))
    (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) (k : Fin 3) {v : Fin 2 → ZMod p}
    (hWitness : v ≠ 0) :
    w.valuation L (f.ξ ((s : L →+* L).comp a) k (f.S s a *ᵥ v) - f.ξ a k v) < 1 := by
  have h := hs _ (valuation_frame_xi_le_one f w hw a hValLe35 k hWitness)
  rwa [f.galoisEquivariant] at h

end ArithmeticResults.DegreeTheory
