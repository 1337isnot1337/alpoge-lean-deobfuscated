/- Reading edition
Defines uniform statements for endomorphisms of projective space over number fields.
Points of small canonical height, and points with the reduction property, number at most
an Ackermann-type bound. A height gap holds otherwise.
-/

import P.AdditionalResults.P.ProjectiveEndomorphismStatements
set_option autoImplicit false

namespace ValuationHeights3

def Uniform3 : Prop := ∀ N δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : SupportingContext.ProjectiveEndomorphism K N δ),
  {x : Projectivization K (Fin (N + 1) → K) | f.FrameReduction x.rep}.encard ≤ (ack 7 (N + δ + Module.finrank ℚ K) : ℕ)
def Small2 : Prop := ∀ N δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : SupportingContext.ProjectiveEndomorphism K N δ),
  {x : Projectivization K (Fin (N + 1) → K) | (ack 7 (N + δ + Module.finrank ℚ K) : ℕ) * f.canonicalHeight8 x.rep ≤ 1}.encard ≤
    (ack 7 (N + δ + Module.finrank ℚ K) : ℕ)
def DegreeBalance : Prop := ∀ N δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : SupportingContext.ProjectiveEndomorphism K N δ) (x : Fin (N + 1) → K), x ≠ 0 → ¬ f.FrameReduction x →
  1 < (ack 7 (N + δ + Module.finrank ℚ K) * δ ^ ack 7 (N + δ + Module.finrank ℚ K) : ℕ) * f.canonicalHeight8 x

end ValuationHeights3
