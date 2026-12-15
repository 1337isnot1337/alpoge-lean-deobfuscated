/- Reading edition
Defines, on the disjoint union of the special and interior index subtypes, the profile
family that uses the translated profile on one part and the shifted profile on the other.
-/

module

public import P.Zeta.S.ShiftedProfileBlockWeights
public import P.Zeta.S.ShiftedProfileStageDefinitions

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.GridAssembly

open ZetaTheory.MatrixExpBound ZetaTheory.DefectVanishesOn

abbrev InteriorBandIndex (m r : ℕ) (Λ : Type) : Type := {α : Λ × Fin (m + 1) // 1 ≤ (α.2 : ℕ) ∧ (α.2 : ℕ) + r < m}

def hPSpec5 {m r : ℕ} {Λ : Type} (f : Λ → ℤ → ℕ) : Setup3 m r Λ ⊕ InteriorBandIndex m r Λ → ℤ → ℕ :=
  Sum.elim (shiftedHeight2 f) (fun i => shiftedProfile3 m f i.1)

end ZetaTheory.DefectVanishesOn.GridAssembly
