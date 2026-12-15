/- Reading edition
Defines a torsion quantity from rational volume and degrees, then sums projection volumes
over subspaces whose preceding coordinate blocks vanish.
-/

module

public import P.Auxiliary.R.RationalVolumeOfMatrices
public import P.Auxiliary.R.RationalVolumeComparisonEstimates
public import P.Auxiliary.L.LocalMapDefectsAndReduction
public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimatesPart2

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix

variable {A : ArithmeticModel} (d : DegreeTheory A) {ι κ : Type} [Fintype ι] [Fintype κ]

def tor (S : A.M.Sub ι) (t : Matrix κ ι ℚ) : ℝ :=
  d.rationalVolume S t - d.deg S + d.deg (S ⊓ SubmoduleModel.Sub.comap2 t ⊥) + d.deg (S.map t : A.M.Sub κ)

variable [DecidableEq κ]

def vanishingPrefix {m : ℕ} (G : A.M.Sub (Fin m × κ)) (j : ℕ) : A.M.Sub (Fin m × κ) :=
  G ⊓ SubmoduleModel.Sub.comap2 (Matrix.of fun p q : Fin m × κ => if p = q ∧ (p.1 : ℕ) < j then (1 : ℚ) else 0) ⊥

def blockProjection {m : ℕ} (j : Fin m) : Matrix κ (Fin m × κ) ℚ :=
  Matrix.of fun k q => if q = (j, k) then 1 else 0

def successiveBlockVolume {m : ℕ} (G : A.M.Sub (Fin m × κ)) : ℝ :=
  ∑ j : Fin m, d.rationalVolume (vanishingPrefix G j) (blockProjection (κ := κ) j)

end ZetaTheory.Probabilistic
