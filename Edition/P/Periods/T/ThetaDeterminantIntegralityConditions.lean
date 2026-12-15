/- Reading edition
Defines normalized theta derivatives and their determinants, then formulates uniform monic
polynomial relations for scaled determinants and theta frames at sufficiently divisible
levels.
-/

import P.AdditionalResults.M.MathlibPairedImportEntry

namespace PeriodLatticeRealization

open Matrix Complex ArithmeticCore.AbelianHeights2 MvPolynomial

def IsIntegralOverCoordinates {D ι : Type} (H : Set D) (x : D → ι → ℂ) (f : D → ℂ) : Prop :=
  ∃ q : Polynomial (MvPolynomial ι ℚ), q.Monic ∧ ∀ d ∈ H, q.eval₂ (aeval (x d)).toRingHom (f d) = 0

variable {g : ℕ}

abbrev ThetaEvaluationPoint (g : ℕ) : Type := Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ)

abbrev ThetaRowIndex (g M : ℕ) : Type := ThetaCharacteristic g M ⊕ ThetaCharacteristic g M

abbrev ThetaColumnIndex (g : ℕ) : Type := (Bool ⊕ Fin g) ⊕ SymmetricIndex g

noncomputable def combinedThetaValue (M : ℕ) (P : ThetaEvaluationPoint g) : ThetaRowIndex g M → ℂ :=
  Sum.elim (thetaConstant M P.1) (thetaSeries M P.1 P.2)

noncomputable def thetaJetEntry (M : ℕ) (P : ThetaEvaluationPoint g) (r : ThetaRowIndex g M) : ThetaColumnIndex g → ℂ
  | .inl (.inl e) => if e = r.isRight then combinedThetaValue M P r else 0
  | .inl (.inr j) => deriv (fun t : ℂ => combinedThetaValue M (P.1, P.2 + Pi.single j t) r) 0 / (2 * Real.pi * I)
  | .inr p => deriv (fun t : ℂ => combinedThetaValue M (P.1 + t • symmetricDirection p, P.2) r) 0 / (2 * Real.pi * I)

noncomputable def thetaJetDeterminant (M : ℕ) (f : ThetaColumnIndex g → ThetaRowIndex g M) (P : ThetaEvaluationPoint g) : ℂ :=
  (of fun s => thetaJetEntry M P (f s)).det

noncomputable def thetaFibreDeterminant (M : ℕ) (f : Option (Fin g) → ThetaCharacteristic g M) (P : ThetaEvaluationPoint g) : ℂ :=
  (of fun s t : Option (Fin g) => thetaJetEntry M P (.inr (f s)) (.inl (t.elim (.inl true) .inr))).det

def IsBigradedIntegral (M k m : ℕ) (F : ThetaEvaluationPoint g → ℂ) : Prop :=
  IsIntegralOverCoordinates {d : ThetaEvaluationPoint g × ℂˣ × ℂˣ | sourceSiegel d.1.1}
    (fun d r => (if r.isRight then d.2.2 else d.2.1 : ℂˣ) * combinedThetaValue M d.1 r) fun d => d.2.1 ^ k * d.2.2 ^ m * F d.1

def ThetaDeterminantIntegrality (g M : ℕ) : Prop :=
  (∀ f : ThetaColumnIndex g → ThetaRowIndex g M, IsBigradedIntegral M
    ((Finset.univ.filter fun i => ¬ (f i).isRight).card + 2 * (g + 2)) (Finset.univ.filter fun i => (f i).isRight).card
      (thetaJetDeterminant M f)) ∧
    (∀ f, IsBigradedIntegral M 2 (g + 1) (thetaFibreDeterminant (g := g) M f)) ∧
    ∀ f : Frame g M, IsIntegralOverCoordinates {d : Matrix (Fin g) (Fin g) ℂ × ℂˣ | sourceSiegel d.1}
      (fun d b => d.2 * thetaConstant M d.1 b) fun d => d.2 ^ thetaFrameExponent g * thetaFrameDeterminant M d.1 f

def EventualThetaDeterminantIntegrality : Prop := ∀ g : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ M : ℕ, 0 < M → N ∣ M → ThetaDeterminantIntegrality g M

end PeriodLatticeRealization
