/- Reading edition
Defines bounded polynomial vanishing transfer, universal coordinates for column exchanges,
and explicit bounds for agreement counts, implicit derivatives, and transfer polynomial
sizes.
-/

import P.ExplicitBounds.P.PivotedMinorLocalModels

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.TransferCertificate
open ArithmeticCore MvPolynomial ArithmeticCore.V.Vojta ProjectiveEstimates.LevelBounds

def PreservesBoundedRelations (g : ℕ) {ι K S : Type} [CommRing K] [CommRing S] (y : ι → K) (w : ι → S) : Prop :=
  ∀ h : MvPolynomial ι ℤ, Bounded2 g h → aeval y h = 0 → aeval w h = 0

abbrev TransferVars (ι : Type) (s s' r' : ℕ) : Type := ι ⊕ ι × Fin s ⊕ ι × Fin s' ⊕ ι × Fin r'

def transferDataCoords {ι S : Type} {s s' r' : ℕ} (z : ColumnExchange ι s s' r' S) : TransferVars ι s s' r' → S
  | .inl l => z.x l
  | .inr (.inl (l, a)) => z.V l a
  | .inr (.inr (.inl (l, a))) => z.A l a
  | .inr (.inr (.inr (l, a))) => z.ν l a

def universalTransferData (ι : Type) (s s' r' : ℕ) : ColumnExchange ι s s' r' (MvPolynomial (TransferVars ι s s' r') ℤ) :=
  ⟨fun l => X (.inl l), fun l a => X (.inr (.inl (l, a))), fun l a => X (.inr (.inr (.inl (l, a)))),
    fun l a => X (.inr (.inr (.inr (l, a))))⟩

def countingBound2 (N s' W : ℕ) : ℕ := 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1)

def auxDegreeBound2 (N W D l' : ℕ) : ℕ := (N + 2) * (W + N + 2) * (D + l' + 2)

def detQuotSizeBound (N g : ℕ) : ℕ := (N + 1) * (2 * g + N + 2)

def combinedDegreeBound3 (N g W D l' : ℕ) : ℕ := 4 * (auxDegreeBound2 N W D l' + detQuotSizeBound N g + N * N + 4)

end ArithBounds.ProjectiveEstimates.TransferCertificate
