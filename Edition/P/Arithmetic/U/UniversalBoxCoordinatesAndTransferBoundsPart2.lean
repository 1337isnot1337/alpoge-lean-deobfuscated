/- Reading edition
Defines bounded polynomial vanishing transfer, universal coordinates for column exchange
data and explicit bounds for agreement counts, polynomial sizes, implicit derivatives and
transfer.
-/

module
public import P.Arithmetic.T.TangentChartsAndHeightReductionsPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.One

def BoundedVanishingTransfer (g : ℕ) {ι K S : Type} [CommRing K] [CommRing S] (y : ι → K) (w : ι → S) : Prop :=
  ∀ h : MvPolynomial ι ℤ, Bounded2 g h → aeval y h = 0 → aeval w h = 0

abbrev Incidence (ι : Type) (s s' r' : ℕ) : Type := ι ⊕ ι × Fin s ⊕ ι × Fin s' ⊕ ι × Fin r'

def boxCoord {ι S : Type} {s s' r' : ℕ} (z : GaussianRayData ι s s' r' S) : Incidence ι s s' r' → S
  | .inl l => z.x l
  | .inr (.inl (l, a)) => z.V l a
  | .inr (.inr (.inl (l, a))) => z.A l a
  | .inr (.inr (.inr (l, a))) => z.ν l a

def universalBox (ι : Type) (s s' r' : ℕ) : GaussianRayData ι s s' r' (MvPolynomial (Incidence ι s s' r') ℤ) :=
  ⟨fun l => X (.inl l), fun l a => X (.inr (.inl (l, a))), fun l a => X (.inr (.inr (.inl (l, a)))),
    fun l a => X (.inr (.inr (.inr (l, a))))⟩

def agreementCountBound (N s' W : ℕ) : ℕ := 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1)

def boxPolynomialSizeBound (N W D l' : ℕ) : ℕ := (N + 2) * (W + N + 2) * (D + l' + 2)

def liftedSizeBound2 (N g : ℕ) : ℕ := (N + 1) * (2 * g + N + 2)

def transferPolynomialSizeBound (N g W D l' : ℕ) : ℕ := 4 * (boxPolynomialSizeBound N W D l' + liftedSizeBound2 N g + N * N + 4)

end ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
