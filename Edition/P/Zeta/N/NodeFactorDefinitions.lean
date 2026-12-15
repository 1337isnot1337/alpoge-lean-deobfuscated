/- Reading edition
Defines binomial shift matrices, coordinate selections, products of translated node
factors split below and away from a node, shifted cofactor powers, node jet spaces, and
images of coefficient subspaces.
-/

module

public import P.Zeta.S.SampledJetSpacesAndLocalWeights

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.StackedRelative

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial

def binomShiftMatrix (c : ℤ) (b e : ℕ) : Matrix (Fin b) (Fin e) ℤ :=
  Matrix.of fun j n => ((n : ℕ).choose (j : ℕ) : ℤ) * c ^ ((n : ℕ) - j)

def low (ι : Type) [DecidableEq ι] {k : ℕ} (m : Fin k) : Matrix (ι × Fin k) (ι × Fin k) ℤ :=
  Matrix.diagonal fun p => if p.2 < m then 1 else 0

def coordSelect (ι : Type) [DecidableEq ι] {k : ℕ} (m : Fin k) : Matrix ι (ι × Fin k) ℤ :=
  selectionMatrix ℤ fun j : ι => (j, m)

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

def lowerNodeFactor (b : ℕ) (m : Fin k) : ℤ[X] :=
  ∏ w ∈ (Finset.univ : Finset (Fin k)).filter (fun w => w < m), (Polynomial.X + Polynomial.C (F.node m - F.node w)) ^ b

def remainingNodeFactor (b i : ℕ) (m : Fin k) : ℤ[X] :=
  ∏ w ∈ Finset.univ.erase m, (Polynomial.X + Polynomial.C (F.node m - F.node w)) ^ (if w < m then i - b else i)

def shiftedCofactorPow (i : ℕ) (v : Fin k) : ℤ[X] := ((F.nodePolyExcept2 v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i

def nodeJetSpace (ℓ : Nat.Primes) (𝔟 : SaturatedFamily A.M) (b : ℕ) (v : Fin k) : (A.pl ℓ).T.Sub (Fin b) :=
  A.placeImage ℓ (𝔟.jets (F.E.g v) b)

def growthMatchingClosure (ℓ : Nat.Primes) (𝔟 : SaturatedFamily A.M) (b i : ℕ) : (A.pl ℓ).T.Sub (Fin b × Fin k) :=
  SubmoduleModel.Sub.stack fun v => (nodeJetSpace F ℓ 𝔟 b v).map (multMatrix (shiftedCofactorPow F i v) b b)

def coefficientImage (ℓ : Nat.Primes) (𝔟 : SaturatedFamily A.M) (b e : ℕ) : (A.pl ℓ).T.Sub (Fin b × Fin k) :=
  (A.placeImage ℓ (𝔟.b e)).map (F.taylorCoeffMatrix2 b e)

def nodeCoefficientImage (ℓ : Nat.Primes) (𝔟 : SaturatedFamily A.M) (b e : ℕ) (m : Fin k) : (A.pl ℓ).T.Sub (Fin b) :=
  (A.placeImage ℓ (𝔟.b e)).map (binomShiftMatrix (F.node m) b e)

end ZetaTheory.Probabilistic.StackedRelative
