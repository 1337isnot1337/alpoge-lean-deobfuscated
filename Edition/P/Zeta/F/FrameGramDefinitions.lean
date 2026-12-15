/- Reading edition
Defines the grouped index type, lifted residues, tiered band weights, signed weight sums,
a shear equivalence, reweighted products and digit-extension maps used in the Gram
identities.
-/

module
public import P.Zeta.F.FilterMainStatement
public import P.Zeta.P.PushedGradedFamilyConstruction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

variable {w : ZeroEstimates.Setup2}

abbrev GroupedIndex (G : Type) (κ m : ℕ) : Type := (G × Fin κ) × Fin (m + 1)

def liftResidues {G : Type} {κ m : ℕ} (𝓔 : Finset (CoordIndex2 κ m → ℤ)) (N : ℕ) {q : GroupedIndex G κ m → ℕ}
    (Z : ∀ α, ZMod (q α)) (γ : G → weightedSimplex 𝓔 N) : ∀ α, ZMod (q α) :=
  GradedFlag.addLift Z fun α => gridLiftInt 𝓔 N (γ α.1.1) (α.1.2, α.2)

def tieredWeight (g : ExtendedGridPoint) {κ m : ℕ} (i₀ kl logTwoSteps : ℕ) (α : CoordIndex2 κ m) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + logTwoSteps),
    (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) *
      (g.schemeTensor i).indicator 1 μ

def signedWeightSum (ρ : IntegralProjectivePoint → ℝ≥0) : ℝ≥0 := ∑ i : Fin 3, nodeWeight (nodeChoices i) * ρ (nodeChoices i)


section Helpers5

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

def shearEquiv7 (q q' : σ → ℕ) : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ≃ ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) where
  toFun V := (fun α => V.1 α - ((V.2 α).val : ZMod (q α)), V.2)
  invFun V := (fun α => V.1 α + ((V.2 α).val : ZMod (q α)), V.2)
  left_inv V := Prod.ext (funext fun α => sub_add_cancel _ _) rfl
  right_inv V := Prod.ext (funext fun α => add_sub_cancel_right _ _) rfl

def reweightProduct (lam c : ℝ≥0) (y₁ : StructuralData w (∀ α, ZMod (q α))) (y₂ : StructuralData w (∀ α, ZMod (q' α))) :
    StructuralData w ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :=
  TransferCertificate.reweight lam Prod.snd
    (TransferCertificate.add (TransferCertificate.comap2 (shearEquiv7 q q') (TransferCertificate.uniform_fibers_equiv _) (TransferCertificate.comap2 Prod.fst TransferCertificate.fst_isBalanced y₁))
      (TransferCertificate.comap2 Prod.snd TransferCertificate.snd_isBalanced (StructuralData.smul c y₂)))

end Helpers5

section Degrees

variable {κ m k : ℕ}

def extendByZero15 (k : ℕ) (D : CoordIndex2 κ k → ℤ) : CoordIndex2 κ m → ℤ :=
  fun α => if h : (α.2 : ℕ) ≤ k then D (α.1, ⟨α.2, Nat.lt_succ_of_le h⟩) else 0

def addLowerEncoding (𝓔 : Finset (CoordIndex2 κ m → ℤ)) (N : ℕ) (targetEquations : Finset (CoordIndex2 κ k → ℤ)) (modulus_eq_step_mul_succ2 : ℕ) (x : weightedSimplex 𝓔 N)
    (γ : weightedSimplex targetEquations modulus_eq_step_mul_succ2) : weightedSimplex 𝓔 N :=
  (x.1, fun α => x.2 α + (extendByZero15 k (gridLiftInt targetEquations modulus_eq_step_mul_succ2 γ) α : ZMod N))

def translate5 (𝓔 : Finset (CoordIndex2 κ m → ℤ)) (N : ℕ) {N₁ : ℕ} (x : weightedSimplex 𝓔 N) (D : CoordIndex2 κ k → ZMod N₁) : weightedSimplex 𝓔 N :=
  (x.1, fun α => x.2 α + (extendByZero15 k (fun β => ((D β).val : ℤ)) α : ZMod N))

def gapWeight (m k : ℕ) : IntegralProjectivePoint → ℝ≥0
  | none => 0
  | some _ => ((m - k : ℕ) : ℝ≥0)

end Degrees

end ZetaTheory.BlockIndex3
