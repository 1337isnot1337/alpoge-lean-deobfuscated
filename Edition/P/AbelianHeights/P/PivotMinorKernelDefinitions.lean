/- Reading edition
Defines the k×k pivot minor of a matrix selected by a column choice and row equivalence,
the adjugate-based kernel row entries, and two statements about kernel minors and
specialisation under adjoining ratios.
-/

module
public import P.AbelianHeights.A.ArchimedeanBoundInterfaces

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ConeHeightReduction

open MvPolynomial Matrix ArithmeticCore.V.Vojta

def pivotMinor {R Q : Type} [CommRing R] {g k : ℕ} (A : Fin g → Q → R) (col : Fin k → Q)
    (σ : Fin (g - k) ⊕ Fin k ≃ Fin g) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j => A (σ (.inr i)) (col j)

def kernelRowEntry {R Q : Type} [CommRing R] {g k : ℕ} (A : Fin g → Q → R) (col : Fin k → Q)
    (σ : Fin (g - k) ⊕ Fin k ≃ Fin g) (i : Fin (g - k)) (j : Fin g) : R :=
  Sum.elim (fun i' => if i = i' then (pivotMinor A col σ).det else 0)
    (fun s => -(((fun t => A (σ (.inl i)) (col t)) ᵥ* (pivotMinor A col σ).adjugate) s)) (σ.symm j)

def kernelMinorStatement : Prop :=
  ∀ (K Q E : Type) [Field K] (g k : ℕ) (A : Fin g → Q → K) (C : E → Fin g → K) (E₀ : Fin g → E) (P : K)
    (col : Fin k → Q), P ≠ 0 → (∀ i j, C (E₀ i) j = if i = j then P else 0) →
    isMaximalNonzeroMinor (fun e q => P⁻¹ * ∑ j, C e j * A j q) col →
    k ≤ g ∧ ∃ σ : Fin (g - k) ⊕ Fin k ≃ Fin g, (pivotMinor A col σ).det ≠ 0 ∧
      (∀ i q, ∑ j, kernelRowEntry A col σ i j * A j q = 0) ∧
      ∀ I : Fin k → E, (pivotMinor A col σ).det ^ (g - k) *
          (Matrix.of fun a b => ∑ j, C (I a) j * A j (col b)).det =
        (pivotMinor A col σ).det *
          (Matrix.of fun a b => Sum.elim (kernelRowEntry A col σ) (fun i => C (I i)) a (σ b)).det

def specialisationRatioStatement : Prop :=
  ∀ (ι J K F : Type) [Fintype J] [Field K] [Field F] (w : ι → K) (x : ι → F) (a b : J → MvPolynomial ι ℤ),
    Specialises2 w x → (∀ j, aeval w (b j) ≠ 0) → (∀ j, aeval x (b j) ≠ 0) →
      Specialises2 (Sum.elim w fun j => aeval w (a j) / aeval w (b j))
        (Sum.elim x fun j => aeval x (a j) / aeval x (b j))

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ConeHeightReduction
