/- Reading edition
Defines number field sum-product bounds for three finite sets and for iterated sums and
products, including explicit constants expressed by towers of height nine.
-/

module
public import P.Consequences.N.NumberFieldSumProductStatements
public import P.AdditionalResults.E.ExplicitAbcTowerBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.ExplicitConstantsForm2
open Finset Module StatementData
open scoped Pointwise Classical

def SumProductWith2 (N₀ : ℕ → ℕ → ℕ) : Prop := ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
    #A ≤ N → #B ≤ N → #C ≤ N → N₀ d n ≤ N →
    (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A + B) ∨ (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A * C)

def ManyFoldWith2 (c : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ h d n : ℕ, 2 ≤ h → ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F ≤ d → ∀ A : Finset F, A.Nonempty →
    (#A : ℝ) ^ ((h : ℝ) - 1 / (n + 1)) ≤ c h d n * max (#(sums2 h A) : ℝ) (#(productSet h A) : ℝ)

def ThreeSets2 : Prop := SumProductWith2 fun d n => expTower 9 (10 ^ 9 * (n + 1) ^ 2 + d)

def ManyTerms2 : Prop := ManyFoldWith2 fun h d n => expTower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1)

end ArithmeticResults.SumProduct2.ExplicitConstantsForm2
