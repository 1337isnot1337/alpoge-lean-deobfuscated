/- Reading edition
Defines size constraints for imported models and polynomial states, selects their
distinguished coordinates and formulates a height bound for bounded polynomial quotients.
-/

import P.AdditionalResults.W.WeightedBlockHeights
import P.Vojta.C.ChartRepresentationsAndHypersurfaceModels
import P.Vojta.E.EffectiveAlgebraicSizePredicates
import P.Vojta.P.PeriodRepresentationModelData
import P.Arithmetic.A.AuxiliaryCertificatesAndSelectionMonotonicity

section

noncomputable section
namespace ArithmeticCore.V.Vojta
open StatementData NumberField Height MvPolynomial Module
open ArithmeticCore.UniformSelection.Core (ImportedModel)

def ImportedModelSize (g : ℕ) {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    (𝓜 : ImportedModel γ s Φ B) : Prop :=
  s + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g ∧ Bounded2 g 𝓜.dl ∧ UnivariateCoefficientBound g 𝓜.W ∧
    (∀ f, UnivariateCoefficientBound g (𝓜.el f)) ∧ ∀ β, Bounded2 g (𝓜.P β)

structure SumProductState (σ : Type) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  U : Finset γ
  H : γ → MvPolynomial γ ℤ
  T : Finset σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ

attribute [instance] SumProductState.fintype

def SumProductState.Size2 {σ : Type} (S : SumProductState σ) (g : ℕ) : Prop :=
  Fintype.card S.γ ≤ g ∧ (∀ j, Bounded2 g (S.H j)) ∧ ∀ i, Bounded2 g (S.R i)

def SumProductState.elimParamsVars {σ F : Type} (S : SumProductState σ) (c : S.γ → F) (t : σ → F) : S.U ⊕ S.T → F :=
  Sum.elim (fun j => c j) fun i => t i

def QuotientHeightBound (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι]
    (w : ι → F) (x : F),
  QuotOfSize2 g w x → ht x ≤ G g * (1 + ∑ l, ht (w l))

end ArithmeticCore.V.Vojta
