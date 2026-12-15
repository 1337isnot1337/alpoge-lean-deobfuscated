/- Reading edition
States that k-linear independence of elements of k[t] persists over an extension field
when t is algebraically independent, and that integral elements over k[t] inside E[t]
already lie in k[t].
-/

module
public import P.AbelianHeights.R.ReductionStepStatementsPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2.CompositumFractionSpec
open IntermediateField

def LinIndepOverAlgIndepField : Prop := ∀ (k E Ω : Type) [Field k] [Field E] [Field Ω] [Algebra k E]
  [Algebra k Ω] [Algebra E Ω] [IsScalarTower k E Ω] (g : ℕ) (t : Fin g → Ω), AlgebraicIndependent E t →
  ∀ (n d : ℕ) (c : Fin n → Fin d → Ω), (∀ i j, c i j ∈ adjoin k (Set.range t)) → LinearIndependent k c →
    ∀ e : Fin n → E, (∀ j, ∑ i, algebraMap E Ω (e i) * c i j = 0) → e = 0

def AdjoinQuotientIntegrality : Prop := ∀ (k E Ω : Type) [Field k] [IsAlgClosed k] [Field E] [Field Ω] [Algebra k E]
  [Algebra k Ω] [Algebra E Ω] [IsScalarTower k E Ω] (g : ℕ) (t : Fin g → Ω), AlgebraicIndependent E t →
  ∀ z ∈ adjoin E (Set.range t), IsIntegral (adjoin k (Set.range t)) z → z ∈ adjoin k (Set.range t)

end ArithmeticCore.AbelianHeights2.Semistable2.CompositumFractionSpec
