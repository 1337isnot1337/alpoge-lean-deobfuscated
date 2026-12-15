/- Reading edition
Variant defining the valuation approximation property for scaled torsion coordinates by
truncated q-expansion sums, with an alternative expansion predicate, and proving
monotonicity in the bound.
-/

module
public import P.Consequences.A.AlgebraicFrickeValuesFromTorsionPart3

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F L : Type} [Field F] [Field L] [Algebra F L]

def FrickeValuationApprox {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) {Ω : Type} [Field Ω] [Algebra L Ω]
    (ν : AddValuation Ω (WithTop ℝ)) (κ : cyclotomicIntegers p →+* L) (x : Ω) (g : SL(2, ℤ)) (Λ : ℝ) :
    Prop :=
  ∀ (k : Fin 3) (a : Fin 2 → ZMod p) (β : ℕ → cyclotomicIntegers p), a ≠ 0 →
    HasShiftedQExpansion p p (fun τ => frickeScale k p *
      frickeFunction k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a) τ) (fun i => β i) →
    ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ((Λ : ℝ) : WithTop ℝ) ≤
      ν (algebraMap L Ω ((frickeScale k p : L) * algebraicFrickeValue2 e k a) * x ^ p -
        ∑ i ∈ Finset.range (D + 1), algebraMap L Ω (κ (β i)) * x ^ i)

theorem FrickeValuationApprox.mono {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} {Ω : Type} [Field Ω] [Algebra L Ω]
    {ν : AddValuation Ω (WithTop ℝ)} {κ : cyclotomicIntegers p →+* L} {x : Ω} {g : SL(2, ℤ)}
    {Λ Λ' : ℝ} (h : FrickeValuationApprox e ν κ x g Λ) (hΛ : Λ' ≤ Λ) : FrickeValuationApprox e ν κ x g Λ' := by
  intro k a β ha hβ
  obtain ⟨D₀, hD⟩ := h k a β ha hβ
  exact ⟨D₀, fun D hDAux => le_trans (WithTop.coe_le_coe.2 hΛ) (hD D hDAux)⟩

end ArithmeticResults
