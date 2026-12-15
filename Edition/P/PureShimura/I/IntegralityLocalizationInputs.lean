/- Reading edition
Packages local integrality data for a semisimple part into a structure with
representations and group actions, and states that finite-index row-span conditions bound
the integrality denominator of the whole subalgebra.
-/

import P.PureShimura.L.LieTheoreticInputStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryPolynomial2
open Matrix
open Lie (monoElt Sub)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def TraceFormReductiveCriterionAlgClosed : Prop := ForallCharZeroLie fun F _ 𝔤 _ _ => IsAlgClosed F → ∀ m (ρ : 𝔤 →ₗ⁅F⁆ SquareMatrix m F),
  (∀ x ∈ Submodule.span F {z | ∃ a r : 𝔤, (∀ b, (ρ r * ρ b).trace = 0) ∧ z = ⁅a, r⁆}, IsNilpotent (ρ x)) ∧
  ((∀ r, (∀ b, (ρ r * ρ b).trace = 0) → r = 0) → LieAlgebra.IsKilling F (LieAlgebra.derivedSeries F 𝔤 1) ∧
    IsCompl (LieAlgebra.derivedSeries F 𝔤 1) (LieAlgebra.center F 𝔤))
structure Loc {n : ℕ} (L : LieLattice2 n) (ι : Type) [Fintype ι] [DecidableEq ι] (c₀ : ℕ) {K : Type} [Field K]
    (O : ValuationSubring K) (β : K) (U : Condition n K) where
  Z : Condition n K
  𝔢 : Condition n K
  𝔰 : Condition n K
  e : Fin n → SquareMatrix n K
  ρ : Vec2 n K →ₗ[K] Matrix ι ι K
  Γ : Subgroup (GL (Fin n) K × GL ι K)
  hCompatible13 : CenterSemisimpleSplitting L c₀ Z 𝔢 U 𝔰
  tor : DiagonalTorsion L O β Z 𝔰 e
  wittVariables : β ∈ O ∧ DualityCondition L O β 𝔢
  rep : Set.InjOn ρ U ∧ ∀ x ∈ U, (∀ x' ∈ U, ρ (monoElt L K x x') = ρ x * ρ x' - ρ x' * ρ x) ∧ (Support2 O x → IsIntegralMatrix2 O (β • ρ x)) ∧
    ((∀ a ∈ U, IsIntegralMatrix2 O (ρ a) → (ρ x * ρ a).trace ∈ O) → IsIntegralMatrix2 O (β • ρ x))
  grp : ∀ γ ∈ Γ, IsIntegralMatrix2 O γ.1.1 ∧ IsIntegralMatrix2 O γ.2.1 ∧ ∀ x ∈ U, γ.1.1 *ᵥ x ∈ U ∧ (x ∈ 𝔰 ⊔ 𝔢 → γ.1.1 *ᵥ x ∈ 𝔰 ⊔ 𝔢) ∧
    γ.2.1 * ρ x = ρ (γ.1.1 *ᵥ x) * γ.2.1
def Loc.SpannedByBounded {n : ℕ} {L : LieLattice2 n} {ι : Type} [Fintype ι] [DecidableEq ι] {c₀ : ℕ} {K : Type} [Field K]
    {O : ValuationSubring K} {β : K} {U : Condition n K} (d : Loc L ι c₀ O β U) : Prop :=
  ∀ Γ' ≤ d.Γ, Γ'.relIndex d.Γ ≠ 0 → Γ'.relIndex d.Γ ≤ Fintype.card ι →
    (∃ π : K, π ≠ 0 ∧ ∀ γ ∈ d.Γ, IsIntegralMatrix2 O (π⁻¹ • (γ.2.1 - 1)) → γ ∈ Γ') →
    ∀ x ∈ U, IsIntegralMatrix2 O (d.ρ x) → β • d.ρ x ∈ Submodule.span O ((·.2.1) '' (Γ' : Set (GL (Fin n) K × GL ι K)))
def jacobsonEtaleLiftsUnderLocalization : Prop := ∀ n (L : LieLattice2 n) (ι : Type) [Fintype ι] [DecidableEq ι] (c₀ : ℕ), (periodPoints2 L).Nonempty → ∃ c : ℕ,
  ∀ (O : ValuationSubring ℂ) β U (d : Loc L ι c₀ O β U), d.SpannedByBounded → DualityCondition L O ((c.factorial * β) ^ c) U

end PureShimura2.BinaryPolynomial2
