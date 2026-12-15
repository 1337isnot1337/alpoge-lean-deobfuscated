/- Reading edition
Derives a bounded statement for reduction data at primes from a given witness and
power-of-two constraints, provided the auxiliary level index is suitably small.
-/

import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.E.EffectivePrimeBoundInstances

set_option autoImplicit false
namespace PureShimuraBounds2.QuantitativeReduction
open PureShimura2 PureShimura2.LatticeModel PureShimuraBounds2.Y
theorem bound_of_pow_two_constraints [TenVarPoly] {S : KernelTestBounds} {j k : ℕ} {X : Prop} {P : ∀ {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime], Environment D C p → ℕ → Prop} {e : X = forAllLargePrimeData P}
    (o : X) (h : FiniteGrowthAlgebra.EffectivePrimeBound (FiniteGrowthAlgebra.PowerOfTwoConstraints · j) X e) [Le 3 k] (a : j ≤ 16384 := by decide) : ∀ (D : Datum2) (C : D.ThetaFamilyData) (g : DominatesLogIterates D C), Top.IsVariableOrZero D →
    ExponentVector ((Condition D).conj2 ((Condition C).conj2 ((Condition g).conj2 S))) k Condition fun c => 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime] (e : Environment D C p), e.toDominatesLogIterates = g → c < p → P e c :=
  fun D C g s => bracket2 1 ((e ▸ o) D C g s) fun R b t => (h D C g s R ⟨b, t.2.2.1.1, t.2.2.1.2.1, t.2.2.1.2.2.1⟩).imp fun _ h =>
    ⟨h.1.trans (AlgebraicHeight.iterate_le_A_one_of_large b a), h.2⟩
end PureShimuraBounds2.QuantitativeReduction
