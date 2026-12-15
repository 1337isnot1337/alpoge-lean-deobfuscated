/- Reading edition
Defines normalized power coordinates, products of symmetric terms and propositions about
spreading solutions over finitely generated subalgebras, base change compatibility and how
these inputs yield finite type valuation data.
-/

import P.GeometricBounds.G.GenusSystemsAndPointHeightBounds

noncomputable section

open MvPolynomial

namespace ArithmeticCore.MilnorWood2.Cone

def symm {R ι : Type} [CommRing R] [Fintype ι] (a : ι → R) (n : ℕ) (k : Fin n) : R :=
  (Finset.univ.val.map a).esymm (k + 1) ^ (n.factorial / (k + 1))

def SymmetricFunctionValuations : Prop := ∀ (L ι : Type) [Field L] [Fintype ι] [Nonempty ι] (a : ι → L) (n : ℕ), Fintype.card ι ≤ n →
  (∀ O : ValuationSubring L, (∀ i, ∃ k, O.valuation (a i) ^ n.factorial ≤ O.valuation (symm a n k)) ∧
    ∀ k, ∃ i, O.valuation (symm a n k) ≤ O.valuation (a i) ^ n.factorial) ∧
  ∀ (K : Type) [Field K] [Algebra K L] [IsGalois K L], (∀ σ : L ≃ₐ[K] L, ∃ e : ι ≃ ι, σ ∘ a = a ∘ e) →
    ∀ k, symm a n k ∈ (algebraMap K L).range

namespace System
variable (Q : System) {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (S : ι → Fin Q.r) (z : ι → Fin Q.N → R)

def normalizedPower (i : ι) (p : Fin Q.N) : R := if p ∈ Q.additional_joint_input_proof then z i p ^ (Q.W / (Q.wt p).toNat) else 0
def optionalCoordDeltaFactor (i : ι) (p : Option (Fin Q.N) × Option (Fin Q.q)) : R :=
  p.1.elim 1 (z i) * p.2.elim 1 fun l => aeval (z i) (Q.δ (S i) l)
def coordProduct3 (t : ι → Fin Q.N) : R := ∏ i, Q.normalizedPower z i (t i)
def den (t : ι × (ι → Fin Q.N)) : R := ∏ i ∈ Finset.univ.erase t.1, Q.normalizedPower z i (t.2 i)
def badLocus (t : ι → Option (Fin Q.N) × Option (Fin Q.q)) : R := ∏ i, Q.optionalCoordDeltaFactor S z i (t i)
def distinguishedDeltaProduct (t : (ι × Fin Q.q) × (ι → Option (Fin Q.N) × Option (Fin Q.q))) : R :=
  aeval (z t.1.1) (Q.δ (S t.1.1) t.1.2) * ∏ i ∈ Finset.univ.erase t.1.1, Q.optionalCoordDeltaFactor S z i (t.2 i)

end System

def DiscriminantValuationCriterion : Prop := ∀ (Q : System) (L ι : Type) [Field L] [CharZero L] [Fintype ι] [DecidableEq ι]
  (S : ι → Fin Q.r) (z : ι → Fin Q.N → L) (x : Fin Q.N → L), Q.BoxEstimates → Q.IsPoint2 x →
  Q.forms2 x = Set.range (fun i => (S i, z i)) → (∃ t, Q.coordProduct3 z t ≠ 0) ∧ (∃ t, Q.den z t ≠ 0) ∧ (∃ t, Q.distinguishedDeltaProduct S z t ≠ 0) ∧
    ∀ O : ValuationSubring L, (∀ t, ∃ t', O.valuation (Q.distinguishedDeltaProduct S z t) ≤ O.valuation (Q.badLocus S z t')) ∧
      (∀ a, Q.ImportedBelow x O a ↔ ∀ t', ∃ t, O.valuation (a ^ Q.W * Q.den z t') ≤ O.valuation (Q.coordProduct3 z t)) ∧
      (Q.Good x O ↔ ∃ t', ∀ t, O.valuation (Q.badLocus S z t) ≤ O.valuation (Q.distinguishedDeltaProduct S z t'))

def FiniteSolutionsSpreadOut : Prop := ∀ (Q : System) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : Fin Q.N → K), Q.BoxEstimates →
  Q.IsPoint2 x → (Q.forms2 x).Finite ∧ ∃ T : Finset K, ∀ R : Subalgebra ℚ K, (T : Set K) ⊆ R → ∃ (x' : Fin Q.N → R)
    (z : Q.forms2 x → Fin Q.N → R), (∀ p, (x' p : K) = x p) ∧ (∀ i p, (z i p : K) = i.1.2 p) ∧
      ∀ (L : Type) [Field L] (ρ : R →+* L), Q.IsPoint2 (ρ ∘ x') ∧ Q.forms2 (ρ ∘ x') = Set.range fun i => (i.1.1, ρ ∘ z i)

def SpecializationExtendsToAlgebraic : Prop := ∀ (K L : Type) [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
  [Algebra.IsAlgebraic K L] (T₀ : Finset K) (T : Finset L), ∃ (R₀ : Subalgebra ℚ K) (R : Subalgebra ℚ L) (j : R₀ →+* R),
    R₀.FG ∧ (T₀ : Set K) ⊆ R₀ ∧ (T : Set L) ⊆ R ∧ (∀ a, (j a : L) = algebraMap K L a) ∧
      ∀ (M : Type) [Field M] [IsAlgClosed M] (ρ₀ : R₀ →+* M), ∃ ρ : R →+* M, ρ.comp j = ρ₀

def BaseChangeCompatibility2 : Prop := ∀ (Q : System) (L M : Type) [Field L] [Field M] (ρ : L →+* M) (x : Fin Q.N → L),
  (Q.IsPoint2 (ρ ∘ x) ↔ Q.IsPoint2 x) ∧ (∀ z ∈ Q.forms2 x, (z.1, ρ ∘ z.2) ∈ Q.forms2 (ρ ∘ x)) ∧
  (Q.IsSplitAlong x → Q.IsSplitAlong (ρ ∘ x) ∧ (Q.forms2 (ρ ∘ x)).encard = (Q.forms2 x).encard ∧ ∀ O : ValuationSubring M,
    (∀ a, Q.ImportedBelow (ρ ∘ x) O (ρ a) ↔ Q.ImportedBelow x (O.comap ρ) a) ∧ (Q.Good (ρ ∘ x) O ↔ Q.Good x (O.comap ρ)))

def TowerFinitenessImpliesSpreading : Prop := Genus2.DualNumberLifting → FiniteSolutionsSpreadOut
def InputsImplyFiniteTypeValuation : Prop := SymmetricFunctionValuations → DiscriminantValuationCriterion → FiniteSolutionsSpreadOut → SpecializationExtendsToAlgebraic → BaseChangeCompatibility2 → Genus2.FiniteTypeValuationData

end ArithmeticCore.MilnorWood2.Cone
