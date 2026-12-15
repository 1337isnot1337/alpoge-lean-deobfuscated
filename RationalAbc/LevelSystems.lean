import RationalAbc.FirstFamily
import RationalAbc.LevelAssembly

/-!
# One system for the family laws and the single lifts

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M27798:39–45.
The same system of combinations supplies the first family and the
targets for every individual lift. We expose one common witness for the
abstract level predicate. Reading back the rules of an arbitrary size
witness additionally uses the forward implication in LocalModel.interpret.
-/

open scoped NNReal
noncomputable section
namespace RationalAbcReading.Preliminary.Levels
open ResidueSampling

variable {A : ArithmeticData} {n : ℕ} {G : Geometry A}

/-- Identify the operations and the meaning of the abstract family predicate
in a concrete arithmetic model. These identifications are explicit inputs. -/
structure LocalModel (G : Geometry A) where
  fibre : ∀ P, Exchange.Geometry A P
  add_eq : ∀ P, (fibre P).add = G.localAdd P
  scale_eq : ∀ P, (fibre P).scale = G.localScale P
  scale_zero : ∀ P x, (fibre P).scale 0 x = A.reduce P G.origin
  interpret : ∀ P {n : ℕ} (ζ : ResidueFamily A.Ω (A.Fibre P) P n) (κ κ₁ : ℝ) (r : ℝ≥0),
    A.familyRules P ζ κ κ₁ r ↔ Exchange.FamilyRules (fibre P) ζ κ κ₁ r

theorem LocalModel.witness_rules (D : LocalModel G) (S : SizeWitness A n)
    {P : Nat.Primes} (hp : P ∈ S.primes) :
    Exchange.FamilyRules (D.fibre P) (S.ζ P) S.κ S.κ₁ S.lam :=
  (D.interpret P _ _ _ _).1 (S.family_rules P hp)

-- P.M27798:21–22, 43. Collapse means multiplying each input weight
-- by the lower endpoint independently at each level (P.M46990:78–79).
structure Systems (D : LocalModel G) (W : SizeWindow A n) where
  atPrime : ∀ P : Nat.Primes, W.J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * W.J ^ 10 →
    Exchange.LevelSystem (D.fibre P) n (mesh W.t) W.Λ
  collapsed : ∀ P h₁ h₂, @Eq (ResidueFamily A.Ω (A.Fibre P) P n)
    (W.ζ P) (Exchange.collapse (atPrime P h₁ h₂))

-- P.M27798:133–145, 151. Scaling by zero gives the zero combination.
def Systems.combinations {D : LocalModel G} {W : SizeWindow A n} (F : Systems D W) :
    Combinations G W where
  comb P h₁ h₂ E := (F.atPrime P h₁ h₂).comb E
  zero P h₁ h₂ E hE := by
    simpa only [zero_smul, D.scale_zero] using (F.atPrime P h₁ h₂).smul E 0 0 hE
  add P h₁ h₂ E a b hE := by
    rw [← D.add_eq P]
    exact (F.atPrime P h₁ h₂).add E a b hE
  scale P h₁ h₂ E a u hE := by
    rw [← D.scale_eq P]
    exact (F.atPrime P h₁ h₂).smul E a u hE
  induced P h₁ h₂ E a :=
    congrArg (fun ξ : ResidueFamily A.Ω (A.Fibre P) P n => ξ E a) (F.collapsed P h₁ h₂)

-- P.M27798:43–45. Open the level predicate stored in a size window.
def CommonSupply (D : LocalModel G) : Prop :=
  ∀ {n : ℕ} (W : SizeWindow A n), A.levelLifts W.C W.J W.t W.Λ W.ζ → ∃ F : Systems D W,
    ∀ (l : W.Λ) (j : Fin n) (z : ℝ) (L : A.Ω → ℤ), W.C * W.t ≤ z → z ≤ 2 * W.J →
      (fromArithmetic A).BoxTest W.J z L → ∃ y bad, SingleLift G W F.combinations l j z L y bad

variable {D : LocalModel G}

theorem CommonSupply.single (H : CommonSupply D) : SingleSupply G := by
  intro n W
  obtain ⟨F, lifts⟩ := H W W.liftData.lifts
  exact ⟨F.combinations, lifts⟩

theorem CommonSupply.realized (H : CommonSupply D) : Exchange.Realized A := by
  intro n W P h₁ h₂
  obtain ⟨F, _⟩ := H W W.liftData.lifts
  exact ⟨D.fibre P, F.atPrime P h₁ h₂, F.collapsed P h₁ h₂, fun ξ κ κ₁ l =>
    (D.interpret P ξ κ κ₁ l).2⟩

theorem size_construction_of_systems (h : fromArithmetic A = Coordinates.experiment)
    (hc : A.heightBound 2000) (supply : ArithmeticSupply A)
    (degree_nn : ∀ {y}, A.regular y → 0 ≤ A.degree y)
    (data : CommonSupply D) (exchange : ExchangeLaw A) : SizeConstruction (CertifiedSizes A) :=
  size_construction_of_single_supply G h hc supply degree_nn data.single
    (Exchange.first_family_laws data.realized) exchange

end RationalAbcReading.Preliminary.Levels
