import RationalAbc.WeightedPoint.Vanishing

/-!
# The membership statements in the two stages

Project 11, P.M41697. The binary coordinates occupy the first two
slots of the larger integer point. At stage one, the generators are
powers of the factor bases. At stage two, only the two linear forms
Y and X + Y are active. The weight bounds are imposed in both stages.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support RationalAbcReading.WeightedPoint

noncomputable section

namespace RationalAbcReading.Membership

-- Project 11 · P.M41697 · lines 39–40
section Embedding
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

-- Embed the binary variables into the first two slots of the larger point.
def embedTwoVariables : WittCoordinatePolynomial K (constantDepth 2 (m + 1)) →ₐ[K]
    WittCoordinatePolynomial K fun _ : VariableIndex r => m + 1 :=
  evalWitt K _ fun i => wittVariables p (fun _ : VariableIndex r => m + 1) K (.inl i)

end Embedding

-- Project 11 · P.M41697 · lines 55–58
-- Embedding preserves weight bounds and commutes with the Frobenius lift.
def WeightTransferSpec : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ),
  (∀ (τ : VariableIndex r → ℝ) (γ : ℝ) (P : WittCoordinatePolynomial K (constantDepth 2 (m + 1))),
    P ∈ weightAtMost p _ K (fun i => τ (.inl i)) γ →
    embedTwoVariables p K r m P ∈ weightAtMost p _ K τ γ) ∧
  ∀ f : MvPolynomial (Fin 2) K, embedTwoVariables p K r m (liftForm p _ K f) =
    liftForm p _ K (rename Sum.inl f)

-- Project 11 · P.M41697 · lines 60–71
-- Isolate one power factor by a substitution. The discrepancy in evaluating
-- a binary polynomial is accounted for by the corresponding relation.
def FactorSubstitution : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (v : Fin 3) (e : Fin r),
  ∃ ψ : WittCoordinatePolynomial K (constantDepth 3 (m + 1)) →ₐ[K]
      WittCoordinatePolynomial K fun _ : VariableIndex r => m + 1,
    ψ (X (vanishingCoord m)) = X ⟨(.inr (.inr (v, e)), 0), Nat.succ_pos m⟩ ∧
    (∀ (γ : ℝ) (Q : WittCoordinatePolynomial K (constantDepth 3 (m + 1))), 0 ≤ γ →
      Q ∈ weightAtMost p _ K 1 γ → ψ Q ∈ weightAtMost p _ K 1 ((r ^ 2 + 1) * γ)) ∧
    ∀ P : WittCoordinatePolynomial K (constantDepth 2 (m + 1)), embedTwoVariables p K r m P =
      evalWitt K _ (mapFamily (ψ : _ →+* _) (vanishingPoint p K m v (e + 1)) +
        Pi.single (![0, 1, 0] v) (wittRelations p K r m v)) P

def SubstitutionWeightBounds : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ),
  (∀ (v : Fin 3) (e : ℕ) (γ : ℝ) (P : WittCoordinatePolynomial K (constantDepth 2 (m + 1))),
    0 ≤ γ → P ∈ weightAtMost p _ K 1 γ →
    evalWitt K _ (vanishingPoint p K m v e) P ∈ weightAtMost p _ K 1 ((e + 1) * γ)) ∧
  ∀ (γ : ℝ) (Q : WittCoordinatePolynomial K fun _ : Fin 3 => m + 1), 0 ≤ γ → Q ∈ weightAtMost p _ K 1 γ →
    evalWitt K _ (wittRelations p K r m) Q ∈ weightAtMost p _ K 1 ((r ^ 2 + 1) * γ)

-- Project 11 · P.M41697 · lines 73–81
-- Use vanishing to get divisibility by the G-th power modulo the relation
-- space, with a weight bound on the multiplier.
def FactorMembership : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (r m N G k : ℕ) (v : Fin 3) (e : Fin r) (g : ℝ)
  (P : WittCoordinatePolynomial K (constantDepth 2 (m + 1))),
    (r + 2) ^ 3 * (N + 1) ≤ k → P ∈ weightAtMost p _ K 1 N → P ∈ vanishingConditions p K m v (e + 1) g →
  (G : ℝ) + (e + m + 2) ≤ g → embedTwoVariables p K r m P ∈
    (Submodule.span K {liftForm p _ K (X (.inr (.inr (v, e)))) ^ G} ⊔
      relationSpace p K (m + 1) k (wittRelations p K r m)) *
      weightAtMost p _ K 1 k

-- Every member of the certificate space has to pass the first stage.
def FirstStageMembership : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m D N κ k : ℕ) (τ : VariableIndex r → ℝ), 1 ≤ m →
  2 * D ≤ N → requiredSize r N κ ≤ k → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → ∀ P ∈ certificateSpace p K r m D N,
    embedTwoVariables p K r m P ∈ stageSpace p K r m D N κ k τ 1

-- Project 11 · P.M41697 · lines 111–113
def FactorMembershipReduction : Prop := FactorSubstitution → SubstitutionWeightBounds → FactorMembership
def FirstStageImplication : Prop := WeightTransferSpec → FactorMembership → FirstStageMembership
def SecondStageReduction : Prop := WeightTransferSpec → FirstStageMembership → SecondStageMembership

end RationalAbcReading.Membership
