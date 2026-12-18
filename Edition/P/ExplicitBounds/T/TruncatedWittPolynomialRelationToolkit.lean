/- Reading edition
Defines toolkit properties of truncated Witt polynomial rings. The definitions cover
denominator clearing operators, derivative bounds, renaming, homogenization and extension
data. The reduction statements at the end are propositions. Nothing is proved here.
-/

import P.ExplicitBounds.W.WittLiftsAndLocalTowerCriteria
import P.ExplicitBounds.M.ModularDualLatticeBoundStatements

noncomputable section
namespace ArithBounds.Construction6
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

abbrev TruncWittPoly (ι : Type) : Type := CoordPolynomial K fun _ : ι => n

def wittEval {S : Type} [CommRing S] [Algebra K S] (x : α → WittVector p S) :
    MvPolynomial α (WittVector p K) →+* WittVector p S :=
  eval₂Hom (WittVector.map (algebraMap K S)) x

def renameWittVariables {σ ι : Type} (e : σ → ι) : TruncWittPoly K n σ →ₐ[K] TruncWittPoly K n ι :=
  ev K _ fun s => wittVariables p _ K (e s)

variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

def clearedFractionVector : CoordinateFamily p β (TruncWittPoly K n (α ⊕ β)) := fun l =>
  wittEval p K (fun a => wittVariables p _ K (.inl a)) den * wittVariables p _ K (.inr l) -
    wittEval p K (fun a => wittVariables p _ K (.inl a)) (num l)

def denominatorPower : TruncWittPoly K n (α ⊕ β) :=
  (wittEval p K (fun a => wittVariables p _ K (.inl a)) den).coeff 0 ^ p ^ (n - 1)

def vanishesOnGraph (A : TruncWittPoly K n (α ⊕ β)) : Prop :=
  ∀ (S : Type) [Field S] [Algebra K S] (x : CoordinateFamily p (α ⊕ β) S),
    (wittEval p K (x ∘ .inl) den).coeff 0 ≠ 0 →
    (∀ l, wittEval p K (x ∘ .inl) den * x (.inr l) = wittEval p K (x ∘ .inl) (num l)) →
    ev K _ x A = 0

def relationSubmodule {ι κ : Type} (t : ℝ) (k : ℕ) (r : CoordinateFamily p κ (TruncWittPoly K n ι)) :
    Submodule K (TruncWittPoly K n ι) :=
  (weightAtLeast p (fun _ : κ => n) K 1 t ⊓ weightAtMost p (fun _ : κ => n) K 1 k).map
    (ev K (fun _ : κ => n) r).toLinearMap

def WittDenominatorClearingOperator [Fintype α] [Fintype β] : Prop :=
  ∀ c t : ℕ, 0 < n → 0 < t → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
    denominatorPower p K n (β := β) den ≠ 0 →
    ∃ T : TruncWittPoly K n (α ⊕ β) →ₗ[K] TruncWittPoly K n (α ⊕ β),
      (∀ N A, T (renameWittVariables p K n .inl N * A) = renameWittVariables p K n .inl N * T A) ∧
      T 1 = denominatorPower p K n den ^ (n * t) ∧
      (∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
        A ∈ weightAtMost p _ K τ γ → T A ∈ weightAtMost p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))) ∧
      ∀ (b : ℕ) A, t ≤ b → A ∈ weightAtMost p _ K 1 b → vanishesOnGraph p K n den num A →
        denominatorPower p K n den ^ (n * (b - t)) * T A ∈
          relationSubmodule p K n t b (clearedFractionVector p K n den num) * weightAtMost p _ K 1 (b + n * c * b : ℕ)

def WittDerivativeWeightBound : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ)
    (t b : ℝ) (I : WittMultiIndex fun _ : ι => n) (A : TruncWittPoly K n ι), (∀ i, (F i).totalDegree ≤ c) →
    A ∈ relationSubmodule p K n t k (fun i => wittEval p K (wittVariables p _ K) (F i)) * weightAtMost p _ K 1 b →
    D p K I A ∈ relationSubmodule p K n (t - indexWeight p 1 I) k (fun i => wittEval p K (wittVariables p _ K) (F i)) *
      weightAtMost p _ K 1 (b + c * k)

def derivativeDenominatorBound : Prop :=
  ∀ {ι : Type} [Fintype ι] (F : MvPolynomial ι (WittVector p K)) (c e : ℕ) (A : TruncWittPoly K n ι)
    (I : WittMultiIndex fun _ : ι => n), 0 < n → F.totalDegree ≤ c → indexWeight p 1 I < e →
    let g := (wittEval p K (wittVariables p _ K) F).coeff 0 ^ p ^ (n - 1)
    g ^ e * D p K I A ∈
        Submodule.span K {x | ∃ I', indexWeight p 1 I' ≤ indexWeight p 1 I ∧ x = D p K I' (g * A)} *
          weightAtMost p _ K 1 (c * e : ℕ) ∧
      ∀ (a : ℕ) (b : ℝ), A ∈ weightAtMost p _ K 1 b →
        D p K I (g ^ (a + e) * A) ∈ Submodule.span K {g ^ a} * weightAtMost p _ K 1 (b + c * e)

def renameCompatibility : Prop :=
  ∀ {σ ι : Type} [Fintype σ] [Fintype ι] (e : σ → ι), Function.Injective e →
    (∀ (τ : ι → ℝ) γ A, A ∈ weightAtMost p _ K (τ ∘ e) γ → renameWittVariables p K n e A ∈ weightAtMost p _ K τ γ) ∧
    (∀ I, ∃ I', indexWeight p 1 I' = indexWeight p 1 I ∧
      ∀ A, renameWittVariables p K n e (D p K I A) = D p K I' (renameWittVariables p K n e A)) ∧
    (∀ (S : Type) [CommRing S] [Algebra K S] (x : CoordinateFamily p ι S) A,
      ev K _ x (renameWittVariables p K n e A) = ev K _ (x ∘ e) A) ∧
    (∀ h, renameWittVariables p K n e (wittFrobeniusSubstitution p _ K h) = wittFrobeniusSubstitution p _ K (rename e h)) ∧
    ∀ {κ κ' : Type} (e' : κ → κ') (r : CoordinateFamily p κ (TruncWittPoly K n σ))
      (r' : CoordinateFamily p κ' (TruncWittPoly K n ι)) (k : ℕ), Function.Injective e' →
      (∀ i, coeffsAgreeBelow n (WittVector.map (renameWittVariables p K n e).toRingHom (r i)) (r' (e' i))) →
      (ArithmeticCore.relationSpace p K n k r).map (renameWittVariables p K n e).toLinearMap ≤ ArithmeticCore.relationSpace p K n k r'

def homogenizationExists : Prop :=
  ∀ {ζ : Type} [Fintype ζ] (k : ℕ) (R : TruncWittPoly K n ζ), 0 < n → R ∈ weightAtMost p _ K 1 k →
    ∃ R' : TruncWittPoly K n (Option ζ), R' ∈ exactWeight p _ K 1 (n * k : ℕ) ∧ (R ≠ 0 → R' ≠ 0) ∧
      ∀ (S : Type) [Field S] [Algebra K S] (x : CoordinateFamily p (Option ζ) S) (y : CoordinateFamily p ζ S),
        (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
        ev K _ x R' = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R

def coordinatePower (a : α) : TruncWittPoly K n (α ⊕ β) :=
  (wittVariables p (fun _ : α ⊕ β => n) K (.inl a)).coeff 0 ^ p ^ (n - 1)

structure IsAdmissiblePolynomial {σ φ : Type} (e : σ → α) (u : φ → α) (k : ℕ)
    (P : TruncWittPoly K n (α ⊕ β)) : Prop where
  deg : P ∈ weightAtMost p _ K 1 k
  loc : ∀ f, ∃ R ∈ weightAtMost p _ K 1 k,
    vanishesOnGraph p K n den num (P - coordinatePower p K n (u f) * R)
  top : ∃ (Q : TruncWittPoly K n σ) (γ : ℝ) (A : TruncWittPoly K n α) (j : ℕ), j ≤ k ∧ Q ≠ 0 ∧
    Q ∈ exactWeight p _ K 1 γ ∧ γ ≤ k ∧ A ∈ weightAtMost p _ K 1 k ∧
    vanishesOnGraph p K n den num (denominatorPower p K n den ^ j *
      renameWittVariables p K n (fun s => .inl (e s)) Q - renameWittVariables p K n .inl A * P)

structure IsExtensionData {σ φ : Type} (e : σ → α) (u : φ → α) (a t κ E k' : ℕ)
    (P : TruncWittPoly K n (α ⊕ β)) (𝒳 : Submodule K (TruncWittPoly K n (α ⊕ β))) : Prop where
  deg : 𝒳 ≤ weightAtMost p _ K 1 k'
  tau : ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → 0 ≤ γ →
    P ∈ weightAtMost p _ K τ γ → 𝒳 ≤ weightAtMost p _ K τ (a * γ + t₀ * t)
  loc : ∀ f, ∀ X ∈ 𝒳, ∃ B ∈ weightAtMost p _ K 1 k', coordinatePower p K n (u f) ^ a * B ∈ weightAtMost p _ K 1 k' ∧
    denominatorPower p K n den ^ E * (X - coordinatePower p K n (u f) ^ a * B) ∈
      ArithmeticCore.relationSpace p K n k' (clearedFractionVector p K n den num) * weightAtMost p _ K 1 k'
  top : ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
    denominatorPower p K n den ^ E * wittFrobeniusSubstitution p _ K (rename (fun s => Sum.inl (e s)) h) ∈
      (𝒳 ⊔ ArithmeticCore.relationSpace p K n k' (clearedFractionVector p K n den num)) * weightAtMost p _ K 1 k'

end

def extensionLemma : Prop :=
  ∀ s n k : ℕ, 0 < n → ∃ t : ℕ, ∀ a : ℕ, ∃ κ E k' : ℕ, ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type) [Fintype α] [Fintype β]
      [Fintype σ] [Nonempty σ] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α)
      (P : TruncWittPoly K n (α ⊕ β)), Fintype.card σ ≤ s → Function.Injective e →
      den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) →
      denominatorPower p K n (β := β) den ≠ 0 → IsAdmissiblePolynomial p K n den num e u k P →
      ∃ 𝒳, IsExtensionData p K n den num e u a t κ E k' P 𝒳

abbrev liftIntPoly (p : ℕ) [Fact p.Prime] {α : Type} (F : MvPolynomial α ℤ) :
    MvPolynomial α (WittVector p (PrimeCoordinates.PrimeFieldClosure p)) :=
  MvPolynomial.map (Int.castRingHom _) F

def integerRelationPrinciple : Prop :=
  ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k : ℕ),
    0 < n → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (z : α ⊕ β → ℤ) (den : MvPolynomial α ℤ)
      (num : β → MvPolynomial α ℤ) (e : σ → α) (u : φ → α) (τ : α ⊕ β → ℝ) (γ : ℝ) (M : ℤ),
      J₀ ≤ J → Function.Injective e →
      (∀ l, ArithmeticCore.integerLogHeight (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ k) → ArithmeticCore.PolynomialBound k Q J den → (∀ l,
          ArithmeticCore.PolynomialBound k Q J (num l)) →
      eval (z ∘ .inl) den ≠ 0 → (∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l)) →
      (∀ f, 0 < z (.inl (u f))) →
      Pairwise (fun f f' => IsCoprime (z (.inl (u f))) (z (.inl (u f')))) →
      0 ≤ γ → γ + 1 / k ≤ ∑ f, ArithmeticCore.integerLogHeight (z (.inl (u f))) / J → M ≠ 0 → ArithmeticCore.integerLogHeight M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∃ P ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) τ γ,
        IsAdmissiblePolynomial p (PrimeCoordinates.PrimeFieldClosure p) n (liftIntPoly p den) (fun l => liftIntPoly p (num l)) e u k P) →
      ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ ArithmeticCore.PolynomialBound κ m J H ∧
        eval (fun s => z (.inl (e s))) H = 0

def wittToolkit : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    (∀ (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), WittDenominatorClearingOperator p K n den num) ∧
    WittDerivativeWeightBound p K n ∧ derivativeDenominatorBound p K n ∧ renameCompatibility p K n ∧ homogenizationExists p K n

def relationPrincipleReduction : Prop :=
  ArithmeticCore.UniformSelection.Core.ExistsSelectionBound → ShortFullRankLift → wittToolkit → extensionLemma → integerRelationPrinciple

def wittCriterionReduction : Prop := wittToolkit → integerRelationPrinciple → wittHeightCriterionHolds

end ArithBounds.Construction6
