import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Matrix.Mul
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.WittVector.Teichmuller
import RationalAbc.Weights.Basic

/-!
# Witt coordinates for the auxiliary polynomial

A slot l has one variable for each level j below its depth. At depth m + 1,
the degree of a monomial in slot l counts the level j variable with weight pʲ.
Dividing by pᵐ gives the normalized degree used to specify the polynomial
spaces. The dimension count uses a different weight j pʲ, which ignores
the level zero variables.

This is the part of P.M36453 and P.M53904 needed for P.M66244. It keeps
the original submodules and substitutions so the support conclusion can
be used directly by the later divisibility argument.
-/

open MvPolynomial

noncomputable section

namespace RationalAbcReading.WeightedCount.Support

section Coordinates

-- Project 11 · P.M36453 · lines 11–38
def WittCoordIdx {ι : Type} (dep : ι → ℕ) : Type := {v : ι × ℕ // v.2 < dep v.1}

instance {ι : Type} [DecidableEq ι] (dep : ι → ℕ) : DecidableEq (WittCoordIdx dep) := Subtype.instDecidableEq

theorem finite_wittCoordIdx {ι : Type} [Finite ι] (dep : ι → ℕ) : Finite (WittCoordIdx dep) :=
  Finite.of_injective (fun v : WittCoordIdx dep => (⟨v.1.1, ⟨v.1.2, v.2⟩⟩ : Σ l, Fin (dep l))) fun v w h => by
    obtain ⟨⟨l, j⟩, hj⟩ := v
    obtain ⟨⟨l', j'⟩, hw⟩ := w
    simp only [Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have : j = j' := by simpa using h
    subst this; rfl

instance {ι : Type} [Finite ι] (dep : ι → ℕ) : Fintype (WittCoordIdx dep) := @Fintype.ofFinite _ (finite_wittCoordIdx dep)

abbrev WittCoordinatePolynomial (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) : Type := MvPolynomial (WittCoordIdx dep) K

abbrev WittMultiIndex {ι : Type} (dep : ι → ℕ) : Type := WittCoordIdx dep →₀ ℕ

abbrev WittFamily (p : ℕ) (ι : Type) (S : Type) : Type := ι → WittVector p S

variable (p : ℕ) {ι : Type} {dep : ι → ℕ}

def coordWeight (v : WittCoordIdx dep) : ℝ := (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1

def indexWeight (ω : ι → ℝ) (a : WittMultiIndex dep) : ℝ := Finsupp.weight (fun v => ω v.1.1 * coordWeight p v) a

def slotDegree [DecidableEq ι] (a : WittMultiIndex dep) (l : ι) : ℕ :=
  Finsupp.weight (fun v : WittCoordIdx dep => if v.1.1 = l then p ^ v.1.2 else 0) a

-- Project 11 · P.M36453 · lines 40–41
section Spaces
variable (K : Type) [CommRing K] (dep)

-- Project 11 · P.M36453 · lines 45–45
def weightAtLeast (ω : ι → ℝ) (γ : ℝ) : Submodule K (WittCoordinatePolynomial K dep) :=
  restrictSupport K {a | γ ≤ indexWeight p ω a}

-- Project 11 · P.M36453 · lines 47–47
def exactWeight (ω : ι → ℝ) (γ : ℝ) : Submodule K (WittCoordinatePolynomial K dep) :=
  restrictSupport K {a | indexWeight p ω a = γ}

end Spaces

-- Project 11 · P.M36453 · lines 59–63
section maps
variable {p} (K : Type) [CommRing K]

-- Evaluate each variable at the corresponding coefficient of z.
def evalWitt (dep : ι → ℕ) {S : Type} [CommRing S] [Algebra K S] (z : WittFamily p ι S) :
    WittCoordinatePolynomial K dep →ₐ[K] S :=
  aeval fun v => (z v.1.1).coeff v.1.2

-- Project 11 · P.M36453 · lines 68–70
-- Extend the variables by zero above the chosen depth.
variable (p dep) in
def wittVariables : WittFamily p ι (WittCoordinatePolynomial K dep) := fun l =>
  WittVector.mk p fun j => if h : j < dep l then X (⟨(l, j), h⟩ : WittCoordIdx dep) else 0

-- Project 11 · P.M36453 · lines 93–95
end maps

def indicatorWeight [DecidableEq ι] (T : Finset ι) : ι → ℝ := fun l => if l ∈ T then 1 else 0

end Coordinates

-- Project 11 · P.M01690 · lines 11–11
abbrev constantDepth (d n : ℕ) : Fin d → ℕ := fun _ => n

section Membership
variable {p : ℕ} {ι : Type} {dep : ι → ℕ}
variable {K : Type} [CommRing K] {ω : ι → ℝ} {γ : ℝ} {Q : WittCoordinatePolynomial K dep}

-- Project 11 · P.M28137 · lines 92–92
theorem mem_weightAtLeast_iff : Q ∈ weightAtLeast p dep K ω γ ↔ ∀ a ∈ Q.support, γ ≤ indexWeight p ω a := Iff.rfl

-- Project 11 · P.M28137 · lines 94–94
theorem mem_exactWeight_iff : Q ∈ exactWeight p dep K ω γ ↔ ∀ a ∈ Q.support, indexWeight p ω a = γ := Iff.rfl

end Membership

-- Project 11 · Q.M32042 · lines 32–33
section Witt
variable (p : ℕ) [Fact p.Prime] {n : ℕ}

-- Project 11 · Q.M32042 · lines 48–56
def mapCoefficients (k : Type*) [CommRing k] (S : Type*) [CommRing S] [Algebra k S] :
    WittVector p k →+* WittVector p S := WittVector.map (algebraMap k S)

-- Map the matrix entries to the coefficient algebra before multiplication.
def applyFrame {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p S) :
    Fin n → WittVector p S := (B.map (mapCoefficients p k S)).mulVec z

-- Replace the zeroth Witt coefficient by 1, leaving all higher levels unchanged.
def unitVector {S : Type*} [CommRing S] (y : ℕ → S) : WittVector p S :=
  WittVector.mk p fun j => if j = 0 then 1 else y j

end Witt

-- Project 11 · P.M53904 · lines 19–25
section Defs
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

-- Change both slots by the Witt matrix B′.
def changeFrame (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) :
    WittCoordinatePolynomial K (constantDepth 2 (m + 1)) →ₐ[K]
      WittCoordinatePolynomial K (constantDepth 2 (m + 1)) :=
  evalWitt K _ (applyFrame B' (wittVariables p (constantDepth 2 (m + 1)) K))

-- In the first slot, raise the unit part to e and restore the Teichmüller factor.
def substitutePower (e : ℕ) :
    WittCoordinatePolynomial K (constantDepth 2 (m + 1)) →ₐ[K]
      WittCoordinatePolynomial K (constantDepth 2 (m + 1)) :=
  evalWitt K _ ![WittVector.teichmuller p ((wittVariables p (constantDepth 2 (m + 1)) K 0).coeff 0) *
      unitVector p (wittVariables p (constantDepth 2 (m + 1)) K 0).coeff ^ e, wittVariables p (constantDepth 2 (m + 1)) K 1]

-- Project 11 · P.M53904 · lines 28–46
-- The scaled head exponent must dominate the slot degree plus the prescribed gap g.
def SupportCondition (e g : ℕ) (Q : WittCoordinatePolynomial K (constantDepth 2 (m + 1))) : Prop :=
  ∀ a ∈ (substitutePower p K m e Q).support, g + slotDegree p a 0 ≤ (e + 1) * a ⟨(0, 0), Nat.succ_pos m⟩
end Defs

def monomialWeight (p m : ℕ) (a : WittMultiIndex (constantDepth 2 (m + 1))) : ℕ :=
  Finsupp.weight (fun v : WittCoordIdx (constantDepth 2 (m + 1)) => v.1.2 * p ^ v.1.2) a

-- Frame.lean proves that a frame preserves total degree and can only lower weight.
def FrameWeights : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ)
    (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (a : WittMultiIndex (constantDepth 2 (m + 1))),
    ∀ b ∈ (changeFrame p K m B' (monomial a 1)).support,
      slotDegree p b 0 + slotDegree p b 1 = slotDegree p a 0 + slotDegree p a 1 ∧
      monomialWeight p m b ≤ monomialWeight p m a

-- Substitution.lean gives these bounds for all powers, including the base case e = 1.
def SubstitutionSupport : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m e : ℕ)
    (a : WittMultiIndex (constantDepth 2 (m + 1))),
    (∀ b ∈ (substitutePower p K m e (monomial a 1)).support,
      b ⟨(0, 0), Nat.succ_pos m⟩ = slotDegree p a 0 ∧ slotDegree p b 1 = slotDegree p a 1 ∧
      monomialWeight p m b ≤ monomialWeight p m a) ∧
    SupportCondition p K m 1 0 (monomial a 1)

-- One nonzero polynomial must meet the conditions in all q frames at once.
def PolynomialWithSupport : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m q D i N : ℕ) (T : ℝ)
    (B' : Fin q → Matrix (Fin 2) (Fin 2) (WittVector p K)),
    2 ≤ q → 0 < T → 1 ≤ m → 1 ≤ i → HarmonicBalance q m D i N T →
    ∃ P : WittCoordinatePolynomial K (constantDepth 2 (m + 1)),
      P ≠ 0 ∧ P ∈ exactWeight p _ K 1 N ∧ ∀ v,
        changeFrame p K m (B' v) P ∈ weightAtLeast p _ K (indicatorWeight {0}) (D + i) ∧
        ∀ e, 1 ≤ e → SupportCondition p K m e ((e - 1) * (D * p ^ m)) (changeFrame p K m (B' v) P)

-- Project 11 · P.M53904 · lines 61–61
def SupportFromDimension : Prop := WeightedDimensionBound → FrameWeights → SubstitutionSupport → PolynomialWithSupport

end RationalAbcReading.WeightedCount.Support
