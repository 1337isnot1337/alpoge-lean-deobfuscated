/- Reading edition
Defines a homogenized Witt family and several propositions describing supports, slot
degrees and exact weights of Witt polynomial combinations, plus weighted homogeneity
under Teichmüller scaling and invariance under inverse matrix substitution.
-/

import P.ExplicitBounds.W.WittRelationCertificateFramework
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def homogenizedWittFamily (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m N : ℕ) :
    CoordinateFamily p (Fin N) (CoordPolynomial K fun _ : Fin (N + 1) => m + 1) :=
  fun i => approxInverse p (m + 1) (wittVariables p (fun _ : Fin (N + 1) => m + 1) K 0) *
    wittVariables p (fun _ : Fin (N + 1) => m + 1) K i.succ

def LinearCombinationWeightSpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (n : ℕ) (β : Type) [Fintype β]
    (c : β → WittVector p K) (l : β → ι), ∀ j < n,
    ∀ a ∈ ((∑ b, WittVector.map (C : K →+* CoordPolynomial K fun _ : ι => n) (c b) *
        wittVariables p (fun _ : ι => n) K (l b)).coeff j).support,
      (∀ v ∈ a.support, v.1.1 ∈ Set.range l) ∧ indexWeight p 1 a = (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n

def HomogenizedSlotDegreeSpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m N : ℕ) (i : Fin N), ∀ j < m + 1,
    ∀ a ∈ ((homogenizedWittFamily p K m N i).coeff j).support,
      slotDegree p a 0 = m * p ^ j ∧ slotDegree p a i.succ = p ^ j ∧ ∀ k : Fin N, k ≠ i → slotDegree p a k.succ = 0

def RelationSlotDegreeSpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) [DecidableEq ι] (n N : ℕ) (c : Fin N →
      WittVector p K)
    (u e : ι) (y : Fin N → ι), u ≠ e → (∀ k, y k ≠ u ∧ y k ≠ e) → Function.Injective y → ∀ j < n,
    ∀ a ∈ ((wittVariables p (fun _ : ι => n) K u - wittVariables p (fun _ : ι => n) K e *
        ∑ k, WittVector.map (C : K →+* CoordPolynomial K fun _ : ι => n) (c k) * wittVariables p (fun _ : ι => n) K (y
            k)).coeff j).support,
      (∀ v ∈ a.support, v.1.1 = u ∨ v.1.1 = e ∨ v.1.1 ∈ Set.range y) ∧
      slotDegree p a u + slotDegree p a e = p ^ j ∧ slotDegree p a u + ∑ k, slotDegree p a (y k) = p ^ j

def ExactWeightHomogeneitySpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (N m : ℕ) (P : CoordPolynomial K fun _ : Fin N => m + 1) (γ : ℝ),
    P ∈ exactWeight p (fun _ : Fin N => m + 1) K 1 γ → ∃ W : ℕ, (P ≠ 0 → (W : ℝ) = γ * (p : ℝ) ^ m) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (z : CoordinateFamily p (Fin N) S) (x : S),
        ev K (fun _ : Fin N => m + 1) (fun i => WittVector.teichmuller p x * z i) P =
          x ^ W * ev K (fun _ : Fin N => m + 1) z P

def InverseSubstitutionSpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m N : ℕ) (substitutionMatrix : Matrix (Fin N) (Fin N)
      (WittVector p K)),
    substitutionMatrix.det.coeff 0 ≠ 0 → ∀ (S : Type) [CommRing S] [Algebra K S] (z : CoordinateFamily p (Fin N) S)
      (P : CoordPolynomial K fun _ : Fin N => m + 1),
      ev K (fun _ : Fin N => m + 1) (fun i => ∑ j, WittVector.map (algebraMap K S) (substitutionMatrix i j) * z j)
          (ev K (fun _ : Fin N => m + 1) (matrixActionFamily p K m N substitutionMatrix⁻¹) P) = ev K (fun _ : Fin N => m +
              1) z P

end ArithBounds.SubspaceTheorem2
