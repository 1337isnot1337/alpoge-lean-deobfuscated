/- Reading edition
Defines frame solutions and formulates principles for filtered fixed points, Witt root
lifting, homogenization, controlled frame perturbations, and transfer of coordinate
duality.
-/

import P.ExplicitBounds.T.TruncatedWittPolynomialRelationToolkit
import P.ExplicitBounds.B.BoundedPeriodStagesAndWittReduction

noncomputable section

namespace ArithBounds.WittPerturbations
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def IsFrameSolution {γ Φ B S : Type} {s : ℕ} [CommRing S] (𝓜 : Construction6.FrameSpecialization γ s Φ B) (c : γ →
    S)
    (T : Fin s → S) (Θ : S) (v : Φ → S) : Prop :=
  IsUnit (evalParamsAndVars c T 𝓜.dl) ∧ evalAtRoot c T Θ 𝓜.W = 0 ∧
    ∀ f, evalParamsAndVars c T 𝓜.dl * v f = evalAtRoot c T Θ (𝓜.el f)

def FilteredApproximateFixedPoint : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S ν κ : Type) [CommRing S] [Fintype ν] [Fintype κ] [DecidableEq κ]
    (Φ : WittAuxiliary.Filtration2 S) (m c t : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)), Monotone Φ.F →
    (∀ i a, WittAuxiliary.HasWittDegreeBound Φ c m ((N i).coeff a)) →
    (∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)) →
      ∃ η : CoordinateFamily p ν (CoordPolynomial S fun _ : κ => m + 1), ∀ i, ∀ j ≤ m,
        (η i).coeff j ∈ weightAtLeast p _ S 1 ((p : ℝ) ^ j / p ^ m) ∧
        (∀ J, ((η i).coeff j).coeff J ∈ Φ.F (2 * c * ∑ k, (slotDegree p J k : ℤ))) ∧
        (η i - eval₂ (WittVector.map C) (Sum.elim η (wittVariables p _ S)) (N i)).coeff j ∈ weightAtLeast p _ S 1 t

def WittRootLifting2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [CharP A p] (n : ℕ)
    (g : Polynomial (WittVector p A)) (θ : WittVector p A), 0 < n → Construction6.coeffsAgreeBelow n (g.eval θ) 0
        →
    IsUnit (((Polynomial.derivative g).eval θ).coeff 0) → ∃ θ', g.eval θ' = 0 ∧ Construction6.coeffsAgreeBelow n
        θ' θ

def WittHomogenization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K ζ : Type) [Field K] [CharP K p] [Fintype ζ] (n k : ℕ)
    (R : Construction6.TruncWittPoly K n ζ), 0 < n → R ∈ weightAtMost p _ K 1 k → ∃ R' : Construction6.TruncWittPoly K
        n (Option ζ),
      R' ∈ exactWeight p _ K 1 (n * k : ℕ) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : CoordinateFamily p ζ S),
        ev K _ (fun o : Option ζ => o.elim 1 y * x) R' =
          (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R

def ControlledFramePerturbation : Prop :=
  ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : Construction6.FrameSpecialization γ s Φ B) (I : Ideal (MvPolynomial γ
      ℤ)),
    satisfiesFrameIdentities 𝓜 I → hasRootAndInverseRepresentatives 𝓜 I → ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type)
        [Field K]
      [CharP K p] (n t : ℕ) (c : γ → WittVector p K), 0 < n → vanishesOnIdeal I c →
      ∃ ρ : CoordinateFamily p Φ (CoordPolynomial (Construction6.TruncWittPoly K n Φ) fun _ : Fin s => n),
        (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧
          ∀ J, ((ρ f).coeff j).coeff J ∈ weightAtMost p _ K 1 (N * indexWeight p 1 J)) ∧
        ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : CoordinateFamily p (Fin s) A) (Θ : WittVector p A)
          (v : CoordinateFamily p Φ A),
          IsFrameSolution 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
          (∀ J : WittMultiIndex fun _ : Fin s => n, t ≤ indexWeight p 1 J → ev K _ ε (monomial J 1) = 0) →
          ∃ (theta3 : WittVector p A) (v' : CoordinateFamily p Φ A),
            IsFrameSolution 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) theta3 v' ∧
            ∀ f, Construction6.coeffsAgreeBelow n (v' f) (v f *
              (1 + WittVector.map (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2)
                (ρ f)))

def CoordinateDualityTransfer : Prop :=
  ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : Construction6.FrameSpecialization γ s Φ B) (I : Ideal (MvPolynomial γ
      ℤ)),
    satisfiesFrameIdentities 𝓜 I → hasRootAndInverseRepresentatives 𝓜 I → ∀ n : ℕ, 0 < n → ∃ D' : ℕ, ∀ k a : ℕ, ∃ e : ℕ,
      ∀ (p : ℕ) [Fact p.Prime], e < p →
      ∀ c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p), vanishesOnIdeal I c →
      ∀ Q₀ : Construction6.TruncWittPoly (PrimeCoordinates.PrimeFieldClosure p) n (Fin s), Q₀ ≠ 0 → Q₀ ∈ weightAtMost p _ _ 1 k →
        ∃ (m : ℕ) (Q A : Fin m → Construction6.TruncWittPoly (PrimeCoordinates.PrimeFieldClosure p) n (Fin s))
          (h : MvPolynomial (Fin s) (PrimeCoordinates.PrimeFieldClosure p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
          wittFrobeniusSubstitution p _ _ h = ∑ i, A i * Q i ∧
          ∀ i, A i ∈ weightAtMost p _ _ 1 e ∧ ∀ (κ : PeriodBounds.TowerIndex Φ B s) (l E : ℕ) R₀, R₀ ∈ weightAtMost p _ _ 1 k
              →
            κ.CoordDual 𝓜 l E p n c Q₀ R₀ →
            ∃ R, R ∈ weightAtMost p _ _ 1 e ∧
              PeriodBounds.TowerIndex.CoordDual 𝓜 { κ with N := a * κ.N } (a * l) (a * E + D') p n c (Q i) R

end ArithBounds.WittPerturbations
