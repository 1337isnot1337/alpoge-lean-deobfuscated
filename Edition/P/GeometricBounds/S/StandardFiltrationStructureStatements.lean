/- Reading edition
States structural facts about standard filtrations, including uniqueness of scaled
automorphisms, gap change criteria via minors, monic two-variable relations, and
integrality and absolute value bounds on coefficients.
-/

import P.GeometricBounds.L.LaurentSeriesScalarIdentities

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

def SupportedIn (S : Set R) (y : R⸨X⸩) : Prop := ∀ n, y.coeff n ∈ S

def LowCoeffsIn (S : Set R) (k M : ℕ) (y : R⸨X⸩) : Prop := ∀ w : ℕ, w ≤ M → y.coeff ((w : ℤ) - k) ∈ S

def small (g : ℕ) : ℕ := ((4 * g + 2) ^ 4).factorial

def IsGapSet (g : ℕ) (S : Finset ℕ) : Prop := S.card = g ∧ ∀ i ∈ S, 1 ≤ i ∧ i < 2 * g

def SaturatedFiltration.gapMinorDet (C : SaturatedFiltration R g) (Φ : R⸨X⸩ → R⸨X⸩) (S : Finset ℕ) : R :=
  (Matrix.of fun a b : Fin g => (Φ (C.f (Nat.nth (· ∉ C.order_nonpos_and_gap_encard_eq) a))).coeff (-(Nat.nth (· ∉ S) b : ℤ))).det

def IsMonicPairRelation (a b : ℕ) (y z : R⸨X⸩) (F : MvPolynomial (Fin 2) R) : Prop := MvPolynomial.aeval ![y, z] F = 0 ∧
  ∀ m ∈ (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).support, m 0 * a + m 1 * b < a * b

def IsNormalizedGenerators (g : ℕ) (A : Subalgebra R R⸨X⸩) (y : ℕ → R⸨X⸩) : Prop := y (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 ∧
  ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), y j ∈ A ∧ IsMonicPole j (y j)

def UniqueAutoFromUniformizer : Prop := ∀ (R : Type) [CommRing R] (μ : Rˣ) (u : R⸨X⸩), u.coeff 1 = μ → (∀ n < 1, u.coeff n = 0) →
  ∃! Φ, IsLeadingScaledAuto μ Φ ∧ Φ (single 1 1) = u

def ScaledAutoGroupoidProperties : Prop := ∀ (R : Type) [CommRing R], IsLeadingScaledAuto (1 : Rˣ) AlgEquiv.refl ∧ ∀ μ : Rˣ,
  (∃ Φ, IsLeadingScaledAuto μ Φ ∧ ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) ∧ ∀ Φ, IsLeadingScaledAuto μ Φ → IsLeadingScaledAuto μ⁻¹ Φ.symm ∧
    (∀ ν Ψ, IsLeadingScaledAuto ν Ψ → IsLeadingScaledAuto (μ * ν) (Φ.trans Ψ)) ∧
    (∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), ∃ Φ', IsLeadingScaledAuto (Units.map (ρ : R →* R') μ) Φ' ∧
      ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ) ∧
    ∀ I : Ideal R, SupportedIn I (Φ (single 1 1) - single 1 1) → ∀ y, SupportedIn I (Φ y - y) ∧
      SupportedIn (I ^ 2 : Ideal R) (Φ y - y - (Φ (single 1 1) - single 1 1) * LaurentSeries.derivative R y)

def UniqueNormalizingAuto : Prop := ∀ (R : Type) [CommRing R] (a : ℕ) (y : R⸨X⸩), 0 < a → IsUnit (a : R) → IsMonicPole a y →
  ∃! Φ, IsLeadingScaledAuto 1 Φ ∧ Φ y = single (-(a : ℤ)) 1

def BasisReduction : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : SaturatedFiltration R g), C.IsStandard →
  (∀ y : R⸨X⸩, y ∈ C.ring ↔ y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • C.f l) ∧ (∀ j ≥ 2 * g, IsMonicPole j (C.f j)) ∧
  (∀ C' : SaturatedFiltration R g, C'.IsStandard → C'.order_nonpos_and_gap_encard_eq = C.order_nonpos_and_gap_encard_eq → C'.ring = C.ring → C' = C) ∧
  C.ring = Algebra.adjoin R (C.f '' Set.Iic (4 * g + 1)) ∧
  (∀ μ : Rˣ, ∃ C' Φ, C'.IsStandard ∧ C.IsWeightedScaling μ C' ∧ C.EquivariantBasisChanges C' μ Φ ∧ (∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) ∧
    C'.base_scale_input = C.base_scale_input ∧ (C.MatchedGenerated → C'.MatchedGenerated) ∧ (C.IsAdmissibleZeta → C'.IsAdmissibleZeta)) ∧
  (∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), (C.map ρ).IsStandard ∧ (C.map ρ).base_scale_input = ρ C.base_scale_input ∧
    (C.MatchedGenerated → (C.map ρ).MatchedGenerated) ∧ (∀ y ∈ C.ring, y.map ρ ∈ (C.map ρ).ring) ∧
    ∀ C' μ Φ Φ', C'.IsStandard → C.EquivariantBasisChanges C' μ Φ → IsLeadingScaledAuto (Units.map (ρ : R →* R') μ) Φ' →
      (∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ) → (C.map ρ).EquivariantBasisChanges (C'.map ρ) (Units.map (ρ : R →* R') μ) Φ') ∧
  ∀ (R₀ : Type) [CommRing R₀] (ρ : R₀ →+* R), Function.Injective ρ → (∀ j w, C.c j w ∈ ρ.range) →
    ∃ C₀ : SaturatedFiltration R₀ g, C₀.IsStandard ∧ C₀.map ρ = C ∧ (C.MatchedGenerated → C₀.MatchedGenerated) ∧ (C.IsAdmissibleZeta → C₀.IsAdmissibleZeta)

def Reduction5 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : SaturatedFiltration R g) (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (S : Finset ℕ),
  C.IsStandard → IsLeadingScaledAuto μ Φ → IsGapSet g S → (IsUnit (C.gapMinorDet Φ S) ↔ ∃ C' : SaturatedFiltration R g, C'.IsStandard ∧ C'.order_nonpos_and_gap_encard_eq = S ∧ C.EquivariantBasisChanges C' μ Φ)

def FieldStructure : Prop := ∀ (K : Type) [Field K] (g : ℕ) (A : Subalgebra K K⸨X⸩),
  ((∀ f ∈ A, f.order ≤ 0) → {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g →
    ∃ C : SaturatedFiltration K g, C.IsStandard ∧ C.IsAdmissibleZeta ∧ C.ring = A) ∧
  ∀ C : SaturatedFiltration K g, C.IsStandard → C.ring = A → (∀ f ∈ A, f.order ≤ 0) ∧ {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g ∧
    ∀ (a : ℕ) (y : A), IsMonicPole a y.1 → 0 < a → Module.Finite (Algebra.adjoin K {y}) A ∧
      Module.finrank (Algebra.adjoin K {y}) A = a

def TwoElementRelation : Prop := ∀ (R : Type) [CommRing R] (a b : ℕ) (y z : R⸨X⸩), 0 < a → 0 < b → a.Coprime b → IsMonicPole a y →
  IsMonicPole b z → (∀ F F', IsMonicPairRelation a b y z F → IsMonicPairRelation a b y z F' → F = F') ∧
  (∀ F (S : Subring R), IsMonicPairRelation a b y z F → LowCoeffsIn S a (a * b) y → LowCoeffsIn S b (a * b) z → ∀ m, F.coeff m ∈ S) ∧
  (∀ F G, IsMonicPairRelation a b y z F → MvPolynomial.aeval ![y, z] G = 0 → F ∣ G) ∧
  ∀ (g : ℕ) (C : SaturatedFiltration R g), IsDomain R → C.IsStandard → y ∈ C.ring → z ∈ C.ring → ∃ F, IsMonicPairRelation a b y z F

def Pair : Prop := ∀ (R : Type) [CommRing R] (S : Subring R) (a b : ℕ) (y z : R⸨X⸩) (F : MvPolynomial (Fin 2) R),
  0 < a → IsUnit (a : S) → IsMonicPole a y → IsMonicPole b z → IsMonicPairRelation a b y z F → (∀ m, F.coeff m ∈ S) → SupportedIn S y →
    SupportedIn S z

def PairRelationCoeffBounds : Prop := ∀ (E : Type) [Field E] [CharZero E] (v : AbsoluteValue E ℝ) (a b : ℕ) (y z : E⸨X⸩)
  (F : MvPolynomial (Fin 2) E) (B : ℝ), 0 < a → 0 < b → a.Coprime b → IsMonicPole a y → IsMonicPole b z →
  IsMonicPairRelation a b y z F → 0 < B → (∀ w : ℕ, v (y.coeff ((w : ℤ) - a)) ≤ B ^ w) →
  (∀ w ≤ a * b, v (z.coeff ((w : ℤ) - b)) ≤ B ^ w) → ∀ w : ℕ,
    (1 ≤ v a → v (z.coeff ((w : ℤ) - b)) ≤ (B * 2 ^ 2 ^ (a * b + 5)) ^ w) ∧
    (IsNonarchimedean v → v (z.coeff ((w : ℤ) - b)) * v a ^ (2 * w) ≤ B ^ w)

def Generate2 : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] (S : Subring R) (g : ℕ) (C : SaturatedFiltration R g), 0 < g →
  IsUnit (small g : S) → C.IsStandard →
  (∀ y, IsNormalizedGenerators g C.ring y → (∀ j ∈ Set.Icc (2 * g) (4 * g + 1), LowCoeffsIn S j ((4 * g + 2) ^ 2) (y j)) →
    (∀ j ∈ Set.Icc (2 * g) (4 * g + 1), SupportedIn S (y j)) ∧ ∀ h ∈ C.ring, (∀ n < -(2 * g : ℤ), h.coeff n = 0) →
      LowCoeffsIn S (2 * g) (2 * g * (2 * g + 1)) h → SupportedIn S h) ∧
  (C.MatchedGenerated → (∀ p ∈ coordinateBox g, C.c p.1 p.2 ∈ S) → ∀ j w, C.c j w ∈ S)

def StandardCoeffAbsBounds : Prop := ∀ (E : Type) [Field E] [CharZero E] (v : AbsoluteValue E ℝ) (g : ℕ) (C : SaturatedFiltration E g), 0 < g →
  C.IsStandard → C.MatchedGenerated → (∀ p ∈ scalingBox g, v (C.c p.1 p.2) ≤ 1) → ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ∀ w : ℕ,
    ((∀ a : ℕ, 0 < a → 1 ≤ v a) → v (C.c j w) ≤ (2 ^ 2 ^ (4 * g + 4) ^ 2) ^ w) ∧
    (IsNonarchimedean v → v (C.c j w) * v (small g) ^ (2 * w) ≤ 1)

end ArithmeticCore.MilnorWood2.Genus2
