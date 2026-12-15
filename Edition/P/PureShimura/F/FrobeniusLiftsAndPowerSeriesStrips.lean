/- Reading edition
Defines Frobenius-lift structures on power series rings, strip data with filtered subrings
and evaluations, twisted iterates of matrices, and the hypotheses packaging lifting,
filtration and chart-normalization properties.
-/

import P.PureShimura.P.PolynomialCongruencesAgainstSpecialPoints
import P.PureShimura.H.HeckeTubeRelationAxioms

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix MvPowerSeries
open Transfer4 (WeightedLieData)

abbrev FormalCoordinateData (m : ℕ) (A : Type) := MvPowerSeries (Fin m) A
def IsPthRootClosed (p : ℕ) (A : Type) [CommRing A] : Prop := ∀ a : A, (p : A) ∣ a ^ p → (p : A) ∣ a
def IsSaturated2 {A B : Type} [CommRing A] [CommRing B] (p : ℕ) (β : A →+* B) : Prop := ∀ a, (p : B) ∣ β a → (p : A) ∣ a
section
variable (p : ℕ) {n l m : ℕ} (H : WeightedLieData n l) (μ : Fin l → ℤ) (Λ : FiniteGrowthAlgebra.AuxVar2 l) {A R : Type} [CommRing A] [CommRing R]
def Upper (N : ℕ) (Γ : SquareMatrix n A) : Prop := (∀ x, (p : A) ^ N • (Γ * ad H.L A x) = ad H.L A (Γ *ᵥ x) * Γ) ∧
  (∃ Γ', Γ * Γ' = (p : A) ^ (2 * N) • 1) ∧ ∀ i j, Γ i j ≠ 0 → H.wt i - H.wt j ∈ Λ
def frobTwist (φ : A →+* A) (G Γ₀ : SquareMatrix n A) (N : ℕ) : SquareMatrix n A := Γ₀.map (φ ^ N : A →+* A) * iterate_shifted_ack_le φ G N
structure Pair (φ : A →+* A) (N : ℕ) (G G' γ : SquareMatrix n A) : Prop where
  wn : HasIndexFactorization p H μ Λ G ∧ HasIndexFactorization p H μ Λ G'
  up : Upper p H Λ N γ
  stabilizer_proj_eq_of_cond_indep : Intertwining2 φ G G' γ
def LocalModelGrowth (φ : FormalCoordinateData m A →+* FormalCoordinateData m A) (G₀ G₀' γ : SquareMatrix n A) (G G' Γ : SquareMatrix n (FormalCoordinateData m A)) : Prop := ∃ g₀ α α' β β', G₀ = hCofWeight p H μ A * g₀ ∧
  (∀ k ∈ ({α, α', β, β'} : Set _), isLatticeAutomorphism H Λ k ∧ k.map constantCoeff = 1) ∧ α' * γ.map C = γ.map C * α ∧
  β' * (γ.map C * hCofWeight p H μ _) = γ.map C * hCofWeight p H μ _ * β ∧ G = hCofWeight p H μ _ * ((β.map φ)⁻¹ * g₀.map C * α) ∧
  G' * β' = G₀'.map C * α' ∧ Γ = β' * γ.map C
def DegreeBound4 (d : ℕ) (G : SquareMatrix n (FormalCoordinateData 1 A)) : Prop := ∀ i j (s : Fin 1 →₀ ℕ), d < s 0 → coeff s (G i j) = 0
def StructuralData (a : LocalAlgebraicChart n m R) (φ : A →+* A) (G : SquareMatrix n A) (x : R →+* A) (k : SquareMatrix n A) : Prop :=
  isLatticeAutomorphism H Λ k ∧ isWeightTriangular H μ k ∧ ∃ G₁, IsLiftCompatible p H a φ x G₁ ∧ Intertwining2 φ G₁ G k
def LocalAlgebraicChart.Condition (a : LocalAlgebraicChart n m R) : Prop := ∀ (B : Type) [CommRing B] (I : Ideal B), IsAdicComplete I B → (p : B) ∈ I →
  ∀ (x : R →+* B ⧸ I) (τ : Fin m → B), (∀ i, Ideal.Quotient.mk I (τ i) = x (a.t i)) →
    ∃! x' : R →+* B, (Ideal.Quotient.mk I).comp x' = x ∧ ∀ i, x' (a.t i) = τ i
end
structure IsRegularCoweight {p : ℕ} (e : Loc p) where
  O : Type
  [ring : CommRing O]
  ι : FormalCoordinateData 1 e.W →+* O
  φ₁ : FormalCoordinateData 1 e.W →+* FormalCoordinateData 1 e.W
  φ : O →+* O
  τ : Oˣ
  ρ : O →+* LaurentSeries (IsLocalRing.ResidueField e.W)
  A : ℕ → Subring O
  scale2 : isPowerSeriesFrobeniusLift p e.frobeniusOnValuationRing φ₁ ∧ φ.comp ι = ι.comp φ₁ ∧ τ.1 = ι (X 0)
  of_boundedStrip : TorsionApproximation p O ∧ Lift p φ ∧ (Ideal.span {(p : O)}).IsMaximal ∧ IsSaturated2 p ι
  res : Function.Surjective ρ ∧ ρ p = 0 ∧ ρ τ = HahnSeries.single 1 1 ∧
    ∀ y, (∃ f, HahnSeries.ofPowerSeries ℤ _ f = ρ y) ↔ ∃ s, (p : O) ∣ y - ι s
  mem : ∀ d, ∃ θ : FormalCoordinateData 1 (FormalCoordinateData 1 e.W) →+* O, θ.comp C = ι ∧ θ (X 0) = p * τ⁻¹.1 ^ d ∧ A d = θ.range
  sg : ∃ s : O →+* O, s.comp ι = ι.comp (MvPowerSeries.map e.frobeniusOnValuationRing) ∧ s.comp φ = φ.comp s
attribute [instance] IsRegularCoweight.ring
def IsRegularCoweight.consistentBlockSum {p : ℕ} {e : Loc p} (r : IsRegularCoweight e) (d : ℕ) (t : e.w.V) (ev : r.A d →+* e.w.V) : Prop := e.v.ν t.1 < 1 ∧
  (p : ℝ)⁻¹ < e.v.ν t.1 ^ d ∧ (∀ c h, ev ⟨r.ι (C c), h⟩ = e.ι c) ∧ ∀ h, ev ⟨r.τ.1, h⟩ = t
def ForAllStripData (Q : ∀ {p : ℕ} (e : Loc p), IsRegularCoweight e → ℕ → Prop) : Prop := ForAllPrimes fun e c => ∀ r, Q e r c

def PowerSeriesLiftProperties : Prop := ∀ (p m : ℕ) (A : Type) [CommRing A] (φ₀ : A →+* A), p.Prime → TorsionApproximation p A → Lift p φ₀ →
  (∃! φ : FormalCoordinateData m A →+* FormalCoordinateData m A, isPowerSeriesFrobeniusLift p φ₀ φ) ∧ (∀ φ : FormalCoordinateData m A →+* FormalCoordinateData m A, isPowerSeriesFrobeniusLift p φ₀ φ → Lift p φ) ∧ TorsionApproximation p (FormalCoordinateData m A) ∧
  (IsPthRootClosed p A → IsPthRootClosed p (FormalCoordinateData m A)) ∧ (∀ (B : Type) [CommRing B] (I : Ideal B), IsAdicComplete I B → ∀ (j : A →+* B) (τ : Fin m → B),
    (∀ i, τ i ∈ I) → ∃! f : FormalCoordinateData m A →+* B, f.comp C = j ∧ ∀ i, f (X i) = τ i) ∧
  IsAdicComplete (Ideal.span (Set.range (X : _ → FormalCoordinateData m A))) (FormalCoordinateData m A) ∧ IsAdicComplete (Ideal.span (insert (p : FormalCoordinateData m A) (Set.range X))) (FormalCoordinateData m A) ∧
  TorsionApproximation p (PowerSeries A) ∧ ∃ φ : PowerSeries A →+* PowerSeries A, Lift p φ ∧ φ .X = .X ^ p ∧ ∀ c, φ (.C c) = .C (φ₀ c)
def UniversalLiftExists : Prop := ∀ (p : ℕ) (A : Type) [CommRing A] (φ : A →+* A) (h : A), p.Prime → IsRegular (p : A) → Lift p φ →
  ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (ψ : B →+* B), TorsionApproximation p B ∧ Lift p ψ ∧ ψ.comp i = i.comp φ ∧ IsUnit (i h) ∧
    (∀ b, ∃ a k, (p : B) ∣ i h ^ k * b - i a) ∧ (∀ a, (p : B) ∣ i a → ∃ k, (p : A) ∣ h ^ k * a) ∧
    ∀ (T : Type) [CommRing T] (f : A →+* T), IsAdicComplete (Ideal.span {(p : T)}) T → IsUnit (f h) → ∃! g : B →+* T, g.comp i = f
def StripDataExists : Prop := ForAllPrimes fun e _ => Nonempty (IsRegularCoweight e)
def StripFiltrationProperties : Prop := ForAllStripData fun {p} e r _ => Monotone r.A ∧ (∀ d s, r.ι s ∈ r.A d) ∧ (∀ y ∈ r.A 0, ∃ s, y = r.ι s) ∧ ∀ d j, 2 * j ≤ d →
  ∃ u π : r.A d, u.1 = p * r.τ⁻¹.1 ^ d ∧ π.1 = p * r.τ⁻¹.1 ^ j ∧ isChartPlace p (Ideal.span {u}) π ∧
    (∀ t : e.w.V, e.v.ν t.1 < 1 → (p : ℝ)⁻¹ < e.v.ν t.1 ^ d → ∃ ev, r.consistentBlockSum d t ev) ∧
    ∀ y : r.A d, (∀ t ev, r.consistentBlockSum d t ev → ev y = 0) → y = 0
def StripAlgebraicBoundedness : Prop := ForAllStripData fun {p} e r _ => (∀ y, IsAlgebraic r.ι.range y → ∃ d j, r.τ.1 ^ j * y ∈ r.A d) ∧
  ∀ (s : FormalCoordinateData 1 e.W) (j : ℕ) y, ¬ (p : e.W) ∣ coeff (Finsupp.single 0 j) s → r.ι s * y ∈ r.ι.range → ∀ d, j ≤ d → r.τ.1 ^ j * y ∈ r.A d
def ResiduePowerLifting : Prop := ForAllStripData fun {p} _ r _ => ∀ n (c : SquareMatrix n r.O) (B B' : SquareMatrix n (FormalCoordinateData 1 _)) d j, (∀ a b, r.τ.1 ^ j * c a b ∈ r.A d) →
  (p : r.O) ^ 2 • c.map r.φ = B.map r.ι * c * B'.map r.ι → ∃ c₀ : SquareMatrix n (FormalCoordinateData 1 _), c = c₀.map r.ι
def ProductCompatibility4 : Prop := ForAllStripData fun {p} e r _ => ∃ (φ₂ : FormalCoordinateData 2 e.W →+* _) (horizontalPoints : Fin 2 → FormalCoordinateData 2 e.W →+* FormalCoordinateData 1 e.W) (pr : Fin 2 → FormalCoordinateData 1 e.W →+* FormalCoordinateData 2 e.W)
  (β : FormalCoordinateData 2 e.W →+* PowerSeries r.O), isPowerSeriesFrobeniusLift p e.frobeniusOnValuationRing φ₂ ∧ IsSaturated2 p β ∧ PowerSeries.constantCoeff.comp β = r.ι.comp (horizontalPoints 0) ∧
  (∀ c, β (C c) = .C (r.ι (C c))) ∧ (∀ φ' : PowerSeries r.O →+* PowerSeries r.O, φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (r.φ c)) →
    φ'.comp β = β.comp φ₂) ∧ ∀ i, r.φ₁.comp (horizontalPoints i) = (horizontalPoints i).comp φ₂ ∧ constantCoeff.comp (horizontalPoints i) = constantCoeff ∧
    (pr i).comp C = C ∧ ∀ j, (horizontalPoints i).comp (pr j) = if i = j then RingHom.id _ else C.comp constantCoeff

def PairIterationProperties : Prop := ForAllLargePrimes fun p n _ H μ Λ _ => ∀ (A : Type) [CommRing A] (φ : A →+* A) N (G G' γ : SquareMatrix n A), TorsionApproximation p A →
  Pair p H μ Λ φ N G G' γ → Pair p H μ Λ φ (2 * N) G (G'.map (φ ^ N : A →+* A)) (frobTwist φ G γ N) ∧
    (∀ k, isLatticeAutomorphism H Λ k → isWeightTriangular H μ γ → (isWeightTriangular H μ (k * γ) ↔ isWeightTriangular H μ k)) ∧
    ∀ m (ψ : FormalCoordinateData m A →+* FormalCoordinateData m A) G₁ subgroupB Γ, isPowerSeriesFrobeniusLift p φ ψ → LocalModelGrowth p H μ Λ ψ G G' γ G₁ subgroupB Γ → Pair p H μ Λ ψ N G₁ subgroupB Γ ∧
      G₁.map constantCoeff = G ∧ subgroupB.map constantCoeff = G' ∧ Γ.map constantCoeff = γ
def CongruentToOneInGroup2 : Prop := FiniteGrowthAlgebra.everyAtom fun H c Λ => ∀ (A : Type) [CommRing A] [IsLocalRing A], FiniteGrowthAlgebra.withinBounds c (⊤ : Subring A) → ∀ g : SquareMatrix _ A,
  isLatticeAutomorphism H Λ g → FiniteGrowthAlgebra.EntrywiseCongrMod (IsLocalRing.maximalIdeal A) g 1 → g ∈ FiniteGrowthAlgebra.G H Λ ⊤
def PairNormalizationExists : Prop := ForAllLargePrimes fun p n _ H μ Λ _ => ∀ (B : Type) [CommRing B] (φ : B →+* B) N (G G' Γ : SquareMatrix n B), TorsionApproximation p B → Lift p φ →
  IsPthRootClosed p B → Pair p H μ Λ φ N G G' Γ → IsUnit (weightOneMinor H μ G) → IsUnit (weightOneMinor H μ G') →
  ∃ Z, ActiveKeysBounded H μ Λ Z ∧ isWeightTriangular H μ (ex H ((p : B) • Z) * frobTwist φ G Γ N)
variable {p : ℕ} (e : Loc p)
def Loc.LocalCompatibility2 (Λ : FiniteGrowthAlgebra.AuxVar2 e.l) (b h : SquareMatrix e.s.N e.K) (G : SquareMatrix e.s.N e.W) : Prop := h ∈ FiniteGrowthAlgebra.G e.H Λ ⊤ ∧ HasIndexFactorization p e.H e.μ Λ G ∧
  b * h.map e.σ * G.map e.W.subtype = (p : e.K) • h
def LiftedPairData (r : IsRegularCoweight e) (Λ : FiniteGrowthAlgebra.AuxVar2 e.l) (N : ℕ) (b h h' : SquareMatrix e.s.N e.K) (G G' Γ : SquareMatrix e.s.N (FormalCoordinateData 1 e.W)) : Prop := ∃ G₀ G₀' γ,
  e.LocalCompatibility2 Λ b h G₀ ∧ e.LocalCompatibility2 Λ b h' G₀' ∧ h' * γ.map e.W.subtype = (p : e.K) ^ N • h ∧ Pair p e.H e.μ Λ e.frobeniusOnValuationRing N G₀ G₀' γ ∧
  LocalModelGrowth p e.H e.μ Λ r.φ₁ G₀ G₀' γ G G' Γ ∧ ¬ (p : FormalCoordinateData 1 e.W) ∣ weightOneMinor e.H e.μ G ∧ ¬ (p : FormalCoordinateData 1 e.W) ∣ weightOneMinor e.H e.μ G'
variable {e} in
def IsRegularCoweight.AdmissibleTwist (r : IsRegularCoweight e) (Λ : FiniteGrowthAlgebra.AuxVar2 e.l) (j : ℕ) (Γ : SquareMatrix e.s.N (FormalCoordinateData 1 e.W)) : Prop := ∃ Z, ActiveKeysBounded e.H e.μ Λ Z ∧
  isWeightTriangular e.H e.μ (ex e.H ((p : r.O) • Z) * Γ.map r.ι) ∧ ∀ i, r.τ.1 ^ j * Z i ∈ r.A j
def transcendentalRatioDiscVariation : Prop := ForAllStripData fun {p} e r c => ∀ Λ b, (∀ h, e.modularRelationBound Λ e.μ b h → ∃ k ∈ FiniteGrowthAlgebra.G e.H Λ e.W.toSubring, ∃ G, e.LocalCompatibility2 Λ b (h * k) G) ∧
  (∀ h G, e.LocalCompatibility2 Λ b h G → b ∈ FiniteGrowthAlgebra.G e.H Λ ⊤ → e.modularRelationBound Λ e.μ b h) ∧
  ∀ N h h' G₀ G₀', e.modularRelationBound Λ e.μ b h → e.LocalCompatibility2 Λ b h G₀ → e.LocalCompatibility2 Λ b h' G₀' → e.SizeAtMost2 N (h⁻¹ * h') →
    ∃ G G' Γ, LiftedPairData e r Λ N b h h' G G' Γ ∧ DegreeBound4 (c * p) G ∧ DegreeBound4 c Γ
def TwistedIterateChartBound : Prop := ∀ c₀ : ℕ, ForAllStripData fun {p} e r c => ∀ Λ N b h h' G G' Γ, LiftedPairData e r Λ N b h h' G G' Γ →
  ∃ j, r.AdmissibleTwist Λ j (frobTwist r.φ₁ G Γ N) ∧ (DegreeBound4 (c₀ * p) G → DegreeBound4 c₀ Γ → j ≤ c * p ^ N)
def AlgebraicChartLiftExists : Prop := ForAllStripData fun {p} e r _ => ∀ m (R : Type) [CommRing R] (a : LocalAlgebraicChart _ m R) x G₂ (G : SquareMatrix _ (FormalCoordinateData 1 e.W)) g, a.withinBounds p e.H e.μ ⊤ →
  a.Condition p → FixesLowVectors r.ρ x → (∀ i, IsAlgebraic r.ι.range (x (a.t i))) → (∀ i j, IsAlgebraic r.ι.range (g i j)) → Lie.isAutomorphismMatrix e.H.L g →
  HasIndexFactorization p e.H e.μ ⊤ G → IsLiftCompatible p e.H a r.φ x G₂ → Intertwining2 r.φ (G.map r.ι) G₂ g → ∃ f k, StructuralData p e.H e.μ ⊤ a r.φ₁ G f k ∧
    IsPrimrecBoundedIndex e.H a (Ideal.span {(p : r.O)}) (r.ι.comp f) x (g * k.map r.ι)

end PureShimura2.LatticeModel
