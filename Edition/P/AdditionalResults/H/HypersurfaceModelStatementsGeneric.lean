/- Reading edition
Repeats the hypersurface model encoding and its input statements over an abstract base
field, so that the same coefficient, height and specialisation hypotheses can feed the
arithmetic descent assembly.
-/

import P.AdditionalResults.D.DynamicalHeightDescentFramework
set_option autoImplicit false

namespace ValuationHeights3.M
end ValuationHeights3.M
namespace DynamicalHeightDescent.M
open ValuationHeights3 ValuationHeights3.M
variable [HeightEliminationData]
open MvPolynomial IntermediateField BoundContext ArithmeticBackground DerivationHeights SupplementaryConsequences ArithmeticCore.V.Vojta
open SupplementaryConsequences.C (polynomialFromCoefficients Definable3 FieldPredicate2)
open Fintype (card)
noncomputable section
abbrev ExponentVector (N d : ℕ) := Fin (N + 1) → Fin (d + 1)
section
variable {M κ δ : ℕ} {K : Type} [Field K]
def dehomogenize11 : FinSuccPolynomial (κ + 1) K →ₐ[K] FinSuccPolynomial κ K := bind₁ (Fin.cons 1 X)
def blockProjectionMatrix (e : Fin (κ + 1) ↪ Fin (M + 1)) (n : Fin (M + 1) → K) : FinSuccPolynomial (κ + 1) K →ₐ[K] FinSuccPolynomial M K :=
  bind₁ (Fin.cons (X (e 0)) (Fin.cons (∑ i, C (n i) * X i) fun j => X (e j.succ)))
structure IsHypersurfaceProjection (I : Ideal (FinSuccPolynomial M K)) (e : Fin (κ + 1) ↪ Fin (M + 1)) (n : Fin (M + 1) → K) (H : FinSuccPolynomial (κ + 1) K)
    (A : Fin (M + 1) → FinSuccPolynomial (κ + 1) K) : Prop where
  ind : ∀ P : FinSuccPolynomial κ K, rename e P ∈ I → P = 0
  dehomogenization_irreducible : Irreducible (dehomogenize11 H)
  key : ∀ R m, R.IsHomogeneous m → (blockProjectionMatrix e n R ∈ I ↔ dehomogenize11 H ∣ dehomogenize11 R)
  eq : ∀ i, blockProjectionMatrix e n (A i) * X (e 0) - blockProjectionMatrix e n (A (e 0)) * X i ∈ I
  off : blockProjectionMatrix e n (A (e 0)) ∉ I
end
structure TaggedSlotIndex (M κ δ : ℕ) where
  (s d t : ℕ)
  e : Fin (κ + 1) ↪ Fin (M + 1)
  n : Fin (M + 1) → Fin s
  h : ExponentVector (κ + 1) d → Fin s
  a : Fin (M + 1) → ExponentVector (κ + 1) d → Fin s
  f : Fin (M + 1) → ExponentVector M δ → Fin s
  c : Fin (M + 1) → Fin (M + 1) → ExponentVector M t → Fin s
  μ : ExponentVector (κ + 1) d
  deg : ∑ i, (μ i : ℕ) = d
  pos : (μ 1 : ℕ) ≠ 0
namespace TaggedSlotIndex
variable {M κ δ : ℕ} (σ : TaggedSlotIndex M κ δ) {K : Type} [Field K] (b : Fin σ.s → K)
def Le (g : ℕ) : Prop := M + δ + σ.s + σ.d + σ.t ≤ g
abbrev H : FinSuccPolynomial (κ + 1) K := polynomialFromCoefficients (b ∘ σ.h)
abbrev A (i : Fin (M + 1)) : FinSuccPolynomial (κ + 1) K := polynomialFromCoefficients (b ∘ σ.a i)
abbrev F (i : Fin (M + 1)) : FinSuccPolynomial M K := polynomialFromCoefficients (b ∘ σ.f i)
abbrev π : FinSuccPolynomial (κ + 1) K →ₐ[K] FinSuccPolynomial M K := blockProjectionMatrix σ.e (b ∘ σ.n)
abbrev squareSlot (i : Fin (M + 1)) : FinSuccPolynomial M K := X i ^ (σ.t + δ) - ∑ l, polynomialFromCoefficients (b ∘ σ.c i l) * σ.F b l
def IsMember2 (P : FinSuccPolynomial M K) : Prop := dehomogenize11 (σ.H b) ∣ bind₁ (fun i => dehomogenize11 (σ.A b i)) P
structure PresentationConditions : Prop where
  one : b (σ.h σ.μ) = 1
  dehomogenization_irreducible : Irreducible (dehomogenize11 (σ.H b))
  del : ¬ σ.IsMember2 b (X (σ.e 0))
  boundedPolyCount_bound : ∀ j : Fin κ, dehomogenize11 (σ.H b) ∣ dehomogenize11 (σ.A b (σ.e j.succ)) - dehomogenize11 (σ.A b (σ.e 0)) * X j.succ
  on : σ.IsMember2 b (bind₁ (σ.F b) (σ.π b (σ.H b)))
  eq : ∀ i, σ.IsMember2 b (bind₁ (σ.F b) (σ.π b (σ.A b i) * X (σ.e 0) - σ.π b (σ.A b (σ.e 0)) * X i))
  off : ¬ σ.IsMember2 b (bind₁ (σ.F b) (X (σ.e 0) * σ.π b (σ.A b (σ.e 0))))
  bounded_integral_coefficient_space : ∀ i, σ.IsMember2 b (σ.squareSlot b i)
def Ab : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L], σ.PresentationConditions (algebraMap K L ∘ b)
def DefinesHomogeneousIdeal (I : Ideal (FinSuccPolynomial M K)) : Prop := Hom I ∧ ∀ P m, P.IsHomogeneous m → (P ∈ I ↔ σ.IsMember2 b P)
def FieldInequalityAt (z : Fin (M + 1) → K) : Prop := ∃ w, eval w (dehomogenize11 (σ.H b)) = 0 ∧ eval w (dehomogenize11 (σ.A b (σ.e 0))) ≠ 0 ∧
  ∀ i, eval w (dehomogenize11 (σ.A b i)) = eval w (dehomogenize11 (σ.A b (σ.e 0))) * z i
end TaggedSlotIndex

def AnalyticFrameCoordinates : Prop := ∀ (K : Type) [Field K] N d, (∀ u : ExponentVector N d → K, (polynomialFromCoefficients u).IsHomogeneous d ∧ (∀ (L : Type) [Field L] (φ : K →+* L),
  MvPolynomial.map φ (polynomialFromCoefficients u) = polynomialFromCoefficients (φ ∘ u))) ∧ (∀ P : FinSuccPolynomial N K, P.IsHomogeneous d → ∃ u : ExponentVector N d → K, polynomialFromCoefficients u = P) ∧
  (∀ P : FinSuccPolynomial N K, P.totalDegree ≤ d → ∃ u : ExponentVector (N + 1) d → K, dehomogenize11 (polynomialFromCoefficients u) = P) ∧ ∀ u : ExponentVector (N + 1) d → K, (dehomogenize11 (polynomialFromCoefficients u)).totalDegree ≤ d ∧
    (∀ μ : ExponentVector (N + 1) d, ∑ i, (μ i : ℕ) = d → (dehomogenize11 (polynomialFromCoefficients u)).coeff (Finsupp.equivFunOnFinite.symm fun i => μ i.succ) = u μ) ∧
    ∀ α ∈ (dehomogenize11 (polynomialFromCoefficients u)).support, ∃ μ : ExponentVector (N + 1) d, ∑ i, (μ i : ℕ) = d ∧ ∀ i, α i = μ i.succ
def IrreducibleRelationDividesVanishing : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] κ (χ : FinSuccPolynomial κ K) (w : Fin (κ + 1) → L), Irreducible χ →
  (AlgebraicIndependent K fun j : Fin κ => w j.succ) → aeval w χ = 0 → ∀ P, aeval w P = 0 → χ ∣ P
def DivisibilityDescentOfCoeffOne : Prop := ∀ (R K : Type) [CommRing R] [CommRing K] (φ : R →+* K) κ (χ P : FinSuccPolynomial κ R) α, Function.Injective φ → χ.coeff α = 1 →
  MvPolynomial.map φ χ ∣ MvPolynomial.map φ P → χ ∣ P

def ExistsNormalizedGenericPoint : Prop := ForAllPeriodSetups fun {M κ _} D k _ => ∃ (L : Type) (_ : Field L) (_ : Algebra Qbar L) (x : Fin (M + 1) → L) (e : Fin (κ + 1) ↪ Fin (M + 1)),
  (∀ P m, P.IsHomogeneous m → (aeval x P = 0 ↔ P ∈ D.I)) ∧ (∀ P : FinSuccPolynomial κ Qbar, rename e P ∈ D.I → P = 0) ∧ x (e 0) = 1 ∧
    ModPReduction Qbar (T 9 k) (fun j : Fin κ => x (e j.succ)) x
def ExistsBoundedHypersurfacePresentation : Prop := ForAllPeriodSetups fun {M κ _} D k _ => ∃ d ≤ T 20 k, ∃ (e : _) (n : Fin (M + 1) → ℕ) (u : ExponentVector (κ + 1) d → Qbar)
  (a : Fin (M + 1) → ExponentVector (κ + 1) d → Qbar) (μ : ExponentVector (κ + 1) d), (∀ i, n i ≤ d) ∧ IsHypersurfaceProjection D.I e (fun i => n i) (polynomialFromCoefficients u) (fun i => polynomialFromCoefficients (a i)) ∧
    ∑ i, (μ i : ℕ) = d ∧ (μ 1 : ℕ) ≠ 0 ∧ u μ ≠ 0
def Lower (U : ℝ) {ι : Type} (q : ι → BaseField) : Prop := ∀ i, SupplementaryConditions.logHouse ![1, q i] ≤ U
def LogHouseArithmeticBounds : Prop := (∀ (γ : Type) [Fintype γ] g (R : MvPolynomial γ ℤ) (c : γ → BaseField) (U : ℝ), card γ ≤ g → Bounded2 g R → 1 ≤ U → Lower U c →
  SupplementaryConditions.logHouse ![1, aeval c R] ≤ (T 6 g : ℕ) * U) ∧ (∀ a b : BaseField, SupplementaryConditions.logHouse ![1, a / b] ≤ SupplementaryConditions.logHouse ![1, a] + SupplementaryConditions.logHouse ![1, b]) ∧ ∀ n : ℕ, SupplementaryConditions.logHouse ![1, (n : BaseField)] ≤ n
def GaloisAnnihilatorHeightBound : Prop := ∀ (α ι V : Type) [Fintype ι] [AddCommGroup V] [Module Qbar V] (v : α → ι → BaseField) (φ : (ι → Qbar) →ₗ[Qbar] V) (u : ι → Qbar)
  (U : ℝ), 1 ≤ U → (∀ a, Lower U (v a)) → (∀ a, ∑ l, u l * v a l = 0) → φ u ≠ 0 → ∃ u' : ι → BaseField, Lower ((T 10 (card ι) : ℕ) * U) u' ∧
    (∀ a, ∑ l, u' l * v a l = 0) ∧ φ (fun l => u' l) ≠ 0 ∧ ∀ l, u l = 0 → u' l = 0
def BoundedPointLowerBound : Prop := ForAllPeriodSetups fun {M _ _} D k G => k ≤ G → ∀ U : ℝ, D.ActiveKeysBounded 1 U → D.Lower2 G {x | D.I ≤ defectIdeal Qbar x ∧ ∃ (p q : Fin (M + 1) → BaseField) (c : Qbar),
  Lower U p ∧ Lower U q ∧ c ≠ 0 ∧ (x = fun i => (p i : Qbar)) ∧ c • map_mem2 D.F x = fun i => (q i : Qbar)}
structure shareChannel {M κ δ : ℕ} (D : depth4 M κ δ) (σ : TaggedSlotIndex M κ δ) (b : Fin σ.s → Qbar) : Prop where
  one : b (σ.h σ.μ) = 1
  par : IsHypersurfaceProjection D.I σ.e (b ∘ σ.n) (σ.H b) (σ.A b)
  sp : ∃ a : Qbar, a ≠ 0 ∧ ∀ i, σ.F b i - C a * D.F i ∈ D.I ∧ σ.squareSlot b i ∈ D.I
def ExistsBoundedPresentation : Prop := ForAllPeriodSetups fun {M κ δ} D k G => T 40 k ≤ G → ∀ U : ℝ, 1 ≤ U → D.ActiveKeysBounded 1 U → ∃ (σ : TaggedSlotIndex M κ δ) (b : Fin σ.s → BaseField),
  σ.Le (T 30 k) ∧ Lower ((T 40 k : ℕ) * U) b ∧ shareChannel D σ fun i => b i
def PresentationConsequences : Prop := ∀ M κ δ (D : depth4 M κ δ) σ b, shareChannel D σ b → σ.PresentationConditions b ∧ (σ.π b (σ.A b (σ.e 0))).IsHomogeneous σ.d ∧
  ∀ z, D.I ≤ defectIdeal Qbar z → z (σ.e 0) = 1 → eval z (σ.π b (σ.A b (σ.e 0))) ≠ 0 → σ.FieldInequalityAt b z

def IsBoundedSpecialisation {ι K F : Type} [Field K] [Field F] (g : ℕ) (β : ι → K) (b : ι → F) : Prop :=
  Specialises2 β b ∧ ∀ R : MvPolynomial ι ℤ, Bounded2 g R → aeval b R = 0 → aeval β R = 0
def ExistsGradedFamilySpecialisation : Prop := ∀ (ι : Type) [Fintype ι] (b : ι → BaseField) (S : Finset ι) k G, 2 * card ι ≤ k → T 2 k ≤ G →
  (∀ i, AlgOfSize2 k (fun t : S => b t) (b i)) → ¬ Exceptional2 (T 10 G) (fun t : S => b t) → ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω)
    (β : ι → Ω), adjoin ℚ (Set.range β) = ⊤ ∧
      B.StructuralData (T 2 k) (fun t : S => β t) β ∧ IsBoundedSpecialisation G β b
def TypeInvariantSpecialisationTransfer : Prop := ∀ (ι K F : Type) [Field K] [Field F] [CharZero K] [CharZero F] [IsAlgClosed K] [IsAlgClosed F] g (β : ι → K) (b : ι → F)
  (P : FieldPredicate2 ι), IsBoundedSpecialisation (T 8 g) β b → Definable3 g P → (P K β ↔ P F b)
def PresentationConditionsLift : Prop := ∀ M κ δ (σ : TaggedSlotIndex M κ δ) (K F : Type) [Field K] [Field F] [CharZero K] [CharZero F] [IsAlgClosed K] [IsAlgClosed F] g
  (β : Fin σ.s → K) (b : Fin σ.s → F), σ.Le g → IsBoundedSpecialisation (T 20 g) β b → σ.PresentationConditions b → σ.PresentationConditions β

def ForAllGaloisExtensions (P : ∀ {M κ δ : ℕ} (σ : TaggedSlotIndex M κ δ) (Ω : Type) [Field Ω] [CharZero Ω], (Fin σ.s → Ω) → Prop) : Prop :=
  ∀ M κ δ (σ : TaggedSlotIndex M κ δ) (Ω : Type) [Field Ω] [CharZero Ω] β, σ.Ab β → P σ Ω β
def ExistsGeometricallyPrimeInvariantIdeal : Prop := ForAllGaloisExtensions fun {M κ _} σ Ω _ _ β => ∃ I : Ideal (FinSuccPolynomial M Ω), σ.DefinesHomogeneousIdeal β I ∧
  (∀ (L : Type) [Field L] [Algebra Ω L], (I.map (MvPolynomial.map (algebraMap Ω L))).IsPrime) ∧
  Algebra.trdeg Ω (FinSuccPolynomial M Ω ⧸ I) = (κ + 1 : ℕ) ∧ (∀ P ∈ I, bind₁ (σ.F β) P ∈ I) ∧ ∀ i, σ.squareSlot β i ∈ I
def SimultaneousPointSpecialisation : Prop := ForAllGaloisExtensions fun {M κ _} σ Ω _ _ β => ∀ I, σ.DefinesHomogeneousIdeal β I → ∀ q (S : Fin q → Fin σ.s) j m, σ.Le j → B.StructuralData j (β ∘ S) β →
  ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharZero L) (_ : Algebra Ω L) (x : Fin m → Fin (M + 1) → L), AlgIndependent I κ x ∧
    (∀ i, x i (σ.e 0) = 1) ∧ IsTranscendenceBasis Ω (fun p : Fin m × Fin κ => x p.1 (σ.e p.2.succ)) ∧
    (∀ i l, AlgOfSize2 (T 25 j) (Sum.elim (algebraMap Ω L ∘ β ∘ S) fun p : Fin κ => x i (σ.e p.succ)) (x i l)) ∧
    ∀ (b : Fin σ.s → Qbar) (z : Fin m → ProjCoords M), Specialises2 β b → (∀ i, σ.FieldInequalityAt b (z i)) →
      Specialises2 (Sum.elim (algebraMap Ω L ∘ β) x.uncurry) (Sum.elim b z.uncurry)
def PeriodDomainReduction : Prop := B.FrobeniusProjectiveFiltration → ExistsBoundedPresentation → PresentationConsequences → ExistsGradedFamilySpecialisation → PresentationConditionsLift → ExistsGeometricallyPrimeInvariantIdeal → SimultaneousPointSpecialisation → ExistsAdmissibleIterationLevel

end
end DynamicalHeightDescent.M
