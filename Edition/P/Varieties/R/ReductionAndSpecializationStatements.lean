/- Reading edition
Defines the propositional statements used in the reduction argument, covering integral
contractions, residue generators, uniform degrees, generic families, projection
polynomials, centered valuations, finite stabilizers and inertia rigidity.
-/

import P.Varieties.G.GenericPointHeightAndFinitenessCriteria
import P.Varieties.M.ModelFinitenessCaseStatements

noncomputable section

open MvPolynomial IsLocalRing SmoothHypersurfaces2 IntermediateField ProjectiveVarieties2.B ProjectiveVarieties2.SmoothCase2

namespace ProjectiveVarieties2.D

def specialSaturation {N : ℕ} {A : Type} [CommRing A] [IsLocalRing A] (J : Ideal (Poly2 N A)) : Ideal (Poly2 N A) :=
  (hom_isSaturated (J.map (map (residue A)))).comap (map (residue A))

def forallModelContraction (Q : ∀ (N _n _d _a _b : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (_ : Ideal (Poly2 N K))
    (_ : Ideal (Poly2 N O)), Prop) : Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K)
  (I : Ideal (Poly2 N K)), importedIsModel n d a b I → ImportedIsSmooth n (I.comap (map O.subtype)) → Q N n d a b K O I (I.comap (map O.subtype))

def homogeneousIntegralSpan : Prop := ∀ (N m : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (I : Ideal (Poly2 N K)),
  (∃ G : Fin (degreeMonomials N m).card → Poly2 N O, ∀ f, f ∈ Submodule.span O (Set.range G) ↔ map O.subtype f ∈ I ∧ f.IsHomogeneous m) ∧
    ∀ f : Poly2 N K, f.IsHomogeneous m → f ∉ I → ∃ (c : K) (f₀ : Poly2 N O), f₀.IsHomogeneous m ∧ f - C c * map O.subtype f₀ ∈ I ∧
      ∀ g : Poly2 N O, map O.subtype g ∈ I → g.IsHomogeneous m → map (residue O) g ≠ map (residue O) f₀

def primeReductionContent : Prop := forallModelContraction fun N _ _ _ _ K _ O I J => I.IsPrime ∧ (specialSaturation J).IsPrime ∧ (∀ l, X l ∉ specialSaturation J) ∧ ∃ e,
  ∀ (f : Poly2 N K) (m : ℕ), e ≤ m → f.IsHomogeneous m → f ∉ I → ∃ (c : K) (f₀ : Poly2 N O), f₀.IsHomogeneous m ∧
    f₀ ∉ specialSaturation J ∧ f - C c * map O.subtype f₀ ∈ I

def SmoothOrbitRelationClosed : Prop := ∀ (N : ℕ) (A k : Type) [CommRing A] [IsLocalRing A] [Field k] (φ : A →+* k) (x : Fin N → k), x ≠ 0 →
  ∃ (k' : Type) (_ : Field k') (φ' : ResidueField A →+* k') (x' : Fin N → k'), x' ≠ 0 ∧ ∀ (f : Poly2 N A) (m : ℕ),
    f.IsHomogeneous m → eval₂ φ x f = 0 → eval₂ (φ'.comp (residue A)) x' f = 0

def residueGeneratorsClosed : Prop := W.residualReductionStatement fun D N n _ _ O J => ∀ (q : ℕ) (G : Fin q → Poly2 N O),
  (∀ f, f ∈ Submodule.span O (Set.range G) ↔ f ∈ J ∧ f.IsHomogeneous D) → MinorsNonvanishing (N - (n + 1)) G ∧
    ∀ (k : Type) [Field k] (φ : ResidueField O →+* k) x, On2 (gen G) (φ.comp (residue O)) x → On2 J (φ.comp (residue O)) x

def generatorsDetermineSaturation : Prop := ∀ (N n : ℕ) (k J : Type) [Field k] [Fintype J] (I : Ideal (Poly2 N k)) (G : J → Poly2 N k), ImportedIsSmooth n I →
  (∀ j, G j ∈ I) → MinorsNonvanishing (N - (n + 1)) G → (∀ (k' : Type) [Field k'] (φ : k →+* k') x, On2 (gen G) φ x → On2 I φ x) →
    IsLocalCompleteIntersection (N - (n + 1)) G ∧ hom_isSaturated (gen G) = hom_isSaturated I

def residueGeneratorsLift : Prop := forallModelContraction fun N _ _ _ _ _ _ O _ J => ∀ (q D : ℕ) (G : Fin q → Poly2 N O),
  (∀ j, G j ∈ J ∧ (G j).IsHomogeneous D) → hom_isSaturated (gen (quarterMin (residue O) G)) = hom_isSaturated (J.map (map (residue O))) → hom_isSaturated (gen G) = J

def reductionGivesModelData : Prop := forallModelContraction fun N n d a b _ _ O _ J => ∀ (q : ℕ) (G : Fin q → Poly2 N O),
  (∀ j, (G j).IsHomogeneous d) → MinorsNonvanishing (N - (n + 1)) G → hom_isSaturated (gen G) = J → ∃ e γ, DeterminantChartData n a b e J γ

def uniformDegreeModel : Prop := ∀ N d : ℕ, ∃ D, ∀ (n a b : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (Poly2 N K)),
  importedIsModel n d a b I → importedIsModel n D a b I ∧ ∀ O : ValuationSubring K, HasSmoothModelAt n O I → GoodReduction2 n D a b O I

def formFamilyParametrization : Prop := ∀ s N c d : ℕ, ∃ (t : ℕ) (ψ : Fin t → MvPolynomial (multiDegreeSupport s N d) ℚ)
  (a : multiDegreeSupport s N d → MvPolynomial ((Fin N × Fin N ⊕ Fin 1 × Fin 1) ⊕ multiDegreeSupport s N d) ℚ), DenseGoodActionData a ψ (dyadicInvertiblePairs N 1) ∧
    ∀ (K : Type) [Field K] [CharZero K] (y : multiDegreeSupport s N d → K), (∀ O, Good ψ O y ↔ GoodReduction3 c d O (ofCoeffs2 y)) ∧ ∀ γ,
      ofCoeffs2 (substitutedCoordinate a γ y) = C (γ (.inr (0, 0))) * linearSubst4 (Matrix.of fun i j => γ (.inl (i, j))) (ofCoeffs2 y)

def finiteOrbitSpecialization : Prop := ∀ (s N d p : ℕ) (E : Type) [Field E] [CharZero E] (x : multiDegreeSupport s N d → E) (τ : Fin p → E)
  (g : GL (Fin N) (AlgebraicClosure E)) (u₀ : MvPolynomial (multiDegreeSupport s N d) ℚ) (w : Fin p → MvPolynomial (multiDegreeSupport s N d) ℚ),
  adjoin ℚ (Set.range x) = ⊤ → (∀ a, aeval x (w a) = aeval x u₀ * τ a) →
  (∀ α, IsAlgebraicOverAdjoin (algebraMap E (AlgebraicClosure E) ∘ τ) ((linearSubst4 g.val (map (algebraMap E _) (ofCoeffs2 x))).coeff α)) →
    ∃ u : MvPolynomial (multiDegreeSupport s N d) ℚ, aeval x u ≠ 0 ∧ ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (v : Fin p → Ω),
      ∃ c : Finset (MultiForm s N Ω), ∀ y, IsSpecialization2 x y → aeval y (u * u₀) ≠ 0 → (∀ a, v a = aeval y (w a) / aeval y u₀) →
        ∃ h : GL (Fin N) Ω, linearSubst4 h.val (ofCoeffs2 y) ∈ c

def coefficientControl (a b : ℕ) : Prop := ∀ (s N n d t : ℕ) (E : Type) [Field E] [CharZero E] (x : multiDegreeSupport s N d → E)
  (ψ : Fin t → MvPolynomial (multiDegreeSupport s N d) ℚ), adjoin ℚ (Set.range x) = ⊤ → IsNiceForm n d a b (ofCoeffs2 x) →
  (∀ O, Good ψ O x → GoodReduction3 (N - (n + 1)) d O (ofCoeffs2 x)) → ∃ (p : ℕ) (τ : Fin p → E) (g : GL (Fin N) (AlgebraicClosure E)),
    HasLogHeightBound x ψ τ ∧
      ∀ α, IsAlgebraicOverAdjoin (algebraMap E (AlgebraicClosure E) ∘ τ) ((linearSubst4 g.val (map (algebraMap E _) (ofCoeffs2 x))).coeff α)

def IsEverywhereIntegralForm {s N : ℕ} {K : Type} [Field K] (n d a b : ℕ) (T : Finset K) (F : MultiForm s N K) : Prop := IsNiceForm n d a b F ∧
  ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → ∃ (u : Kˣ) (g : GL (Fin N) K), HasGoodModelAt n d a b O (C (u : K) * linearSubst4 g.val F)

def formsFiniteUpToGL : Prop := ∀ a b, 0 < a → coefficientControl a b → ∀ (s N n d : ℕ) (K : Type) [Field K] [CharZero K] (T : Finset K),
  (⊤ : IntermediateField ℚ K).FG → ∃ c : Finset (MultiForm s N (AlgebraicClosure K)), ∀ F : MultiForm s N K, IsEverywhereIntegralForm n d a b T F →
    ∃ h : GL (Fin N) (AlgebraicClosure K), linearSubst4 h.val (map (algebraMap K _) F) ∈ c

def finiteStabilizer3 : Prop := ∀ (s N n d a b : ℕ) (L : Type) [Field L] [CharZero L] (F : MultiForm s N L), IsNiceForm n d a b F →
  {g : GL (Fin N) L | linearSubst4 g.val F = F}.Finite

def congruentRootIsScalar : Prop := ∀ (N e : ℕ) (L : Type) [Field L] (O : ValuationSubring L) (A : Matrix (Fin N) (Fin N) L) (c : L),
  O.valuation (e : L) = 1 → O.valuation c = 1 → A ^ e = c • (1 : Matrix _ _ L) →
  (∀ i j, O.valuation ((A - 1) i j) < 1) → ∃ ζ : L, A = ζ • (1 : Matrix _ _ L)

def galoisCocycleScalar : Prop := ∀ (s N n d a b : ℕ) (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (T : Finset K) (F F' : MultiForm s N K) (g : GL (Fin N) Ω) (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (e : ℕ), 0 < a →
  IsEverywhereIntegralForm n d a b T F → IsEverywhereIntegralForm n d a b T F' → map (algebraMap K Ω) F' = linearSubst4 g.val (map (algebraMap K Ω) F) →
  (∀ t ∈ T, algebraMap K Ω t ∈ O) → ActsTriviallyOnResidueField O σ → O.valuation (e : Ω) = 1 → (g.val.map σ * (g⁻¹).val) ^ e = 1 →
    ∃ ζ : Ω, g.val.map σ = ζ • g.val

def finiteTwistsOverField : Prop := ∀ (s N n d a b : ℕ) (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (T : Finset K) (F₀ : MultiForm s N K), 0 < a → BoundedDegreeUnramifiedFiniteness K → IsEverywhereIntegralForm n d a b T F₀ → ∃ c : Finset (MultiForm s N K), ∀ F,
    IsEverywhereIntegralForm n d a b T F → (∃ g : GL (Fin N) Ω, map (algebraMap K Ω) F = linearSubst4 g.val (map (algebraMap K Ω) F₀)) →
      ∃ (u : Kˣ) (γ : GL (Fin N) K), C (u : K) * linearSubst4 γ.val F ∈ c

def genericFamily (N d q : ℕ) (j : Fin q) : Poly2 N (MvPolynomial (Fin q × degreeMonomials N d) ℚ) := formOfCoefficients fun α => X (j, α)

def genericFamilyParametrization : Prop := ∀ N c d q : ℕ, ∃ (t : ℕ) (ψ : Fin t → MvPolynomial (Fin q × degreeMonomials N d) ℚ)
  (a : Fin q × degreeMonomials N d → MvPolynomial ((Fin N × Fin N ⊕ Fin q × Fin q) ⊕ Fin q × degreeMonomials N d) ℚ),
  DenseGoodActionData a ψ (dyadicInvertiblePairs N q) ∧ (∀ j, (genericFamily N d q j).IsHomogeneous d) ∧ ∀ (K : Type) [Field K] [CharZero K],
    (∀ G : Fin q → Poly2 N K, (∀ j, (G j).IsHomogeneous d) → ∃ y, eval2 (genericFamily N d q) y = G) ∧ ∀ y : _ → K,
      (∀ O, Good ψ O y ↔ hasIntegralModel c O (eval2 (genericFamily N d q) y)) ∧ ∀ γ j, eval2 (genericFamily N d q) (substitutedCoordinate a γ y) j =
        ∑ j', C (γ (.inr (j, j'))) * subst (Matrix.of fun i i' => γ (.inl (i, i'))) (eval2 (genericFamily N d q) y j')

def spansDegreePart {N : ℕ} {K J : Type} [Field K] (D : ℕ) (I : Ideal (Poly2 N K)) (G : J → Poly2 N K) : Prop :=
  ∀ f, f ∈ Submodule.span K (Set.range G) ↔ f ∈ I ∧ f.IsHomogeneous D

def uniformGeneratorDegree : Prop := ∀ N n d : ℕ, ∃ D q : ℕ, ∀ (K : Type) [Field K] [CharZero K] (T : Finset K) (I : Ideal (Poly2 N K)),
  ProjectiveFiniteness.IsAdmissibleVariety n d T I → (∀ (g : GL (Fin N) K) (G : Fin q → Poly2 N K), spansDegreePart D (move g I) G →
    hom_isSaturated (gen G) = move g I ∧ IsGeneralTypeSystem n D G) ∧ ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) →
      ∃ (g : GL (Fin N) K) (G : Fin q → Poly2 N K), spansDegreePart D (move g I) G ∧ hasIntegralModel (N - (n + 1)) O G

def IsProjectionPolynomial {N n : ℕ} {K : Type} [Field K] (I : Ideal (Poly2 N K)) (χ : Poly2 (n + 1) K) : Prop := χ ≠ 0 ∧ ∃ (R : Type)
  (_ : Field R) (_ : Algebra (AlgebraicClosure K) R) (x : Fin N → R) (t : Fin (n + 1) → R),
    BirationalCase2.IsHomogeneousGenericPoint (I.map (map (algebraMap K (AlgebraicClosure K)))) x ∧ Algebra.trdeg (AlgebraicClosure K) R = n ∧
      adjoin (AlgebraicClosure K) (Set.range t) = ⊤ ∧ aeval t (map (algebraMap K (AlgebraicClosure K)) χ) = 0

def uniformProjectionInFamilies : Prop := ForParametrizedFamilies fun N n d E _ ι _ _ y G => ∀ (p : ℕ) (τ : Fin p → E) (u₀ : MvPolynomial ι ℚ)
  (w : Fin p → MvPolynomial ι ℚ) (R' : Type) [Field R'] [Algebra (AlgebraicClosure E) R'] (x : Fin N → R'),
  (∀ a, aeval y (w a) = aeval y u₀ * τ a) → IsGeneratingGenericPoint (quarterMin (algebraMap E (AlgebraicClosure E)) (eval2 G y)) x →
  Algebra.trdeg (AlgebraicClosure E) R' = n → IsAlgebraicOverParams n R' (algebraMap E (AlgebraicClosure E) ∘ τ) →
  ∃ (u : MvPolynomial ι ℚ) (χ : Poly2 (n + 1) (MvPolynomial (Fin p) ℚ)), aeval y u ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K]
    (y' : ι → K), IsSpecialization2 y y' → aeval y' (u * u₀) ≠ 0 → IsGeneralTypeSystem n d (eval2 G y') → IsProjectionPolynomial (hom_isSaturated (gen (eval2 G y')))
      (map (aeval fun a => aeval y' (w a) / aeval y' u₀ : _ →ₐ[ℚ] K).toRingHom χ)

def finiteProjectionPolynomials : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (T : Finset K), (⊤ : IntermediateField ℚ K).FG →
  ∃ c : Finset (Poly2 (n + 1) K), ∀ I : Ideal (Poly2 N K), ProjectiveFiniteness.IsAdmissibleVariety n d T I → ∃ χ ∈ c, IsProjectionPolynomial I χ

def BirationalFiniteness : Prop := ∀ (N n : ℕ) (K : Type) [Field K] (χ : Poly2 (n + 1) K) (𝓘 : Set (Ideal (Poly2 N K))),
  (∀ I ∈ 𝓘, IsProjectionPolynomial I χ) → ∃ s : Finset (Ideal (Poly2 N K)), ∀ I ∈ 𝓘, ∃ J ∈ s, J ∈ 𝓘 ∧ BirationalCase2.Birational2 (AlgebraicClosure K) I J

def IsCenteredValuation {N : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] {O : ValuationSubring K} (J : Ideal (Poly2 N O))
    (x : Fin N → R) (V : ValuationSubring R) : Prop := V.comap (algebraMap K R) = O ∧
  (∀ (f : Poly2 N O) (m : ℕ) l, f.IsHomogeneous m → aeval x (map O.subtype f) / x l ^ m ∈ V ∧
    (V.valuation (aeval x (map O.subtype f) / x l ^ m) < 1 ↔ f ∈ specialSaturation J)) ∧
  ∀ w : R, ∃ (c : K) (f g : Poly2 N O) (m : ℕ), f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ f ∉ specialSaturation J ∧ g ∉ specialSaturation J ∧
    w = algebraMap K R c * (aeval x (map O.subtype f) / aeval x (map O.subtype g))

def centeredValuationExists : Prop := forallModelContraction fun N _ _ _ _ K _ O I J => ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R),
  BirationalCase2.IsHomogeneousGenericPoint I x → ∃ V, IsCenteredValuation J x V

def derivationsPreserveValuation : Prop := forallModelContraction fun N n _ _ _ K _ O I J => ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R) V
  (y : Fin n → R) (D : Fin n → Derivation K R R), BirationalCase2.IsHomogeneousGenericPoint I x → IsCenteredValuation J x V → UniformBounds2.TranscendenceBasisWithDualDerivations y D → JacobianValuationBound O V D

def uniqueValuationGeneralType : Prop := ∀ (n : ℕ) (K R : Type) [Field K] [CharZero K] [Field R] [Algebra K R] (O : ValuationSubring K)
  (V : Bool → ValuationSubring R) (y : Fin n → R) (D : Fin n → Derivation K R R), UniformBounds2.TranscendenceBasisWithDualDerivations y D → GT.GeneralType2 K R →
  (∀ i, (V i).comap (algebraMap K R) = O ∧ JacobianValuationBound O (V i) D ∧
    ∀ w, ∃ c, (V i).valuation w = (V i).valuation (algebraMap K R c)) → V true = V false

def inertiaAutomorphismTrivial : Prop := ∀ (K R : Type) [Field K] [Field R] [Algebra K R] (V : ValuationSubring R) (γ : R ≃ₐ[K] R) (e : ℕ),
  (∀ w, ∃ c, V.valuation w = V.valuation (algebraMap K R c)) → ActsTriviallyOnResidueField V γ → γ ^ e = 1 → V.valuation (e : R) = 1 → γ = 1

def inertiaLiftsAgree : Prop := ∀ (N n d : ℕ) (K Ω R : Type) [Field K] [CharZero K] [Field Ω] [Field R] [Algebra K Ω]
  [IsAlgClosure K Ω] [Algebra Ω R] [Finite (R ≃ₐ[Ω] R)] (T : Finset K) (I I' : Ideal (Poly2 N K)) (x x' : Fin N → R)
  (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (α β : R ≃+* R), ProjectiveFiniteness.IsAdmissibleVariety n d T I → ProjectiveFiniteness.IsAdmissibleVariety n d T I' →
  BirationalCase2.IsHomogeneousGenericPoint (I.map (map (algebraMap K Ω))) x → BirationalCase2.IsHomogeneousGenericPoint (I'.map (map (algebraMap K Ω))) x' →
  (∀ t ∈ T, algebraMap K Ω t ∈ O) → O.valuation (Nat.card (R ≃ₐ[Ω] R) : Ω) = 1 → ActsTriviallyOnResidueField O σ →
  (∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c) ∧ β (algebraMap Ω R c) = algebraMap Ω R (σ c)) →
  (∀ i j, α (x i / x j) = x i / x j ∧ β (x' i / x' j) = x' i / x' j) → α = β

end ProjectiveVarieties2.D
