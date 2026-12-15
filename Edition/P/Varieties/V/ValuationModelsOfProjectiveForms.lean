/- Reading edition
States reduction properties of polynomial ideals over local and valuation rings,
comparison of canonical forms under coordinate changes, stabilizer rigidity, and height
bounds for good models of forms over number fields.
-/

import P.Varieties.C.CanonicalClassAnalyticStatements

noncomputable section

open MvPolynomial NumberField IsDedekindDomain IsLocalRing SmoothHypersurfaces2

namespace ProjectiveVarieties2

section Defs
variable {s N n a : ℕ} {A L : Type} [CommRing A] [Field L]

def Flat (I : Ideal (Poly2 N A)) : Prop := ∀ (u : A) f, u ≠ 0 → C u * f ∈ I → f ∈ I

def HasIrreducibleReduction [IsLocalRing A] (I : Ideal (Poly2 N A)) : Prop := ∀ l : Fin N → A, (∃ i, IsUnit (l i)) →
  ∃ Q P : Ideal (Poly2 N A), Q.IsPrime ∧ P.IsPrime ∧ I ≤ Q ∧ Q ≤ P ∧ (∀ u, C u ∈ Q → u = 0) ∧
    (maximalIdeal A).map C ≤ P ∧ ∑ i, C (l i) * X i ∉ P ∧ ∀ f ∈ P, ∃ h ∉ P, h * f ∈ I ⊔ (maximalIdeal A).map C

def TransportsChartData (e e' : ℕ) (I I' : Ideal (Poly2 N A)) (γ γ' : ChartPolynomialFamily N n a A) (ι : A →+* L) (g : Matrix (Fin N) (Fin N) L)
    (c₀ : L) : Prop := ∀ (k : Type) [Field k] (φ : L →+* k) (x) (w : Fin (n + 1) → Fin N → k), On2 I (φ.comp ι) x →
  IsAdaptedBasis2 I (φ.comp ι) x w → On2 I' (φ.comp ι) ((g.map φ).mulVec x) ∧
    IsAdaptedBasis2 I' (φ.comp ι) ((g.map φ).mulVec x) (fun i => (g.map φ).mulVec (w i)) ∧ ∀ c, Val e γ (φ.comp ι) x w c →
      Val e' γ' (φ.comp ι) ((g.map φ).mulVec x) (fun i => (g.map φ).mulVec (w i)) (φ c₀ * c)

def IsPrimitive6 (O : ValuationSubring L) (F : MultiForm s N L) : Prop := (∀ α, F.coeff α ∈ O) ∧ ∃ α, O.valuation (F.coeff α) = 1

def HasGoodModelAt (n d a b : ℕ) (O : ValuationSubring L) (F : MultiForm s N L) : Prop :=
  IsPrimitive6 O F ∧ importedIsModel n d a b ((defectIdeal d F).comap (map O.subtype))

def HasGoodSmoothReduction (n d a b : ℕ) (O : ValuationSubring L) (F : MultiForm s N L) : Prop := IsPrimitive6 O F ∧ ∃ I : Ideal (Poly2 N O),
  hom_isSaturated (I.map (map O.subtype)) = defectIdeal d F ∧ HasIrreducibleReduction I ∧ ∃ e γ, DeterminantChartData n a b e I γ

def StabilizerIntegral (F : MultiForm s N L) : Prop := ∀ (K : Type) [Field K] [Algebra L K] (O : ValuationSubring K)
  [PerfectField (ResidueField O)] (g : GL (Fin N) K), Over L O →
    linearSubst4 g.val (map (algebraMap L K) F) = map (algebraMap L K) F → ∀ i j, g.val i j ∈ O

end Defs

def ValLaws : Prop := ∀ (N n a e : ℕ) (A k : Type) [CommRing A] [Field k] (γ : ChartPolynomialFamily N n a A) (φ : A →+* k) (x : Fin N → k)
  (w : Fin (n + 1) → Fin N → k), (∀ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) k) c,
    Val e γ φ x (fun i => ∑ j, M i j • w j) c ↔ Val e γ φ x w (c * M.det ^ a)) ∧
  (x ≠ 0 → LinearIndependent k w → ∀ c c', Val e γ φ x w c → Val e γ φ x w c' → c = c') ∧
  ∀ b I, DeterminantChartData n a b e I γ → (∀ c t, Val e γ φ x w c → Val e γ φ (t • x) (fun i => t • w i) (t ^ b * c)) ∧
    (On2 I φ x → IsAdaptedBasis2 I φ x w → ∃ c, c ≠ 0 ∧ Val e γ φ x w c)

def FlatImpliesReduction : Prop := ∀ (N n d a b : ℕ) (A : Type) [CommRing A] [IsDomain A] [IsLocalRing A] (I : Ideal (Poly2 N A)),
  importedIsModel n d a b I → Flat I → HasIrreducibleReduction I

def LciImpliesReduction : Prop := ∀ (N c : ℕ) (A J : Type) [CommRing A] [IsDomain A] [IsLocalRing A] [Fintype J]
  (G : J → Poly2 N A), IsLocalCompleteIntersection c G → IsNondegenerate3 (gen G) → HasIrreducibleReduction (gen G)

def DerivationExtensionCriterion : Prop := ∀ (N : ℕ) (k E : Type) [Field k] [Field E] [Algebra k E] (x w : Fin N → E),
  IntermediateField.adjoin k (Set.range x) = ⊤ → (∀ f : Poly2 N k, aeval x f = 0 → ∑ i, aeval x (pderiv i f) * w i = 0) →
    ∃ D : Derivation k E E, ∀ i, D (x i) = w i

def PrimeIdealOfGenericPoint : Prop := ∀ (N n : ℕ) (k E : Type) [Field k] [PerfectField k] [Field E] [Algebra k E] (P : Ideal (Poly2 N k))
  (x : Fin N → E) (D : Fin (n + 1) → Derivation k E E), P.IsPrime → (∀ (K : Type) [Field K] (φ : k →+* K) y,
    On2 P φ y → ∃ w : Fin (n + 1) → Fin N → K, IsAdaptedBasis2 P φ y w) → (∀ f ∈ P, aeval x f = 0) →
  LinearIndependent E (fun i j => D i (x j)) → ∀ f, aeval x f = 0 → f ∈ P

def RatioConstantCriterion : Prop := ∀ (N n d a b : ℕ) (L ι : Type) [Field L] [Fintype ι] (I : Ideal (Poly2 N L)) (u v : ι → Poly2 N L)
  (r : ℕ), importedIsModel n d a b I → (∀ i, (u i).IsHomogeneous r ∧ (v i).IsHomogeneous r) →
  (∀ i j, u i * v j - u j * v i ∈ I) →
  (∀ (k : Type) [Field k] (φ : L →+* k) x, On2 I φ x → ∃ i, eval₂ φ x (v i) ≠ 0) → ∃ c : L, ∀ i, u i - C c * v i ∈ I

def CanonicalRatioExists : Prop := ∀ (N n d a b e e' : ℕ) (A L : Type) [CommRing A] [Field L] (ι : A →+* L) (I I' : Ideal (Poly2 N A))
  (γ γ' : ChartPolynomialFamily N n a A) (g : GL (Fin N) L), DeterminantChartData n a b e I γ → DeterminantChartData n a b e' I' γ' →
  importedIsModel n d a b (hom_isSaturated (I.map (map ι))) → hom_isSaturated (I.map (map ι)) = move g (hom_isSaturated (I'.map (map ι))) →
    ∃ c₀, TransportsChartData e e' I I' γ γ' ι g.val c₀

def FrameOverValuationRing : Prop := ∀ (N n a b e : ℕ) (A F : Type) [CommRing A] [Field F] (O : ValuationSubring F) (f : A →+* O)
  (I : Ideal (Poly2 N A)) (γ : ChartPolynomialFamily N n a A) (x : Fin N → O), DeterminantChartData n a b e I γ → (∃ i, IsUnit (x i)) →
  (∀ g ∈ I, eval₂ f x g = 0) → ∃ (w : Fin (n + 1) → Fin N → O) (c : Oˣ), Val e γ f x w c.val ∧
    IsAdaptedBasis2 I (O.subtype.comp f) (fun i => x i) (fun i j => w i j) ∧
    IsAdaptedBasis2 I ((residue O).comp f) (fun i => residue O (x i)) (fun i j => residue O (w i j)) ∧
    ∀ v : Fin N → O, (fun i => (v i : F)) ∈ tangent2 I (O.subtype.comp f) (fun i => x i) →
      ∃ m : Fin (n + 1) → O, v = ∑ i, m i • w i

def RatioValuationBound2 : Prop := ∀ (N n d a b e e' : ℕ) (L : Type) [Field L] (O : ValuationSubring L)
  [PerfectField (ResidueField O)] (I I' : Ideal (Poly2 N O)) (γ γ' : ChartPolynomialFamily N n a O) (g : Matrix (Fin N) (Fin N) O) (c₀ : L),
  DeterminantChartData n a b e I γ → DeterminantChartData n a b e' I' γ' → HasIrreducibleReduction I → (∃ i j, IsUnit (g i j)) →
  TransportsChartData e e' I I' γ γ' O.subtype (g.map O.subtype) c₀ →
    1 ≤ O.valuation c₀ ∧ (0 < a → O.valuation c₀ = 1 → importedIsModel n d a b I' → IsUnit g.det)

def ScaledIntegralTransformExists : Prop := ∀ (N n d a b e : ℕ) (L : Type) [Field L] (O : ValuationSubring L) [PerfectField (ResidueField O)]
  (I I' : Ideal (Poly2 N O)) (γ : ChartPolynomialFamily N n a O) (g : GL (Fin N) L), 0 < a → DeterminantChartData n a b e I γ → HasIrreducibleReduction I →
  importedIsModel n d a b I' → Flat I' → hom_isSaturated (I.map (map O.subtype)) = move g (hom_isSaturated (I'.map (map O.subtype))) →
    ∃ t : Lˣ, ∀ i j, (t : L) * g.val i j ∈ O ∧ (t : L)⁻¹ * (g⁻¹).val i j ∈ O

def IdealBaseChangeCompat : Prop := ∀ (N : ℕ) (K L : Type) [Field K] [Field L] [Algebra K L] (O : ValuationSubring K)
  (O' : ValuationSubring L) (f : O →+* O') (I : Ideal (Poly2 N K)), (∀ x : O, (f x : L) = algebraMap K L x) →
    (I.comap (map O.subtype)).map (map O.subtype) = I ∧
    (I.map (map (algebraMap K L))).comap (map O'.subtype) = (I.comap (map O.subtype)).map (map f)

def GoodModelLaws : Prop := ∀ (s N n d a b : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (F : MultiForm s N K), IsMultihomogeneous d F →
  (F ≠ 0 → (∃ u : Kˣ, IsPrimitive6 O (C (u : K) * F)) ∧ (importedIsModel n d a b (defectIdeal d F) → HasGoodModelAt n d a b ⊤ F)) ∧
  (∀ (u : Kˣ) (g : GL (Fin N) K), defectIdeal d (C (u : K) * linearSubst4 g.val F) = move g (defectIdeal d F)) ∧
  (HasGoodModelAt n d a b O F → HasGoodSmoothReduction n d a b O F ∧ (∀ (u : K) (g : GL (Fin N) K), O.valuation u = 1 →
      (∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) → HasGoodModelAt n d a b O (C u * linearSubst4 g.val F)) ∧
    ∀ (L : Type) [Field L] [Algebra K L] (O' : ValuationSubring L), O'.comap (algebraMap K L) = O →
      HasGoodModelAt n d a b O' (map (algebraMap K L) F))

def GoodModelRigidity : Prop := ∀ (s N n d a b : ℕ) (L : Type) [Field L] (O : ValuationSubring L) [PerfectField (ResidueField O)]
  (F : MultiForm s N L) (u : Lˣ) (g : GL (Fin N) L), 0 < a → 0 < d → IsMultihomogeneous d F → HasGoodModelAt n d a b O F →
  HasGoodSmoothReduction n d a b O (C (u : L) * linearSubst4 g.val F) → HasGoodModelAt n d a b O (C (u : L) * linearSubst4 g.val F) ∧
    (u = 1 → ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O)

def NilpotentStabilizerTrivial : Prop := ∀ s N d : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (F : MultiForm s N k)
  (Y : Matrix (Fin N) (Fin N) k), (q : k) ≠ 0 → IsMultihomogeneous d F → StabilizerIntegral F → IsNilpotent Y → matrixAction2 Y F = 0 → Y = 0

def DiagonalActionInjective : Prop := ∀ s N d : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (F : MultiForm s N k) (y : Fin N → k),
  (q : k) ≠ 0 → IsMultihomogeneous d F → StabilizerIntegral F → matrixAction2 (Matrix.diagonal y) F = 0 → y = 0

def StabilizerJordanDecomposition : Prop := ∀ (s N d : ℕ) (k : Type) [Field k] [IsAlgClosed k] (F : MultiForm s N k) (Y : Matrix (Fin N) (Fin N) k),
  IsMultihomogeneous d F → matrixAction2 Y F = 0 → ∃ (g : GL (Fin N) k) (y : Fin N → k) (Z : Matrix (Fin N) (Fin N) k), IsNilpotent Z ∧
    Y = g.val * (Matrix.diagonal y + Z) * (g⁻¹).val ∧ matrixAction2 (Matrix.diagonal y) (linearSubst4 g.val F) = 0 ∧
      matrixAction2 Z (linearSubst4 g.val F) = 0

def Stab : Prop := ∀ s N d : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ (n a b : ℕ) (k : Type) [Field k] (F : MultiForm s N k), (q : k) ≠ 0 → 0 < a →
  0 < d → IsMultihomogeneous d F → F ≠ 0 → importedIsModel n d a b (defectIdeal d F) → ∃ I, (jacobianCoeffMatrix I F).det ≠ 0

def IntegralSpanCharacterization : Prop := ∀ (s N n d a b : ℕ) (L : Type) [Field L] [CharZero L] (O : ValuationSubring L) (F : MultiForm s N O),
  IsNiceForm n d a b (map O.subtype F) → IsPrimitive6 O (map O.subtype F) → ∀ f : Poly2 N O,
    f ∈ Submodule.span O (Set.range (components3 d F)) ↔ map O.subtype f ∈ defectIdeal d (map O.subtype F) ∧ f.IsHomogeneous d

def ModelGivesSmoothReduction : Prop := ∀ s N d : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ (n a b : ℕ) (L : Type) [Field L] [CharZero L]
  (O : ValuationSubring L) (F : MultiForm s N L), 0 < a → O.valuation (q : L) = 1 → IsNiceForm n d a b F → HasGoodModelAt n d a b O F →
    GoodReduction3 (N - (n + 1)) d O F

def IdealFromAlternatingForm : Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (Poly2 N K)), 0 < a →
  importedIsModel n d a b I → IsLinearlyNormal I →
    I = ⊥ ∨ ∃ s < (degreeMonomials N d).card, ∃ F : MultiForm s N K, IsNiceForm n d a b F ∧ defectIdeal d F = I

def BoundedStabilizingMatrix : Prop := ∀ s N d r : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [NumberField L] (F : MultiForm s N L) (g : GL (Fin N) L)
  (H : ℝ), Module.finrank ℚ L ≤ r → 1 ≤ H → IsMultihomogeneous d F → (∃ I, (jacobianCoeffMatrix I F).det ≠ 0) →
  (∀ α, Size2 H (F.coeff α) ∧ Size2 H ((linearSubst4 g.val F).coeff α)) → ∀ i j, Size2 (c * H ^ c) (g.val i j)

def ShiftChainCondition : Prop := ∀ s N n d a b r : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [NumberField L] (F : MultiForm s N L) (H : ℝ),
  Module.finrank ℚ L ≤ r → 1 ≤ H → IsNiceForm n d a b F → (∀ α, IntegralSize H (F.coeff α)) → ∃ D : ℕ, 0 < D ∧
    (D : ℝ) ≤ c * H ^ c ∧ ∀ O : ValuationSubring L, O.valuation (D : L) = 1 → HasGoodSmoothReduction n d a b O F

def FoundationalBounds : Prop := (∀ (L : Type) [Field L] [NumberField L] (O : ValuationSubring L), PerfectField (ResidueField O)) ∧
  ∀ s N d : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [NumberField L] (F : MultiForm s N L) (H : ℝ), IsMultihomogeneous d F → 1 ≤ H →
    (∀ (g : Matrix (Fin N) (Fin N) L), (∀ α, IntegralSize H (F.coeff α)) → (∀ i j, IntegralSize H (g i j)) →
      ∀ α, IntegralSize (c * H ^ c) ((linearSubst4 g F).coeff α)) ∧
    (0 < d → (∀ α, Size2 H (F.coeff α)) → ∃ t : ℕ, 0 < t ∧ (t : ℝ) ≤ c * H ^ c ∧
      ∀ α, IntegralSize (c * H ^ c) ((C ((t : L) ^ ((s + 1) * d)) * F).coeff α))

def SmoothReductionBound (a b : ℕ) : Prop := ∀ s N n d r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K],
  Module.finrank ℚ K = r → ∀ (M : ℕ) (F : MultiForm s N K), 0 < M → IsNiceForm n d a b F →
    (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → GoodReduction3 (N - (n + 1)) d O F) → BoundedSizeAfterExtension c M F

def IntegralCoefficientBound (a b : ℕ) : Prop := ∀ s N n d r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K],
  Module.finrank ℚ K = r → ∀ (M : ℕ) (F : MultiForm s N K), 0 < M → IsNiceForm n d a b F →
    (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → HasGoodModelAt n d a b O F) →
      ∃ g : GL (Fin N) K, ∀ α, IntegralSize (c * ((M : ℝ) * |(discr K : ℝ)|) ^ c) ((linearSubst4 g.val F).coeff α)

def GlobalGoodModelExists : Prop := ∀ s N n d a b r : ℕ, 0 < a → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K],
  Module.finrank ℚ K = r → ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (F : MultiForm s N K), IsNiceForm n d a b F →
    importedIsModel n d a b (defectIdeal d F) → (∀ v ∉ S, GoodReduction2 n d a b (v.valuation K).valuationSubring (defectIdeal d F)) →
      ∃ (u : Kˣ) (g : GL (Fin N) K) (t : ℕ), 0 < t ∧ (t : ℝ) ≤ c * |(discr K : ℝ)| ^ c ∧ ∀ O : ValuationSubring K,
        O.valuation ((t * ∏ w ∈ S, Ideal.absNorm w.asIdeal : ℕ) : K) = 1 → HasGoodModelAt n d a b O (C (u : K) * linearSubst4 g.val F)

end ProjectiveVarieties2
