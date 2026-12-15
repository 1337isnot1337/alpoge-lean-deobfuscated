/- Reading edition
Packages finite data for complex forms and states uniformly computable bounds on heights,
conjugating matrices, integral models and good reduction for forms over number fields,
ending with counts of bounded-height ideals.
-/

import P.Varieties.E.EffectiveCertificatesForProjectiveVarieties

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta
open Filter hiding map

namespace ProjectiveVarieties2.E

structure SystemData3 where
  (s N n d a b e T : ℕ)
  G : Fin (s + 1) → Poly2 N ℂ
  y : Fin T → ℂ
  g : Matrix (Fin N) (Fin N) ℂ

def SystemData3.le (D : SystemData3) (σ : ℕ) : Prop := D.s + D.N + D.n + D.d + D.a + D.b + D.e + D.T ≤ σ ∧ ∀ j, (D.G j).totalDegree ≤ σ

def HasEventualBound (P : SystemData3 → ℕ → ℕ → Prop) : Prop := ∀ D, ∃ k, ∀ E, P D k E

def UniformlyBounded2 (P : SystemData3 → ℕ → ℕ → Prop) : Prop := ∀ E : ℕ → ℕ → ℕ, Computable₂ E →
  HasComputableWitness fun σ c => ∀ D : SystemData3, D.le σ → ∃ k ≤ c, P D k (E σ k)

def SystemData3.UniformBoundStatement4 (D : SystemData3) (k : ℕ) : Prop := ∀ e ≤ k, GoodHomogeneousSystem D.n D.d D.a D.b e D.G

def StabilizerEntriesBounded (D : SystemData3) (k level19 : ℕ) : Prop := D.g.det ≠ 0 → (∀ Y, matrixAction2 Y (determinantForm D.G) = 0 → Y = 0) →
  (∀ α, (determinantForm D.G).coeff α ∈ rangeWithZero D.y) → (∀ α, (linearSubst4 D.g (determinantForm D.G)).coeff α ∈ rangeWithZero D.y) → ∀ i j, HasBoundedAlgebraicRelation k D.y (D.g i j)

def CertificateFromGeometricPoint (D : SystemData3) (k level19 : ℕ) : Prop := D.UniformBoundStatement4 k → (∀ j, HasBoundedDegreeCoeffsIn (rangeWithZero D.y) D.d (D.G j)) → HasScaledEffectiveCertificates D.n D.a D.b k D.G D.y

def BoundedJacobianCase (D : SystemData3) (k E : ℕ) : Prop := 0 < D.a ∧ D.b = 0 → D.UniformBoundStatement4 k →
  HasIntegralGoodData (rangeWithZero D.y) (D.N - (D.n + 1)) D.e (determinantForm D.G) →
    ∃ p ≤ k, ∃ τ : Fin p → ℂ, HasBoundedJacobianData E k D.y τ ∧ HasBoundedCoordinateChange k (determinantForm D.G) D.y τ

def BoundedFrameCase (D : SystemData3) (k E : ℕ) : Prop := 0 < D.a ∧ 0 < D.b → D.UniformBoundStatement4 k →
  HasIntegralGoodData (rangeWithZero D.y) (D.N - (D.n + 1)) D.e (determinantForm D.G) →
    ∃ p ≤ k, ∃ τ : Fin p → ℂ, HasBoundedFrameData E k D.y τ ∧ HasBoundedCoordinateChange k (determinantForm D.G) D.y τ

def ComputableMonotoneMajorant : Prop := ∀ f : ℕ → ℕ, Computable f → ∃ g : ℕ → ℕ, Computable g ∧ Monotone g ∧ f ≤ g

def EventualFrameDataExists : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (p m : ℕ) (y : ι → K) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K), IntermediateField.adjoin ℚ (Set.range y) = ⊤ → AlgebraicIndependent ℚ τ → π ≠ 0 →
  (∀ O : ValuationSubring K, Over ℚ O → hasIntegralLogTensorExpansion ℚ O {z | (∀ i, y i ∈ O) → O.valuation z = 1} τ π) →
    ∀ᶠ k in atTop, ∀ E, HasBoundedFrameData E k y τ

def FrameDataEmbeddingInvariant : Prop := ∀ (ι K L : Type) [Fintype ι] [Field K] [Field L] (φ : K →+* L) (E k p : ℕ) (y : ι → K)
  (τ' : Fin p → L), HasBoundedFrameData E k (φ ∘ y) τ' ↔ ∃ τ, τ' = φ ∘ τ ∧ HasBoundedFrameData E k y τ

def NonarchFrameBound : Prop := HasComputableWitness fun σ c => 0 < c ∧ ∀ (k T p q h m : ℕ) (K : Type) [Field K] [CharZero K]
  (y : Fin T → K) (τ : Fin p → K) (z : Fin q → K) (t : Fin h → Fin q → Fin p → K) (π : (Fin m → Fin p) → K)
  (w : AbsoluteValue K ℝ) (v : Fin m → Fin p → K) (size2 : Fin m → Fin q → K) (o : Option (Fin p)), k + q + h + m ≤ σ →
  (∀ l, z l ≠ 0) → (∀ j i a, v i a = ∑ l, t j l a * size2 i l) →
  (RestrictsWithDiagonal k (fun _ : Unit => (0 : K)) (fun j (u : Option (Fin p) × (Fin m → Fin q)) =>
      invOrOne (u.1.elim 1 τ * multilinearContract π (t j ∘ u.2))) (fun _ _ => 0) → ∀ Λ : ℝ, 1 ≤ Λ → (∀ i l, w (size2 i l) ≤ Λ) →
    ((∀ N : ℕ, 0 < N → 1 ≤ w N) → w (o.elim 1 τ * multilinearContract π v) ≤ c * Λ ^ m) ∧
      (IsNonarchimedean w → w (c * (o.elim 1 τ * multilinearContract π v)) ≤ Λ ^ m)) ∧
  (RestrictsWithDiagonal k y (fun j => Sum.elim (fun u : Option (Fin p) × (Fin m → Fin q) => invOrOne (u.1.elim 1 τ * multilinearContract π (t j ∘ u.2)))
      fun l : Fin q ⊕ Fin q => guardByZero (t j (l.elim id id)) (l.elim z fun l => (z l)⁻¹)) (fun _ _ => 0) →
    IsNonarchimedean w → w c = 1 → (∀ i, w (y i) ≤ 1) → (∀ i l, w (z l) = 1 → w (size2 i l) ≤ 1) →
      w (o.elim 1 τ * multilinearContract π v) ≤ 1)

def RationalExpressionHeightBound : Prop := HasComputableWitness fun σ c => ∀ (k T : ℕ) (K : Type) [Field K] [NumberField K] (y : Fin T → K) (x : K), k + T ≤ σ →
  HasBoundedRationalExpression k y x → Height.logHeight₁ x ≤ c * (finrank ℚ K + ∑ i, Height.logHeight₁ (y i))

def FrameHeightBound2 : Prop := ∃ E : ℕ → ℕ, Computable E ∧ HasComputableWitness fun σ c => ∀ (k T p M : ℕ) (K : Type) [Field K] [NumberField K]
  (y : Fin T → K) (τ : Fin p → K), k + T + finrank ℚ K ≤ σ → 0 < M → HasBoundedFrameData (E σ) k y τ →
  (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → ∀ i, y i ∈ O) → ∀ a, Height.logHeight₁ (τ a) ≤
    c * (1 + Real.log M + Real.log |(discr K : ℝ)|) + (∑ i, Height.logHeight₁ (y i)) / (σ + 1)

def ForAllNumberFieldForms (Q : ∀ (_σ _c s N _n _d _a _b : ℕ) (K : Type) [Field K] [NumberField K] (_ : MultiForm s N K), Prop) : Prop :=
  HasComputableWitness fun σ c => ∀ (s N n d a b : ℕ) (K : Type) [Field K] [NumberField K] (F : MultiForm s N K), s + N + n + d + a + b ≤ σ →
    0 < a → IsNiceForm n d a b F → Q σ c s N n d a b K F

def IsAdapted {K : Type} [Field K] (M : ℕ) (P : ValuationSubring K → Prop) : Prop := ∀ O : ValuationSubring K,
  O.valuation (M : K) = 1 → P O

def SmallIdealGenerators : Prop := ∃ c, ∀ (K : Type) [Field K] [NumberField K] (D : ℕ), 0 < D →
  (∀ I : Ideal (𝓞 K), (D : 𝓞 K) ∈ I → ∃ (x : 𝓞 K) (t : ℕ), x ∈ I ∧ 0 < t ∧ (t : ℝ) ≤ rowSchedule c (finrank ℚ K) |(discr K : ℝ)| ∧
    IntegralSize (D * rowSchedule c (finrank ℚ K) |(discr K : ℝ)|) (x : K) ∧ ∀ y ∈ I, x ∣ t * y) ∧
  ∀ y : 𝓞 K, ∃ z : 𝓞 K, IntegralSize (D * rowSchedule c (finrank ℚ K) |(discr K : ℝ)|) ((y - D * z : 𝓞 K) : K)

def BoundedRightInverse : Prop := HasComputableWitness fun σ c => ∀ (μ ν K : Type) [Fintype μ] [DecidableEq μ] [Fintype ν] [Field K] [NumberField K]
  (A : Matrix μ ν K) (M : ℕ) (H : ℝ), Fintype.card μ + Fintype.card ν ≤ σ → 0 < M → 1 ≤ H → (∀ i j, Size2 H (A i j)) →
  (IsAdapted M fun O => (∀ i j, A i j ∈ O) ∧ ∃ I : μ → ν, O.valuation (A.submatrix id I).det = 1) → ∃ B : Matrix ν μ K,
    A * B = 1 ∧ ∀ i j, Size2 (rowSchedule c (finrank ℚ K) (H * |(discr K : ℝ)|)) (B i j) ∧ IsAdapted M fun O => B i j ∈ O

def ExtendedGridPoint : Prop := ∀ (s N d : ℕ) (k : Type) [Field k] (F : MultiForm s N k), (d.factorial : k) ≠ 0 → IsMultihomogeneous d F →
  ((∀ z : CoordIndex s N → Fin (d + 1), eval (fun q => ((z q : ℕ) : k)) F = 0) → F = 0) ∧ ∀ β, components3 d F β ∈
    Submodule.span k (Set.range fun z : CoordIndex s N → Fin (d + 1) => specializeForm F fun q => ((z q : ℕ) : k))

def IntegralJacobianEncoding : Prop := ForAllNumberFieldForms fun _ c _ N n d _ _ K _ _ F => ∀ (M : ℕ) (H : ℝ), 0 < M → 1 ≤ H → (∀ α, Size2 H (F.coeff α)) →
  (IsAdapted M fun O => GoodReduction3 (N - (n + 1)) d O F) → ∃ e ≤ c, ∃ y : Fin c → K, HasIntegralGoodData (rangeWithZero y) (N - (n + 1)) e F ∧
    ∀ i, Size2 (rowSchedule c (finrank ℚ K) (H * |(discr K : ℝ)|)) (y i) ∧ IsAdapted (M * d.factorial) fun O => y i ∈ O

def FieldModelFromSymmetry : Prop := ForAllNumberFieldForms fun σ c _ _ _ _ _ _ K _ _ F => ∀ (k T p : ℕ) (φ : K →+* ℂ) (y : Fin T → K) (τ : Fin p → K)
  (H : ℝ), k ≤ σ → p ≤ σ → 1 ≤ H → HasBoundedCoordinateChange k (map φ F) (φ ∘ y) (φ ∘ τ) → (∀ i, Size2 H (τ i)) →
    HasBoundedFieldModel (c * finrank ℚ K) (rowSchedule c (finrank ℚ K) H) F

def FormSizeBoundOverExtension : Prop := ForAllNumberFieldForms fun _ c _ N n d _ b K _ _ F => b = 0 → ∀ M : ℕ, 0 < M →
  (IsAdapted M fun O => GoodReduction3 (N - (n + 1)) d O F) → HasBoundedFieldModel (c * finrank ℚ K) (rowSchedule c (finrank ℚ K) (M * |(discr K : ℝ)|)) F

def PositiveShiftFieldModel : Prop := ∀ J : ℕ → ℕ, Computable J → ForAllNumberFieldForms fun σ c _ N n d _ b K _ _ F => 0 < b → finrank ℚ K ≤ σ →
  ∀ (M : ℕ) (H : ℝ), 0 < M → 1 ≤ H → (IsAdapted M fun O => GoodReduction3 (N - (n + 1)) d O F) → (∀ α, Size2 H (F.coeff α)) →
    ∃ c₀ ≤ c, σ ≤ c₀ ∧ ∀ H' : ℝ, 1 ≤ H' → H ≤ H' ^ J c₀ →
      HasBoundedFieldModel (c₀ * finrank ℚ K) (rowSchedule c (finrank ℚ K) (M * |(discr K : ℝ)|) * H') F

def TransversalityMatrixInvertible : Prop := HasComputableWitness fun σ c => 0 < c ∧ ∀ (s N n d a b : ℕ) (k : Type) [Field k] (F : MultiForm s N k), s + N + d ≤ σ →
  (c : k) ≠ 0 → 0 < a → 0 < d → IsMultihomogeneous d F → F ≠ 0 → importedIsModel n d a b (defectIdeal d F) → ∃ I, (jacobianCoeffMatrix I F).det ≠ 0

def GoodModelImpliesReduction : Prop := ForAllNumberFieldForms fun _ c _ N n d a b _ _ _ F => 0 < c ∧ IsAdapted c fun O => HasGoodModelAt n d a b O F →
  GoodReduction3 (N - (n + 1)) d O F

def StabilizerEntryHeightBound : Prop := ForAllNumberFieldForms fun _ c _ N _ _ _ _ K _ _ F => ∀ (g : GL (Fin N) K) (H : ℝ), 1 ≤ H →
  (∀ α, Size2 H (F.coeff α) ∧ Size2 H ((linearSubst4 g.val F).coeff α)) → ∀ i j, Size2 (rowSchedule c (finrank ℚ K) H) (g.val i j)

def IntegralModelCertificates : Prop := ForAllNumberFieldForms fun _ c s N n d a b K _ _ F => ∀ (φ : K →+* ℂ) (H : ℝ), 1 ≤ H → (∀ α, IntegralSize H (F.coeff α)) →
  ∃ (D k e' : ℕ) (G : Fin (s + 1) → Poly2 N (𝓞 K)) (γ : ChartPolynomialFamily N n a ℂ) (Z : Set ℂ), 0 < D ∧ (D : ℝ) ≤ rowSchedule c (finrank ℚ K) H ∧
    n + 1 ≤ N ∧ (∀ j, (G j).IsHomogeneous d) ∧ gen (quarterMin (algebraMap (𝓞 K) K) G) = gen (components3 d F) ∧
    (∃ α, F.coeff α ≠ 0 ∧ IsIntegral ℤ (D / F.coeff α)) ∧ (∀ t ∈ Z, ∃ x : 𝓞 K, φ x = D * t) ∧
    IsEffectiveCanonicalCertificate Z n a b k e' (quarterMin (φ.comp (algebraMap (𝓞 K) K)) G) γ ∧ HasIntegralPointFrame Z k (quarterMin (φ.comp (algebraMap (𝓞 K) K)) G)

def ShallowRatioOverExtensions : Prop := ForAllNumberFieldForms fun _ c _ _ n d a b K _ _ F => ∀ H : ℝ, 1 ≤ H → (∀ α, IntegralSize H (F.coeff α)) → ∃ D : ℕ, 0 < D ∧
  (D : ℝ) ≤ rowSchedule c (finrank ℚ K) H ∧ ∀ (L : Type) [Field L] [NumberField L] [Algebra K L],
    IsAdapted D fun O : ValuationSubring L => HasGoodSmoothReduction n d a b O (map (algebraMap K L) F)

def ControlledApproxBound : Prop := ForAllNumberFieldForms fun _ c _ _ n d a b K _ _ F => ∀ H : ℝ, 1 ≤ H → (∀ α, IntegralSize H (F.coeff α)) → ∃ D : ℕ, 0 < D ∧
  (D : ℝ) ≤ rowSchedule c (finrank ℚ K) H ∧ ∀ O : ValuationSubring K, ChartValuationBound n a b O (D : K) (defectIdeal d F)

def CoefficientSizeTransport : Prop := ForAllNumberFieldForms fun _ c s N _ d _ _ K _ _ F => ∀ H : ℝ, 1 ≤ H →
  (∀ (g : Matrix (Fin N) (Fin N) K), (∀ α, IntegralSize H (F.coeff α)) → (∀ i j, IntegralSize H (g i j)) →
    ∀ α, IntegralSize (c * H ^ c) ((linearSubst4 g F).coeff α)) ∧ ((∀ α, Size2 H (F.coeff α)) → ∃ t : ℕ, 0 < t ∧ (t : ℝ) ≤ c * H ^ c ∧
      ∀ α, IntegralSize (c * H ^ c) ((C ((t : K) ^ ((s + 1) * d)) * F).coeff α))

def ReducedFormExists : Prop := ForAllNumberFieldForms fun σ c _ N n d a b K _ _ F => ∀ (M : ℕ) (H : ℝ), 0 < M → 1 ≤ H →
  (IsAdapted M fun O => HasGoodModelAt n d a b O F) → HasBoundedFieldModel (σ * finrank ℚ K) H F →
    ∃ g : GL (Fin N) K, ∀ α, IntegralSize (rowSchedule c (finrank ℚ K) (M * |(discr K : ℝ)| * H)) ((linearSubst4 g.val F).coeff α)

def IntegralConjugatorBound : Prop := ForAllNumberFieldForms fun _ c _ N n d a b K _ _ F => 0 < b → ∀ (M : ℕ) (g : GL (Fin N) K) (H : ℝ), 1 ≤ H →
  (IsAdapted M fun O => HasGoodModelAt n d a b O F) → (∀ α, IntegralSize H ((linearSubst4 g.val F).coeff α)) →
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ rowSchedule c (finrank ℚ K) H ∧ IsIntegralConjugatorAway M D g

def ConjugatorDenominatorClearing2 : Prop := HasComputableWitness fun σ c => ∀ N ≤ σ, ∀ (K : Type) [Field K] [NumberField K] (M D : ℕ) (g : GL (Fin N) K),
  0 < D → IsIntegralConjugatorAway M D g → ∃ (γ : GL (Fin N) K) (t : ℕ), 0 < t ∧ (t : ℝ) ≤ rowSchedule c (finrank ℚ K) |(discr K : ℝ)| ∧
    IsIntegralConjugatorAway (M * t) 1 (g * γ) ∧ ∀ i j, IntegralSize (rowSchedule c (finrank ℚ K) (D * |(discr K : ℝ)|)) ((D : K) * γ.val i j)

def IntegralReducedFormExists : Prop := ∃ c₁ : ℕ → ℕ, Computable c₁ ∧ ForAllNumberFieldForms fun σ c _ N n d a b K _ _ F => 0 < b → ∀ (M : ℕ) (H : ℝ), 0 < M →
  1 ≤ H → (IsAdapted M fun O => HasGoodModelAt n d a b O F) → HasBoundedFieldModel (σ * finrank ℚ K) H F → ∃ (g : GL (Fin N) K) (t : ℕ), 0 < t ∧
    (t : ℝ) ≤ rowSchedule (c₁ N) (finrank ℚ K) |(discr K : ℝ)| ∧ IsIntegralConjugatorAway (M * t) 1 g ∧
      ∀ α, Size2 (rowSchedule c (finrank ℚ K) (M * |(discr K : ℝ)| * H)) ((linearSubst4 g.val F).coeff α)

def FormSizeBoundOverBase (ok : ℕ → ℕ → ℕ → Prop) : Prop := ForAllNumberFieldForms fun σ c _ N n d a b K _ _ F => ok b (finrank ℚ K) σ → ∀ M : ℕ, 0 < M →
  (IsAdapted M fun O => HasGoodModelAt n d a b O F) →
    ∃ g : GL (Fin N) K, ∀ α, IntegralSize (rowSchedule c (finrank ℚ K) (M * |(discr K : ℝ)|)) ((linearSubst4 g.val F).coeff α)

def GoodModelOutsideSet : Prop := ForAllNumberFieldForms fun _ c _ N n d a b K _ _ F => ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
  importedIsModel n d a b (defectIdeal d F) → (∀ v ∉ S, GoodReduction2 n d a b (v.valuation K).valuationSubring (defectIdeal d F)) →
    ∃ (u : Kˣ) (g : GL (Fin N) K) (t : ℕ), 0 < t ∧ (t : ℝ) ≤ rowSchedule c (finrank ℚ K) |(discr K : ℝ)| ∧
      IsAdapted (t * ∏ w ∈ S, Ideal.absNorm w.asIdeal) fun O => HasGoodModelAt n d a b O (C (u : K) * linearSubst4 g.val F)

def BoundedHeightGenerators (ok : ℕ → ℕ → ℕ → Prop) : Prop := HasComputableWitness fun σ c => ∀ (N n d a b : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (Poly2 N K)), N + d + a + b ≤ σ → 0 < a → ok b (finrank ℚ K) σ →
  importedIsModel n d a b I → IsLinearlyNormal I → (∀ v ∉ S, GoodReduction2 n d a b (v.valuation K).valuationSubring I) →
    ∃ (g : GL (Fin N) K) (G : Set (Poly2 N K)), (∀ f, f ∈ move g I ↔ IsSaturated2 (Ideal.span G) f) ∧
      ∀ f ∈ G, f.IsHomogeneous d ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ (2 * finrank ℚ K) ^ c * SmoothHypersurfaces2.EffectiveCase2.discriminantBound5 S

def BoundedHeightIdealCount : Prop := ∀ (N d : ℕ) (K : Type) [Field K] [NumberField K] (B : ℝ), 1 ≤ B →
  ∃ T : Finset (Ideal (Poly2 N K)), (T.card : ℝ) ≤ Real.exp (16 * finrank ℚ K ^ 2 * ((d + 1) ^ N) ^ 2 * B) ∧ ∀ J, J ∈ T ↔
    ∃ G : Set (Poly2 N K), (∀ f, f ∈ J ↔ IsSaturated2 (Ideal.span G) f) ∧
      ∀ f ∈ G, f.IsHomogeneous d ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ B

end ProjectiveVarieties2.E
