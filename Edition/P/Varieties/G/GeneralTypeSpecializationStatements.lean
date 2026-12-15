/- Reading edition
States the Prop interfaces for height and discriminant bounds on specializations of
general-type projective varieties, covering generic points, logarithmic derivative
descent, integral generators, and good reduction outside a finite set S.
-/

import P.Varieties.L.LogTensorAndJetInterfaces
import P.Varieties.P.ProjectiveFinitenessConjectures
import P.Varieties.I.IntegralOrbitIngredientList

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces2 IntermediateField

namespace ProjectiveVarieties2.B

def LogDerivativeAdjoinDescent : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (p q s : ℕ) (τ : Fin p → K)
  (z : Fin q → K) (c : Fin s → Fin q → K) (M : Fin s → Fin p → K), Over ℚ O → (∀ i, z i ≠ 0 ∧ ∀ j, c j i ∈ O) →
  (∀ (D : Derivation ℚ K K) j, ∑ a, M j a * D (τ a) = ∑ i, c j i * (D (z i) / z i)) →
    ∃ (q' : ℕ) (u : Fin q' → K) (Ξ : Fin s → Fin q' → K), (∀ i, u i ≠ 0 ∧ u i ∈ adjoin ℚ (Set.range τ) ∧ ∀ j, Ξ j i ∈ O ∧
      ((∀ l, O.valuation (z l) = 1) → O.valuation (u i) = 1 ∨ O.valuation (Ξ j i) < 1)) ∧
      ∀ (D : Derivation ℚ K K) j, ∑ a, M j a * D (τ a) = ∑ i, Ξ j i * (D (u i) / u i)

def LogTensorInversionBound : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (p m : ℕ) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K) (g : Prop), Over ℚ O → AlgebraicIndependent ℚ τ →
  hasIntegralLogTensorExpansion ℚ O {z | g → O.valuation z = 1} τ π → ∃ (q : ℕ) (u : Fin q → K) (Ξ : Fin p → Fin q → K) (t : Fin p → Fin p → K),
    (∀ i, u i ≠ 0 ∧ u i ∈ adjoin ℚ (Set.range τ) ∧ ∀ j, Ξ j i ∈ O ∧
      (g → O.valuation (u i) = 1 ∨ O.valuation (Ξ j i) < 1)) ∧
    (∀ (D : Derivation ℚ K K) a, D (τ a) = ∑ j, t j a * ∑ i, Ξ j i * (D (u i) / u i)) ∧
      ∀ i (I : Fin m → Fin p), one2 τ i * multilinearContract π (t ∘ I) ∈ O

def DualBasisSpecializationBound : Prop := ForAllFramedSpecializations fun K _ _ _ _ _ p m x ψ τ π => ∀ δ : Fin p → Derivation ℚ K K,
  (∀ a b, δ a (τ b) = if a = b then 1 else 0) → ∃ (q M₀ : ℕ) (z : Fin q → K) (T : Finset K), 0 < M₀ ∧
    (∀ l, z l ≠ 0 ∧ z l ∈ adjoin ℚ (Set.range τ)) ∧ ∀ (B : Subalgebra ℚ K) (F : Type) [Field F] [CharZero F] (φ : B →+* F)
    (ev : K → F) (v : AbsoluteValue F ℝ) (t : Fin m → Fin p → F) (a) (Λ : ℝ), (T : Set K) ⊆ B → (∀ u : B, ev u = φ u) →
    1 ≤ Λ → (∀ i l, v ((∑ c, t i c * ev (δ c (z l))) / ev (z l)) ≤ Λ) →
      ((∀ c : ℚ, v c = |(c : ℝ)|) → v (ev (one2 τ a) * multilinearContract (ev ∘ π) t) ≤ M₀ * Λ ^ m) ∧ (IsNonarchimedean v →
        v (M₀ * (ev (one2 τ a) * multilinearContract (ev ∘ π) t)) ≤ Λ ^ m ∧ (v M₀ = 1 → (∀ i, v (ev (x i)) ≤ 1) →
        (∃ l, v (aeval (ev ∘ x) (ψ l)) = 1) → (∀ b, v b < 1 → v b * Λ ≤ 1) →
        (∀ i l, v (ev (z l)) = 1 → v ((∑ c, t i c * ev (δ c (z l))) / ev (z l)) ≤ 1) →
          v (ev (one2 τ a) * multilinearContract (ev ∘ π) t) ≤ 1))

def AdjoinHeightControl : Prop := (∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (τ : Fin p → K) (z : K), z ∈ adjoin ℚ (Set.range τ) →
    ∃ (R : MvPolynomial (Option (Fin p)) ℤ) (c : ℕ), aeval (fun o => o.elim z τ) R = 0 ∧
      aeval (fun o => o.elim z τ) (pderiv none R) ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (y : Option (Fin p) → F),
        aeval y R = 0 → aeval y (pderiv none R) ≠ 0 →
          Height.logHeight₁ (y none) ≤ c * (finrank ℚ F + ∑ a, Height.logHeight₁ (y (some a)))) ∧
  ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F) (b : F), w b < 1 →
    w b * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ 1

def SpecializedRatioHeightBound : Prop := ForAllFramedSpecializations fun _ ι _ _ _ _ p _ x ψ τ _ => ∀ (u₀ : MvPolynomial ι ℚ)
  (w : Fin p → MvPolynomial ι ℚ) (r : ℕ), (∀ a, aeval x (w a) = aeval x u₀ * τ a) → ∃ (u : MvPolynomial ι ℚ) (c : ℝ),
    aeval x u ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (y : ι → F) (M : ℕ), finrank ℚ F = r → 0 < M →
      (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) → aeval y (u * u₀) ≠ 0 →
      (∀ O : ValuationSubring F, O.valuation (M : F) = 1 → (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) →
        ∀ a, Height.logHeight₁ (aeval y (w a) / aeval y u₀) ≤ c * (1 + Real.log M + Real.log |(discr F : ℝ)|)

section Defs
variable {N : ℕ} {K J : Type} [Field K]

def IsGeneratingGenericPoint (G : J → Poly2 N K) {R : Type} [Field R] [Algebra K R] (x : Fin N → R) : Prop :=
  IsGenericPoint4 G x ∧ adjoin K {w | ∃ i j, w = x i / x j} = ⊤

def IsGeneralTypeSystem (n d : ℕ) (G : J → Poly2 N K) : Prop := IsSmoothCanonical n d 0 0 G ∧ ∃ (R : Type) (_ : Field R) (_ : Algebra K R)
  (x : Fin N → R), IsGeneratingGenericPoint G x ∧ Algebra.trdeg K R = n ∧ UniformBounds2.FinitenessOverClosure K R ∧ GT.GeneralType2 K R

def BoundedHeightModel2 (n c : ℕ) (H : ℝ) [NumberField K] (G : J → Poly2 N K) : Prop :=
  ∃ (L R : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : Field R) (_ : Algebra L R) (x : Fin N → R)
    (t : Fin (n + 1) → R) (χ : Poly2 (n + 1) L), finrank ℚ L ≤ c ∧ IsGeneratingGenericPoint (quarterMin (algebraMap K L) G) x ∧
    adjoin L (Set.range t) = ⊤ ∧ χ ≠ 0 ∧ aeval t χ = 0 ∧ χ.totalDegree ≤ c ∧ ∀ α, Size2 H (χ.coeff α)

end Defs

def GenericPointBaseChange : Prop := ∀ (N d : ℕ) (K R J : Type) [Field K] [CharZero K] [Field R] [Algebra K R] [Fintype J]
  (G : J → Poly2 N K) (x : Fin N → R), (∀ j, (G j).IsHomogeneous d) → IsGeneratingGenericPoint G x → IsGenericProjectivePoint G x ∧ UniformBounds2.FinitelyGeneratedExtension K R ∧
    (∀ (R₂ : Type) [Field R₂] [Algebra K R₂] (x₂ : Fin N → R₂), IsGeneratingGenericPoint G x₂ → Nonempty (R ≃ₐ[K] R₂)) ∧
    ∀ (Ω : Type) [Field Ω] (φ : K →+* Ω), (∃ (R' : Type) (_ : Field R') (_ : Algebra Ω R') (j : R →+* R'), IsTrdegPreservingExtension φ j) ∧
      ∀ (R' : Type) [Field R'] [Algebra Ω R'] (j : R →+* R'), UniformBounds2.FinitenessOverClosure K R → IsTrdegPreservingExtension φ j → IsGeneratingGenericPoint (quarterMin φ G) (j ∘ x) ∧
        UniformBounds2.FinitenessOverClosure Ω R' ∧ (GT.GeneralType2 Ω R' ↔ GT.GeneralType2 K R)

def GenericPointExistence : Prop := ∀ (N n d : ℕ) (K J : Type) [Field K] [CharZero K] [Fintype J] (G : J → Poly2 N K), IsSmoothCanonical n d 0 0 G →
  (hom_isSaturated (gen (quarterMin (algebraMap K (AlgebraicClosure K)) G))).IsPrime → ∃ (R : Type) (_ : Field R) (_ : Algebra K R)
    (x : Fin N → R), IsGeneratingGenericPoint G x ∧ Algebra.trdeg K R = n ∧ UniformBounds2.FinitenessOverClosure K R

def FractionFieldGenericPoint : Prop := ∀ (N n d : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E]
  [IsFractionRing A E] [Fintype J] (G : J → Poly2 N A), (∀ j, (G j).IsHomogeneous d) → HoldsGenerically A fun L _ φ => CharZero L →
    IsGeneralTypeSystem n d (quarterMin φ G) → IsSmoothCanonical n d 0 0 (quarterMin (algebraMap A E) G) ∧ ∃ (R : Type) (_ : Field R) (_ : Algebra E R)
      (x : Fin N → R), IsGeneratingGenericPoint (quarterMin (algebraMap A E) G) x ∧ Algebra.trdeg E R = n ∧ UniformBounds2.FinitenessOverClosure E R

def ForParametrizedFamilies (Q : ∀ (N _n _d : ℕ) (K J ι : Type) [Field K] [CharZero K] (_ : ι → K)
    (_ : J → Poly2 N (MvPolynomial ι ℚ)), Prop) : Prop := ∀ (N n d : ℕ) (K J ι : Type) [Field K] [CharZero K] [Fintype J]
  [Fintype ι] (y : ι → K) (G : J → Poly2 N (MvPolynomial ι ℚ)), adjoin ℚ (Set.range y) = ⊤ →
    (∀ j, (G j).IsHomogeneous d) → Q N n d K J ι y G

abbrev eval2 {N : ℕ} {K J ι : Type} [Field K] [CharZero K] (G : J → Poly2 N (MvPolynomial ι ℚ)) (y : ι → K) : J → Poly2 N K :=
  quarterMin (aeval y : MvPolynomial ι ℚ →ₐ[ℚ] K).toRingHom G

def GeneralTypeDescendsFromSpecialization : Prop := ForParametrizedFamilies fun _ n d _ _ ι _ _ y G => ∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧
  ∀ (F : Type) [Field F] [CharZero F] (y' : ι → F), (∀ P : MvPolynomial ι ℚ, aeval y P = 0 → aeval y' P = 0) →
    aeval y' u ≠ 0 → IsGeneralTypeSystem n d (eval2 G y') → IsGeneralTypeSystem n d (eval2 G y)

def ExistsHypersurfaceModel : Prop := ∀ (n p : ℕ) (Ω R : Type) [Field Ω] [CharZero Ω] [Field R] [Algebra Ω R] (τ : Fin p → Ω),
  Algebra.trdeg Ω R = n → IsAlgebraicOverParams n R τ → ∃ (t : Fin (n + 1) → R) (χ : Poly2 (n + 1) (MvPolynomial (Fin p) ℚ)),
    adjoin Ω (Set.range t) = ⊤ ∧ map (aeval τ : _ →ₐ[ℚ] Ω).toRingHom χ ≠ 0 ∧
      aeval t (map (aeval τ : _ →ₐ[ℚ] Ω).toRingHom χ) = 0

def RelationSpreadsToSpecialization : Prop := ∀ (N n d : ℕ) (Ω R J : Type) [Field Ω] [IsAlgClosed Ω] [Field R] [Algebra Ω R] [Fintype J]
  (G : J → Poly2 N Ω) (x : Fin N → R) (t : Fin (n + 1) → R) (χ : Poly2 (n + 1) Ω), (∀ j, (G j).IsHomogeneous d) → IsGeneratingGenericPoint G x →
  adjoin Ω (Set.range t) = ⊤ → aeval t χ = 0 → ∃ T : Set Ω, T.Finite ∧ ∀ (A : Subring Ω) (G₀ : J → Poly2 N A)
    (χ₀ : Poly2 (n + 1) A) (L R' : Type) [Field L] [Field R'] [Algebra L R'] (ψ : A →+* L) (x' : Fin N → R'), T ⊆ A →
    quarterMin A.subtype G₀ = G → map A.subtype χ₀ = χ → IsGeneratingGenericPoint (quarterMin ψ G₀) x' →
      ∃ t' : Fin (n + 1) → R', adjoin L (Set.range t') = ⊤ ∧ aeval t' (map ψ χ₀) = 0

def SpecializationNumberFieldBounds : Prop := ForParametrizedFamilies fun N n d K _ ι _ _ y G => ∀ (p : ℕ) (τ : Fin p → K) (u₀ : MvPolynomial ι ℚ)
  (w : Fin p → MvPolynomial ι ℚ) (R' : Type) [Field R'] [Algebra (AlgebraicClosure K) R'] (x : Fin N → R'),
  (∀ a, aeval y (w a) = aeval y u₀ * τ a) → IsGeneratingGenericPoint (quarterMin (algebraMap K (AlgebraicClosure K)) (eval2 G y)) x →
  Algebra.trdeg (AlgebraicClosure K) R' = n → IsAlgebraicOverParams n R' (algebraMap K (AlgebraicClosure K) ∘ τ) →
  ∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧ ∀ r, ∃ c : ℕ, ∀ (F : Type) [Field F] [NumberField F] (y' : ι → F) (H : ℝ),
    finrank ℚ F = r → 1 ≤ H → (∀ P : MvPolynomial ι ℚ, aeval y P = 0 → aeval y' P = 0) → aeval y' (u * u₀) ≠ 0 →
    (∀ a, Size2 H (aeval y' (w a) / aeval y' u₀)) → IsGeneralTypeSystem n d (eval2 G y') → BoundedHeightModel2 n c (c * H ^ c) (eval2 G y')

def AdaptedUniformBounds : Prop := ∀ N n d q r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = r →
  ∀ (M : ℕ) (G : Fin q → Poly2 N K), 0 < M → IsGeneralTypeSystem n d G → (E.IsAdapted M fun O => hasIntegralModel (N - (n + 1)) O G) →
    BoundedHeightModel2 n c (c * ((M : ℝ) * |(discr K : ℝ)|) ^ c) G

def IntegralGeneratorsBoundedDenominator : Prop := ∀ N d r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = r →
  ∀ I : Ideal (Poly2 N K), ∃ (t : ℕ) (G : Fin c → Poly2 N K), 0 < t ∧ (t : ℝ) ≤ c * |(discr K : ℝ)| ^ c ∧ E.IsAdapted t fun O =>
    ∃ G₀ : Fin c → Poly2 N O, quarterMin O.subtype G₀ = G ∧
      ∀ f, f ∈ Submodule.span O (Set.range G₀) ↔ map O.subtype f ∈ I ∧ f.IsHomogeneous d

def NormalizedGeneratorsOutsideS : Prop := ∀ N n d r : ℕ, ∃ c D : ℕ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = r →
  ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (Poly2 N K)), BirationalCase2.IsAdmissibleVariety n d S I →
    ∃ (g : GL (Fin N) K) (t : ℕ) (G : Fin c → Poly2 N K), 0 < t ∧ (t : ℝ) ≤ c * |(discr K : ℝ)| ^ c ∧
      hom_isSaturated (gen G) = move g I ∧ IsGeneralTypeSystem n D G ∧
        E.IsAdapted (t * ∏ w ∈ S, Ideal.absNorm w.asIdeal) fun O => hasIntegralModel (N - (n + 1)) O G

end ProjectiveVarieties2.B
