/- Reading edition
Defines derivation data on models and atlases, the grading, Cramer, frame invariance,
constant jet and independence conditions forming admissible mod p relations, and the
factorization compatibility and good reduction hypotheses.
-/

module
public import P.AbelianHeights.C.ConeDerivationRelationData
public import P.AbelianHeights.S.ScaledDerivationAtlasSetup
public import P.AbelianHeights.C.ConeWittPresentationReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
open MvPolynomial SlotRelation Matrix ArithmeticCore.VarietyChartAndMorphismExistence

structure FrameRelations (B E Θ : Type) (g : ℕ) where
  t : Θ → B
  D : (Fin g → E) → B
  R : Θ → E → E → Θ → B

variable {k E Θ : Type} [Field k] [Fintype E] [DecidableEq E] [Fintype Θ] {𝒮 : ProductCompatibility k}

structure ModelDerivationData {T : Type} [CommRing T] [Algebra k T] (M : ImportedModel 𝒮 T) (Λ : FrameRelations 𝒮.Base E Θ 𝒮.dim) where
  η : E → Fin 𝒮.dim → M.Red2
  det_eq : ∀ I, (Matrix.of fun i => η (I i)).det = algebraMap _ _ (Λ.D I)
  ℓ : Fin 𝒮.dim → 𝒮.GaussianRayAgreement → M.Lift
  sub_mem : ∀ b c c', M.dualNumberDatum.red (ℓ b c) - M.dualNumberDatum.red (ℓ b c') ∈ M.dualNumberDatum.overlap c c'
  stageBound2 : ∀ f i, ∃ (v : Matrix (Fin 𝒮.dim) (Fin 𝒮.dim) M.Red2) (d : 𝒮.GaussianRayAgreement → Derivation ℤ M.Lift M.Lift),
    (∀ c b, d c (algebraMap _ _ b) = algebraMap _ _ ((M.polynomialJacobianCoords f).part i b)) ∧
    (∀ c, ∀ z ∈ M.dualNumberDatum.baseAlg c, d c z ∈ M.dualNumberDatum.baseAlg c) ∧
    (∀ c z, d c z = d M.dualNumberDatum.origin z - ∑ a, ∑ b, v a b • (ℓ b c * M.dualNumberDatum.baseDeriv a z)) ∧
    ∀ a e e', 2 ^ 𝒮.dim * algebraMap _ _ (Λ.t a) ^ 2 * (η e ⬝ᵥ v *ᵥ η e') =
      ∑ c, algebraMap _ _ (Λ.R a e e' c) * (M.polynomialJacobianCoords f).part i (algebraMap _ _ (Λ.t c))

structure AtlasDerivationData (𝒜 : LiftingAtlas 𝒮) (Λ : FrameRelations 𝒮.Base E Θ 𝒮.dim) where
  gen : ModelDerivationData 𝒜.gen Λ
  loc : ∀ a, ModelDerivationData (𝒜.loc a) Λ
  res : ∀ a e, (𝒜.res a).matrix *ᵥ (fun i => (𝒜.res a).onBase2 ((𝒜.loc a).dualNumberDatum.base ((loc a).η e i))) =
    fun i => 𝒜.gen.dualNumberDatum.base (gen.η e i)
  pick4 : ∀ t e, (𝒜.pick4 t).matrix *ᵥ (fun i => (𝒜.pick4 t).onBase2 (𝒜.gen.dualNumberDatum.base (gen.η e i))) =
    fun i => (t : k) • 𝒜.gen.dualNumberDatum.base (gen.η e i)

section Laws
variable (𝒜 : LiftingAtlas 𝒮) (Λ : FrameRelations 𝒮.Base E Θ 𝒮.dim) (p b : ℕ) {ℒ : Type} (P₀ : ℒ → 𝒮.Frame → E → 𝒮.Red)
  (P : ℒ → 𝒮.Frame → E → 𝒮.Coord → 𝒮.Red)

def GradedFrobeniusRelations : Prop := ∀ l f e, P₀ l f e ∈ 𝒮.grade (p * (𝒮.degree6 + 1) + b) ∧
  (∀ i, P l f e i ∈ 𝒮.grade (p * 𝒮.degree6 + b)) ∧ ∑ i, P l f e i * 𝒮.red (𝒮.frame f i) ^ p = 0

def cramerCompatible : Prop := ∀ l f e I,
  𝒮.red (Λ.D I) ^ p * P₀ l f e = ∑ j, 𝒮.red (Λ.D (Function.update I j e)) ^ p * P₀ l f (I j) ∧
    ∀ i, 𝒮.red (Λ.D I) ^ p * P l f e i = ∑ j, 𝒮.red (Λ.D (Function.update I j e)) ^ p * P l f (I j) i

def frameChangeInvariant : Prop := ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (δ : 𝒮.Base → A), 𝒜.AdmissibleCondition x →
  IsPDerivation p (x.comp 𝒮.red) 1 δ → ∀ l f f' e,
    x (𝒮.red (𝒮.jacobian f')) ^ p * (x (P₀ l f e) + ∑ i, x (P l f e i) * δ (𝒮.frame f i)) =
      x (𝒮.red (𝒮.jacobian f)) ^ p * (x (P₀ l f' e) + ∑ i, x (P l f' e i) * δ (𝒮.frame f' i))

def FrobeniusKernelCompatibility : Prop := ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (v : 𝒮.Base →+ A), 𝒜.AdmissibleCondition x →
  (∀ a b, v (a * b) = x (𝒮.red a) * v b + x (𝒮.red b) * v a) → ∀ a f I,
  IsUnit (x (𝒮.red (Λ.t a * 𝒮.jacobian f * Λ.D I))) → ∀ z : E → A,
  (∀ e', ∑ e, z e * ∑ c, x (𝒮.red (Λ.R a e e' c)) * v (Λ.t c) = 0) →
    ∀ l, ∑ e, ∑ i, z e ^ p * x (P l f e i) * v (𝒮.frame f i) ^ p = 0

def RegularFibreLinearIndependence : Prop := ∀ (A : Type) [Field A] (x : 𝒮.Red →+* A) f I (ξ : 𝒮.Coord → A), 𝒜.Regular2 x →
  x (𝒮.red (𝒮.jacobian f * Λ.D I)) ≠ 0 →
    LinearIndependent A fun j l => x (P₀ l f (I j)) + ∑ i, x (P l f (I j) i) * ξ i

def admissibleRelations : Prop := GradedFrobeniusRelations p b P₀ P ∧ cramerCompatible Λ p P₀ P ∧ frameChangeInvariant 𝒜 p P₀ P ∧ FrobeniusKernelCompatibility 𝒜 Λ p P ∧ RegularFibreLinearIndependence 𝒜 Λ P₀ P
end Laws

def existsAdmissibleRelations : Prop := ∀ (p : ℕ) [Fact p.Prime] (k E Θ : Type) [Field k] [CharP k p] [Infinite k] [Fintype E]
  [DecidableEq E] [Fintype Θ] (𝒮 : ProductCompatibility k) (𝒜 : LiftingAtlas 𝒮) (Λ : FrameRelations 𝒮.Base E Θ 𝒮.dim) (b : ℕ), p ≠ 2 →
  AtlasDerivationData 𝒜 Λ → 𝒮.rank * 𝒮.offset6 + (𝒮.rank + 1) * 𝒮.orderBound4 = b →
    ∃ (ℒ : Type) (P₀ : ℒ → _) (P : ℒ → _), admissibleRelations 𝒜 Λ p b P₀ P

def isFactorizationCompatible {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} (F : ScaledDerivationSetup R K g) (ι : E → F.Target5)
    (Λ : FrameRelations R E Θ g) : Prop := F.dimension3 = 1 ∧ (∀ I, Λ.D I = F.minor (ι ∘ I)) ∧
  ∀ f i, ∃ (v : Matrix (Fin g) (Fin g) K) (d : F.Source2 → Derivation ℤ K K),
    (∀ c j, d c (algebraMap R K (F.frame f j)) = if i = j then algebraMap R K (F.jacobian f) else 0) ∧
    (∀ o c a, d c (F.coord a / F.coord c) ∈ chart2 (adjoinInverse K (F.den o)) F.coord c) ∧
    (∀ c z, d c z = d F.origin z - ∑ j, ∑ l, v j l *
      (F.deriv l (F.coord c / F.coord F.origin) / (F.coord c / F.coord F.origin) * F.deriv j z)) ∧
    (∀ o e e', F.coordinates2 e ⬝ᵥ v *ᵥ F.coordinates2 e' ∈ adjoinInverse K (F.den o)) ∧
    ∀ a e e', 2 ^ g * algebraMap R K (Λ.t a) ^ 2 * (F.coordinates2 (ι e) ⬝ᵥ v *ᵥ F.coordinates2 (ι e')) =
      ∑ c, algebraMap R K (Λ.R a e e' c) * d F.origin (algebraMap R K (Λ.t c))

def atlasDataExists : Prop := ∀ (R K E Θ : Type) [CommRing R] [IsNoetherianRing R] [Field K] [CharZero K]
  [Algebra R K] [Fintype Θ] (g : ℕ), 0 < g → ∀ (F : ScaledDerivationSetup R K g) (ι : E → F.Target5) (Λ : FrameRelations R E Θ g)
  (k : Type) [Field k] (ρ : F.GradedReduction2 k), Nonempty F.Open → isFactorizationCompatible F ι Λ → ∃ 𝒜 : LiftingAtlas (F.toProductCompatibility2 ρ),
    Nonempty (AtlasDerivationData 𝒜 Λ) ∧ (∀ (A : Type) [CommRing A] (x : ρ.Red →+* A) i I,
      IsUnit (x (ρ.red (F.den i * F.minor I))) → ρ.red (F.minor I) ≠ 0 → 𝒜.AdmissibleCondition x) ∧
    ∀ (A : Type) [Field A] (x : ρ.Red →+* A) i, x (ρ.red (F.den i)) ≠ 0 → 𝒜.Regular2 x

def ConePolynomialData.indeterminateValues2 {𝒞 : Cone} {g g' : ℕ} (𝓗 : ConePolynomialData 𝒞 g) (h : g = g') {B : Type} [CommRing B]
    (π : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ →+* B) : FrameRelations B 𝓗.E 𝒞.θ g' :=
  ⟨fun a => π (X (.inl a)), fun I => π (𝓗.D (I ∘ Fin.cast h)), fun a e e' c => π (𝓗.R a e e' c)⟩

def ConePolynomialData.hasGoodReduction {𝒞 : Cone} {g : ℕ} (𝓗 : ConePolynomialData 𝒞 g) (b p₀ : ℕ) : Prop :=
  ∃ (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (q : Polynomial ℤ), root.IsWeightedHomogeneous 𝒞.lossWeight 0 ∧ q.Monic ∧
    Polynomial.aeval root q ∈ 𝒞.I ∧ ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
    (∀ α, ∃ n : ℕ, ¬p ∣ n ∧ 𝒞.Δ α = n • 𝓗.U α) ∧ (q.map (Int.castRingHom (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p))).Separable ∧
    ∀ ω : AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p, Polynomial.aeval ω q = 0 → ∃ (𝒮 : ProductCompatibility (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)) (𝒜 : LiftingAtlas 𝒮)
      (π : 𝒞.ReducedPresentation (𝒞.rootIdeal root ω) 𝒜) (h : g = 𝒮.dim) (ℒ : Type) (P₀ : ℒ → _) (P : ℒ → _),
        𝒮.degree6 = 𝒞.k₁ ∧ admissibleRelations 𝒜 (𝓗.indeterminateValues2 h π.toBase) p b P₀ P

def columnExchangeOfGoodReduction : Prop := ∀ (𝒞 : Cone) (g : ℕ) (𝓗 : ConePolynomialData 𝒞 g) (b p₀ : ℕ), 𝓗.hasGoodReduction b p₀ → 𝓗.HasWeightedFrobeniusRelations b p₀

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
