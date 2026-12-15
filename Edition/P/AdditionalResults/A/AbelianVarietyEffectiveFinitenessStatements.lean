/- Reading edition
Defines abelian varieties over number fields inside the algebraic closure of ℚ, good
reduction, charts, period lattices and theta constants, and states effective height,
torsion and enumeration conjectures with their consequences.
-/

import P.AdditionalResults.Z.ZilberPinkMathlibWrapper

namespace EffectiveAbelianVarieties

open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height Module Matrix

abbrev Algebraic2 := AlgebraicClosure ℚ

abbrev Ground2 := IntermediateField ℚ Algebraic2

structure AbelianVariety2 (K : Ground2) extends Grp (Over (Spec (.of K))) where
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

variable {K : Ground2} {R S : Type} [CommRing R] [CommRing S] {g h m : ℕ}

noncomputable abbrev specMap2 (i : R →+* S) : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom i)

open Classical in
noncomputable def value2 {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

namespace AbelianVariety2

variable (A : AbelianVariety2 K)

abbrev pointsOver (i : K →+* R) : Type := Over.mk (specMap2 i) ⟶ A.X

noncomputable def dim2 : ℕ := ((topologicalKrullDim A.X.left).unbotD 0).toNat

def GoodReduction3 (w : HeightOneSpectrum (𝓞 K)) : Prop := ∀ (p : ℕ) [Fact p.Prime] (e : Algebraic2 →+* PadicAlgCl p)
  (s : Algebraic2 ≃ₐ[K] Algebraic2) (n : ℕ) (P : A.pointsOver (algebraMap K Algebraic2)),
  (∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e (z : K)‖ < 1) → (∀ z, ‖e z‖ ≤ 1 → ‖e (s z - z)‖ < 1) → (n : 𝓞 K) ∉ w.asIdeal →
    P ^ n = 1 → specMap2 (s : Algebraic2 →+* Algebraic2) ≫ P.left = P.left

def HasProperModelAt [NumberField K] (w : HeightOneSpectrum (𝓞 K)) : Prop := ∃ G : Grp (Over _), IsProper G.X.hom ∧
  Nonempty (A.toGrp ≅ (Over.pullback (specMap2 (w.valuation K).valuationSubring.subtype)).mapGrp.obj G)

def GoodReductionAwayFrom (b : ℕ) (δ : 𝓞 K) : Prop := A.dim2 ≤ b ∧ ∀ w, δ ∉ w.asIdeal → A.GoodReduction3 w

structure importedCharts (m : ℕ) where
  domain : Fin m → A.X.left.Opens
  ratio : ∀ j, Fin m → Γ(A.X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  ratio_self2 : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = A.X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ A.X.left) i j k, ⊤ ≤ P ⁻¹ᵁ domain i → ⊤ ≤ P ⁻¹ᵁ domain j →
    value2 P _ (ratio j k) = value2 P _ (ratio j i) * value2 P _ (ratio i k)
  generate : ∀ j s, ∃ p : MvPolynomial (Fin m) K, ∀ (R : Type) [CommRing R] (e : K →+* R) (P : A.pointsOver e),
    ⊤ ≤ P.left ⁻¹ᵁ domain j → value2 P.left (domain j) s = p.eval₂ e fun i => value2 P.left _ (ratio j i)

def importedCharts.IsChartCoordinate {A : AbelianVariety2 K} (c : A.importedCharts m) (P : A.pointsOver (algebraMap K Algebraic2))
    (y : Fin m → Algebraic2) : Prop :=
  ∃ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ IsUnit (y j) ∧ ∀ i, y i = y j * value2 P.left _ (c.ratio j i)

def TangentRealization (o : Fin m → Algebraic2) (Z : Set (Fin m → Algebraic2)) : Prop :=
  ∃ c : A.importedCharts m, c.IsChartCoordinate 1 o ∧ ∀ y, (∃ P, c.IsChartCoordinate P y) ↔ y ≠ 0 ∧ y ∈ Z

def HasUniformization (σ : K →+* ℂ) (Λ : AddSubgroup (Fin A.dim2 → ℂ)) : Prop :=
  ∃ (u : _ →+ Additive (A.pointsOver σ)) (U : _) (t : Fin A.dim2 → Γ(A.X.left, U)), u.ker = Λ ∧ Function.Surjective u ∧
    (∀ V s, IsOpen {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V} ∧
      DifferentiableOn ℂ (fun z => value2 (u z).toMul.left V s) {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V}) ∧
    ⊤ ≤ (u 0).toMul.left ⁻¹ᵁ U ∧ HasFDerivAt (fun z i => value2 (u z).toMul.left U (t i)) (ContinuousLinearMap.id ℂ _) 0

end AbelianVariety2

def sourceSiegel (g : ℕ) : Type := {Ω : Matrix (Fin g) (Fin g) ℂ // Ω.IsSymm ∧ (Ω.map Complex.im).PosDef}

def periodLattice3 (Ω : sourceSiegel g) : Set (Fin g → ℂ) := .range fun n : Fin g ⊕ Fin g → ℤ => fromCols Ω.1 1 *ᵥ fun j => (n j : ℂ)

def IsPeriodRetract (Λ : AddSubgroup (Fin g → ℂ)) (Ω : sourceSiegel h) : Prop := ∃ (N : Matrix (Fin h) (Fin g) ℂ)
  (Q : Matrix (Fin g) (Fin h) ℂ), Q * N = 1 ∧ (∀ z ∈ Λ, N *ᵥ z ∈ periodLattice3 Ω) ∧ ∀ z ∈ periodLattice3 Ω, Q *ᵥ z ∈ Λ

def IsPeriodLatticeUpTo (Λ : AddSubgroup (Fin g → ℂ)) (Ω : sourceSiegel g) (k : ℕ) : Prop := ∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧
  (∀ z, N *ᵥ z ∈ Λ → z ∈ periodLattice3 Ω) ∧ ∀ z ∈ periodLattice3 Ω, k • N *ᵥ z ∈ Λ

noncomputable def thetaConstantsLevelEight (Ω : sourceSiegel g) (c : (Fin g → Fin 8) × (Fin g → Fin 8)) : ℂ :=
  ∑' n : Fin g → ℤ, Complex.exp (Real.pi * Complex.I * ((fun i => n i + ((c.1 i : ℕ) : ℂ) / 8) ⬝ᵥ
    (Ω.1 *ᵥ (fun i => n i + ((c.1 i : ℕ) : ℂ) / 8) + fun i => ((c.2 i : ℕ) : ℂ) / 4)))

def ThetaHeightBounded (Ω : sourceSiegel g) (D : ℕ) (H : ℝ) : Prop := ∃ (L : Ground2) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L)
  (κ : ℂ), thetaConstantsLevelEight Ω = κ • (i ∘ y) ∧ finrank ℚ L ≤ D ∧ logHeight y ≤ H

def IsWeightedPerturbation (c : ℕ × ℕ × ℕ → ℕ) : Prop := ∀ (K : Ground2) [NumberField K] (A : AbelianVariety2 K) (S : Finset _) σ Λ k,
  (∀ w ∉ S, A.GoodReduction3 w) → A.HasUniformization σ Λ → k ≠ 0 → let D := c (A.dim2, finrank ℚ K, k)
    let H := D * (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| + 1)
    (∃ Ω : sourceSiegel (8 * A.dim2), IsPeriodRetract Λ Ω ∧ ThetaHeightBounded Ω D H) ∧ ∀ Ω, IsPeriodLatticeUpTo Λ Ω k → ThetaHeightBounded Ω D H

def TorsionCountBound (t : ℕ → ℕ → ℕ) : Prop := ∀ (K : Ground2) [NumberField K] (A : AbelianVariety2 K),
  {P : A.pointsOver (RingHom.id K) | IsOfFinOrder P}.encard ≤ t A.dim2 (finrank ℚ K)

def Count2 (β : ℕ → ℕ) : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n (K : Ground2) [NumberField K],
  finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → ∃ l : List (AbelianVariety2 K), l.length ≤ H n ∧
    ∀ A : AbelianVariety2 K, A.GoodReductionAwayFrom (β n) n.factorial → ∃ B ∈ l, Nonempty (A.toGrp ≅ B.toGrp)

abbrev EquationEncoding := List Algebraic2 × List (List (Algebraic2 × List ℕ))

def QuotientRepresentation (x : EquationEncoding) (A : AbelianVariety2 K) : Prop := (∀ a ∈ x.1, a ∈ K) ∧ (∀ Q ∈ x.2, ∀ t ∈ Q, t.1 ∈ K) ∧
  A.TangentRealization x.1.get {y | ∀ Q ∈ x.2, (Q.map fun t => t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0}

def abelianVarietyEnumeration (L : (Algebraic2 × Algebraic2) × ℕ → List EquationEncoding) (b : ℕ) : Prop := ∀ α (δ : 𝓞 ℚ⟮α⟯), finrank ℚ ℚ⟮α⟯ ≤ b →
  δ ≠ 0 → (∀ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), ∃ A : AbelianVariety2 ℚ⟮α⟯, A.GoodReductionAwayFrom b δ ∧ QuotientRepresentation x A) ∧
    ∀ A : AbelianVariety2 ℚ⟮α⟯, A.GoodReductionAwayFrom b δ → ∃ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), QuotientRepresentation x A

def fieldOpsComputable [Primcodable Algebraic2] : Prop :=
  (Computable₂ fun a b : Algebraic2 => a + b) ∧ Computable₂ fun a b : Algebraic2 => a * b

def IsEffectiveNumberField (K : Ground2) : Prop := (∃ α, ℚ⟮α⟯ = K) ∧ (∀ w : HeightOneSpectrum (𝓞 K), ∃ (p : ℕ) (_ : Fact p.Prime)
  (e : Algebraic2 →+* PadicAlgCl p), ∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e (z : K)‖ < 1) ∧
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)), ∃ δ ≠ 0, ∀ w, w ∈ S ↔ δ ∈ w.asIdeal

def AbelianVarietyAxioms [NumberField K] (A : AbelianVariety2 K) : Prop := (∀ w, A.HasProperModelAt w → A.GoodReduction3 w) ∧
  {w | ¬ A.GoodReduction3 w}.Finite ∧ (∀ σ, ∃ Λ, A.HasUniformization σ Λ) ∧
    ∀ (B : AbelianVariety2 K) m o (Z : Set (Fin m → _)), A.TangentRealization o Z → B.TangentRealization o Z → Nonempty (A.toGrp ≅ B.toGrp)

def CMFieldProperties2 : Prop := (∀ (K : Ground2) [NumberField K], IsEffectiveNumberField K ∧ ∀ A : AbelianVariety2 K, AbelianVarietyAxioms A) ∧
  (∃ _ : Primcodable Algebraic2, fieldOpsComputable) ∧ ∀ g, (∀ Ω : sourceSiegel g, thetaConstantsLevelEight Ω ≠ 0) ∧
    (∃ (K : Ground2) (_ : NumberField K) (A : AbelianVariety2 K), A.dim2 = g ∧
      ∃ σ Λ Ω, A.HasUniformization σ Λ ∧ IsPeriodLatticeUpTo Λ Ω 1) ∧ ∀ n : ℕ, n ≠ 0 → ∃ (K : Ground2) (_ : NumberField K)
        (A : AbelianVariety2 K), A.dim2 = g ∧ {P : A.pointsOver (RingHom.id K) | P ^ n = 1}.encard = (n ^ (2 * g) : ℕ)

open HeightFunctions in
def IntegralAndThueCorollaries : Prop := CMFieldProperties2 ∧ (CenteredGaussianCombinations → (∃ c, IsWeightedPerturbation c) ∧ (∃ t, TorsionCountBound t) ∧ ∀ b, Count2 fun _ => b) ∧
  (IsEffective → (∃ c, Computable c ∧ IsWeightedPerturbation c) ∧ (∃ t, Computable₂ t ∧ TorsionCountBound t) ∧ Count2 id) ∧
  ∀ [Primcodable Algebraic2], fieldOpsComputable →
    (CenteredGaussianCombinations → ∃ L : ℕ → _, Computable₂ L ∧ ∀ b, ∃ c, ∀ E ≥ c, abelianVarietyEnumeration (L E) b) ∧
      (IsEffective → ∃ L, Computable L ∧ ∀ b, abelianVarietyEnumeration L b)

end EffectiveAbelianVarieties
