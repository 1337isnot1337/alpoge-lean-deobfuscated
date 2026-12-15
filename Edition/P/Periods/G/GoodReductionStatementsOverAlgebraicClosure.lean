/- Reading edition
Restates the good-reduction and theta-integrality definitions over the algebraic closure
of the rationals, including smooth models, local group-law bounds, isogeny data, and theta
divisibility hypotheses.
-/

import P.Periods.A.AbelianVarietyRigidityFromCoordinates
import P.Periods.I.InfinitesimalProductsAndInertia
import P.AdditionalResults.T.ThetaSystemsAndHeightInduction

open ArithBounds.IsArithmeticSubgroup ArithBounds.CoordinateBoundParameters
namespace PeriodLatticeRealization

open NumberField CategoryTheory AlgebraicGeometry MvPolynomial Matrix TensorProduct

def HasSmoothProperModel {K : AlgebraicIntermediateField2} [NumberField K] (A : AbelianVariety5 K) (w : Place4 K) :
    Prop :=
  ∃ G : Grp (Over (Spec (.of (localRing2 w)))), IsProper G.X.hom ∧ Smooth G.X.hom ∧
    Nonempty (Grp.mk A.X ≅ (Over.pullback (specMap4 (localRing2 w).subtype)).mapGrp.obj G)

def GoodReductionGivesModel (S : ℕ → Prop) : Prop :=
  ∀ (K : AlgebraicIntermediateField2) [NumberField K] (A : AbelianVariety5 K) (w : Place4 K) (E : PadicEmbeddingAtPlace w),
  S E.p → InertiaFixesTorsion2 A w → HasSmoothProperModel A w

def Generates2 {F ι : Type} [Field F] (R : Subring F) (x : ι → F) (ν : F) : Prop :=
  ν ≠ 0 ∧ (∀ i, x i / ν ∈ R) ∧ ∃ j, x j ≠ 0 ∧ ν / x j ∈ R

structure localGroupLawEstimate {K : AlgebraicIntermediateField2} {A : AbelianVariety5 K} {ι F : Type} [Field F]
    (c : importedCharts A.X ι) (O : Subring K) (π : O)
    (i : K →+* F) (R : Subring F) : Prop where
  sub : ∀ (P Q : Points4 A i) x y, c.HasChartCoordinates P.toSchemeHom x →
    c.HasChartCoordinates Q.toSchemeHom y → Generates2 R x 1 →
    Generates2 R y 1 → ∃ z, c.HasChartCoordinates (P - Q).toSchemeHom z ∧ Generates2 R z 1
  reduced : ∀ (Φ Ψ : MvPolynomial ι O) n m, Φ.IsHomogeneous n → Ψ.IsHomogeneous (n * m) →
    (∀ (P : GeometricPoints2 A) y, c.HasChartCoordinates P.toSchemeHom y →
      aeval y (map O.subtype (Φ ^ m - C π * Ψ)) = 0) →
    ∀ (P : Points4 A i) x, c.HasChartCoordinates P.toSchemeHom x → Generates2 R x 1 →
      eval₂ (i.comp O.subtype) x Φ / i π ∈ R

def HasLocalLawAllExtensions {K : AlgebraicIntermediateField2} {A : AbelianVariety5 K} {ι : Type} (c : importedCharts A.X ι)
    (O : Subring K) (π : O) : Prop :=
  ∀ (F : Type) [Field F] [Algebra K F] [Countable F] [IsDomain (F ⊗[K] AlgebraicClosureRat)] (R : Subring F)
    [IsLocalRing R],
    R.comap (algebraMap K F) = O → localGroupLawEstimate c O π (algebraMap K F) R

def ModelFromLocalLaw : Prop :=
  ∀ (K : AlgebraicIntermediateField2) [NumberField K] (A : AbelianVariety5 K) (w : Place4 K) (ι : Type)
  [Fintype ι]
  (c : importedCharts A.X ι) π, Irreducible π → HasLocalLawAllExtensions c (localRing2 w).toSubring π → HasSmoothProperModel A w

def LocalLawFromComplexCase : Prop :=
  ∀ (K : AlgebraicIntermediateField2) [NumberField K] (A : AbelianVariety5 K) (w : Place4 K) (E : PadicEmbeddingAtPlace w)
  (e : AlgebraicClosureRat →+* ℂ)
  (ι : Type) (c : importedCharts A.X ι) π, (∀ (R : Subring ℂ) [IsLocalRing R],
    R.comap e = (abc_and_gap E.e).toSubring →
    localGroupLawEstimate c (localRing2 w).toSubring π (e.comp (algebraMap K AlgebraicClosureRat)) R) →
      HasLocalLawAllExtensions c (localRing2 w).toSubring π

def ModelInvariantUnderIso : Prop :=
  ∀ (K : AlgebraicIntermediateField2) [NumberField K] (A B : AbelianVariety5 K) (w : Place4 K), Isomorphic2 A B →
  HasSmoothProperModel B w → HasSmoothProperModel A w

section
variable {g h k : ℕ} {Γ : Subgroup (RingAut ℂ)}

def IsRationalPeriodMap (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ)
    (T : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair (Fin h)) :
    Prop := (∃ M : Matrix _ _ ℂ, ∀ a, periodMap W (T a) = M *ᵥ periodMap Ω a) ∧ ∀ a, ∃ b,
      T (rationalToRealPair a) = rationalToRealPair b

structure ArithmeticThetaSystem.IsogenyEmbeddingData (X : ArithmeticThetaSystem g k Γ) (W : Matrix (Fin h) (Fin h) ℂ)
    (N Q' : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair (Fin h)) (Q : RealCoordinatePair (Fin h) →ₗ[ℝ] RealCoordinatePair
      (Fin g)) (q n : ℕ) : Prop where
  siegelProof : IsPeriodMatrix W
  independence : IsRationalPeriodMap X.Ω W N ∧ IsRationalPeriodMap X.Ω W Q' ∧ IsRationalPeriodMap W X.Ω Q
  retract : ∀ a, Q (N a) = a
  polysMappingInto : ∀ l ∈ X.lattice, ∃ m, N (rationalToRealPair l) = integerToRealPair m
  jet_block_map_eq_top : ∀ m, ∃ l ∈ X.lattice, Q (integerToRealPair m) = rationalToRealPair l
  ne_zero : q ≠ 0
  pullback : ∀ a b, symplecticPairing3 (N a) (N b) = q * symplecticPairing3 a b
  adjoint : ∀ a b, symplecticPairing3 (Q' a) b = q * symplecticPairing3 a (Q b)
  square : ∀ a, Q (Q' a) = n • a

def hasControlledLatticePair (r : ℕ) (W : Matrix (Fin h) (Fin h) ℂ) (κ : ℂ) (R : Subring ℂ) : Prop :=
  (r : ℂ)⁻¹ ∈ R ∧ (∀ t : ℚ, expPiI t ∈ R) ∧ ∀ a : RationalCoordinatePair (Fin h),
    Generates2 R (fun b : BoundedCoordinatePair (Fin h) r =>
      κ * theta7 W (rationalToRealPair (a + boundedToRationalPair b))) 1

def ArithmeticThetaSystem.IntegralAt2 (X : ArithmeticThetaSystem g k Γ) (r : ℕ) (R : Subring ℂ) (F : RealCoordinatePair (Fin g) →
    ℂ) : Prop :=
  ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → F (rationalToRealPair a) ∈ R

structure ArithmeticThetaSystem.IntegralSpanningFamily (X : ArithmeticThetaSystem g k Γ) (r d : ℕ) (R : Subring ℂ) {ι : Type}
    [Fintype ι]
    (ψ : ι → RealCoordinatePair (Fin g) → ℂ) : Prop where
  form : ∀ i, IsLatticeSection X.Ω X.lattice d (ψ i)
  integral : ∀ i, X.IntegralAt2 r R (ψ i)
  coeffs_eq_zero : ∀ F, IsLatticeSection X.Ω X.lattice d F → ∃ c : ι → ℂ, F = ∑ i, c i • ψ i ∧
    (X.IntegralAt2 r R F → ∀ i, c i ∈ R)

def ArithmeticThetaSystem.RamificationModulus (X : ArithmeticThetaSystem g k Γ) (r : ℕ) (e : AlgebraicClosureRat →+* ℂ) {p : ℕ} [Fact p.Prime]
    (ι : AlgebraicClosureRat →+* PadicAlgCl p) : Prop :=
      ∀ (σ : Γ) (s : RingAut AlgebraicClosureRat), (∀ z, σ.1 (e z) = e (s z)) → IsResiduePowerAction2 ι 1 s →
      ∀ (j : ℕ) y, r ^ j • y = 0 → X.action σ y = y

def ArithmeticThetaSystem.TorsionFixedByFiniteSet (X : ArithmeticThetaSystem g k Γ) (e : AlgebraicClosureRat →+* ℂ) : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∃ S : Finset AlgebraicClosureRat, ∀ σ : Γ,
  (∀ z ∈ S, σ.1 (e z) = e z) → ∀ y, n • y = 0 → X.action σ y = y

end

def ThetaIntegralityTransfer (r : ℕ) : Prop :=
  ∀ g h k Γ (X : ArithmeticThetaSystem g k Γ) (W : Matrix (Fin h) (Fin h) ℂ) N Q' Q q n κ
  (R₀ R : Subring ℂ) [IsLocalRing R] (m : ℕ) (ψ : Fin m → RealCoordinatePair (Fin g) → ℂ),
    X.IsogenyEmbeddingData W N Q' Q q n →
  hasControlledLatticePair r W κ R₀ → R₀ ≤ R → X.IntegralSpanningFamily r ((16 * r ^ 2 * q) ^ 2) R₀ ψ → ∀ a μ,
    Generates2 R (ψ · a) μ →
    (∀ b ν, Generates2 R (ψ · b) ν → ∃ ξ, Generates2 R (ψ · (a - b)) ξ) ∧ ∀ d F,
      IsLatticeSection X.Ω X.lattice (d * (16 * r ^ 2 * q) ^ 2) F → X.IntegralAt2 r R₀ F → F a / μ ^ d ∈ R

def ExistsIntegralThetaEmbedding (r : ℕ) : Prop := ∀ (K : AlgebraicIntermediateField2) [NumberField K] (e : AlgebraicClosureRat →+* ℂ) g k
  (X : ArithmeticThetaSystem g k (pointwiseFixingSubgroup2 (e '' K))) (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosureRat →+* PadicAlgCl p),
    ¬ p ∣ r →
  X.RamificationModulus r e ι → X.TorsionFixedByFiniteSet e →
  ∃ (W : Matrix (Fin (8 * g)) _ ℂ) (N Q' Q q n κ : _), X.IsogenyEmbeddingData W N Q' Q q n ∧
    hasControlledLatticePair r W κ ((abc_and_gap ι).toSubring.map e)

def ThetaDivisibilityCriterion : Prop :=
  ∀ (K : AlgebraicIntermediateField2) [NumberField K] (e : AlgebraicClosureRat →+* ℂ) g k
  (X : ArithmeticThetaSystem g k (pointwiseFixingSubgroup2 (e '' K)))
  (w : Place4 K) (E : PadicEmbeddingAtPlace w) (r s : ℕ) (π : (localRing2 w).toSubring), 2 ≤ r → s ≠ 0 →
    Even s → Irreducible π →
  X.RamificationModulus r e E.e → X.TorsionFixedByFiniteSet e →
  (∃ κ ≠ 0, ∀ a, κ * theta7 X.Ω (rationalToRealPair a) ∈ (abc_and_gap E.e).toSubring.map e) →
  (∃ (m : ℕ) (ψ : Fin m → RealCoordinatePair (Fin g) → ℂ),
    X.IntegralSpanningFamily r (s ^ 2) ((abc_and_gap E.e).toSubring.map e) ψ ∧
    ∀ σ i, ConjugateOnRationalClasses σ.1 (X.action σ) (ψ i) (ψ i)) ∧ ∀ d F, Even d →
      IsLatticeSection X.Ω X.lattice d F →
      (∀ σ, ConjugateOnRationalClasses σ.1 (X.action σ) F F) → ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → ∀ z,
        F (rationalToRealPair a) = e z →
        ‖E.e z‖ < 1 → F (rationalToRealPair a) / e (π : K) ∈ (abc_and_gap E.e).toSubring.map e

def ExistsIntegralThetaScale (r : ℕ) : Prop := ∀ (K : AlgebraicIntermediateField2) [NumberField K] (e : AlgebraicClosureRat →+* ℂ) g k
  (X : ArithmeticThetaSystem g k (pointwiseFixingSubgroup2 (e '' K))) (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosureRat →+* PadicAlgCl p),
    ¬ p ∣ r →
  X.RamificationModulus r e ι → X.TorsionFixedByFiniteSet e → ∃ κ, hasControlledLatticePair r X.Ω κ ((abc_and_gap ι).toSubring.map e)

def ThetaProjectiveModelExists : Prop :=
  ∀ (K : AlgebraicIntermediateField2) [NumberField K] (A : AbelianVariety5 K) (e : AlgebraicClosureRat →+* ℂ),
  ∃ (k : ℕ) (X : ArithmeticThetaSystem (dimension6 A) k (pointwiseFixingSubgroup2 (e '' K))), X.TorsionFixedByFiniteSet e ∧
    (∀ (w : Place4 K) (E : PadicEmbeddingAtPlace w) (r : ℕ), r.Prime → r ≠ E.p → InertiaFixesTorsion2 A w →
      X.RamificationModulus r e E.e) ∧
    ∀ (s m : ℕ) (ψ : Fin m → RealCoordinatePair (Fin (dimension6 A)) → ℂ), s ≠ 0 → 16 ∣ s →
      (∀ i, IsLatticeSection X.Ω X.lattice (s ^ 2) (ψ i)) →
      (∀ F, IsLatticeSection X.Ω X.lattice (s ^ 2) F → F ∈ Submodule.span ℂ (Set.range ψ)) →
      (∀ σ i, ConjugateOnRationalClasses σ.1 (X.action σ) (ψ i) (ψ i)) →
      ∃ (B : AbelianVariety5 K) (c : importedCharts B.X (Fin m))
        (u : RealCoordinatePair (Fin (dimension6 A)) →+ Points4 B (e.comp (algebraMap K AlgebraicClosureRat))),
        Isomorphic2 A B ∧ Function.Surjective u ∧ ∀ a, c.HasChartCoordinates (u a).toSchemeHom (ψ · a)

end PeriodLatticeRealization
