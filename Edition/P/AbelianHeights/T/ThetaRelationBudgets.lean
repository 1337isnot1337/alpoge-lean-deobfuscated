/- Reading edition
Defines bounded algebraic relations among theta constants, derivatives, and Jacobians over
frames. It also defines Fourier determination predicates, and gives explicit degree,
height, and count functions combined into cumulative tower budgets.
-/

module
public import P.AbelianHeights.T.ThetaChartAlgebraAndReductionActions
public import P.AbelianHeights.T.ThetaJacobianAlgebraGrading
public import P.AbelianHeights.S.SiegelChartFourierCoefficient

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.BoundedDifferenceChartEquations

open MvPolynomial

def Bounded2 (s : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ s ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ s

variable {g M : ℕ}

def HasBoundedPolynomialRelation (s : ℕ) {ι D : Type} (H : Set D) (F : ι → D → ℂ) : Prop :=
  ∃ P : MvPolynomial ι ℤ, P ≠ 0 ∧ Bounded2 s P ∧ ∀ d ∈ H, aeval (fun i => F i d) P = 0

def hasBoundedThetaRelation (s M k : ℕ) (u : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop := ∀ f : Frame g M,
  HasBoundedPolynomialRelation s {d : ℂ × Matrix (Fin g) (Fin g) ℂ | sourceSiegel d.2} fun (o : Option (Option (SymmetricIndex g))) d =>
    o.elim (d.1 ^ k * u d.2) fun i => d.1 * thetaConstant M d.2 (f i)

def allThetaRelationsBounded (g M s : ℕ) : Prop := (∀ a : ThetaCharacteristic g M, hasBoundedThetaRelation s M 1 fun τ => thetaConstant M τ a) ∧
  (∀ f : Frame g M, hasBoundedThetaRelation s M (thetaFrameExponent g) fun τ => thetaFrameDeterminant M τ f) ∧
  (∀ E : Fin g → ThetaCharacteristic g M, hasBoundedThetaRelation s M (g + 2) fun τ => gradientThetaDet M τ E) ∧
  ∀ (f : Frame g M) (c : Fin (g + 2) → ThetaCharacteristic g M),
    HasBoundedPolynomialRelation s {d : (ℂ × ℂ) × Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) | sourceSiegel d.2.1}
      (Sum.elim (fun i d => d.1.1 * thetaConstant M d.2.1 (f i)) fun j d => d.1.2 * thetaSeries M d.2.1 d.2.2 (c j))

def uniformRelationBounds (M₀ G : ℕ → ℕ) : Prop :=
  ∀ g, 0 < M₀ g ∧ ∀ M, 0 < M → M₀ g ∣ M → allThetaRelationsBounded g M (G (g + M))

def lowFourierVanishingImpliesZero (g M C : ℕ) : Prop :=
  ∀ (d : ℕ) (F : SiegelChartAlgebra g), F ∈ boundedDegreeSpan2 g M d →
    (∀ (Γ : ThetaChartTransformation g M) (G : SiegelChartAlgebra g), G ∈ boundedDegreeSpan2 g M d → Γ.comap7 G = F →
      ∀ m, frequencyTrace m ≤ (C : ℤ) * (d + 1) → fourierCoeffFunctional M d m G = 0) → F = 0

def uniformFourierDetermination (level : ℕ → ℕ) (slope : ℕ → ℕ → ℕ) : Prop :=
  ∀ g, 0 < level g ∧ 4 ∣ level g ∧ ∀ M, 0 < M → level g ∣ M → lowFourierVanishingImpliesZero g M (slope g M)

abbrev ActionSignature (g M : ℕ) : Type :=
  Equiv.Perm (ThetaCharacteristic g M) × (ThetaCharacteristic g M → ZMod (8 * M ^ 2)) × ZMod (8 * M ^ 2) × ZMod (8 * M ^ 2)

def normalizedDimensionGain (g : ℕ) : ℕ := g * (g + 1) / 2

def actionSignatureCount (g M : ℕ) : ℕ := (M ^ (2 * g)).factorial * (8 * M ^ 2) ^ (M ^ (2 * g)) * (8 * M ^ 2) ^ 2

def monomialCountBound3 (g M r k C : ℕ) : ℕ := 2 * actionSignatureCount g M * (8 * M ^ 2) * (3 * C * k * r) ^ normalizedDimensionGain g

def relationDegreeBound3 (g M r k C : ℕ) : ℕ := r * k * (monomialCountBound3 g M r k C - 1)

def coefficientHeightBound (g M r k H E C : ℕ) : ℕ :=
  2 ^ (normalizedDimensionGain g * r) * (2 ^ normalizedDimensionGain g * H) ^ relationDegreeBound3 g M r k C *
    (C * (relationDegreeBound3 g M r k C + 1) + 1) ^ ((E + normalizedDimensionGain g) * relationDegreeBound3 g M r k C + normalizedDimensionGain g * r)

def relationSizeBound2 (g M r k H E C : ℕ) : ℕ :=
  monomialCountBound3 g M r k C ^ (r - 1) * monomialCountBound3 g M r k C ^ (r - 1) * (coefficientHeightBound g M r k H E C + 1)

def radicalInstanceSize (g M k H E C δ : ℕ) : ℕ :=
  relationDegreeBound3 g M (normalizedDimensionGain g + 2) k C +
    relationSizeBound2 g M (normalizedDimensionGain g + 2) k H E C * δ ^ relationDegreeBound3 g M (normalizedDimensionGain g + 2) k C

def jacobianHeightConst (g : ℕ) : ℕ := g.factorial * 2 ^ ((normalizedDimensionGain g + g + 1) * (2 * g + 4))

def jacobianExponent (g : ℕ) : ℕ := (normalizedDimensionGain g + 1) * (2 * g + 4)

def determinantWeight (g : ℕ) : ℕ := normalizedDimensionGain g + 1 + 2 * (g + 1)

def determinantHeightConst (g : ℕ) : ℕ := (normalizedDimensionGain g + 1).factorial * 2 ^ ((normalizedDimensionGain g + g + 1) * (2 * determinantWeight g + 2 * normalizedDimensionGain g + 4))

def determinantExponent (g : ℕ) : ℕ := (normalizedDimensionGain g + 1) * (2 * determinantWeight g + 2 * normalizedDimensionGain g + 4)

def cumulativeBound2 (slope : ℕ → ℕ → ℕ) (g M : ℕ) : ℕ :=
  radicalInstanceSize g M 1 (2 ^ g) 0 (max 1 (slope g M)) 1 +
    radicalInstanceSize g M (determinantWeight g) (determinantHeightConst g) (determinantExponent g) (max 1 (slope g M)) (M ^ (2 * normalizedDimensionGain g)) +
    radicalInstanceSize g M (g + 2) (jacobianHeightConst g) (jacobianExponent g) (max 1 (slope g M)) (M ^ g) +
    radicalInstanceSize (g + 1) M 1 (2 ^ (g + 1)) 0 (max 1 (slope (g + 1) M)) 1

def combinedLevel (level : ℕ → ℕ) (g : ℕ) : ℕ := level g * level (g + 1)

def cumulativeTowerBudget (slope : ℕ → ℕ → ℕ) (t : ℕ) : ℕ :=
  ∑ g ∈ Finset.range (t + 2), ∑ M ∈ Finset.range (t + 1), cumulativeBound2 slope g M

end ArithmeticCore.AbelianHeights2.BoundedDifferenceChartEquations
