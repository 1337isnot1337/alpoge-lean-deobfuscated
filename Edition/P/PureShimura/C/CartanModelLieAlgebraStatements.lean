/- Reading edition
Defines roots of a positive definite symmetric Cartan matrix, minuscule-type weight sets,
signed shift matrices spanning matrix Lie algebras, and propositions specifying
simplicity, intertwiners, parity blocks and type A chains.
-/

import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LieFrameReduction
open Matrix Finset
abbrev IntVector (r : ℕ) := Fin r → ℤ
abbrev weights5 (ι : Type) := Matrix ι ι ℂ

section
variable {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (𝓜 : Set (IntVector r)) (ϖ : IntVector r)
def firstRadius (I : Finset (Fin r)) (v : IntVector r) : Prop := v ⬝ᵥ A *ᵥ v = 2 ∧ ∀ i ∉ I, v i = 0
def sumOutside (I : Finset (Fin r)) (v : IntVector r) : ℤ := ∑ i ∈ Iᶜ, v i
def IsConnected3 (I : Finset (Fin r)) : Prop := 2 ≤ #I ∧ ∀ S ⊆ I, S.Nonempty → (∀ i ∈ S, ∀ j ∈ I, A i j ≠ 0 → j ∈ S) → S = I
def wt (m : IntVector r) : IntVector r := ϖ - m ᵥ* A
structure OddBlockData (I : Finset (Fin r)) (I' : Fin 2 → Finset (Fin r)) (β : Finset (IntVector r)) : Prop where
  sub : ∀ i, I' i ⊆ I ∧ IsConnected3 A (I' i)
  liftArgumentPerm : ∀ b ∈ β, firstRadius A I b ∧ (∀ μ ∈ 𝓜, b ⬝ᵥ μ = 0) ∧ (∀ i, Odd (sumOutside (I' i) b)) ∧ ∀ b' ∈ β, b ≠ b' → b ⬝ᵥ A *ᵥ b' = 0
  level2 : ∀ i v, ∀ μ ∈ 𝓜, firstRadius A I v → v ⬝ᵥ μ ≠ 0 → Even (sumOutside (I' i) v) → firstRadius A (I' i) v
  tr : ∀ v, ∀ μ ∈ 𝓜, firstRadius A I v → v ⬝ᵥ μ ≠ 0 → (∀ b ∈ β, v ⬝ᵥ A *ᵥ b = 0) → ∃ i, Even (sumOutside (I' i) v)
  nd : ∀ i, ∃ μ ∈ 𝓜, (∃ j ∈ I' i, μ j ≠ 0) ∧ ∀ u u', u = 0 ∨ firstRadius A I u → u' = 0 ∨ firstRadius A I u' →
    (∀ j ∈ I' i, (A *ᵥ u) j = (A *ᵥ u') j) → u ⬝ᵥ μ = u' ⬝ᵥ μ
structure WeightStringData (s : Finset (IntVector r)) (col : Finset (Fin r)) : Prop where
  sym : Aᵀ = A
  two : ∀ i, A i i = 2
  neg : ∀ i j, i ≠ j → A i j ≤ 0
  pos : ∀ v : IntVector r, v ≠ 0 → 0 < v ⬝ᵥ A *ᵥ v
  con : IsConnected3 A univ
  z : 0 ∈ s ∧ ϖ ≠ 0
  hStepMem : ∀ m ∈ s, ∀ i, m + Pi.single i (wt A ϖ m i) ∈ s
  rowSchedule : ∀ m ∈ s, ∀ i, |wt A ϖ m i| ≤ 1
  down2 : ∀ m ∈ s, m ≠ 0 → ∃ i, wt A ϖ m i = -1
  col : ∀ i j, i ≠ j → A i j ≠ 0 → (i ∈ col ↔ j ∉ col)
def Std {n : ℕ} (g : Fin n → Fin r) (k : Fin (n + 1)) (m : IntVector r) : Prop :=
  ∀ i, wt A ϖ m (g i) = (if i.castSucc = k then 1 else 0) - if i.succ = k then 1 else 0
structure LocalAlgebraicChart (s : Finset (IntVector r)) (I' : Finset (Fin r)) (π : ℤ) {n : ℕ} (g : Fin n → Fin r) : Prop where
  isActiveSlot : A.submatrix g g = CartanMatrix.A n ∧ 2 ≤ n ∧ ∀ i, g i ∈ I'
  ex : ∃ m ∈ s, Even (sumOutside I' m + π) ∧ Std A ϖ g 0 m
  sep : ∀ m ∈ s, ∀ m' ∈ s, (∀ j ∈ I', wt A ϖ m j = wt A ϖ m' j) → Even (sumOutside I' m + sumOutside I' m')
  iso : ∀ μ ∈ 𝓜, ∀ m ∈ s, ∀ m' ∈ s, Even (sumOutside I' m + π) → Even (sumOutside I' m' + π) → Std A ϖ g 0 m → Std A ϖ g 0 m' →
    m ⬝ᵥ μ = m' ⬝ᵥ μ
structure RealizationData (s : Finset (IntVector r)) (col : Finset (Fin r)) (I' : Fin 2 → Finset (Fin r)) (β : Finset (IntVector r)) (π : Fin 2 → ℤ) :
    Prop where
  ws : WeightStringData A ϖ s col
  height_bound_of_offdiag : OddBlockData A 𝓜 univ I' β
  mu : ∀ μ ∈ 𝓜, (∀ v, firstRadius A univ v → |v ⬝ᵥ μ| ≤ 1) ∧ ∃ n, ∀ i, ∀ m ∈ s, Even (sumOutside (I' i) m + π i) → m ⬝ᵥ μ = n ∨ m ⬝ᵥ μ = n + 1
  cd : #{m ∈ s | Even (sumOutside (I' 0) m + π 0)} = #{m ∈ s | Even (sumOutside (I' 1) m + π 1)}
  pr : ∃ o N, 0 < N ∧ ∀ i, o ∈ I' i ∧ #{m ∈ s | Even (sumOutside (I' i) m + π i) ∧ wt A ϖ m o = 1} = N
  cr : (I' 0 = I' 1 ∧ π 0 = π 1 ∧ 2 * #{m ∈ s | Even (sumOutside (I' 0) m + π 0)} ≠ #s) ∨ ∀ m ∈ s, ∀ m' ∈ s,
    (∀ b ∈ β, b ⬝ᵥ wt A ϖ m = 0 ∧ b ⬝ᵥ wt A ϖ m' = 0) → (∀ i, Even (sumOutside (I' i) m + sumOutside (I' i) m')) → m = m'
  inner_frame_apply_eq_matrix_sum : ∀ i, ∃ (n : ℕ) (g : Fin n → Fin r) (β' : Finset (IntVector r)), OddBlockData A 𝓜 (I' i) (fun _ => univ.image g) β' ∧
    LocalAlgebraicChart A 𝓜 ϖ s (I' i) (π i) g
def HasRootRealization : Prop := ∃ ϖ s col I' β π, RealizationData A 𝓜 ϖ s col I' β π

variable (s : Finset (IntVector r)) (col : Finset (Fin r))
def signMatrix (v m : IntVector r) : ℂ := (-1) ^ ∑ i ∈ col, v i * (wt A ϖ m i - 1)
def translationSum (v : IntVector r) : weights5 s := of fun p q => if q.1 = p.1 + v then signMatrix A ϖ col v p else 0
def mul_supported (I : Finset (Fin r)) : Submodule ℂ (weights5 s) :=
  Submodule.span ℂ (translationSum A ϖ s col '' {v | firstRadius A I v} ∪ (fun i => diagonal fun p : s => (wt A ϖ p i : ℂ)) '' I)
def Upper (I : Finset (Fin r)) (π : ℤ) : Finset s := {p | Even (sumOutside I p.1 + π)}
end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (E : IntermediateField ℚ ℂ) (h : ι → ℂ) {T : Type} (ν : T → ι → ℤ)
  (𝔪 subspace3 : Submodule ℂ (weights5 ι))
def IsIntegralMatrix2 {a b : Type} (X : Matrix a b ℂ) : Prop := ∀ p q, X p q ∈ E
def degree4 (ν : ι → ℤ) : weights5 ι := diagonal fun p => (ν p : ℂ)
def blockProjectionMatrix (U : Finset ι) : weights5 ι := diagonal fun p => if p ∈ U then 1 else 0
def totalVariationDistance (U : Finset ι) : weights5 ι := diagonal fun p => if p ∈ U then -1 else 1
def HasLocalProductExpansion (X : weights5 ι) (W : Submodule ℂ (weights5 ι)) : Prop := ∀ Z ∈ W, X * Z - Z * X ∈ W
def weightAt (ν : ι → ℤ) (X : weights5 ι) : Prop := ∀ p q, X p q ≠ 0 → (ν q - ν p) ^ 2 = 1
def fiberTranslationCentralizer (C : weights5 ι) : Prop := ∀ X ∈ 𝔪, C * X = X * C
structure Condition : Prop where
  lie : ∀ X ∈ 𝔪, HasLocalProductExpansion X 𝔪
  ne : ∃ X ∈ 𝔪, ¬ fiberTranslationCentralizer 𝔪 X
  min : ∀ W ≤ 𝔪, (∀ X ∈ 𝔪, HasLocalProductExpansion X W) → W = ⊥ ∨ W = 𝔪
structure IsAdmissibleConjugator (K K' : weights5 ι) : Prop where
  inv : K * K' = 1 ∧ IsIntegralMatrix2 E K ∧ IsIntegralMatrix2 E K' ∧ Kᴴ * diagonal h * K = diagonal h
  stabilizer_proj_eq_of_cond_indep : ∀ σ, K * degree4 (ν σ) = degree4 (ν σ) * K
  left_combined_of_linear_input : ∀ X ∈ 𝔪, K * X * K' ∈ 𝔪 ∧ K' * X * K ∈ 𝔪
structure logT (U : Finset ι) : Prop where
  hBaseRep : IsAdmissibleConjugator E h ν 𝔪 (totalVariationDistance U) (totalVariationDistance U)
  scaleChain : Condition subspace3 ∧ subspace3 ≤ 𝔪 ∧ fiberTranslationCentralizer subspace3 (blockProjectionMatrix U)
  level2 : ∀ σ, ∀ X ∈ 𝔪, weightAt (ν σ) X → blockProjectionMatrix U * X = X * blockProjectionMatrix U → X ∈ subspace3
  nd : ∃ σ, ∀ W ≤ 𝔪, (∀ X ∈ subspace3, weightAt (ν σ) X → HasLocalProductExpansion X W) → HasLocalProductExpansion (degree4 (ν σ)) W
  gen : ∃ (k : ℕ) (B : Matrix (Fin k) (Fin k) ℤ) (e : Fin k → weights5 ι) (c : Fin k → ℂ) (μ : T → Fin k → ℤ), 2 ≤ k ∧ Bᵀ = B ∧
    B.PosDef ∧ (∀ S : Set (Fin k), S.Nonempty → (∀ i ∈ S, ∀ j, B i j ≠ 0 → j ∈ S) → S = Set.univ) ∧ (∃ σ, μ σ ≠ 0) ∧
    (∀ i, B i i = 2 ∧ e i ≠ 0 ∧ IsIntegralMatrix2 E (e i) ∧ (e i)ᴴ * diagonal h + c i • (diagonal h * (e i)ᵀ) = 0 ∧
      (∀ σ, e i * degree4 (ν σ) - degree4 (ν σ) * e i = μ σ i • e i) ∧ ∀ j, (i ≠ j → B i j ≤ 0 ∧ e i * (e j)ᵀ = (e j)ᵀ * e i) ∧
        (e j * (e j)ᵀ - (e j)ᵀ * e j) * e i - e i * (e j * (e j)ᵀ - (e j)ᵀ * e j) = B i j • e i) ∧
    IsLeast {W : Submodule ℂ (weights5 ι) | (∀ X ∈ W, HasLocalProductExpansion X W) ∧ ∀ i, e i ∈ W ∧ (e i)ᵀ ∈ W} subspace3
def TrivialAnticommutant (U : Fin 2 → Finset ι) (K K' : weights5 ι) : Prop := ∀ σ, ∀ X ∈ 𝔪, weightAt (ν σ) X → totalVariationDistance (U 0) * X = -(X * totalVariationDistance (U 0)) →
  totalVariationDistance (U 1) * (K' * X * K) = -(K' * X * K * totalVariationDistance (U 1)) → X = 0
def CoordStepRel (U : Fin 2 → Finset ι) (K' : weights5 ι) : Prop := #(U 0) = #(U 1) ∧ ∀ V : Fin 2 → Finset ι,
  (∀ i, V i = U i ∨ (V i = (U i)ᶜ ∧ #(V i) = #(U i))) → #(U 0) ≤ (blockProjectionMatrix (V 1) * K' * blockProjectionMatrix (V 0)).rank + 1
structure UniformResiduesBelowDepth (residueSpace2 : Submodule ℂ (weights5 ι)) (U U' : Finset ι) : Prop where
  sub : U' ⊆ U ∧ fiberTranslationCentralizer residueSpace2 (blockProjectionMatrix U') ∧ (∀ C, fiberTranslationCentralizer subspace3 C → C * blockProjectionMatrix U' = blockProjectionMatrix U' * C) ∧ ∀ X ∈ residueSpace2, X * blockProjectionMatrix U' = 0 → X = 0
  iso : ∀ σ C, fiberTranslationCentralizer residueSpace2 C → blockProjectionMatrix U' * C * blockProjectionMatrix U' * degree4 (ν σ) = degree4 (ν σ) * (blockProjectionMatrix U' * C * blockProjectionMatrix U')
  ext : ∃ Ψ : Matrix ι ι (MvPolynomial (ι × ι) ℤ), let G := fun g : weights5 ι => Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)
    G 1 = 1 ∧ ∀ g : weights5 ι, g * (1 - blockProjectionMatrix U') = 1 - blockProjectionMatrix U' → (∀ C, fiberTranslationCentralizer residueSpace2 C → blockProjectionMatrix U' * C * blockProjectionMatrix U' * g = g * (blockProjectionMatrix U' * C * blockProjectionMatrix U')) →
      g.det = 1 → (∀ ζ ∈ Submonoid.closure (spectrum ℂ g), IsOfFinOrder ζ → ζ = 1) → G g * blockProjectionMatrix U' = g * blockProjectionMatrix U' ∧
        (∀ C, fiberTranslationCentralizer residueSpace2 C → C * G g = G g * C) ∧ (∀ W : Submodule ℂ (weights5 ι), (∀ X ∈ residueSpace2, HasLocalProductExpansion X W) → ∃ G', G' * G g = 1 ∧
          ∀ X ∈ W, G g * X * G' ∈ W) ∧ ∀ g', g'ᵀ * diagonal h * g = diagonal h → (G g')ᵀ * diagonal h * G g = diagonal h
end

def ForAllEmbeddedDomainCoordinates (P : ∀ {r : ℕ} (_ : Matrix (Fin r) (Fin r) ℤ) (_ : Set (IntVector r)) (_ : IntVector r) (s : Finset (IntVector r)),
    IntermediateField ℚ ℂ → (s → ℂ) → ((ℂ ≃+* ℂ) → s → ℤ) → (Finset (Fin r) → Submodule ℂ (weights5 s)) → Prop) : Prop :=
  ∀ r A ϖ s col (E : IntermediateField ℚ ℂ) (η : Fin r → ℝ) (μ : (ℂ ≃+* ℂ) → IntVector r), WeightStringData A ϖ s col →
    (∀ i, (η i : ℂ) ∈ E ∧ 0 < η i * (-1) ^ μ (.refl ℂ) i) → (∀ σ v, firstRadius A univ v → |v ⬝ᵥ μ σ| ≤ 1) →
    P A (Set.range μ) ϖ s E (fun p => ∏ i, (η i : ℂ) ^ p.1 i) (fun σ p => p.1 ⬝ᵥ μ σ) (mul_supported A ϖ s col)
def CanonicalHeights2 : Prop := ForAllEmbeddedDomainCoordinates fun A 𝓜 ϖ s E h ν 𝔪 => Condition (𝔪 univ) ∧ (∀ C, fiberTranslationCentralizer (𝔪 univ) C → ∃ c : ℂ, C = c • 1) ∧
  (∀ (U : Finset s) C, (∀ X ∈ 𝔪 univ, X * blockProjectionMatrix U = blockProjectionMatrix U * X → C * X = X * C) → C * blockProjectionMatrix U = blockProjectionMatrix U * C) ∧ ∀ I I' β, OddBlockData A 𝓜 I I' β →
    ∀ i π, logT E h ν (𝔪 I) (𝔪 (I' i)) (Upper s (I' i) π) ∧ ∀ o ∈ I' i, ∀ X ∈ 𝔪 (I' i),
      (X * X * blockProjectionMatrix (Upper s (I' i) π)).trace * #{m ∈ s | wt A ϖ m o = 1} =
        (X * X).trace * #{m ∈ s | Even (sumOutside (I' i) m + π) ∧ wt A ϖ m o = 1}
def BoundedConjugatorPair : Prop := ForAllEmbeddedDomainCoordinates fun A 𝓜 ϖ s E h ν 𝔪 => ∀ I I' β π, OddBlockData A 𝓜 I I' β → ∃ K K', (∀ I₁, I ⊆ I₁ → IsAdmissibleConjugator E h ν (𝔪 I₁) K K') ∧
  (∀ C, fiberTranslationCentralizer (𝔪 I) C → C * K = K * C) ∧ TrivialAnticommutant ν (𝔪 I) (fun i => Upper s (I' i) (π i)) K K' ∧
  ∀ col, RealizationData A 𝓜 ϖ s col I' β π → CoordStepRel (fun i => Upper s (I' i) (π i)) K'
def RetractionForLocalCharts : Prop := ForAllEmbeddedDomainCoordinates fun A 𝓜 ϖ s _ h ν 𝔪 => ∀ I' π n (g : Fin n → _), LocalAlgebraicChart A 𝓜 ϖ s I' π g → IsConnected3 A (univ.image g) →
  ∃ U', UniformResiduesBelowDepth h ν (𝔪 I') (𝔪 (univ.image g)) (Upper s I' π) U'

end PureShimura2.LieFrameReduction
