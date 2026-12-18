/- Reading edition
Defines section spaces descended through Galois extensions and formulates trace, base
change and growth criteria for bounding degrees over fields of general type.
-/

import P.UniformPoints.V.ValuationChartsAndFilteredSectionBounds
import P.UniformPoints.I.InvariantFibersAndAutomorphismBounds
import P.AdditionalResults.G.GeneralTypeSubfieldFiniteness

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.P
open MvPolynomial IntermediateField Set GT Module
open UniformBounds2 (ForAllDerivationBases PrimeDefects TranscendenceBasisWithDualDerivations FinitelyGeneratedExtension TaggedIndex AdaptedHeightBound inWidth Box RatiosGenerate FinitenessOverClosure GridBoundary ht growthRate)
open SmoothHypersurfaces2.Vojta (HasComputableWitness)
open BoundContext (Over)
open Fintype (card)
open Coordinates4 (Qbar)
section cmFieldPropertiesProof
variable {k : Type} (K : Type) {N σ : Type} [Field k] [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N]
def descendedSections [Fintype σ] [DecidableEq σ] (D : σ → Derivation k N N) (m : ℕ) : Submodule k K := Submodule.span k {g | algebraMap K N g ∈ inWidth D m}
variable (k N)
def HasDescendedHeightWitness (m : ℕ) : Prop := ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (z : σ → K) (D : _), TranscendenceBasisWithDualDerivations (k := k) (algebraMap K N ∘ z) D ∧
  ∃ g ≠ (0 : K), TaggedIndex D m (fun O => (ht (algebraMap K N ∘ z) O)⁻¹) (algebraMap K N g)
end cmFieldPropertiesProof
def ForAllGaloisExtensions (p : ∀ (k K N : Type) [Field k] [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N], Prop) : Prop := PrimeDefects fun k K N _ _ _ _ _ _ => IsGalois K N → p k K N
def ForAllDerivationsOverExtensions (p : ∀ (k K N σ : Type) [Field k] [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N] [Fintype σ] [DecidableEq σ], (σ → K) → (σ → Derivation k N N) → Prop) : Prop :=
  ForAllGaloisExtensions fun k K N _ _ _ _ _ _ => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D, TranscendenceBasisWithDualDerivations (k := k) (algebraMap K N ∘ z) D → p k K N σ z D
def GaloisWeightDescent : Prop := ForAllDerivationsOverExtensions fun k K N _ _ _ _ _ _ _ _ _ z D => ∃ D₀ μ, TranscendenceBasisWithDualDerivations (k := k) z D₀ ∧ (∀ O, 0 < μ O) ∧ ∀ (ι : Type) [Fintype ι] (x : ι → K) (c : ℤ) m g,
  AdaptedHeightBound D₀ μ m (fun O => ht x O ^ c) g ↔ TaggedIndex D m (fun O => ht (algebraMap K N ∘ x) O ^ c) (algebraMap K N g)
def DescendedSectionProperties : Prop := ForAllDerivationsOverExtensions fun k K N _ _ _ _ _ _ _ _ _ _ D => (∀ m, (∀ g ∈ inWidth D m, Algebra.trace K N g ∈ descendedSections K D m) ∧ (descendedSections K D m).FG ∧ (∀ j > 0, HasDescendedHeightWitness k K N m → HasDescendedHeightWitness k K N (j * m)) ∧
  (HasDescendedHeightWitness k K N m ↔ descendedSections K D m ≠ ⊥ ∧ Algebra.IsAlgebraic (adjoin k {a | ∃ g ∈ descendedSections K D m, ∃ g' ∈ descendedSections K D m, a = g / g'}) K)) ∧
    (GeneralType2 k N → ∀ (ι : Type) [Fintype ι] (x : ι → N), ∃ m > 0, ∃ g ≠ (0 : K), TaggedIndex D m (fun O => (ht x O)⁻¹) (algebraMap K N g))
def DescendedGrowthOfBox : Prop := ForAllDerivationsOverExtensions fun k K N _ _ _ _ _ _ _ _ _ _ D => ∀ (F : Type) [Field F] [Algebra k F] [Algebra F K] [Algebra F N] [IsScalarTower k F K] [IsScalarTower F K N] [Algebra Qbar k] lam W, FinitelyGeneratedExtension Qbar k →
  FinitenessOverClosure k N → 0 < W → Box k F (descendedSections K D (lam * W) : Set K) (2 * W + 1) → (Function.Surjective (algebraMap F K) → HasDescendedHeightWitness k K N (lam + 1)) ∧ (GeneralType2 k N → ∀ m > 0, ∀ d : ℕ, HasDescendedHeightWitness F K N m →
    Algebra.trdeg F K = d → ∃ w, ∀ J, (W * J + d).choose d ≤ growthRate F (descendedSections K D ((lam + 1) * m * W * J + w) : Set K))
def auxPoly (v : Prop) (n m : ℕ) : Prop := ForAllGaloisExtensions fun k K N _ _ _ _ _ _ => ∀ [Algebra Qbar k], FinitelyGeneratedExtension Qbar k → (v → FinitenessOverClosure k N) → Algebra.trdeg k N = n → GeneralType2 k N → HasDescendedHeightWitness k K N m
def RemoveGaloisCompanionHypothesis : Prop := ∀ n m, auxPoly True n m → auxPoly False n m
def computableLevelFromGrowth : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ n, ∀ m > 0, (∀ d < n, auxPoly True d m) → ForAllDerivationsOverExtensions fun k K N σ _ _ _ _ _ _ _ _ _ D => ∀ [Algebra Qbar k], FinitelyGeneratedExtension Qbar k → FinitenessOverClosure k N → GeneralType2 k N →
  card σ = n → ∀ μ > 0, ∀ w, ∀ b > 0, w ≤ μ * b → b ^ n < finrank k (descendedSections K D w) → ∃ l > 0, l ≤ C n m * μ ∧ HasDescendedHeightWitness k K N l
def NonzeroWindowsOfOneDegree : Prop := ForAllDerivationBases fun k _ σ _ _ _ _ _ z D => ∀ [Algebra Qbar k] μ, FinitelyGeneratedExtension Qbar k → (∀ O, 0 < μ O) → ∀ l > 0, filteredWindow D μ z l 0 ≠ ⊥ → hDivLe D μ (card σ + 1) z
def BoundedPolynomialForIntegrality : Prop := HasComputableWitness fun s a => ForAllDerivationBases fun k K σ _ _ _ _ _ z D => ∀ μ, ∀ l > 2, ∀ u ≠ (0 : K), card σ ≤ s → AdaptedHeightBound D μ l (fun O => (ht z O)⁻¹) u → hDivLe D μ s z →
  (∀ j > 0, (filteredWindow D μ z (l * j) 0).FG ∧ finrank k (filteredWindow D μ z (l * j) 0) ≤ (s * j) ^ card σ) → ∃ p ≠ (0 : MvPolynomial σ k), p.totalDegree ≤ a ∧
    ∀ O, Over k O → (∀ i, z i ∈ O) → O.valuation (aeval z p) = 1 → u ∈ O
def DescendedSectionsBaseChange : Prop := ForAllDerivationsOverExtensions fun k K N σ _ _ _ _ _ _ _ _ z D => FinitenessOverClosure k N → ∀ (F L : Type) [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] (j : N →ₐ[k] L), GridBoundary F j →
  ∀ K' : IntermediateField F L, K' = adjoin F (range (j ∘ algebraMap K N)) → IsGalois K' L ∧ (∀ m, HasDescendedHeightWitness F K' L m ↔ HasDescendedHeightWitness k K N m) ∧ ∀ D' : σ → Derivation F L L, TranscendenceBasisWithDualDerivations (j ∘ algebraMap K N ∘ z) D' → ∀ m,
    (descendedSections K' D' m).map K'.val.toLinearMap = Submodule.span F (j ∘ algebraMap K N '' descendedSections K D m) ∧ (RatiosGenerate F (descendedSections K' D' m : Set K') ↔ RatiosGenerate k (descendedSections K D m : Set K))
def generalFieldLevelBound : Prop := HasComputableWitness fun s B => ForAllGaloisExtensions fun k K N _ _ _ _ _ _ => ∀ [Algebra Qbar k], FinitelyGeneratedExtension Qbar k → FinitenessOverClosure k N → ∀ n ≤ s, ∀ (z : Fin (n + 1) → K) D, ∀ l > 0, ∀ u ≠ (0 : K), 0 < n →
  TranscendenceBasisWithDualDerivations (k := k) (algebraMap K N ∘ z ∘ Fin.succ) D → z 0 ≠ 0 → adjoin k (range z) = ⊤ → (∃ P ≠ (0 : MvPolynomial _ k), P.totalDegree ≤ s ∧ aeval z P = 0) →
    TaggedIndex D l (fun O => (ht (algebraMap K N ∘ z) O)⁻¹) (algebraMap K N u) → (∀ b > 0, finrank k (descendedSections K D (l * b)) ≤ (s * b) ^ n) → l ≤ B
def uniformGeneralTypeBound : Prop := HasComputableWitness fun n m => 0 < m ∧ auxPoly True n m
def GaloisModelOverSubfield : Prop := ForAllGaloisExtensions fun k K N _ _ _ _ _ _ => ∀ [Algebra Qbar k] [Algebra Qbar N] [IsScalarTower Qbar k N], FinitelyGeneratedExtension k N → FinitenessOverClosure k N → ∃ (k₁ : IntermediateField Qbar k) (N₁ : IntermediateField k₁ N)
  (K₁ : IntermediateField k₁ N₁), FinitelyGeneratedExtension Qbar k₁ ∧ FinitelyGeneratedExtension k₁ N₁ ∧ FinitenessOverClosure k₁ N₁ ∧ GridBoundary k N₁.val ∧ IsGalois K₁ N₁ ∧ (adjoin k (range (N₁.val ∘ algebraMap K₁ N₁)) : Set N) = range (algebraMap K N)
def restrictTo : Prop := uniformGeneralTypeBound → RegularQuotientsGenerate
def UniformBoundsAndPairImplication : Prop := UniformBounds2.FiniteGeneralTypeEmbeddings → RegularQuotientsGenerate → automorphismCountBound
end UniformPoints2.P
