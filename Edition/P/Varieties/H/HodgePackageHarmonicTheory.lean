/- Reading edition
Defines abstract Hodge packages with differential, weight and Lefschetz operators,
harmonic spaces, smoothing families, isomorphisms and families, and states Kähler
identities, finiteness and basis transport properties.
-/

import P.Varieties.S.Sl2WeightsAndHiggsCurvature

noncomputable section

open Filter Topology Asymptotics Metric UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel

namespace ProjectiveVarieties2.OperatorModel

structure HodgePackage (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] where
  n : ℕ
  d : Module.End ℂ S
  (N L Λ h : S →L[ℂ] S)

variable {S S₀ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀]

abbrev toEnd3 (X : S →L[ℂ] S) : Module.End ℂ S := X.toLinearMap

namespace HodgePackage
variable (P : HodgePackage S)

def T : S →L[ℂ] S := P.N + I • (P.L - P.Λ)
def σ : S →L[ℂ] S := alternatingProjectorSum P.n P.T
def Q (u v : S) : ℂ := ⟪u, P.σ v⟫_ℂ
def det_map_star_eq : Module.End ℂ S := toEnd3 P.N * P.d - P.d * toEnd3 P.N
def delPart : Module.End ℂ S := (1 / 2 : ℂ) • (P.d + P.det_map_star_eq)
def halfDifferentialMinusCommutator : Module.End ℂ S := (1 / 2 : ℂ) • (P.d - P.det_map_star_eq)
def d' : Module.End ℂ S := -(toEnd3 P.σ * P.d * toEnd3 P.σ)
def dMinusAdjoint : Module.End ℂ S := -(toEnd3 P.σ * P.halfDifferentialMinusCommutator * toEnd3 P.σ)
def dPlusAdjoint : Module.End ℂ S := -(toEnd3 P.σ * P.delPart * toEnd3 P.σ)
def lefschetzSubalgebra : Subalgebra ℂ (S →L[ℂ] S) := Algebra.adjoin ℂ {P.N, P.L, P.Λ}

structure HodgePackageAxioms : Prop where
  sl : IsSl2Triple2 P.L P.Λ P.h
  hCommNL : Commute P.N P.L
  hNLam : Commute P.N P.Λ
  hasSl2Weights_sumNumberOp : HasSl2Weights P.n P.T
  hAdjN : IsAdjointPair2 (toEnd3 P.N) (toEnd3 P.N)
  hAdjL : IsAdjointPair2 (toEnd3 P.L) (toEnd3 P.Λ)
  sq : P.d * P.d = 0
  hCommLd : Commute (toEnd3 P.L) P.d
  hd : IsAdEigenvector (toEnd3 P.h) P.d 1
  hDerivBracket : toEnd3 P.N * P.det_map_star_eq - P.det_map_star_eq * toEnd3 P.N = P.d
  dSkewAdj : ∀ u v, P.Q (P.d u) v = -P.Q u (P.d v)

structure IsSmoothingFamily (J : ℕ → S →L[ℂ] S) : Prop where
  symm : ∀ k u v, P.Q (J k u) v = P.Q u (J k v)
  bdd : ∃ C, ∀ k, ‖J k‖ ≤ C
  commutatorBound : ∃ C, ∀ k u, ‖P.d (J k u) - J k (P.d u)‖ ≤ C * ‖u‖
  comm : ∀ b ∈ P.lefschetzSubalgebra, ∃ C, ∀ k u, ‖P.d (b (J k u) - J k (b u))‖ ≤ C * ‖u‖
  smooth : ∀ k, ∃ C, ∀ u, ‖P.d (J k u)‖ ≤ C * ‖u‖
  homotopy : ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∃ A R : S →L[ℂ] S, ‖A‖ ≤ ε ∧ ‖R‖ ≤ ε ∧
    ∀ u, J k u - u = P.d (A u) + A (P.d u) + R u
  compact : ∀ k, ∀ δ > (0 : ℝ), ∃ (m : ℕ) (F : S →L[ℂ] (Fin m → ℂ)), ∀ u, ‖J k u‖ ≤ δ * ‖u‖ + ‖F u‖

def IsAdmissible11 : Prop := P.HodgePackageAxioms ∧ ∃ J, P.IsSmoothingFamily J

def IsOrthogonalToRange (X : Module.End ℂ S) (u : Completion S) : Prop := ∀ s : S, ⟪((X s : S) : Completion S), u⟫_ℂ = 0

def harmonicSubspace : Submodule ℂ (Completion S) where
  carrier := {u | IsOrthogonalToRange P.d u ∧ IsOrthogonalToRange P.d' u}
  add_mem' := fun hu hv => ⟨fun s => by rw [inner_add_right, hu.1 s, hv.1 s, add_zero],
    fun s => by rw [inner_add_right, hu.2 s, hv.2 s, add_zero]⟩
  zero_mem' := ⟨fun _ => inner_zero_right _, fun _ => inner_zero_right _⟩
  smul_mem' := fun c _ hu => ⟨fun s => by rw [inner_smul_right, hu.1 s, mul_zero],
    fun s => by rw [inner_smul_right, hu.2 s, mul_zero]⟩

def InClosedGraph (X : Module.End ℂ S) (u a : Completion S) : Prop := ∃ s : ℕ → S,
  Tendsto (fun j => (s j : Completion S)) atTop (𝓝 u) ∧ Tendsto (fun j => ((X (s j) : S) : Completion S)) atTop (𝓝 a)

def IsWeakHarmonic (u : Completion S) : Prop := ∃ s : ℕ → S, Tendsto (fun j => (s j : Completion S)) atTop (𝓝 u) ∧
  ∀ X ∈ [P.delPart, P.halfDifferentialMinusCommutator, P.dMinusAdjoint, P.dPlusAdjoint], Tendsto (fun j => X (s j)) atTop (𝓝 0)

def IsAdaptedBasis2 {r : ℕ} (b : Fin r → Completion S) : Prop := Orthonormal ℂ b ∧ Submodule.span ℂ (Set.range b) = P.harmonicSubspace

def IsAnticommutatorBoundary (X : Module.End ℂ S) (y : S →L[ℂ] S) : Prop := ∃ w : S →L[ℂ] S, toEnd3 y = X * toEnd3 w + toEnd3 w * X

structure IsPackageIso (P₀ : HodgePackage S₀) (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) : Prop where
  n_eq : P.n = P₀.n
  left : ∀ u, e' (e u) = u
  right : ∀ u, e (e' u) = u
  d : ∀ u, e (P.d u) = P₀.d (e u)
  h : ∀ u, e (P.h u) = P₀.h (e u)
  Q : ∀ u v, P₀.Q (e u) (e v) = P.Q u v

end HodgePackage

open HodgePackage

def co {r : ℕ} (b : Fin r → Completion S) (u : Completion S) : Fin r → ℂ := fun i => ⟪b i, u⟫_ℂ
def opMatrix {r₀ r : ℕ} (b₀ : Fin r₀ → Completion S₀) (b : Fin r → Completion S) :
    (S →L[ℂ] S₀) →ₗ[ℂ] Matrix (Fin r₀) (Fin r) ℂ where
  toFun X := Matrix.of fun i j => ⟪b₀ i, X.completion (b j)⟫_ℂ
  map_add' X Y := by
    ext i j
    have : (X + Y).completion (b j) = X.completion (b j) + Y.completion (b j) := by
      induction b j using Completion.induction_on with
      | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
      | ih a => simp [Completion.coe_add]
    simp [this, inner_add_right]
  map_smul' c X := by
    ext i j
    have : (c • X).completion (b j) = c • X.completion (b j) := by
      induction b j using Completion.induction_on with
      | hp => exact isClosed_eq (c • X).completion.continuous (c • X.completion).continuous
      | ih a => simp [Completion.coe_smul]
    simp [this, inner_smul_right]
abbrev selfOpMatrix {r : ℕ} (b : Fin r → Completion S) := opMatrix b b

def conjugateOp (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) (y : S →L[ℂ] S) : S₀ →L[ℂ] S₀ := e ∘L y ∘L e'

def rep {r₀ r : ℕ} (b₀ : Fin r₀ → Completion S₀) (b : Fin r → Completion S) (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S)
    (j : Fin r₀) : Completion S₀ := e.completion (∑ i, opMatrix b b₀ e' i j • b i)

def forallPackages (p : ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (_P : HodgePackage S), Prop) : Prop :=
  ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (P : HodgePackage S), p S P

def KaehlerIdentities : Prop := forallPackages fun _ _ _ P => P.HodgePackageAxioms → TwinDiffOperators P.halfDifferentialMinusCommutator P.dPlusAdjoint P.delPart P.dMinusAdjoint ∧ P.d = P.delPart + P.halfDifferentialMinusCommutator ∧
  P.d' = P.dMinusAdjoint + P.dPlusAdjoint ∧ IsAdjointPair2 (toEnd3 P.σ) (toEnd3 P.σ) ∧ P.σ * P.σ = 1 ∧ P.σ ∈ P.lefschetzSubalgebra ∧ P.h ∈ P.lefschetzSubalgebra ∧
  IsAdEigenvector (toEnd3 P.N) P.delPart 1 ∧ IsAdEigenvector (toEnd3 P.N) P.halfDifferentialMinusCommutator (-1) ∧ IsAdEigenvector (toEnd3 P.h) P.delPart 1 ∧ IsAdEigenvector (toEnd3 P.h) P.halfDifferentialMinusCommutator 1 ∧
  Commute (toEnd3 P.L) P.delPart ∧ Commute (toEnd3 P.L) P.halfDifferentialMinusCommutator ∧
  toEnd3 P.Λ * P.halfDifferentialMinusCommutator - P.halfDifferentialMinusCommutator * toEnd3 P.Λ = -I • P.dMinusAdjoint ∧ toEnd3 P.Λ * P.delPart - P.delPart * toEnd3 P.Λ = I • P.dPlusAdjoint ∧
  (∀ y ∈ P.lefschetzSubalgebra, ∃ y' ∈ P.lefschetzSubalgebra, IsAdjointPair2 (toEnd3 y) (toEnd3 y')) ∧
  ∀ u, ‖(P.d + P.d') u‖ ^ 2 = ‖P.d u‖ ^ 2 + ‖P.d' u‖ ^ 2 ∧ ‖(P.halfDifferentialMinusCommutator + P.dPlusAdjoint) u‖ ^ 2 = ‖P.halfDifferentialMinusCommutator u‖ ^ 2 + ‖P.dPlusAdjoint u‖ ^ 2 ∧
    ‖(P.delPart + P.dMinusAdjoint) u‖ ^ 2 = ‖P.delPart u‖ ^ 2 + ‖P.dMinusAdjoint u‖ ^ 2 ∧
    ‖(P.d + P.d') u‖ ^ 2 = 2 * ‖(P.halfDifferentialMinusCommutator + P.dPlusAdjoint) u‖ ^ 2 ∧ ‖(P.delPart + P.dMinusAdjoint) u‖ = ‖(P.halfDifferentialMinusCommutator + P.dPlusAdjoint) u‖

def WeakStrongClosure : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (X : Module.End ℂ S)
  (J J' : ℕ → S →L[ℂ] S), IsAdjointPair2 X X → (∀ k, IsAdjointPair2 (toEnd3 (J k)) (toEnd3 (J' k))) → (∃ C, ∀ k, ‖J k‖ ≤ C) →
  (∀ s s', Tendsto (fun k => ⟪s', J k s⟫_ℂ) atTop (𝓝 ⟪s', s⟫_ℂ)) → (∀ k, ∃ C, ∀ u, ‖X (J k u)‖ ≤ C * ‖u‖) →
  (∃ C, ∀ k u, ‖X (J k u) - J k (X u)‖ ≤ C * ‖u‖) → ∀ u, IsOrthogonalToRange X u → InClosedGraph X u 0

def HarmonicCharacterization : Prop := forallPackages fun _ _ _ P => P.IsAdmissible11 →
  (∀ u, (u ∈ P.harmonicSubspace ↔ P.IsWeakHarmonic u) ∧ (u ∈ P.harmonicSubspace ↔ IsOrthogonalToRange (P.halfDifferentialMinusCommutator + P.dPlusAdjoint) u) ∧ (u ∈ P.harmonicSubspace ↔ IsOrthogonalToRange (P.delPart + P.dMinusAdjoint) u) ∧
    (u ∈ P.harmonicSubspace ↔ IsOrthogonalToRange (P.d + P.d') u)) ∧ ∀ y ∈ P.lefschetzSubalgebra, ∀ u ∈ P.harmonicSubspace, y.completion u ∈ P.harmonicSubspace

def HarmonicFiniteDim : Prop := forallPackages fun S _ _ P => P.IsAdmissible11 → FiniteDimensional ℂ P.harmonicSubspace ∧
  (∃ b : Fin (Module.finrank ℂ P.harmonicSubspace) → Completion S, P.IsAdaptedBasis2 b) ∧
  ∃ C, ∀ s : S, ∃ k ∈ P.harmonicSubspace, ‖(s : Completion S) - k‖ ≤ C * ‖(P.d + P.d') s‖

def OrthogonalSolvability : Prop := forallPackages fun _ _ _ P => P.IsAdmissible11 → ∀ a ∈ P.harmonicSubspaceᗮ,
  ∀ X ∈ [(P.d, P.d'), (P.delPart, P.dMinusAdjoint), (P.halfDifferentialMinusCommutator, P.dPlusAdjoint)], IsOrthogonalToRange X.2 a → ∃ u ∈ P.harmonicSubspaceᗮ, InClosedGraph X.1 u a

def HarmonicMatrixRep : Prop := forallPackages fun S _ _ P => P.IsAdmissible11 → ∀ (r : ℕ) (b : Fin r → Completion S), P.IsAdaptedBasis2 b →
  r = Module.finrank ℂ P.harmonicSubspace ∧ selfOpMatrix b 1 = 1 ∧
  (∀ y ∈ P.lefschetzSubalgebra, (∀ x, selfOpMatrix b (y * x) = selfOpMatrix b y * selfOpMatrix b x ∧ selfOpMatrix b (x * y) = selfOpMatrix b x * selfOpMatrix b y) ∧
    ∀ u, co b (y.completion u) = selfOpMatrix b y *ᵥ co b u) ∧
  (∀ x x', IsAdjointPair2 (toEnd3 x) (toEnd3 x') → selfOpMatrix b x' = (selfOpMatrix b x)ᴴ) ∧ HasSl2Weights P.n (selfOpMatrix b P.T) ∧ selfOpMatrix b P.σ = alternatingProjectorSum P.n (selfOpMatrix b P.T) ∧
  IsSl2Triple2 (selfOpMatrix b P.L) (selfOpMatrix b P.Λ) (selfOpMatrix b P.h) ∧
  (∀ u, normSq2 (co b u) ≤ ‖u‖ ^ 2 ∧ (u ∈ P.harmonicSubspace → normSq2 (co b u) = ‖u‖ ^ 2) ∧ (co b u = 0 ↔ u ∈ P.harmonicSubspaceᗮ)) ∧
  (∀ x β, normSq2 (selfOpMatrix b x *ᵥ β) ≤ ‖x‖ ^ 2 * normSq2 β) ∧
  (∀ X ∈ [P.d, P.delPart, P.halfDifferentialMinusCommutator], (∀ s : S, co b (X s : S) = 0) ∧ (∀ y, IsAnticommutatorBoundary X y → selfOpMatrix b y = 0) ∧
    ∀ (x : S →L[ℂ] S) (s : S), Commute (toEnd3 x) X → X s = 0 → co b (x s : S) = selfOpMatrix b x *ᵥ co b s) ∧
  ∀ s : S, P.d s = 0 → P.T s = (P.n : ℂ) • s → (s : Completion S) ∈ P.harmonicSubspace

def forallIsoPairs (p : ∀ (S S₀ : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀]
    [InnerProductSpace ℂ S₀] (_P : HodgePackage S) (hSpace2 : HodgePackage S₀) (_e : S →L[ℂ] S₀) (inclusionMap : S₀ →L[ℂ] S) (r r₀ : ℕ)
    (_b : Fin r → Completion S) (vecs : Fin r₀ → Completion S₀), Prop) : Prop :=
  forallPackages fun S _ _ P => forallPackages fun S₀ _ _ P₀ => ∀ e e' r r₀ b b₀, P.IsAdmissible11 → P₀.IsAdmissible11 → P.IsPackageIso P₀ e e' →
    P.IsAdaptedBasis2 b → P₀.IsAdaptedBasis2 b₀ → p S S₀ P P₀ e e' r r₀ b b₀

def FrameChangeLaws : Prop := forallIsoPairs fun S _ _ _ _ _ P P₀ e e' r r₀ b b₀ => r = r₀ ∧ opMatrix b₀ b e * opMatrix b b₀ e' = 1 ∧
  opMatrix b b₀ e' * opMatrix b₀ b e = 1 ∧ (opMatrix b b₀ e')ᴴ * selfOpMatrix b P.σ * opMatrix b b₀ e' = selfOpMatrix b₀ P₀.σ ∧
  (∀ s : S, P.d s = 0 → co b₀ (e s : _) = opMatrix b₀ b e *ᵥ co b s) ∧
  (∀ y i j, (selfOpMatrix b₀ P₀.σ * (opMatrix b₀ b e * selfOpMatrix b y * opMatrix b b₀ e')) i j =
    ⟪rep b₀ b e e' i, (P₀.σ * conjugateOp e e' y).completion (rep b₀ b e e' j)⟫_ℂ) ∧
  (∀ j, (∃ u, InClosedGraph P₀.d u (rep b₀ b e e' j - b₀ j)) ∧
    ∀ y ∈ P.lefschetzSubalgebra, InClosedGraph P₀.d ((conjugateOp e e' y).completion (rep b₀ b e e' j)) 0) ∧
  (IsAnticommutatorBoundary P₀.d (conjugateOp e e' P.L - P₀.L) → opMatrix b₀ b e * selfOpMatrix b P.L * opMatrix b b₀ e' = selfOpMatrix b₀ P₀.L ∧
    opMatrix b₀ b e * selfOpMatrix b P.Λ * opMatrix b b₀ e' = selfOpMatrix b₀ P₀.Λ)

def FrameTransferLaws : Prop := forallIsoPairs fun S _ _ _ _ _ P P₀ e e' _ _ b b₀ => conjugateOp e e' P.N = P₀.N →
  opMatrix b₀ b e * selfOpMatrix b P.N * opMatrix b b₀ e' = selfOpMatrix b₀ P₀.N ∧
  (∀ x, Commute (toEnd3 x) P.halfDifferentialMinusCommutator → opMatrix b₀ b e * selfOpMatrix b x * opMatrix b b₀ e' = selfOpMatrix b₀ (conjugateOp e e' x)) ∧
  (∀ s : S, P.halfDifferentialMinusCommutator s = 0 → co b₀ (e s : _) = opMatrix b₀ b e *ᵥ co b s) ∧
  (IsAnticommutatorBoundary P₀.d (conjugateOp e e' P.L - P₀.L) → opMatrix b b₀ e' = (opMatrix b₀ b e)ᴴ)

structure IsPackageFamily {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] (O : Set B) {S : B → Type}
    [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)] (P : ∀ t, HodgePackage (S t))
    (x x' : ∀ t, B → S t →L[ℂ] S t) (P₀ : HodgePackage S₀) (e : ∀ t, S t →L[ℂ] S₀) (e' : ∀ t, S₀ →L[ℂ] S t) : Prop where
  isOpen : IsOpen O
  baseCond : P₀.IsAdmissible11
  pack : ∀ t ∈ O, (P t).IsAdmissible11
  iso : ∀ t ∈ O, (P t).IsPackageIso P₀ (e t) (e' t)
  cls : ∀ t ∈ O, IsAnticommutatorBoundary P₀.d (conjugateOp (e t) (e' t) (P t).L - P₀.L)
  cont : ContinuousOn (fun t => conjugateOp (e t) (e' t) (P t).σ) O
  wt : ∀ t ∈ O, ∀ v, IsAdEigenvector (P t).N (x t v) (-2)
  adj : ∀ t ∈ O, ∀ v u w, (P t).Q (x t v u) w = (P t).Q u (x' t v w)
  deriv : ∀ s ∈ O, VanishesToFirstOrder (fun t => conjugateOp (e t) (e' t) (P t).N - conjugateOp (e s) (e' s) (P s).N -
    (2 : ℂ) • conjugateOp (e s) (e' s) (x s (t - s) + x' s (t - s))) s

def forallPackageFamilies (p : ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B] (domain3 : Set B) (S : B → Type)
    [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)] (_P : ∀ t, HodgePackage (S t))
    (_x : ∀ t, B → S t →L[ℂ] S t) (S₀ : Type) [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀] (hSpace2 : HodgePackage S₀)
    (_e : ∀ t, S t →L[ℂ] S₀) (inclusionMap : ∀ t, S₀ →L[ℂ] S t) (r : ℕ) (_b : ∀ t, Fin r → Completion (S t))
    (vecs : Fin r → Completion S₀), Prop) : Prop :=
  forallBases fun B _ _ _ => forallPackages fun S₀ _ _ P₀ => ∀ (O : Set B) (S : B → Type) [∀ t, NormedAddCommGroup (S t)]
    [∀ t, InnerProductSpace ℂ (S t)] (P : ∀ t, HodgePackage (S t)) (x x' : ∀ t, B → S t →L[ℂ] S t) e e' r b b₀,
    IsPackageFamily O P x x' P₀ e e' → (∀ t ∈ O, (P t).IsAdaptedBasis2 (b t)) → P₀.IsAdaptedBasis2 b₀ → p B O S P x S₀ P₀ e e' r b b₀

def TransportedBasisContinuous : Prop := forallPackageFamilies fun _ _ _ _ O _ _ _ _ _ _ _ _ _ e e' _ b b₀ =>
  ∀ j, ContinuousOn (fun t => rep b₀ (b t) (e t) (e' t) j) O

def FrameMatrixContinuity : Prop := forallPackageFamilies fun B _ _ _ O _ _ _ P x _ _ _ P₀ e e' r b b₀ =>
  ∀ θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ, (∀ t ∈ O, ∀ v, θ t v = selfOpMatrix (b t) (x t v)) →
    (∀ s ∈ O, ∃ C, ∀ v, ‖x s v‖ ≤ C * ‖v‖) →
    ConjugatedSl2VariationDatum matrixIsLittleO P₀.n O (fun t => selfOpMatrix (b t) (P t).T) θ (fun t => opMatrix b₀ (b t) (e t)) fun t => opMatrix (b t) b₀ (e' t)

end ProjectiveVarieties2.OperatorModel
