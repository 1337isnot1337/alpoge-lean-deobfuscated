/- Reading edition
Defines polynomial size, complex operator models with differential and multiplication
operators, matrix representations on finite-rank projections, and the algebraic, analytic,
spectral, and perturbation specifications culminating in commuting nilpotent form matrix
representations.
-/

import P.Hypersurfaces.S.SmoothFormMetricStructures
import P.Hypersurfaces.L.LadderOperatorsAndPerturbationBounds

noncomputable section

open MvPolynomial Filter Topology MeasureTheory Matrix
open scoped InnerProductSpace

namespace SmoothHypersurfaces2.OperatorModel

variable {n : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

def size (F : ComplexPolynomial n) : ℝ := ∑ α ∈ F.support, ‖F.coeff α‖

def GradientVanishesOnlyAtZero (F : ComplexPolynomial n) : Prop := ∀ x : Fin n → ℂ, (∀ i, eval x (pderiv i F) = 0) → x = 0

def FoundationalBounds : Prop := ∀ n d : ℕ, (∀ (F G : ComplexPolynomial n) (a : ℂ) α, ‖F.coeff α‖ ≤ size F ∧ size (F + G) ≤ size F + size G ∧
    size (a • F) = ‖a‖ * size F) ∧
  (∃ s : Finset (Fin n →₀ ℕ), (∀ α ∈ s, (monomial α (1 : ℂ)).IsHomogeneous d) ∧ ∀ F : ComplexPolynomial n, F.IsHomogeneous d →
    F = ∑ α ∈ s, F.coeff α • monomial α (1 : ℂ) ∧ size F = ∑ α ∈ s, ‖F.coeff α‖) ∧
  (∀ (T : Type) (l : Filter T) (Φ : T → ComplexPolynomial n) (F : ComplexPolynomial n), F.IsHomogeneous d → (∀ᶠ t in l, (Φ t).IsHomogeneous d) →
    (FormTendsto d l Φ F ↔ Tendsto (fun t => size (Φ t - F)) l (𝓝 0))) ∧
  ∀ (Φ : ℂ → ComplexPolynomial n) (t₀ : ℂ), IsAnalyticGerm d Φ t₀ → FormTendsto d (𝓝 t₀) Φ (Φ t₀) ∧ (∃ η : ℂ → ComplexPolynomial n, IsAnalyticGerm d η t₀ ∧
    ∀ᶠ t in 𝓝 t₀, HasCoeffDerivAt Φ (η t) t) ∧ ∀ η, HasCoeffDerivAt Φ η t₀ → η.IsHomogeneous d ∧
      ∃ C : ℝ, ∀ᶠ t in 𝓝 t₀, size (Φ t - Φ t₀ - (t - t₀) • η) ≤ C * ‖t - t₀‖ ^ 2

def MultilinearFormRegularity : Prop := ∀ (n d : ℕ) (B₀ : ComplexPolynomial n →ₗ[ℂ] ℂ) (B₁ : ComplexPolynomial n →ₗ[ℂ] ComplexPolynomial n →ₗ[ℂ] ℂ)
  (B₂ : ComplexPolynomial n →ₗ[ℂ] ComplexPolynomial n →ₗ[ℂ] ComplexPolynomial n →ₗ[ℂ] ℂ), (∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ξ : ComplexPolynomial n, ζ.IsHomogeneous d → ξ.IsHomogeneous d →
    ‖B₀ ξ‖ ≤ C * size ξ ∧ ‖B₁ ζ ξ‖ ≤ C * size ζ * size ξ ∧ ‖B₂ ζ ζ ξ‖ ≤ C * size ζ ^ 2 * size ξ) ∧
  ∀ (ζ ξ : ℂ → ComplexPolynomial n) (t₀ : ℂ), IsAnalyticGerm d ζ t₀ → IsAnalyticGerm d ξ t₀ →
    AnalyticAt ℂ (fun t => B₀ (ξ t) + B₁ (ζ t) (ξ t) + B₂ (ζ t) (ζ t) (ξ t)) t₀

def SmoothnessJacobianCriterion : Prop := ∀ (n d : ℕ) (F : ComplexPolynomial n), 1 ≤ d → F.IsHomogeneous d → (IsSmoothForm2 F ↔ GradientVanishesOnlyAtZero F) ∧
  (GradientVanishesOnlyAtZero F → ∀ i, ∃ N : ℕ, (X i : ComplexPolynomial n) ^ N ∈ Ideal.span (Set.range fun j => pderiv j F))

def SmoothFormPerturbationBound : Prop := ∀ (n d : ℕ) (F : ComplexPolynomial n), 1 ≤ d → IsForm2 d F → ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ ζ : ComplexPolynomial n,
  ζ.IsHomogeneous d → size ζ < δ → IsForm2 d (F + ζ) ∧
    ∀ x : Fin n → ℂ, ε * ‖x‖ ^ (d - 1) * ‖x‖ ≤ ‖fun i => eval x (pderiv i (F + ζ))‖ * ‖x‖

def SmoothFormConnectedness : Prop := ∀ (n d : ℕ) (r : ComplexPolynomial n → ℕ), 1 ≤ d → (∀ F, IsForm2 d F → ∃ δ > (0 : ℝ), ∀ ζ : ComplexPolynomial n,
  ζ.IsHomogeneous d → size ζ < δ → r (F + ζ) = r F) → ∀ F G, IsForm2 d F → IsForm2 d G → r F = r G

def SubstAlgebraLaws : Prop := ∀ (A : Type) [CommRing A] (n d : ℕ) (g g' : Matrix (Fin n) (Fin n) A)
  (F : MvPolynomial (Fin n) A), subst 1 F = F ∧ subst g (subst g' F) = subst (g' * g) F ∧
  (F.IsHomogeneous d → (subst g F).IsHomogeneous d) ∧ (IsUnit g → IsSmoothForm2 F → IsSmoothForm2 (subst g F)) ∧
  (∀ j, pderiv j (subst g F) = ∑ i, g i j • subst g (pderiv i F)) ∧ (∀ x, eval x (subst g F) = eval (g *ᵥ x) F) ∧
  ∀ (B : Type) [CommRing B] (φ : A →+* B), map φ (subst g F) = subst (g.map φ) (map φ F)

def SubstAnalyticLaws : Prop := ∀ n d : ℕ, (∀ (g : ℂ → Matrix (Fin n) (Fin n) ℂ) (Φ : ℂ → ComplexPolynomial n) (t₀ : ℂ),
    (∀ i j, AnalyticAt ℂ (fun t => g t i j) t₀) → IsAnalyticGerm d Φ t₀ → IsAnalyticGerm d (fun t => subst (g t) (Φ t)) t₀) ∧
  (∀ (T : Type) (l : Filter T) (g : T → Matrix (Fin n) (Fin n) ℂ) (g₀ : Matrix (Fin n) (Fin n) ℂ) (Φ : T → ComplexPolynomial n)
    (F : ComplexPolynomial n), Tendsto g l (𝓝 g₀) → FormTendsto d l Φ F → FormTendsto d l (fun t => subst (g t) (Φ t)) (subst g₀ F)) ∧
  ∀ (g Y : Matrix (Fin n) (Fin n) ℂ) (Φ : ℂ → ComplexPolynomial n) (η : ComplexPolynomial n) (t₀ : ℂ), IsAnalyticGerm d Φ t₀ → HasCoeffDerivAt Φ η t₀ →
    HasCoeffDerivAt (fun t => subst g (Φ t)) (subst g η) t₀ ∧
    HasCoeffDerivAt (fun t => subst (1 + (t - t₀) • Y) (Φ t)) (η + ∑ i, ∑ j, Y i j • (X j * pderiv i (Φ t₀))) t₀

def LowerDegreeGradientBound : Prop := ∀ (n d : ℕ) (F g : ComplexPolynomial n), 2 ≤ d → IsForm2 d F → g.totalDegree ≤ d - 1 →
  ∃ C ≥ (0 : ℝ), ∀ x, ‖eval x g‖ ^ 2 ≤ C * ∑ i, ‖eval x (pderiv i F)‖ ^ 2 + C

def CommutingPolynomialEvaluation2 : Prop := ∀ (σ R : Type) [Ring R] [Algebra ℂ R] (z : σ → R), (∀ i j, Commute (z i) (z j)) →
  ∃ φ : MvPolynomial σ ℂ →ₐ[ℂ] R, ∀ i, φ (X i) = z i

variable (n S) in
structure SectionHilbertModel where
  (c c' e e' : Fin n ⊕ Fin n → Module.End ℂ S)
  π : ℕ → Module.End ℂ S
  m : ComplexPolynomial n →ₐ[ℂ] Module.End ℂ S
  m' : ComplexPolynomial n → Module.End ℂ S
  w : S
  l : S →ₗ[ℂ] ℂ
  alg : LadderCutoffAlgebra c c' π
  top : LadderCutoffTopology c c' π
  cValid : LadderCompactness2 c
  isActiveSlot : AnticommLadderAlgebra e e'
  eCommute : ∀ i j, Commute (e i) (c j) ∧ Commute (e i) (c' j) ∧ Commute (e' i) (c j) ∧ Commute (e' i) (c' j)
  mapX : ∀ i, m (X i) = c' (.inl i) + c (.inr i)
  mAdjoint : ∀ g, IsAdjointPair2 (m g) (m' g)
  cVacuum : ∀ i, c i w = 0
  e_w : ∀ i, e (.inr i) w = 0
  evalW : l w = 1
  evalELeft : ∀ i u, l (e (.inl i) u) = 0
  evalCRight : ∀ i u, l (c (.inr i) u) = l (c' (.inl i) u)

namespace SectionHilbertModel
variable (M : SectionHilbertModel n S)

def p (i : Fin n) : Module.End ℂ S := (1 / 2 : ℂ) • (M.c (.inl i) - M.c' (.inr i))
def p' (i : Fin n) : Module.End ℂ S := (1 / 2 : ℂ) • (M.c' (.inl i) - M.c (.inr i))
def A (ζ : ComplexPolynomial n) : Module.End ℂ S := ∑ i, M.e (.inl i) * M.m (pderiv i ζ)
def A' (ζ : ComplexPolynomial n) : Module.End ℂ S := ∑ i, M.e' (.inl i) * M.m' (pderiv i ζ)
def D (F : ComplexPolynomial n) : Module.End ℂ S := M.A F - ∑ i, M.e (.inr i) * M.p' i
def D' (F : ComplexPolynomial n) : Module.End ℂ S := M.A' F - ∑ i, M.e' (.inr i) * M.p i
def P (F : ComplexPolynomial n) : Module.End ℂ S := ∑ i, M.e (.inl i) * M.p i + ∑ i, M.e (.inr i) * M.m' (pderiv i F)
def P' (F : ComplexPolynomial n) : Module.End ℂ S := ∑ i, M.e' (.inl i) * M.p' i + ∑ i, M.e' (.inr i) * M.m (pderiv i F)

structure ModelOperatorIdentities : Prop where
  adjointsP : ∀ i, IsAdjointPair2 (M.p i) (M.p' i)
  add' : ∀ g h, M.m' (g + h) = M.m' g + M.m' h
  mConjSmul : ∀ (a : ℂ) g, M.m' (a • g) = starRingEnd ℂ a • M.m' g
  mul' : ∀ g h, M.m' (g * h) = M.m' g * M.m' h
  one' : M.m' 1 = 1
  X' : ∀ i, M.m' (X i) = M.c (.inl i) + M.c' (.inr i)
  mm : ∀ g h, Commute (M.m g) (M.m h) ∧ Commute (M.m g) (M.m' h) ∧ Commute (M.m' g) (M.m' h)
  cm : ∀ i g, M.c (.inl i) * M.m g - M.m g * M.c (.inl i) = M.m (pderiv i g) ∧ Commute (M.c (.inr i)) (M.m g) ∧
    Commute (M.c' (.inl i)) (M.m g) ∧ M.m g * M.c' (.inr i) - M.c' (.inr i) * M.m g = M.m (pderiv i g)
  cCommutator : ∀ i g, M.c (.inr i) * M.m' g - M.m' g * M.c (.inr i) = M.m' (pderiv i g) ∧ Commute (M.c (.inl i)) (M.m' g) ∧
    Commute (M.c' (.inr i)) (M.m' g) ∧ M.m' g * M.c' (.inl i) - M.c' (.inl i) * M.m' g = M.m' (pderiv i g)
  pm : ∀ i g, M.p i * M.m g - M.m g * M.p i = M.m (pderiv i g) ∧ Commute (M.p' i) (M.m g) ∧
    Commute (M.p i) (M.m' g) ∧ M.m' g * M.p' i - M.p' i * M.m' g = M.m' (pderiv i g)
  pp : ∀ i j, Commute (M.p i) (M.p j) ∧ Commute (M.p i) (M.p' j) ∧ Commute (M.p' i) (M.p' j)
  em : ∀ s g, Commute (M.e s) (M.m g) ∧ Commute (M.e s) (M.m' g) ∧ Commute (M.e' s) (M.m g) ∧ Commute (M.e' s) (M.m' g)
  ep_commute : ∀ s i, Commute (M.e s) (M.p i) ∧ Commute (M.e s) (M.p' i) ∧ Commute (M.e' s) (M.p i) ∧ Commute (M.e' s) (M.p' i)
  enorm : ∀ s u, ‖M.e s u‖ ≤ ‖u‖ ∧ ‖M.e' s u‖ ≤ ‖u‖
  mNormEq : ∀ g u, ‖M.m' g u‖ = ‖M.m g u‖
  pNormEq : ∀ i u, ‖M.p' i u‖ = ‖M.p i u‖

def HasGraphNormBounds (d : ℕ) (F : ComplexPolynomial n) : Prop :=
  (∀ g : ComplexPolynomial n, g.totalDegree ≤ d - 1 → ∃ C, ∀ u, ‖M.m g u‖ ≤ C * graphNorm (M.D F) (M.D' F) u) ∧
    ∀ i, ∃ C, ∀ u, ‖M.p i u‖ ≤ C * graphNorm (M.D F) (M.D' F) u

end SectionHilbertModel

def ForAllModels (Q : ∀ (n : ℕ) (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S], SectionHilbertModel n S → Prop) : Prop :=
  ∀ (n : ℕ) (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (M : SectionHilbertModel n S), Q n S M

def ModelsExist2 : Prop := ∀ n : ℕ, ∃ (S : Type) (_ : NormedAddCommGroup S) (_ : InnerProductSpace ℂ S),
  Nonempty (SectionHilbertModel n S)

def SmoothnessLaws : Prop := ForAllModels fun _ _ _ _ M => M.ModelOperatorIdentities

def LaplacianIdentity : Prop := ForAllModels fun n _ _ _ M => ∀ F : ComplexPolynomial n, ∀ L, L = ∑ i, M.p' i * M.p i +
    ∑ i, M.m' (pderiv i F) * M.m (pderiv i F) + ∑ i, ∑ j, (M.e (.inl i) * M.e' (.inr j) * M.m (pderiv i (pderiv j F)) +
      M.e (.inr i) * M.e' (.inl j) * M.m' (pderiv i (pderiv j F))) →
  M.D F * M.D' F + M.D' F * M.D F = L ∧ M.P F * M.P' F + M.P' F * M.P F = L

def ModelTwinDiffOperators : Prop := ForAllModels fun n _ _ _ M => ∀ F : ComplexPolynomial n, TwinDiffOperators (M.D F) (M.D' F) (M.P F) (M.P' F)

def OperatorPerturbationIdentities : Prop := ForAllModels fun n _ _ _ M => ∀ F ζ : ComplexPolynomial n,
  NilpotentCommutatorRelations (M.D F) (M.D' F) (M.P F) (M.P' F) (M.m ζ) (M.m' ζ) (M.A ζ) (M.A' ζ) ∧ M.D (F + ζ) = M.D F + M.A ζ ∧
    M.D' (F + ζ) = M.D' F + M.A' ζ ∧ (∀ i, M.m (pderiv i F) = M.D F * M.e' (.inl i) + M.e' (.inl i) * M.D F) ∧
      ∀ u, M.l (M.D F u) = 0

def ExistsComplexFactorialMomentMeasure : Prop := ∀ n : ℕ, ∃ μ : Measure (Fin n → ℂ), ∀ α β : Fin n → ℕ,
  Integrable (fun x => ∏ i, (x i ^ α i * starRingEnd ℂ (x i) ^ β i)) μ ∧
    ∫ x, ∏ i, (x i ^ α i * starRingEnd ℂ (x i) ^ β i) ∂μ = if α = β then ∏ i, ((α i).factorial : ℂ) else 0

def MonomialVacuumInnerProd : Prop := ForAllModels fun n _ _ _ M => ∀ (α β : Fin n →₀ ℕ) u v, (∀ i, M.c i u = 0) → (∀ i, M.c i v = 0) →
  ⟪M.m (monomial β 1) v, M.m (monomial α 1) u⟫_ℂ = (if α = β then ∏ i, ((α i).factorial : ℂ) else 0) * ⟪v, u⟫_ℂ

def PolynomialProjectionApproximation : Prop := ForAllModels fun n S _ _ M => (∀ k u, ∃ (s : ℕ) (g h : Fin s → ComplexPolynomial n) (v : Fin s → S),
  (∀ a i, M.c i (v a) = 0) ∧ M.π k u = ∑ a, M.m (g a) (M.m' (h a) (v a))) ∧
    ∀ (g : ComplexPolynomial n) u, Tendsto (fun k => M.m g (M.π k u)) atTop (𝓝 (M.m g u))

def PointwiseToOperatorBound : Prop := ForAllModels fun n _ _ _ M => ∀ (g : ComplexPolynomial n) (h : Fin n → ComplexPolynomial n) (a b : ℝ),
  (∀ x, ‖eval x g‖ ^ 2 ≤ a * ∑ i, ‖eval x (h i)‖ ^ 2 + b) → ∀ u, ‖M.m g u‖ ^ 2 ≤ a * ∑ i, ‖M.m (h i) u‖ ^ 2 + b * ‖u‖ ^ 2

def Applications4 : Prop := ForAllModels fun n _ _ _ M => ∀ (d : ℕ) (F : ComplexPolynomial n), 2 ≤ d → IsForm2 d F → M.HasGraphNormBounds d F

def HomogeneousOperatorBounds : Prop := ForAllModels fun n _ _ _ M => ∀ (d : ℕ) (F : ComplexPolynomial n), 2 ≤ d → M.HasGraphNormBounds d F → ∃ C > (0 : ℝ),
  ∀ ζ : ComplexPolynomial n, ζ.IsHomogeneous d → ∀ u v, ‖M.A ζ u‖ ≤ C * size ζ * graphNorm (M.D F) (M.D' F) u ∧
    ‖M.A' ζ u‖ ≤ C * size ζ * graphNorm (M.D F) (M.D' F) u ∧
      ‖⟪v, M.m ζ u⟫_ℂ‖ ≤ C * size ζ * graphNorm (M.D F) (M.D' F) v * graphNorm (M.D F) (M.D' F) u

def ModelHarmonicSplitExists : Prop := ForAllModels fun n S _ _ M => ∀ (d : ℕ) (F : ComplexPolynomial n), 2 ≤ d → F.IsHomogeneous d → M.HasGraphNormBounds d F →
  ∃ h : HodgeData S, h.D = M.D F ∧ h.D' = M.D' F

def OffTangentKernelVector : Prop := ForAllModels fun n S _ _ M => ∀ (d : ℕ) (F ξ : ComplexPolynomial n) (φ : ComplexPolynomial n →ₐ[ℂ] Module.End ℂ S), 1 ≤ d →
  (∀ i, φ (X i) = (2 : ℂ) • M.c (.inr i)) → F.IsHomogeneous d → ξ.IsHomogeneous d → ξ ∉ tangent2 F →
    ∃ q, (∀ i, M.e (.inr i) q = 0 ∧ φ (pderiv i F) q = 0) ∧ φ ξ q = M.w

def NonTangentKernelSeparation : Prop := ForAllModels fun n _ _ _ M => ∀ (d : ℕ) (F ξ : ComplexPolynomial n), 1 ≤ d → F.IsHomogeneous d → ξ.IsHomogeneous d →
  ξ ∉ tangent2 F → ∃ u, M.D F u = 0 ∧ M.l (M.m ξ u) = 1

def IsAdaptedBasis2 {r : ℕ} (h : HodgeData S) (b : Fin r → S) : Prop :=
  Orthonormal ℂ b ∧ ∀ u, h.H u = ∑ i, ⟪b i, u⟫_ℂ • b i

def matrixOfInnerProducts {r : ℕ} (b : Fin r → S) (Y : Module.End ℂ S) : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j => ⟪b i, Y (b j)⟫_ℂ

def normSq2 {r : ℕ} (v : Fin r → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

def IsApproximateDualMatrixPair {r : ℕ} (T U V : Matrix (Fin r) (Fin r) ℂ) (ε : ℝ) : Prop := Vᴴ * U = 1 ∧
  (∀ β, normSq2 (U *ᵥ β) ≤ normSq2 β + normSq2 (Tᴴ *ᵥ β) - normSq2 (T *ᵥ β) + ε * normSq2 β) ∧
    ∀ β, normSq2 (V *ᵥ β) ≤ normSq2 β + normSq2 (T *ᵥ β) - normSq2 (Tᴴ *ᵥ β) + ε * normSq2 β

def MultiplicationOperatorModel : Prop := ForAllModels fun n S _ _ M => ∀ (d r : ℕ) (F : ComplexPolynomial n) (h : HodgeData S) (b : Fin r → S), 1 ≤ d → IsForm2 d F →
  h.D = M.D F → IsAdaptedBasis2 h b → (∀ ξ η, Commute (matrixOfInnerProducts b (M.m ξ)) (matrixOfInnerProducts b (M.m η))) ∧
    ∀ ξ : ComplexPolynomial n, ξ.IsHomogeneous d → IsNilpotent (matrixOfInnerProducts b (M.m ξ)) ∧ (matrixOfInnerProducts b (M.m ξ) = 0 ↔ ξ ∈ tangent2 F)

def Frames2 : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S],
  (∀ (h : HodgeData S) (r : ℕ), Module.finrank ℂ (LinearMap.range h.H) = r → ∃ b : Fin r → S, IsAdaptedBasis2 h b) ∧
  ∀ (h h₁ : HodgeData S) (P P' x x' A A' : Module.End ℂ S) (δ : ℝ), SmallDiffPerturbation h h₁ P P' x x' A A' δ →
    Module.finrank ℂ (LinearMap.range h₁.H) = Module.finrank ℂ (LinearMap.range h.H) ∧
    ∀ (r : ℕ) (b b₁ : Fin r → S), IsAdaptedBasis2 h b → IsAdaptedBasis2 h₁ b₁ → ∃ U V, IsApproximateDualMatrixPair (matrixOfInnerProducts b x) U V (20 * δ ^ 3) ∧
      ∀ (y : Module.End ℂ S) (c : ℝ), Commute y h₁.D → (∀ u v, ‖⟪v, y u⟫_ℂ‖ ≤ c * graphNorm h.D h.D' v * graphNorm h.D h.D' u) →
        ∀ i j, ‖(Vᴴ * matrixOfInnerProducts b₁ y * U - matrixOfInnerProducts b (iteratedCorrection (h.D' * h.G) A y)) i j‖ ≤ 20 * c * δ ^ 3

structure FormMatrixRepresentation (d r : ℕ) (θ : ComplexPolynomial n → ComplexPolynomial n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) : Prop where
  comm : ∀ F ξ η, IsForm2 d F → Commute (θ F ξ) (θ F η)
  nil : ∀ F ξ, IsForm2 d F → ξ.IsHomogeneous d → IsNilpotent (θ F ξ)
  ker : ∀ F ξ, IsForm2 d F → ξ.IsHomogeneous d → (θ F ξ = 0 ↔ ξ ∈ tangent2 F)
  frame : ∀ F, IsForm2 d F → ∃ (B₁ : ComplexPolynomial n →ₗ[ℂ] ComplexPolynomial n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ)
    (B₂ : ComplexPolynomial n →ₗ[ℂ] ComplexPolynomial n →ₗ[ℂ] ComplexPolynomial n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (C δ : ℝ), 0 ≤ C ∧ 0 < δ ∧
    ∀ ζ : ComplexPolynomial n, ζ.IsHomogeneous d → size ζ < δ → ∃ U V, IsApproximateDualMatrixPair (θ F ζ) U V (C * size ζ ^ 3) ∧
      ∀ ξ : ComplexPolynomial n, ξ.IsHomogeneous d → ∀ i j,
        ‖(Vᴴ * θ (F + ζ) ξ * U - (θ F ξ + B₁ ζ ξ + B₂ ζ ζ ξ)) i j‖ ≤ C * size ζ ^ 3 * size ξ

def FormMatrixRepExists : Prop := ∀ n d : ℕ, 2 ≤ d → ∃ (r : ℕ) (θ : ComplexPolynomial n → ComplexPolynomial n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ), FormMatrixRepresentation d r θ

end SmoothHypersurfaces2.OperatorModel
