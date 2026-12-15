import RationalAbc.CenteredLimit
import RationalAbc.LocalEstimate.DiagonalLimit
import RationalAbc.LocalEstimate.NoiseUltralimit

/-!
# Atomless prime-field filtrations in a larger space

A finite perturbation can leave atoms. The common displacement bound
and bounded approximants control the tails of the new filtrations.
Their laws are convolutions with symmetric noise. For each n the noise
eventually assigns mass at most 2⁻ⁿ to every interval of a suitable
positive width. This bounds every singleton mass in the ultralimit
by 2⁻ⁿ. Opposition, cancellation and the error bound survive as well.

We restrict each family to the prime-field directions. Interpolation
only uses the three reference values here. The remaining inputs are
finite perturbations and compatibility of interpolation with limits.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Function Filter MeasureTheory
open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open ValuedSpace LatticeFiltration FiltrationLimits
open scoped NNReal ENNReal Measure

noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.AtomRemoval

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
  {Y : ValuedSpace.{0} K → Type} [∀ M, MetricSpace (Y M)] [∀ M, MetricCone (Y M)]
  (J : ∀ M : ValuedSpace.{0} K, ProjectiveInterpolation K M.UnitFiltration (Y M))
  (e : OnePoint (ZMod p) ↪ OnePoint K)
  {M : ValuedSpace.{0} K} (D : OnePoint (ZMod p) → M.UnitFiltration)

-- Project 11 · P.M70192 · lines 80–91, restricted to prime-field directions
structure Perturbation (r : ℝ) (ν : Measure ℝ) where
  N : ValuedSpace.{0} K
  mass : N.totalValue = 1
  φ : M.toSubmoduleModel.Hom N.toSubmoduleModel
  length : ∀ A : M.Sub Unit, subspaceLength (M := N) (φ.app Unit A) = subspaceLength A
  T : OnePoint (ZMod p) → N.UnitFiltration
  opposite : ∀ s t, s ≠ t → IsOpposite (T s) (T t)
  fixed : (J N).ThreeNodeFixed e T
  cancel : ∀ s t y, s ≠ t → CancelsOnSteps (D s) (D t) y →
    CancelsOnSteps (T s) (T t) (mapUnitFiltration φ length y)
  close : ∀ s, dist (T s) (mapUnitFiltration φ length (D s)) ≤ r
  tail : ∀ s (A : ℝ≥0), ∃ y, BoundedLevels y (A + r) ∧
    dist (T s) y ≤ dist (D s) ((D s).truncate A)
  law : ∀ s, (T s).distribution = (D s).distribution ∗ ν

-- Project 11 · P.M83911 · lines 105–108, specialized to hyperfilter ℕ
def CommutesWithLimits : Prop :=
  ∀ {B : ℕ → ValuedSpace.{0} K} {N : ValuedSpace.{0} K}
    (U : ValuedSpace.Ultraproduct (hyperfilter ℕ) B N),
    (∀ i, (B i).totalValue ≤ 1) →
    ∀ (F : Finset (OnePoint K)) (z : OnePoint K → ∀ i, (B i).UnitFiltration),
      (∀ v ∈ F, UniformTails (hyperfilter ℕ) (z v)) →
      ∀ s, (J N).interpolate F (fun v => (U.lattice Unit).ultralimit (z v)) s =
        (U.lattice Unit).ultralimit fun i => (J (B i)).interpolate F (fun v => z v i) s

-- Project 11 · P.M68785 · lines 53–87 and P.M57972 · lines 16–30
theorem atomless_extension (limit : CommutesWithLimits J) (mass : M.totalValue = 1)
    (supply : ∀ i₀ n, Nonempty (Perturbation J e D
      (noiseScale p i₀ 0 - noiseScale p i₀ n) (noise (noiseScale p i₀) n)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ValuedSpace.{0} K) (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
      (hφ : ∀ A : M.Sub Unit, subspaceLength (M := N) (φ.app Unit A) = subspaceLength A)
      (T : OnePoint (ZMod p) → N.UnitFiltration),
      (∀ s t, s ≠ t → IsOpposite (T s) (T t)) ∧ (J N).ThreeNodeFixed e T ∧
      (∀ s a, (T s).distribution {a} = 0) ∧
      (∀ s, dist (T s) (mapUnitFiltration φ hφ (D s)) ≤ ε) ∧
      ∀ y ∈ tripleBackground D, mapUnitFiltration φ hφ y ∈ tripleBackground T := by
  classical
  obtain ⟨i₀, small⟩ := small_displacements p hε
  let S := fun i => (supply i₀ i).some
  have bound : ∀ i, (S i).N.totalValue ≤ 1 := fun i => (S i).mass.le
  obtain ⟨N, ⟨U⟩⟩ := exists_ultraproduct (hyperfilter ℕ) (fun i => (S i).N) 1 bound
  let V := U.lattice Unit
  let φ := fun i => (S i).φ
  have h := fun i => (S i).length
  have H := U.length_diagonalHom φ Unit (.of_forall h)
  have tails : ∀ s, UniformTails (hyperfilter ℕ) (fun i => (S i).T s) :=
    fun s => tails_of_approximation (D s) (ρ := ⟨ε, hε.le⟩) small (fun i => (S i).tail s)
  have image := ValuedSpace.Ultraproduct.tails_diagonal (𝒰 := hyperfilter ℕ) φ h
  have diag := U.diagonal_filtration φ h
  refine ⟨N, U.diagonalHom φ, H, fun s => V.ultralimit fun i => (S i).T s,
    fun s t ne => opposite_limit V (tails s) (tails t) fun i => (S i).opposite s t ne,
    ?_, ?_, ?_, ?_⟩
  · intro s
    let F : Finset (OnePoint (ZMod p)) :=
      {((0 : ZMod p) : OnePoint _), ((1 : ZMod p) : OnePoint _), OnePoint.infty}
    exact (limit U bound (F.map e) (fun v i => (S i).T (invFun e v))
      (fun v _ => tails _) (e s)).trans (congrArg V.ultralimit (funext fun i => (S i).fixed s))
  · intro s a
    have : IsProbabilityMeasure (D s).distribution :=
      isProbabilityMeasure_iff_real.2 ((distribution_univ _).trans mass)
    exact atomless_prime_noise p i₀ V (tails s) (fun i => (S i).law s) a
  · intro s
    rw [diag]
    exact le_of_tendsto' (V.tendsto_dist (tails s) (image _))
      fun i => ((S i).close s).trans (small i)
  · intro y hy
    rw [diag]
    have pair (s t) (ne : s ≠ t) (c : CancelsOnSteps (D s) (D t) y) :=
      cancel_limit V (tails s) (tails t) (image y)
        (fun i => (S i).opposite s t ne) (fun i => (S i).cancel s t y ne c)
    exact ⟨pair _ _ (by simp) hy.1, pair _ _ (by simp) hy.2.1, pair _ _ (by simp) hy.2.2⟩

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.AtomRemoval
