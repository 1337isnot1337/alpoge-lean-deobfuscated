import RationalAbc.LocalEstimate.DoubleDirections
import RationalAbc.LocalEstimate.InterpolationUltralimit
import RationalAbc.LocalEstimate.LineInterpolation
import RationalAbc.LocalEstimate.JetHomomorphisms
import RationalAbc.LocalEstimate.FinitePerturbation
import RationalAbc.LocalEstimate.AtomTransfer

/-!
# Fixedness after adding a two-point perturbation

The bounded weight theorem splits a family of repeated subspaces
plus a multiple of the graph direction into two parts. Apply the
same theorem to the zero background. The selected graph term then
equals the interpolation of the graph perturbation alone, so we can
use the three-node identities for the two summands separately.

This proves the fixedness needed at P.M70192:62–69. It is an
alternative to transferring arbitrary independent systems. Only a
single doubled model and a repeated background are involved here.
-/

open Function RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open ValuedSpace LatticeFiltration
open scoped NNReal
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.AtomRemoval

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

omit [Field K] in
open Classical in
private theorem fixed_box {Z Y : Type} [MetricSpace Z] [MetricCone Z] [HadamardSpace Z]
    [MetricSpace Y] [MetricCone Y] {I : ProjectiveInterpolation K Z Y}
    {e : OnePoint (ZMod p) ↪ OnePoint K} {L : OnePoint K → Z} {B : Set Z}
    {T : OnePoint (ZMod p) → Z} {c : ℝ≥0}
    (law : I.TransferLaw e L B) (zero : (0 : Z) ∈ B) (background : ∀ s, T s ∈ B)
    (fixed : I.ThreeNodeFixed e T) (shift : I.ThreeNodeFixed e (fun s => c • L (e s))) :
    I.ThreeNodeFixed e (fun s => T s ⊞₂ c • L (e s)) := by
  intro s
  let N : Finset (OnePoint (ZMod p)) :=
    {((0 : ZMod p) : OnePoint _), ((1 : ZMod p) : OnePoint _), OnePoint.infty}
  let ω : OnePoint (ZMod p) → ℝ≥0 := fun _ => c
  let w : OnePoint K → ℝ≥0 := fun _ => c
  let y := fun v => T (invFun e v)
  have vanish : I.interpolate (N.map e) (fun _ => 0) (e s) = 0 := by
    apply coneNorm_eq_zero.mp
    exact le_antisymm (by simpa using I.norm_le (N.map e) (fun _ => 0) (e s))
      (coneNorm_nonneg _)
  have pure := law.fibre N (fun _ => 0) (fun _ _ => zero) ω w (fun _ _ => rfl) s
  simp only [vanish, box_zero] at pure
  have recover : I.interpolate (N.map e) (fun v => w v • L v) (e s) = c • L (e s) := by
    refine (I.interpolate_congr _ _ (fun v => c • L (e (invFun e v))) _ ?_).trans (shift s)
    intro v hv
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.1 hv
    change c • L (e u) = _
    rw [leftInverse_invFun e.injective u]
  refine (I.interpolate_congr _ _ (fun v => w v • L v ⊞₂ y v) _ ?_).trans ?_
  · intro v hv
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.1 hv
    unfold y w
    rw [leftInverse_invFun e.injective u, box_comm]
  · rw [law.fibre N y (fun _ _ => background _) ω w (fun _ _ => rfl) s, ← pure, recover]
    exact (congrArg (fun t => c • L (e s) ⊞₂ t) (fixed s)).trans (box_comm _ _)

namespace DoubleModel
variable [IsAlgClosed K] [DecidableEq K] [DecidableEq (OnePoint K)]
  [CharP K p] [Algebra (ZMod p) K] [PerfectRing K p]
  {Y : ValuedSpace.{0} K → Type} [∀ M, MetricSpace (Y M)] [∀ M, MetricCone (Y M)]
  (J : ∀ M : ValuedSpace.{0} K, ProjectiveInterpolation K M.UnitFiltration (Y M))
  (limits : ∀ A, (J A).HasJetLimits (M := A) ⊥ id p (inverseFrobenius K p))
  (four : ∀ A, (J A).FourPointProbe) (integral : ∀ A, (J A).IntegralJetSteps)
include limits four integral

-- Project 11 · P.M70192 · lines 62–69, fixedness part
private theorem graph_law (M : ValuedSpace.{0} K) :
    (J (space M)).TransferLaw (primeNodes K p) (fun v => halfIndicator (line M v))
      {y | ∀ a, (weights M).Admissible (y.step a)} := by
  have h := (weights M).bounded_weight_transfer (supported M)
    (integral (space M)) (four (space M)) (limits (space M))
  rw [funext (direction_eq M)] at h
  exact h

omit [IsAlgClosed K] [DecidableEq K] in
private theorem graph_fixed (M : ValuedSpace.{0} K) (mass : M.totalValue = 1) (i : ℕ) :
    (J (space M)).ThreeNodeFixed (primeNodes K p)
      (fun s => ((p : ℝ≥0) ^ i)⁻¹ • halfIndicator (line M (primeNodes K p s))) := by
  have mono := (limits (space M)).preservesSteps (Fact.out : p.Prime).one_lt (fun _ _ => Iff.rfl)
  have scale := (limits (space M)).primeScale (integral (space M)) (four (space M))
    (primeNodes K p) (inverseFrobenius_fixed K p)
  exact fixed_inverse_power scale (fixed_half M (integral (space M)) mono (four (space M)) mass) i

omit four integral [IsAlgClosed K] [DecidableEq K] [DecidableEq (OnePoint K)] in
private theorem repeat_fixed (M : ValuedSpace.{0} K) (T : OnePoint (ZMod p) → M.UnitFiltration)
    (fixed : (J M).ThreeNodeFixed (primeNodes K p) T) :
    (J (space M)).ThreeNodeFixed (primeNodes K p)
      (fun s => mapUnitFiltration (repeatHom M) (repeat_length M) (T s)) := by
  intro s
  refine ((limits M).mapUnit (φ := repeatHom M) (limits (space M)) (Fact.out : p.Prime).one_lt
    (repeat_length M) _ (fun v => T (invFun (primeNodes K p) v)) _).trans ?_
  exact congrArg (mapUnitFiltration (repeatHom M) (repeat_length M)) (fixed s)

omit limits four integral [IsAlgClosed K] [DecidableEq K] [DecidableEq (OnePoint K)]
  [CharP K p] [Algebra (ZMod p) K] [PerfectRing K p] in
private theorem pack_shift {M B : ValuedSpace.{0} K} (e : OnePoint (ZMod p) ↪ OnePoint K)
    (mass : B.totalValue = 1) (φ : M.toSubmoduleModel.Hom B.toSubmoduleModel)
    (length : ∀ A : M.Sub Unit, subspaceLength (M := B) (φ.app Unit A) = subspaceLength A)
    (L : OnePoint K → B.Sub Unit)
    (disj : ∀ {s t}, s ≠ t → L s ⊓ L t = ⊥)
    (half : ∀ A s, val ((φ.app Unit A : B.Sub Unit) ⊓ L s) = val (φ.app Unit A : B.Sub Unit) / 2)
    (T : OnePoint (ZMod p) → M.UnitFiltration) (c : ℝ≥0)
    (P : B.Sub Unit → Prop)
    (law : (J B).TransferLaw e (fun v => halfIndicator (L v))
      {y | ∀ a, P (y.step a)})
    (admissible : ∀ A : M.Sub Unit, P (φ.app Unit A))
    (old : (J B).ThreeNodeFixed e (fun s => mapUnitFiltration φ length (T s)))
    (graph : (J B).ThreeNodeFixed e (fun s => c • halfIndicator (L (e s)))) :
    ∃ F : HalfFrame p M, (J F.N).ThreeNodeFixed e (F.shift c T) := by
  have zero : ∀ a, P ((0 : B.UnitFiltration).step a) := by
    rw [← mapUnitFiltration_zero φ length]
    exact fun a => admissible ((0 : M.UnitFiltration).step a)
  have background (s : OnePoint (ZMod p)) :
      ∀ a, P ((mapUnitFiltration φ length (T s)).step a) := by
    intro a
    rw [step_mapUnitFiltration]
    exact admissible _
  have shifted := fixed_box
    (Z := B.UnitFiltration) (Y := Y B) (I := J B) (e := e)
    (L := fun v => halfIndicator (L v)) (B := {y | ∀ a, P (y.step a)})
    (T := fun s => mapUnitFiltration φ length (T s)) (c := c)
    law zero background old graph
  exact ⟨⟨B, mass, φ, length, fun s => L (e s), fun _ _ h => disj (e.injective.ne h),
    fun A s => half A (e s)⟩, shifted⟩

theorem fixed_shift (M : ValuedSpace.{0} K) (mass : M.totalValue = 1)
    (T : OnePoint (ZMod p) → M.UnitFiltration)
    (fixed : (J M).ThreeNodeFixed (primeNodes K p) T) (i : ℕ) :
    ∃ F : HalfFrame p M,
      (J F.N).ThreeNodeFixed (primeNodes K p) (F.shift ((p : ℝ≥0) ^ i)⁻¹ T) := by
  exact pack_shift J (B := space M) (primeNodes K p) (DoubleModel.mass M mass)
    (repeatHom M) (repeat_length M) (line M) (fun h => disjoint M h) (half M) T
    ((p : ℝ≥0) ^ i)⁻¹ (weights M).Admissible (graph_law J limits four integral M)
    (admissible_repeat M) (repeat_fixed J limits M T fixed)
    (graph_fixed J limits four integral M mass i)

variable {M : ValuedSpace.{0} K} (mass : M.totalValue = 1)
include mass

theorem supply (D : OnePoint (ZMod p) → M.UnitFiltration)
    (opp : ∀ s t, s ≠ t → IsOpposite (D s) (D t))
    (fixed : (J M).ThreeNodeFixed (primeNodes K p) D) (i₀ n : ℕ) :
    Nonempty (Perturbation J (primeNodes K p) D
      (noiseScale p i₀ 0 - noiseScale p i₀ n) (noise (noiseScale p i₀) n)) :=
  finite_perturbations (fun A hA T _ hT i =>
    fixed_shift J limits four integral A hA T hT i)
    mass D opp fixed i₀ n

-- Project 11 · P.M35418 · lines 37–51
theorem transfer
    (D : OnePoint (ZMod p) → M.UnitFiltration)
    (opp : ∀ s t, s ≠ t → IsOpposite (D s) (D t))
    (fixed : (J M).ThreeNodeFixed (primeNodes K p) D) :
    (J M).TransferLaw (primeNodes K p) (fun v => D (invFun (primeNodes K p) v))
      (tripleBackground D) :=
  transfer_of_perturbations J limits four integral (JetSteps.commutes J four integral limits) mass
    (supply J limits four integral mass) D opp fixed

theorem centered
    (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)) :
    (J M).CenteredInterpolation (primeNodes K p) N s :=
  centered_of_perturbations J limits four integral (JetSteps.commutes J four integral limits) mass
    (supply J limits four integral mass) N s

end DoubleModel
end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.AtomRemoval
