import RationalAbc.LocalEstimate.FiltrationUltralimit
import RationalAbc.LocalEstimate.NoiseLimit

/-!
# Excluding atoms from the ultralimit

For uniform tails we use approximants of radius A plus a bounded
allowance, with errors at most the truncation error at A of one
fixed filtration. With uniform tails, suppose every law is the
convolution of a fixed probability measure with noise. For each n
require a positive width such that eventually every interval of this
width has noise mass at most 2⁻ⁿ. Then the ultralimit has no atoms.
Opposition and cancellation at every index pass to the same limit.

The construction of the perturbed spaces and the fixed interpolation
values at the reference nodes remain separate.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open MeasureTheory Filter Topology
open RationalAbcReading.LocalGeometry.LinearSystems
open LatticeFiltration FiltrationLimits
open scoped NNReal ENNReal Measure

noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.AtomRemoval

universe u
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteValuedLattice (L i)]
  {N : Type u} [CompleteValuedLattice N] (U : CompleteValuedLattice.Ultraproduct 𝒰 L N)
  {x y z : ∀ i, LatticeFiltration (L i)} (hx : UniformTails 𝒰 x)

-- Project 11 · P.M68785 · lines 21–29
include hx in
theorem opposite_limit (hy : UniformTails 𝒰 y) (h : ∀ i, IsOpposite (x i) (y i)) :
    IsOpposite (U.ultralimit x) (U.ultralimit y) := by
  rw [IsOpposite, ← (U.ultralimit_box hx hy).2, funext h]
  exact (U.ultralimit_const 0).2

include hx in
theorem cancel_limit (hy : UniformTails 𝒰 y) (hz : UniformTails 𝒰 z)
    (o : ∀ i, IsOpposite (x i) (y i)) (h : ∀ i, CancelsOnSteps (x i) (y i) (z i)) :
    CancelsOnSteps (U.ultralimit x) (U.ultralimit y) (U.ultralimit z) := by
  have lim := (U.tendsto_inner hz hx).add (U.tendsto_inner hz hy)
  simp only [fun i => ((o i).cancelsOnSteps_iff (z i)).1 (h i)] at lim
  exact ((opposite_limit U hx hy o).cancelsOnSteps_iff _).2
    (tendsto_nhds_unique lim tendsto_const_nhds)

-- Project 11 · P.M68785 · lines 53–58, for one family of filtrations
theorem tails_of_approximation {L₀ : Type*} [CompleteValuedLattice L₀]
    (w : LatticeFiltration L₀) {r : I → ℝ} {ρ : ℝ≥0} (hr : ∀ i, r i ≤ ρ)
    (tail : ∀ i, ∀ A : ℝ≥0, ∃ y, BoundedLevels y (A + r i) ∧
      dist (x i) y ≤ dist w (w.truncate A)) : UniformTails 𝒰 x := fun ε hε => by
  obtain ⟨A, hA⟩ := ((dist_truncate_nat_tendsto_zero w).eventually
    (ge_mem_nhds (half_pos hε))).exists
  refine ⟨A + ρ, .of_forall fun i => ?_⟩
  obtain ⟨y, hy, close⟩ := tail i A
  have := dist_truncate_le_of_bounded (x := x i) (R := A + ρ)
    (hy.mono (by push_cast; linarith [hr i]))
  linarith

-- Project 11 · P.M68785 · lines 31–45 and 79–83
include hx in
theorem atomless_limit {ν : I → Measure ℝ} [∀ i, SFinite (ν i)]
    (small : ∀ n : ℕ, ∃ g > 0, ∀ᶠ i in (𝒰 : Filter I), IntervalBound (ν i) g (2⁻¹ ^ n))
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (law : ∀ i, (x i).distribution = μ ∗ ν i)
    (a : ℝ) : (U.ultralimit x).distribution {a} = 0 :=
  atom_eq_zero U (U.step_ultralimit hx) small law a

-- Project 11 · P.M57972 · lines 26–29, specialized to a single node
theorem atomless_prime_noise (p i₀ : ℕ) [Fact p.Prime]
    {L : ℕ → Type u} [∀ i, CompleteValuedLattice (L i)]
    (U : CompleteValuedLattice.Ultraproduct (hyperfilter ℕ) L N)
    {x : ∀ i, LatticeFiltration (L i)} (hx : UniformTails (hyperfilter ℕ) x)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (law : ∀ i, (x i).distribution = μ ∗ noise (noiseScale p i₀) i)
    (a : ℝ) : (U.ultralimit x).distribution {a} = 0 :=
  atomless_limit U hx (small_windows p i₀) law a

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.AtomRemoval
