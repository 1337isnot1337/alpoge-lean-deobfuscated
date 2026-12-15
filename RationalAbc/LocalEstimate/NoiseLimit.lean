import RationalAbc.LocalEstimate.NoiseWindows

/-!
# Excluding an atom under the step formula

The prime-power schedule can be started late enough that c₀ − cₙ
stays below any prescribed tolerance. This bounds a numerical budget.
The geometric displacement estimate is separate (P.M70192 lines
149–156). From stage n onwards, intervals of width 2cₙ have noise
mass at most 2⁻ⁿ. Convolving with a fixed probability preserves this.

Assume the step formula of P.M33755 lines 26–27. The two endpoints
around an atom bound its mass in the limit. Then let n grow. See
atomless_prime_noise in NoiseUltralimit for the hyperfilter case.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open MeasureTheory Filter Topology
open RationalAbcReading.LocalGeometry.LinearSystems
open scoped NNReal ENNReal Measure

noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.AtomRemoval

-- Project 11 · P.M70192 · lines 132–147
def noiseScale (p i₀ n : ℕ) : ℝ := (((p : ℝ≥0) ^ (i₀ + n))⁻¹ : ℝ≥0)

variable {p : ℕ} [Fact p.Prime]

theorem noiseScale_pos (i₀ n : ℕ) : 0 < noiseScale p i₀ n := by
  have := (Fact.out : p.Prime).pos
  unfold noiseScale
  positivity

theorem noiseScale_decay (i₀ n : ℕ) : 2 * noiseScale p i₀ (n + 1) ≤ noiseScale p i₀ n := by
  have two : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have e : noiseScale p i₀ n = p * noiseScale p i₀ (n + 1) := by
    simp only [noiseScale, ← add_assoc, pow_succ]
    push_cast
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right two (noiseScale_pos _ _).le

-- Project 11 · P.M57972 · lines 21–25
theorem small_displacements (p : ℕ) [Fact p.Prime] {ε : ℝ} (hε : 0 < ε) :
    ∃ i₀, ∀ n, noiseScale p i₀ 0 - noiseScale p i₀ n ≤ ε := by
  have one_lt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨i₀, hi⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ one_lt)
  have : noiseScale p i₀ 0 < ε := by simpa [noiseScale] using hi
  exact ⟨i₀, fun n => (sub_le_self _ (noiseScale_pos i₀ n).le).trans this.le⟩

-- Project 11 · P.M57972 · lines 26–29
theorem small_windows (p : ℕ) [Fact p.Prime] (i₀ n : ℕ) :
    ∃ g > 0, ∀ᶠ i in (hyperfilter ℕ : Filter ℕ),
      IntervalBound (noise (noiseScale p i₀) i) g (2⁻¹ ^ n) :=
  ⟨_, mul_pos two_pos (noiseScale_pos (p := p) i₀ n),
    Nat.hyperfilter_le_atTop <| (eventually_ge_atTop n).mono fun _ =>
      noise_bound_of_le (fun j => (noiseScale_pos i₀ j).le) (noiseScale_decay i₀)⟩

universe u
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteValuedLattice (L i)]
  {N : Type u} [CompleteValuedLattice N] (U : CompleteValuedLattice.Ultraproduct 𝒰 L N)
  {x : ∀ i, LatticeFiltration (L i)} {z : LatticeFiltration N}
  (steps : ∀ a, z.step a = ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b)
include steps

-- Project 11 · P.M68785 · lines 31–45
theorem atom_le {g : ℝ} (hg : 0 < g) {m : ℝ≥0∞} (hm : m ≠ ∞)
    (h : ∀ᶠ i in (𝒰 : Filter I), IntervalBound (x i).distribution g m)
    (a : ℝ) : z.distribution {a} ≤ m := by
  have up : z.step a ≤ U.cls fun i => (x i).step (a - g / 2) :=
    (steps a).trans_le (iInf₂_le _ (by simpa using hg))
  have low : (U.cls fun i => (x i).step (a - g / 2 + g)) ≤ z.step (a - g / 2 + g) := by
    rw [steps]
    exact le_iInf₂ fun b hb => OrderHomClass.mono U.cls fun i => (x i).anti (le_of_lt hb)
  have bound := le_of_tendsto (b := m.toReal) ((U.tendsto_val fun i => (x i).step (a - g / 2)).sub
    (U.tendsto_val fun i => (x i).step (a - g / 2 + g))) (h.mono fun i hi => by
      rw [← distribution_Ico (x i) (by linarith)]
      exact ENNReal.toReal_mono hm (hi _))
  have sub : ({a} : Set ℝ) ⊆ Set.Ico a (a - g / 2 + g) := by simp; linarith
  refine (measure_mono sub).trans ((ENNReal.toReal_le_toReal (measure_ne_top _ _) hm).1 ?_)
  rw [← measureReal_def, distribution_Ico _ (by linarith)]
  linarith [ValuedLattice.val_mono up, ValuedLattice.val_mono low]

-- Project 11 · P.M68785 · lines 79–83
theorem atom_eq_zero {ν : I → Measure ℝ} [∀ i, SFinite (ν i)]
    (small : ∀ n : ℕ, ∃ g > 0, ∀ᶠ i in (𝒰 : Filter I), IntervalBound (ν i) g (2⁻¹ ^ n))
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (law : ∀ i, (x i).distribution = μ ∗ ν i)
    (a : ℝ) : z.distribution {a} = 0 := by
  refine le_zero_iff.1 (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (r := 2⁻¹) (by simp)) fun n => ?_)
  obtain ⟨g, hg, h⟩ := small n
  exact atom_le U steps hg (by simp) (h.mono fun i hi => law i ▸ hi.conv_left _) a

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.AtomRemoval
