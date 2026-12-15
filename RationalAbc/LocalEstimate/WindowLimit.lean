import RationalAbc.LocalEstimate.WeightWindow
import RationalAbc.LocalEstimate.BinomialShears
import RationalAbc.LocalEstimate.FiltrationLevels

/-!
# Removing the errors in a binomial shift estimate

First fix the weight window and the level tolerance θ. Refine the
scale by p^b. At each scale Λ = p^e the energy is at most EΛ for
large R, with E independent of e. Division by p^(2b) eliminates
this error as b grows. Next choose a large window and send θ to
zero. Atomlessness of the zero input controls the finitely many
boundary slices. Left continuity then gives the exact inclusion
for the diagonal with entries choose(−i−1,n).

The finite estimate and the linear energy bound are explicit inputs.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Filter Topology
open scoped NNReal
open RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel Coordinates.GaussianGrid ValuedSpace LatticeFiltration ValuedLattice
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
open WeightWindow

variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

-- Project 11 · P.M53369 · lines 79–89 and 109
structure SampledTriple (M : ValuedSpace.{0} K) where
  L₀ : M.UnitFiltration
  L' : M.UnitFiltration
  L₁ : M.UnitFiltration
  G : IntegerResolution M
  h : ℝ
  compl : ∀ a, IsCompl (L₀.step a) (L'.step (-a))
  ge : ∀ i : ℤ, G.atLeast i = L₀.step (i * h)
  lt : ∀ i : ℤ, G.below i = L'.step (-(i * h))

namespace SampledTriple
variable (S : SampledTriple M)

def boundary (θ : ℝ) (H : ℤ) : M.Sub Unit := S.L'.step (-(H * S.h + θ))

-- Project 11 · P.M56535 · lines 41–71
theorem boundary_length {θ : ℝ} (hθ : 0 ≤ θ) (H : ℤ) :
    subspaceLength (S.G.atLeast H ⊓ S.boundary θ H) ≤ subspaceLength (S.L₀.step (H * S.h)) - subspaceLength (S.L₀.step (H * S.h + θ)) := by
  have h := length_modular (S.G.atLeast H ⊓ S.boundary θ H) (S.L₀.step (H * S.h + θ))
  have bot : S.G.atLeast H ⊓ S.boundary θ H ⊓ S.L₀.step (H * S.h + θ) = ⊥ := by
    rw [inf_assoc, inf_comm (S.boundary θ H), boundary, (S.compl _).inf_eq_bot, inf_bot_eq]
  have le : S.G.atLeast H ⊓ S.boundary θ H ⊔ S.L₀.step (H * S.h + θ) ≤ S.L₀.step (H * S.h) :=
    sup_le (inf_le_left.trans (S.ge H).le) (S.L₀.anti (by linarith))
  rw [bot, dim_bot] at h
  linarith [length_mono le]

theorem small_errorSpace (hh : 0 < S.h) (ha : ∀ a, S.L₀.distribution {a} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ θ in 𝓝 (0 : ℝ), 0 ≤ θ → subspaceLength (errorSpace S.G (S.boundary θ) N) ≤ ε := by
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨n, h₀, h'⟩ := (((LatticeFiltration.tendsto_val_step_nat S.L₀).eventually_le_const h3).and
    ((LatticeFiltration.tendsto_val_step_nat S.L').eventually_le_const h3)).exists
  obtain ⟨N, hN⟩ := exists_nat_ge (n / S.h)
  have hN : (n : ℝ) ≤ N * S.h := (div_le_iff₀ hh).1 hN
  have lim : Tendsto (fun θ : ℝ => ∑ H ∈ Finset.Ico (-N : ℤ) N,
      (subspaceLength (S.L₀.step (H * S.h)) - subspaceLength (S.L₀.step (H * S.h + θ)))) (𝓝 0) (𝓝 (∑ _H ∈ Finset.Ico (-N : ℤ) N, 0)) := by
    refine tendsto_finsetSum _ fun H _ => ?_
    have : Tendsto (fun θ : ℝ => H * S.h + θ) (𝓝 0) (𝓝 (H * S.h)) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_add (H * S.h)
    have := ((S.L₀.continuousAt_val_step_of_no_atom (ha _)).tendsto.comp this).const_sub (val (S.L₀.step (H * S.h)))
    rwa [sub_self] at this
  rw [Finset.sum_const_zero] at lim
  refine ⟨N, (lim.eventually_le_const h3).mono fun θ hθ h => (length_errorSpace _).trans ?_⟩
  have t₀ : subspaceLength (S.G.atLeast N) ≤ ε / 3 := by
    rw [S.ge]; exact (length_mono (S.L₀.anti (by simpa using hN))).trans h₀
  have t' : subspaceLength (S.G.below (-N)) ≤ ε / 3 := by
    rw [S.lt]; exact (length_mono (S.L'.anti (by simpa using hN))).trans h'
  linarith [Finset.sum_le_sum fun H (_ : H ∈ Finset.Ico (-N : ℤ) N) => S.boundary_length h H]

variable (p : ℕ) [Fact p.Prime]

/-- The finite bound at P.M53369 lines 113–117 with the half-difference
of squared norms written as energy Λ hΛ R. -/
def FiniteWindowBound (energy : ∀ Λ : ℝ≥0, Λ ≠ 0 → ℕ → ℝ) : Prop :=
  ∀ {Λ : ℝ≥0} (hΛ : Λ ≠ 0) {θ β : ℝ} {q J k n W R : ℕ} {N : ℤ},
    ((p ^ q : ℕ) : ℝ) = Λ * S.h → (W : ℝ) = Λ * θ → 0 < W → W ≤ p ^ q → n < p ^ J →
    R = p ^ q * (p ^ J * k) → (p ^ q : ℕ) * N ≤ R → |⌊Λ * β⌋| + 2 * W + (p ^ q * n : ℕ) ≤ R →
    ValuedLattice.rel ((S.L₁.step β).mapEnd (S.G.diagonal (chooseWeight K (-1) (-1) n)) : M.Sub Unit)
      (S.L₁.step (β - n * S.h - θ)) ≤ energy Λ hΛ R / W ^ 2 + subspaceLength (errorSpace S.G (S.boundary θ) N)

variable (energy : ∀ Λ : ℝ≥0, Λ ≠ 0 → ℕ → ℝ)
  (bound : S.FiniteWindowBound p energy)
  (linear : ∃ E : ℝ, ∀ (e : ℕ) (h : (p : ℝ≥0) ^ e ≠ 0),
    ∀ᶠ R in atTop, energy _ h R ≤ E * (↑((p : ℝ≥0) ^ e) : ℝ))
include bound linear

-- Project 11 · P.M56535 · lines 97–120
theorem rel_le_errorSpace {j : ℕ} (hh : S.h = 1 / p ^ j)
    (n a : ℕ) (β : ℝ) (N : ℤ) :
    ValuedLattice.rel ((S.L₁.step β).mapEnd (S.G.diagonal (chooseWeight K (-1) (-1) n)) : M.Sub Unit)
      (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) ≤ subspaceLength (errorSpace S.G (S.boundary (1 / p ^ (j + a))) N) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  obtain ⟨E, hE⟩ := linear
  have lim : Tendsto (fun b : ℕ => E * p ^ (j + a) / (p : ℝ) ^ b + subspaceLength (errorSpace S.G (S.boundary (1 / p ^ (j + a))) N)) atTop
      (𝓝 (0 + _)) := ((tendsto_pow_atTop_atTop_of_one_lt hp').const_div_atTop _).add_const _
  rw [zero_add] at lim
  refine ge_of_tendsto' lim fun b => ?_
  have hΛ : (p : ℝ≥0) ^ (j + a + b) ≠ 0 := by positivity
  have mul : Tendsto (fun k : ℕ => p ^ (a + b) * (p ^ n * k)) atTop atTop :=
    (tendsto_id.const_mul_atTop' (by positivity)).const_mul_atTop' (by positivity)
  have int : ∀ c : ℤ, ∀ᶠ R : ℕ in atTop, c ≤ R := fun c => tendsto_natCast_atTop_atTop.eventually_ge_atTop c
  obtain ⟨k, hk, hN, hβ⟩ := (mul.eventually ((hE _ hΛ).and
    ((int ((p ^ (a + b) : ℕ) * N)).and (int (|⌊((p : ℝ≥0) ^ (j + a + b) : ℝ≥0) * β⌋| + 2 * (p ^ b : ℕ) +
      (p ^ (a + b) * n : ℕ)))))).exists
  refine (bound hΛ (θ := 1 / p ^ (j + a)) ?_ ?_ (by positivity) (Nat.pow_le_pow_right hp.le (by omega))
    (Nat.lt_pow_self hp) rfl hN hβ).trans (add_le_add ?_ le_rfl)
  · rw [hh]; push_cast; field_simp; ring
  · push_cast; field_simp; ring
  · refine (div_le_div_of_nonneg_right hk (by positivity)).trans_eq ?_
    push_cast; field_simp; ring

-- Project 11 · P.M56535 · lines 122–135
theorem binomial_shift {j : ℕ} (hh : S.h = 1 / p ^ j)
    (ha : ∀ a, S.L₀.distribution {a} = 0) (n : ℕ) (β : ℝ) :
    (S.L₁.step β).mapEnd (S.G.diagonal (chooseWeight K (-1) (-1) n)) ≤ S.L₁.step (β - n * S.h) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have lim : Tendsto (fun a : ℕ => 1 / (p : ℝ) ^ (j + a)) atTop (𝓝 0) :=
    ((tendsto_pow_atTop_atTop_of_one_lt hp).comp
      (tendsto_atTop_mono (fun a => Nat.le_add_left a j) tendsto_id)).const_div_atTop 1
  rw [S.L₁.left (β - n * S.h)]
  refine le_iInf₂ fun γ hγ => ValuedLattice.le_of_rel_nonpos (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨N, hN⟩ := S.small_errorSpace (by rw [hh]; positivity) ha hε
  obtain ⟨a, h₁, h₂⟩ := ((lim.eventually hN).and (lim.eventually_le_const (sub_pos.2 (Set.mem_Iio.1 hγ)))).exists
  rw [zero_add]
  exact (ValuedLattice.rel_anti_right _ (S.L₁.anti (by linarith))).trans
    ((S.rel_le_errorSpace p energy bound linear hh n a β N).trans (h₁ (by positivity)))

end SampledTriple
end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
