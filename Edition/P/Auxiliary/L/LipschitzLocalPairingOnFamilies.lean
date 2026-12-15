/- Reading edition
Extends normalized evaluations to Lipschitz local pairings on approximable families,
proves their translation and monotonicity properties, and establishes degree bounds, lower
semicontinuity and a submodularity inequality for the degree.
-/

module

public import P.Auxiliary.C.CompleteValuedLatticeOfApproximableFamilies
import P.Auxiliary.L.LipschitzPairingExtensions

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

namespace ApproximableFamily
theorem exists_lipschitz_extension (s : OnePoint K) (z : M.F) : ∃ c : ApproximableFamily Λ M → ℝ,
    (∀ f 𝔟 h, c (gen Λ f 𝔟 h) = 𝔟.normalizedEvalAt Λ f s z) ∧
      ∀ x y, c x - c y ≤ norm2 z * √(ValuedLattice.dist2 x y) :=
  LatticeApproximation2.exists_pairing_extension s z
def localPairing (s : OnePoint K) (z : M.F) : ApproximableFamily Λ M → ℝ := (exists_lipschitz_extension s z).choose
theorem extension_gen (s : OnePoint K) (z : M.F) (f : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) :
    localPairing s z (gen Λ f 𝔟 h) = 𝔟.normalizedEvalAt Λ f s z :=
  (exists_lipschitz_extension s z).choose_spec.1 ..
theorem extension_sub_le (s : OnePoint K) (z : M.F) (x y : ApproximableFamily Λ M) :
    localPairing s z x - localPairing s z y ≤ norm2 z * √(ValuedLattice.dist2 x y) :=
  (exists_lipschitz_extension s z).choose_spec.2 ..
private theorem local_pairing_is_pairing_extension (s) (z : M.F) : LatticeApproximation2.IsPairingExtension s z (localPairing (Λ := Λ) s z) :=
  (exists_lipschitz_extension s z).choose_spec
theorem energy_gen_le (f : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) :
    degree4 (gen Λ f 𝔟 h) ≤ ENNReal.ofReal (𝔟.degree4 / Λ.Q f) :=
  LatticeApproximation2.energy_gen_le ..
theorem energy_basic_eq_zero (S : M.Sub Unit) : degree4 (constantLift Λ S) = 0 := nonpos_iff_eq_zero.1 <| by
  rw [LatticeApproximation2.eq_gen_const]
  exact (LatticeApproximation2.energy_gen_le ..).trans (by simp [(SaturatedFamily.const_finiteDegree_and_degree_zero S).2])
theorem energy_le_of_tendsto (x : ℕ → ApproximableFamily Λ M) (y : ApproximableFamily Λ M) (c : ℝ≥0∞)
    (h : Tendsto (fun i => ValuedLattice.dist2 (x i) y) atTop (𝓝 0))
    (hc : ∀ i, degree4 (x i) ≤ c) : degree4 y ≤ c :=
  LatticeApproximation2.energy_le_of_tendsto _ _ _ h hc
theorem exists_approx_energy (x : ApproximableFamily Λ M) (h : degree4 x ≠ ∞) {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ 𝔟, ControlledApprox Λ x.1 f 𝔟 ε ∧ 𝔟.degree4 / Λ.Q f ≤ (degree4 x).toReal + ε := by
  obtain ⟨g, ⟨𝔠, hc, hd, hq⟩, hg⟩ :=
    ((LatticeApproximation2.exists_approx_energy x h hε).and (eventually_ge_atTop f₀)).exists
  exact ⟨g, hg, 𝔠, (LatticeApproximation2.controlledApprox_iff_dist_le hc).2 hd, hq⟩
theorem energy_sup_add_inf_le (x y : ApproximableFamily Λ M) : degree4 (x ⊔ y) + degree4 (x ⊓ y) ≤ degree4 x + degree4 y :=
  LatticeApproximation2.energy_sup_add_inf_le ..
theorem drop (x y : ApproximableFamily (FrobeniusData.one2 K) M) (T : Finset (OnePoint K)) :
    degree4 (x ⊔ y) + degree4 (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤
      degree4 x + degree4 y :=
  LatticeApproximation2.drop ..
theorem extension_basic (s : OnePoint K) (z : M.F) (S : M.Sub Unit) :
    localPairing s z (constantLift Λ S) = pairing2 (Filtration2.indicator2 S) z :=
  (local_pairing_is_pairing_extension s z).constantLift S
theorem extension_zero (s : OnePoint K) (x : ApproximableFamily Λ M) : localPairing s (0 : M.F) x = 0 :=
  (local_pairing_is_pairing_extension s 0).topPath x
theorem extension_shift (s : OnePoint K) (z : M.F) (a : ℝ) (x : ApproximableFamily Λ M) :
    localPairing s (z.translate2 a) x = localPairing s z x + a * val x :=
  (local_pairing_is_pairing_extension s z).translate2 (local_pairing_is_pairing_extension s (z.translate2 a)) x
theorem extension_sub_mono (s : OnePoint K) {x y : ApproximableFamily Λ M} (h : y ≤ x) {z z' : M.F}
    (hz : ∀ a, z.step a ≤ z'.step a) :
    localPairing s z x - localPairing s z y ≤ localPairing s z' x - localPairing s z' y :=
  (local_pairing_is_pairing_extension s z).sub_le_sub_of_step_le (local_pairing_is_pairing_extension s z') h hz
theorem extension_of_step_window (s : OnePoint K) {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤)
    (h₁ : ∀ b > a + 1, z.step b = ⊥)
    (x : ApproximableFamily (FrobeniusData.one2 K) M) : localPairing s z x = pairing2 (Filtration2.indicator2 (x.1 s)) z :=
  (local_pairing_is_pairing_extension s z).eq_inner_of_bounded h₀ h₁ x
end ApproximableFamily
end LocalModels
end AuxiliaryTheory
