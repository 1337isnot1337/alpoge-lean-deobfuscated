/- Reading edition
Proves that coordinate ratios lie in chart rings, ratios multiply transitively, every
element becomes chart-integral after a unit multiplier, and chart elements move between
charts after multiplying by a ratio power.
-/

module
public import P.AbelianHeights.P.ProjectiveChartsAndCechStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

variable {R K C : Type} [CommRing R] [CommRing K] [Algebra R K]

private theorem ratio_mem_chartRing (x : C → Kˣ) (a c : C) :
    ((x a * (x c)⁻¹ : Kˣ) : K) ∈ chartRing2 R x c :=
  Algebra.subset_adjoin ⟨a, rfl⟩

private theorem ratio_mul_ratio (x : C → Kˣ) (a c c' : C) :
    ((x c * (x c')⁻¹ : Kˣ) : K) * ((x a * (x c)⁻¹ : Kˣ) : K) = ((x a * (x c')⁻¹ : Kˣ) : K) := by
  rw [← Units.val_mul, mul_comm (x c * _), mul_assoc, inv_mul_cancel_left]

private theorem exists_unit_mul_mem_chart (x : C → Kˣ) (o : C) (ho : x o = 1)
    (htop : Algebra.adjoin R (Set.range (fun a => (x a : K)) ∪
      Set.range fun a => (((x a)⁻¹ : Kˣ) : K)) = ⊤) (c : C) (v : K) :
    ∃ τ ∈ chartRing2 R x c, IsUnit τ ∧ τ * v ∈ chartRing2 R x c := by
  have hWitness : v ∈ Algebra.adjoin R (Set.range (fun a => (x a : K)) ∪
      Set.range fun a => (((x a)⁻¹ : Kˣ) : K)) := htop ▸ Algebra.mem_top
  induction hWitness using Algebra.adjoin_induction with
  | mem v hWitness =>
    rcases hWitness with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · refine ⟨_, ratio_mem_chartRing x o c, Units.isUnit _, ?_⟩
      rw [ho, one_mul, ← Units.val_mul, mul_comm]
      exact ratio_mem_chartRing x a c
    · refine ⟨_, ratio_mem_chartRing x a c, Units.isUnit _, ?_⟩
      rw [← Units.val_mul, mul_right_comm, mul_inv_cancel, one_mul, ← one_mul (x c)⁻¹, ← ho]
      exact ratio_mem_chartRing x o c
  | algebraMap r =>
    exact ⟨1, one_mem _, isUnit_one, by simp⟩
  | add v w _ _ hWitness hw =>
    obtain ⟨τ, hτ, hTauProp4, hTauRest⟩ := hWitness
    obtain ⟨σ, hσ, hSigmaProp3, hSigmaRest⟩ := hw
    refine ⟨τ * σ, mul_mem hτ hσ, hTauProp4.mul hSigmaProp3, ?_⟩
    convert add_mem (mul_mem hσ hTauRest) (mul_mem hτ hSigmaRest) using 1
    ring
  | mul v w _ _ hWitness hw =>
    obtain ⟨τ, hτ, hTauProp4, hTauRest⟩ := hWitness
    obtain ⟨σ, hσ, hSigmaProp3, hSigmaRest⟩ := hw
    refine ⟨τ * σ, mul_mem hτ hσ, hTauProp4.mul hSigmaProp3, ?_⟩
    convert mul_mem hTauRest hSigmaRest using 1
    ring

private theorem exists_pow_mul_mem2 (x : C → Kˣ) (c c' : C) (v : K)
    (hWitness : v ∈ chartRing2 R x c) :
    ∃ N : ℕ, ((x c * (x c')⁻¹ : Kˣ) : K) ^ N * v ∈ chartRing2 R x c' := by
  have hr := ratio_mem_chartRing (R := R) x c c'
  unfold chartRing2 at hWitness
  induction hWitness using Algebra.adjoin_induction with
  | mem v hWitness =>
    obtain ⟨a, rfl⟩ := hWitness
    exact ⟨1, by rw [pow_one, ratio_mul_ratio]; exact ratio_mem_chartRing x a c'⟩
  | algebraMap r => exact ⟨0, by simp⟩
  | add v w _ _ hWitness hw =>
    obtain ⟨M, hM⟩ := hWitness
    obtain ⟨N, hN⟩ := hw
    refine ⟨M + N, ?_⟩
    convert add_mem (mul_mem (pow_mem hr N) hM) (mul_mem (pow_mem hr M) hN) using 1
    ring
  | mul v w _ _ hWitness hw =>
    obtain ⟨M, hM⟩ := hWitness
    obtain ⟨N, hN⟩ := hw
    refine ⟨M + N, ?_⟩
    convert mul_mem hM hN using 1
    ring

theorem chart_localization_props_hold : chartLocalizationProps :=
  fun _ _ _ _ _ _ x o ho =>
    ⟨fun htop c v => exists_unit_mul_mem_chart x o ho htop c v,
      fun c c' v hWitness => exists_pow_mul_mem2 x c c' v hWitness⟩

end ArithmeticCore.AbelianHeights2.SlotRelation
