/- Reading edition
Proves the theta dimension, product level, level and separation factorial constants are
computable and bounded by Ackermann functions of fixed rank, via tower constant estimates.
-/

import P.Periods.E.ElementaryBoundFunctionsPart2
import P.Periods.A.AckermannBoundsForEffectiveConstants

namespace PeriodLatticeRealization

private theorem theta_dimension_tower_constants : TowerConstants2 id 4 thetaDimensionLevelTwo :=
  have h : TowerConstants2 id 0 fun g : ℕ => g := .towerConstants_zero2 .id fun _ => le_rfl
  have h₁ := h.add (.const (c := 1) (by decide))
  .mul (h₁.mono (by decide)) (.pow (h₁.mul (.const (by decide))) (h.mono (by decide)))

private theorem product_level_tower_constants :
    TowerConstants2 (fun x : ℕ × ℕ × ℕ => x.1 + x.2.1 + x.2.2) 1 fun x => productLevel x.1 x.2.1 x.2.2 :=
  .mul (.towerConstants_zero2 (Computable2.tailComplementSum.toPaired .snd) fun _ => by omega) (.towerConstants_zero2 (Computable2.tailComplementSum.snd .snd) fun _ => by omega)

theorem computable_theta_level_constants : Computable thetaDimensionLevelTwo ∧ (Computable fun x : ℕ × ℕ × ℕ => productLevel x.1 x.2.1 x.2.2) ∧
    Computable thetaLevelBound ∧ Computable₂ separationFactorialBound :=
  ⟨theta_dimension_tower_constants.1, product_level_tower_constants.1, thetaLevelBound_tower.1, separationFactorialBound_tower.1⟩

theorem theta_constants_le_ackermann {r : ℕ} (hr : 5 ≤ r) : (∀ g, thetaDimensionLevelTwo g ≤ ack r (g + 5)) ∧
    (∀ g N k, productLevel g N k ≤ ack r (g + N + k + 5)) ∧ (∀ g, thetaLevelBound g ≤ ack r (g + 5)) ∧
    ∀ g M, separationFactorialBound g M ≤ ack r (g + M + 5) :=
  ⟨fun g => (theta_dimension_tower_constants.le_ack_of_towerConstants (by decide) g).trans (ack_mono_left _ hr),
    fun g N k => (product_level_tower_constants.le_ack_of_towerConstants (by decide) (g, N, k)).trans (ack_mono_left _ hr),
    fun g => (thetaLevelBound_tower.le_ack_of_towerConstants (by decide) g).trans (ack_mono_left _ hr),
    fun g M => (separationFactorialBound_tower.le_ack_of_towerConstants (by decide) (g, M)).trans (ack_mono_left _ hr)⟩

end PeriodLatticeRealization
