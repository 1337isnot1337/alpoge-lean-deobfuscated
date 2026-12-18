/- Reading edition
Extends lattice compatible actions from generators to their additive closure and lifts
a period coordinate action to a lattice preserving rational linear map. Two arithmetic
power and Ackermann estimates come first.

Warning: `diagonal_equalizer_stable` contains no diagonal and no equalizer. The binder
`hIdem4` is an exponent inequality, with no idempotence.
-/

import P.Heights.A.AdditivityAndPowerEstimates
import P.Heights.I.IntegralMatricesInPeriodCoordinates
set_option autoImplicit false
noncomputable section
namespace CanonicalHeights2.P.PeriodActionLifts
open Matrix Torsion5 Transcendence.K TorsionPoints2.P.SymplecticLift CanonicalHeights2.P.PeriodEndomorphisms
open TorsionPoints2 (intMatrixCast4)

theorem absorb_factors_into_degree_power (d w k a c e e' : ℕ) (hd : 0 < d) (hk : k ≤ w * d) (hb : 1 ≤ a) (he : 9 * (1 + w) * (a + c) ≤ e) (hIdem4 : e ≤ e')
    (t : ℝ) (h : 1 ≤ (2 * ((w * d : ℕ) : ℝ)) ^ a * ((16 * ((2 * k) ^ c : ℕ) + 1) * max t 0)) :
    (2 * ((w * d : ℕ) : ℝ)) ^ a * ((16 * ((2 * k) ^ c : ℕ) + 1) * max t 0) ≤ (2 * (d : ℝ)) ^ e' * t := by
  simpa using PowerBoundArithmetic.real_power_bound 0 d w k a a c e' hd hk le_rfl hb (he.trans hIdem4) t (by simpa using h)

theorem hkName (m g : ℕ) (hm : 5 ≤ m) : 2 * (8 * g) ≤ ack m g := by
  have h := ack_add_one_sq_lt_ack_add_three 2 g
  rw [ack_two] at h
  exact le_trans (by nlinarith) (h.trans (ack_le_ack hm le_rfl))

theorem diagonal_equalizer_stable {E G : Type} [AddCommGroup E] [AddCommGroup G] {Λ : AddSubgroup E} {u : AddSubgroup (E × G)}
    (ker : ∀ z, (z, 0) ∈ u ↔ z ∈ Λ) (N : E →+ E) (hN : ∀ l ∈ Λ, N l ∈ Λ) {S : Set G}
    (h : ∀ a ∈ S, ∃ z, ∃ a' ∈ AddSubgroup.closure S, (z, a) ∈ u ∧ (N z, a') ∈ u) (z : E) (a : G)
    (ha : a ∈ AddSubgroup.closure S) (hz : (z, a) ∈ u) : ∃ a' ∈ AddSubgroup.closure S, (N z, a') ∈ u := by
  obtain ⟨w, a', h1, h2, h3⟩ : ∃ z, ∃ a' ∈ AddSubgroup.closure S, (z, a) ∈ u ∧ (N z, a') ∈ u := by
    clear hz
    induction ha using AddSubgroup.closure_induction with
    | mem a ha => exact h a ha
    | zero => exact ⟨0, 0, zero_mem _, zero_mem _, by rw [map_zero]; exact zero_mem _⟩
    | add a b _ _ ha hb =>
      obtain ⟨z, a', h1, h2, h3⟩ := ha
      obtain ⟨w, b', hwMem, hbMem, hMapMem⟩ := hb
      exact ⟨z + w, a' + b', add_mem h1 hwMem, add_mem h2 hbMem, by rw [map_add]; exact add_mem h3 hMapMem⟩
    | neg a _ ha =>
      obtain ⟨z, a', h1, h2, h3⟩ := ha
      exact ⟨-z, -a', neg_mem h1, neg_mem h2, by rw [map_neg]; exact neg_mem h3⟩
  have := add_mem ((ker _).2 (hN _ ((ker (z - w)).1 (by simpa using sub_mem hz h2)))) h3
  exact ⟨a', h1, by simpa using this⟩

theorem exists_lattice_map_of_period_action {h : ℕ} {W N : Siegel2.CoordinateFamily h} (hN : ∀ a ∈ ThetaArithmetic.T.standardLattice2 h, ∃ a' ∈ ThetaArithmetic.T.standardLattice2 h, remaining_condition W a' = N *ᵥ remaining_condition W a) :
    ∃ y : RatCharSpace (Fin h) →ₗ[ℚ] RatCharSpace (Fin h), (∀ a, remaining_condition W (withTensor (y a)) = N *ᵥ remaining_condition W (withTensor a)) ∧ ∀ l ∈ intLattice (Fin h), y l ∈ intLattice (Fin h) := by
  have key : ∀ k : Siegel2.SymplecticIndex h, ∃ m : Siegel2.SymplecticIndex h → ℤ, (Siegel2.periodGraphQuotient W *ᵥ fun i => (m i : ℂ)) = (N * Siegel2.periodGraphQuotient W) *ᵥ Pi.single k 1 := fun k => by
    obtain ⟨_, m, e⟩ := hN _ (ThetaArithmetic.T.LevelFourTheta.mem_lattice_iff_exists_shift.2 (RationalLattice.mem_lattice_iff_eq_shift_point.1 (coordSwap_mem_lattice_iff.2 ⟨Pi.single k 1, rfl⟩)))
    obtain ⟨l, rfl⟩ := ThetaArithmetic.T.LevelFourTheta.mem_lattice_iff_exists_shift.1 m
    have e1 : localShiftPoint l = realPeriodCoords fun i => ((Sum.elim l.2 (-l.1) i : ℤ) : ℝ) := by ext <;> simp [realPeriodCoords, localShiftPoint]
    rw [e1, period_eq_matrix_mulVec, periodMap_coordSwap, mulVec_mulVec] at e
    refine ⟨Sum.elim l.2 (-l.1), Eq.trans ?_ (e.trans ?_)⟩
    · simp only [Complex.ofReal_intCast]
    · congr 1
      ext i
      by_cases q : i = k <;> simp [Pi.single_apply, q]
  choose m hm using key
  have e : Siegel2.periodGraphQuotient W * intMatrixCast4 ℂ (of m)ᵀ = N * Siegel2.periodGraphQuotient W := by
    ext i k
    have := congrFun (hm k) i
    rw [mulVec_single_one] at this
    exact this
  refine ⟨integralMatrixAction (of m)ᵀ, fun a => ?_, integral_matrix_preserves_lattice _⟩
  obtain ⟨y, rfl⟩ := co.surjective a
  rw [integral_matrix_action_on_coords, periodMap_coordSwap, periodMap_coordSwap, mulVec_mulVec, ← e, ← mulVec_mulVec]
  congr 1
  ext i
  simp [mulVec, dotProduct]

end CanonicalHeights2.P.PeriodActionLifts
