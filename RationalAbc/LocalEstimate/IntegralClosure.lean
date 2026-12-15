import RationalAbc.IntegralMoment
import RationalAbc.LocalEstimate.FiltrationBounds

/-!
# Common radii for integer-step inputs

The doubled midpoint adds the two input levels. If the input steps
only change at integers, the convolution defining the output can be
computed at integer indices. In particular the integer-step property
survives this operation. The two radii add.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone RationalAbcReading.LocalGeometry.LinearSystems
open LatticeFiltration
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

variable {A : Type} [CompleteValuedLattice A] {z z' : LatticeFiltration A} {R R' : ℕ}

-- Project 11 · P.M57948 · lines 24–34
private theorem convolution_eq (h : IntegralLevels z R) (h' : IntegralLevels z' R') (c : ℝ) :
    ⨆ a, z.step a ⊓ z'.step (c - a) = ⨆ a : ℤ, z.step a ⊓ z'.step (⌈c⌉ - a : ℤ) := by
  refine le_antisymm (iSup_le fun a => le_iSup_of_le ⌈a⌉ (inf_le_inf (h.1 a).le ?_))
    (iSup_le fun a => le_iSup_of_le (a : ℝ) (inf_le_inf_left _ ?_))
  · have : ⌈c⌉ - ⌈a⌉ ≤ ⌈c - a⌉ := by
      have := Int.ceil_add_le (c - a) a
      rw [sub_add_cancel] at this
      linarith
    rw [h'.1 (c - a)]
    exact z'.anti (Int.cast_le.2 this)
  · rw [h'.1 (c - a), Int.ceil_sub_intCast]

-- Project 11 · P.M57948 · lines 36–44
theorem IntegralLevels.step_box_eq (h : IntegralLevels z R) (h' : IntegralLevels z' R') (c : ℝ) :
    (z ⊞₂ z').step c = ⨆ a : ℤ, z.step a ⊓ z'.step (⌈c⌉ - a : ℤ) := by
  rw [step_box]
  simp only [convolution_eq h h']
  refine le_antisymm ?_ (le_iInf₂ fun c' hc' => iSup_mono fun a => inf_le_inf_left _ (z'.anti ?_))
  · obtain ⟨c', low, high⟩ := exists_between (show (⌈c⌉ : ℝ) - 1 < c by linarith [Int.ceil_lt_add_one c])
    have same : ⌈c'⌉ = ⌈c⌉ := Int.ceil_eq_iff.2 ⟨low, high.le.trans (Int.le_ceil c)⟩
    exact iInf₂_le_of_le c' high (by rw [same])
  · exact Int.cast_le.2 (sub_le_sub_right (Int.ceil_mono (le_of_lt hc')) a)

-- Project 11 · P.M19127 · lines 89–90
theorem IntegralLevels.mono (h : IntegralLevels z R) (hr : R ≤ R') : IntegralLevels z R' := by
  have b := h.bounded.mono (Nat.cast_le.2 hr)
  exact ⟨h.1, b.low _ le_rfl, b.high _ (by linarith)⟩

-- Project 11 · P.M57948 · lines 46–59
-- Project 11 · P.M19127 · lines 93–94
theorem IntegralLevels.box (h : IntegralLevels z R) (h' : IntegralLevels z' R') :
    IntegralLevels (z ⊞₂ z') (R + R') := by
  refine ⟨fun c => ?_, ?_, ?_⟩
  · rw [h.step_box_eq h', h.step_box_eq h', Int.ceil_intCast]
  · have low := inf_le_step_box z z' (-R) (-R')
    rw [h.2.1, h'.2.1, inf_idem] at low
    rw [show -((R + R' : ℕ) : ℝ) = -(R : ℝ) + -(R' : ℝ) by push_cast; ring]
    exact top_unique low
  · rw [h.step_box_eq h']
    refine bot_unique (iSup_le fun a => ?_)
    rcases le_or_gt a (R : ℤ) with ha | ha
    · have high : (R' : ℤ) < ⌈((R + R' : ℕ) : ℝ) + 1⌉ - a := by
        rw [Int.ceil_add_one, Int.ceil_natCast]
        omega
      rw [h'.bounded.high _ (by exact_mod_cast high), inf_bot_eq]
    · rw [h.bounded.high _ (by exact_mod_cast ha), bot_inf_eq]

-- Project 11 · P.M57948 · lines 61–76
private theorem ceil_div (a : ℝ) {n : ℕ} (hn : 0 < n) : ⌈(⌈a⌉ : ℝ) / n⌉ = ⌈a / n⌉ := by
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine eq_of_forall_ge_iff fun k => ?_
  rw [Int.ceil_le, Int.ceil_le, div_le_iff₀ pos, div_le_iff₀ pos]
  exact_mod_cast Int.ceil_le (z := k * n)

-- Project 11 · P.M19127 · lines 98–99
theorem IntegralLevels.smul (h : IntegralLevels z R) (n : ℕ) :
    IntegralLevels ((n : ℝ≥0) • z) (n * R) := by
  have b : BoundedLevels ((n : ℝ≥0) • z) (↑(n * R : ℕ)) := by simpa using h.bounded.smul n
  refine ⟨?_, b.low _ le_rfl, b.high _ (by linarith)⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · intro a
    simp only [Nat.cast_zero, MetricCone.zero_smul', step_zero, Int.cast_nonpos, Int.ceil_nonpos]
  · intro a
    have ne : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [step_smul_of_ne_zero ne, step_smul_of_ne_zero ne, h.1, h.1 (_ / _),
      NNReal.coe_natCast, ceil_div a hn]

/-- Enlarge the finitely many radii to a common bound. P.M12300
lines 38–42 do this with the sum of the individual radii. -/
theorem common_radius {ι : Type} (C : Finset ι) (x : ι → LatticeFiltration A)
    (hx : ∀ v ∈ C, ∃ r, IntegralLevels (x v) r) :
    ∃ R, ∀ v ∈ C, IntegralLevels (x v) R := by
  choose r hr using fun v : ↥C => hx v v.property
  exact ⟨∑ v, r v, fun v hv => (hr ⟨v, hv⟩).mono
    (Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))⟩

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
