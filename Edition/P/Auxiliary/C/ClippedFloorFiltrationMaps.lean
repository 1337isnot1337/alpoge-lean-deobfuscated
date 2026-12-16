/- Reading edition
Defines a clipped floor map that rounds a rescaled shifted value into the integer range
from −R to R, proves monotonicity and boundedness, and composes filtrations with it.
-/

module
public import P.Auxiliary.C.CoordinateFiltrationsAndIntegerSteps

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone
namespace LocalModels.JointFiltration
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

def clippedFloor (δ θ : ℝ) (R : ℕ) (a : ℝ) : ℝ := (⌊max (-R : ℝ) (min R (a / δ + θ))⌋ : ℤ)

variable {δ θ : ℝ} {R : ℕ}

theorem le_clippedFloor_iff (hδ : 0 < δ) {m : ℤ} {a : ℝ} : m ≤ clippedFloor δ θ R a ↔ m ≤ -(R : ℤ) ∨ (m ≤ R ∧ (m - θ) * δ ≤ a) := by
  rw [clippedFloor, Int.cast_le, Int.le_floor, le_max_iff, le_min_iff, ← sub_le_iff_le_add, le_div_iff₀ hδ]
  norm_cast

theorem mono49 (hδ : 0 < δ) : Monotone (clippedFloor δ θ R) := fun a b h =>
  Int.cast_le.2 (Int.floor_mono (max_le_max le_rfl (min_le_min le_rfl (by gcongr))))

theorem abs_clippedFloor_le (a : ℝ) : |clippedFloor δ θ R a| ≤ R := by
  rw [clippedFloor, abs_le]
  exact ⟨by exact_mod_cast Int.le_floor.2 (by push_cast; exact le_max_left _ _),
    (Int.floor_le _).trans (max_le (by simp) (min_le_left _ _))⟩

private theorem le_mul_one_add_abs (a : ℝ) : (R : ℝ) ≤ R * (1 + |a|) :=
  le_mul_of_one_le_right R.cast_nonneg (by linarith [abs_nonneg a])

theorem clippedFloor_admissible (hδ : 0 < δ) : Filtration2.MonotoneWithLinearGrowth (clippedFloor δ θ R) :=
  ⟨mono49 hδ, R, fun a => (abs_clippedFloor_le a).trans (le_mul_one_add_abs a)⟩

theorem reflectedClippedFloor_admissible (hδ : 0 < δ) : Filtration2.MonotoneWithLinearGrowth fun a => -clippedFloor δ θ R (-a) :=
  ⟨((mono49 hδ).comp_antitone monotone_id.neg).neg, R,
    fun a => by rw [abs_neg]; exact (abs_clippedFloor_le _).trans (le_mul_one_add_abs a)⟩

theorem comp_clippedFloor_eq_normalizeTrunc {δ : ℝ≥0} (hδ : (0 : ℝ) < δ) (n : M.F) :
    Filtration2.comp (clippedFloor δ θ R) (clippedFloor_admissible hδ) n = normalizeTrunc R ((δ⁻¹ • n).translate2 θ) := by
  refine Filtration2.ext (funext fun a => ?_)
  have key b : a ≤ clippedFloor δ θ R b ↔ _ := Int.ceil_le.symm.trans (Int.cast_le.symm.trans (le_clippedFloor_iff hδ))
  simp [Filtration2.step_comp, normalizeTrunc, Filtration2.step_discretize, Filtration2.step_truncate, Filtration2.step_translate,
    Filtration2.smul_step_of_ne_zero (inv_ne_zero (NNReal.coe_pos.1 hδ).ne'), div_inv_eq_mul]
  norm_cast
  split_ifs with h₁ h₂
  · exact top_le_iff.1 (n.top.symm.le.trans (iSup_le fun b =>
      le_biSup n.step ((key b).2 (.inl h₁))))
  · exact le_antisymm (iSup₂_le fun b hb => n.anti (((key b).1 hb).resolve_left h₁).2)
      (le_biSup n.step ((key ((⌈a⌉ - θ) * δ)).2 (.inr ⟨h₂, le_rfl⟩)))
  · exact iSup₂_eq_bot.2 fun b hb => (h₂ (((key b).1 hb).resolve_left h₁).1).elim

theorem comp_reflectedClippedFloor_step (hδ : 0 < δ) (n' : M.F) {m : ℤ} (low : -(R : ℤ) < m) (high : m ≤ R) :
    (Filtration2.comp _ (reflectedClippedFloor_admissible (θ := θ) (R := R) hδ) n').step (1 - m) = ⨆ b > -((m - θ) * δ), n'.step b := by
  refine iSup_congr fun b => iSup_congr_Prop ?_ fun _ => rfl
  obtain ⟨k, hk⟩ : ∃ k : ℤ, clippedFloor δ θ R (-b) = k := ⟨_, rfl⟩
  have h := le_clippedFloor_iff (θ := θ) (R := R) hδ (m := m) (a := -b)
  rw [or_iff_right (by omega), and_iff_right high] at h
  simp only [Set.mem_ofPred_eq, gt_iff_lt]
  rw [neg_lt, ← not_le, ← h, not_le, hk]
  norm_cast
  omega

end LocalModels.JointFiltration
end AuxiliaryTheory
