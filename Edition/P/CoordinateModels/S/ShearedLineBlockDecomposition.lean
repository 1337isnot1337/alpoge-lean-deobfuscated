/- Reading edition
Shows the full 0-basis line over ZMod p^(m+1) and its p^m-shear share join and meet
with splitBlock p m and that line. For a modular embedding ζ, proves box-sum identities
for splitBlock p m and the sheared pair, plus step cancellation at l = 0 or 1.
-/

module

public import P.CoordinateModels.M.ModularEmbeddingConsequences
public import P.CoordinateModels.C.CoordinateSupportedSubmodules
import P.CoordinateModels.P.PrimePowerCoordinateBoxes

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.FrameEstimates
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime]

abbrev splitBlock (p m : ℕ) : Condition p m := cyclicSubmodule (basisVector 0) m ⊔ cyclicSubmodule (basisVector 1) 1

theorem split_block_fg : (splitBlock p m).FG := (linePoint_fg _ _).sup (linePoint_fg _ _)

omit [Fact p.Prime] in
theorem line_point_le_span (a : LevelVector p m) (i : ℕ) : cyclicSubmodule a i ≤ .span _ {a} :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a))

omit [Fact p.Prime] in
theorem line_point_le_hyp_of_ne {a b : ℕ} (h : a ≠ b) (i : ℕ) : cyclicSubmodule (basisVector a : LevelVector p m) i ≤ hyp 1 b :=
  (line_point_le_span _ i).trans ((Submodule.span_singleton_le_iff_mem _ _).2 (SupportedCoordinates.mem_hyp_iff.2 (by simp [h])))

theorem disjoint_basis_families (i i' : ℕ) : Disjoint (cyclicSubmodule (basisVector 0 : LevelVector p m) i) (cyclicSubmodule (basisVector 1) i') :=
  (isCompl_span_hyp (1 : LinearGroup p m) 0).disjoint.mono (line_point_le_span _ i) (line_point_le_hyp_of_ne one_ne_zero i')

theorem sheared_line_sup_eq : cyclicSubmodule (basisVector 0 : LevelVector p m) (m + 1) ⊔ cyclicSubmodule (basisVector 0 + (p ^ m : ZMod (p ^ (m + 1))) • basisVector 1) (m + 1) =
    splitBlock p m ⊔ cyclicSubmodule (basisVector 0) (m + 1) := by
  rw [splitBlock, sup_right_comm, sup_eq_right.2 (linePoint_mono _ m.le_succ), linePoint_full, linePoint_full, cyclicSubmodule, Nat.add_sub_cancel]
  have self := fun v : LevelVector p m => Submodule.mem_span_singleton_self (R := ZMod (p ^ (m + 1))) v
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;> rw [Submodule.span_singleton_le_iff_mem]
  · exact add_mem (Submodule.mem_sup_left (self _)) (Submodule.mem_sup_right (self _))
  · exact (add_mem_cancel_left (Submodule.mem_sup_left (self _))).1 (Submodule.mem_sup_right (self _))

theorem sheared_line_inf_eq : cyclicSubmodule (basisVector 0 : LevelVector p m) (m + 1) ⊓ cyclicSubmodule (basisVector 0 + (p ^ m : ZMod (p ^ (m + 1))) • basisVector 1) (m + 1) =
    splitBlock p m ⊓ cyclicSubmodule (basisVector 0) (m + 1) := by
  rw [splitBlock, sup_inf_assoc_of_le _ (linePoint_mono _ m.le_succ), (disjoint_basis_families (m + 1) 1).symm.eq_bot, sup_bot_eq]
  refine le_antisymm ?_ (le_inf (linePoint_mono _ m.le_succ) ?_)
  · rw [linePoint_full, linePoint_full]
    rintro _ ⟨hw, hw'⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw'
    have one : (p : ZMod (p ^ (m + 1))) ^ m * c = 0 := by
      have off := SupportedCoordinates.mem_hyp_iff.1 (line_point_le_hyp_of_ne zero_ne_one (m + 1) (linePoint_full (basisVector 0 : LevelVector p m) ▸ hw))
      rw [Finsupp.smul_apply, Finsupp.add_apply, Finsupp.smul_apply] at off
      simpa [mul_comm] using off
    obtain ⟨e, rfl⟩ := (CoordinateBoxes.prime_pow_dvd_pow_mul_iff le_rfl m c).1 (CoordinateBoxes.modulus_pow_dvd_iff_zero.2 one)
    rw [smul_add, smul_smul, mul_comm _ (_ ^ m), one, _root_.zero_smul, add_zero, mul_comm, mul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [linePoint_full, cyclicSubmodule, Nat.add_sub_cancel_left, pow_one, Submodule.span_singleton_le_iff_mem,
      Submodule.mem_span_singleton]
    refine ⟨p, ?_⟩
    rw [smul_add, smul_smul, ← pow_succ', CoordinateBoxes.prime_pow_eq_zero_of_le_exponent le_rfl, _root_.zero_smul, add_zero]

variable {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} {ζ : Condition p m → M.F} (h : IsModularEmbedding m κ ζ)
include h

theorem zeta_split_block_eq_sum : ζ (cyclicSubmodule (basisVector 0) m) ⊞₂ ζ (cyclicSubmodule (basisVector 1) 1) = ζ (splitBlock p m) :=
  h.zeta_sup_of_disjoint (.inl (linePoint_fg _ _)) (.inl (linePoint_fg _ _)) (disjoint_basis_families _ _)

theorem zeta_sheared_pair_eq : ζ (cyclicSubmodule (basisVector 0) (m + 1)) ⊞₂ ζ (cyclicSubmodule (basisVector 0 + (p ^ m : ZMod (p ^ (m + 1))) • basisVector 1) (m + 1)) =
    ζ (splitBlock p m) ⊞₂ ζ (cyclicSubmodule (basisVector 0) (m + 1)) := by
  rw [h.mod _ _ (.inl (linePoint_fg _ _)) (.inl (linePoint_fg _ _)), h.mod _ _ (.inl split_block_fg) (.inl (linePoint_fg _ _)), sheared_line_sup_eq,
    sheared_line_inf_eq]

theorem line_cancels_on_steps {l : ℕ} (hl : l = 0 ∨ l = 1) :
    Filtration2.CancelsOnSteps (ζ (cyclicSubmodule (basisVector l) (m + 1))) (ζ (hyp 1 l)) (ζ (splitBlock p m)) := by
  rw [linePoint_full]
  refine h.cancelsOnSteps_of_split (Submodule.fg_span_singleton _) (cofinite_hyp 1 l) (isCompl_span_hyp 1 l) (.inl split_block_fg)
    (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  rcases hl with rfl | rfl
  · exact sup_le_sup (le_inf le_sup_left (line_point_le_span _ _)) (le_inf le_sup_right (line_point_le_hyp_of_ne one_ne_zero _))
  · rw [sup_comm (splitBlock p m ⊓ _)]
    exact sup_le_sup (le_inf le_sup_left (line_point_le_hyp_of_ne zero_ne_one _)) (le_inf le_sup_right (line_point_le_span _ _))

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.FrameEstimates
