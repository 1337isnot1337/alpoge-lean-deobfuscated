/- Reading edition
Studies cyclic line submodules over integers modulo prime powers, showing basis lines are
disjoint, computing sums and intersections of sheared lines, and transferring these
identities to valuations of a split block.
-/

module

public import P.CoordinateModels.T.TameSubmoduleFiltrationLawsPart2
public import P.CoordinateModels.S.SupportedCoordinateSubmodulesPart2
import P.CoordinateModels.D.DivisibilityBoxSubmodulesOverPrimePowersPart2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.FrameEstimates
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime]

abbrev splitBlock (p m : ℕ) : Condition p m := linearCombo (basisVector 0) m ⊔ linearCombo (basisVector 1) 1

theorem split_block_fg : (splitBlock p m).FG := (linePoint_fg _ _).sup (linePoint_fg _ _)

omit [Fact p.Prime] in
theorem line_point_le_span (a : LevelVector p m) (i : ℕ) : linearCombo a i ≤ .span _ {a} :=
  Submodule.span_singleton_smul_le _ _ _

omit [Fact p.Prime] in
theorem line_point_le_hyp_of_ne {a b : ℕ} (h : a ≠ b) (i : ℕ) : linearCombo (basisVector a : LevelVector p m) i ≤ hyp 1 b :=
  (line_point_le_span _ i).trans <| Submodule.span_le.2 <| Set.singleton_subset_iff.2 <|
    SupportedCoordinates.mem_hyp_iff.2 (Finsupp.single_eq_of_ne' h)

theorem disjoint_basis_families (i i' : ℕ) : Disjoint (linearCombo (basisVector 0 : LevelVector p m) i) (linearCombo (basisVector 1) i') :=
  (isCompl_span_hyp 1 0).disjoint.mono (line_point_le_span _ i) (line_point_le_hyp_of_ne one_ne_zero i')

theorem sheared_line_sup_eq :
    linearCombo (basisVector 0 : LevelVector p m) (m + 1) ⊔ linearCombo (basisVector 0 + (p ^ m : ZMod (p ^ (m + 1))) • basisVector 1) (m + 1) =
    splitBlock p m ⊔ linearCombo (basisVector 0) (m + 1) := by
  rw [splitBlock, sup_right_comm, sup_eq_right.2 (linePoint_mono _ m.le_succ), linePoint_full, linePoint_full, linearCombo,
    Nat.add_sub_cancel]
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;>
    refine (Submodule.span_singleton_le_iff_mem _ _).2 ?_
  · exact add_mem (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  · exact Submodule.mem_sup.2 ⟨_, neg_mem (Submodule.mem_span_singleton_self _), _,
      Submodule.mem_span_singleton_self _, neg_add_cancel_left _ _⟩

theorem sheared_line_inf_eq :
    linearCombo (basisVector 0 : LevelVector p m) (m + 1) ⊓ linearCombo (basisVector 0 + (p ^ m : ZMod (p ^ (m + 1))) • basisVector 1) (m + 1) =
    splitBlock p m ⊓ linearCombo (basisVector 0) (m + 1) := by
  have e : (p : ZMod (p ^ (m + 1))) • (basisVector 0 + (p : ZMod (p ^ (m + 1))) ^ m • basisVector 1 : LevelVector p m) =
      (p : ZMod (p ^ (m + 1))) • basisVector 0 := by
    rw [smul_add, smul_smul, ← pow_succ', CoordinateBoxes.prime_pow_eq_zero_of_le_exponent le_rfl, zero_smul, add_zero]
  rw [splitBlock, sup_inf_assoc_of_le _ (linePoint_mono _ m.le_succ), (disjoint_basis_families _ _).symm.eq_bot, sup_bot_eq,
    linePoint_full, linePoint_full, linearCombo, Nat.add_sub_cancel_left, pow_one]
  refine le_antisymm (fun v ⟨h0, h1⟩ => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2
    ⟨Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), by
      rw [← e]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩)
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h1
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 h0
  have h1 := congrArg (· 1) hb
  simp at h1
  obtain ⟨c, rfl⟩ := (CoordinateBoxes.prime_pow_dvd_pow_mul_iff le_rfl m a).1
    (CoordinateBoxes.modulus_pow_dvd_iff_zero.2 (by simpa [mul_comm] using h1.symm))
  rw [Nat.add_sub_cancel_left, pow_one, mul_comm, mul_smul, e]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

variable {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} {ζ : Condition p m → M.F} (h : IsModularEmbedding m κ ζ)
include h

theorem zeta_split_block_eq_sum : ζ (linearCombo (basisVector 0) m) ⊞₂ ζ (linearCombo (basisVector 1) 1) = ζ (splitBlock p m) :=
  h.zeta_sup_of_disjoint (.inl (linePoint_fg _ _)) (.inl (linePoint_fg _ _)) (disjoint_basis_families _ _)

theorem zeta_sheared_pair_eq :
    ζ (linearCombo (basisVector 0) (m + 1)) ⊞₂ ζ (linearCombo (basisVector 0 + (p ^ m : ZMod (p ^ (m + 1))) • basisVector 1) (m + 1)) =
    ζ (splitBlock p m) ⊞₂ ζ (linearCombo (basisVector 0) (m + 1)) := by
  rw [h.mod _ _ (.inl (linePoint_fg _ _)) (.inl (linePoint_fg _ _)), sheared_line_sup_eq, sheared_line_inf_eq,
    ← h.mod _ _ (.inl split_block_fg) (.inl (linePoint_fg _ _))]

theorem line_cancels_on_steps {l : ℕ} (hl : l = 0 ∨ l = 1) :
    Filtration2.CancelsOnSteps (ζ (linearCombo (basisVector l) (m + 1))) (ζ (hyp 1 l)) (ζ (splitBlock p m)) := by
  refine h.eval_pairing_cancels (linePoint_fg _ _) (cofinite_hyp 1 l) (by rw [linePoint_full]; exact isCompl_span_hyp 1 l) (.inl split_block_fg)
    (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  rcases hl with rfl | rfl
  · exact sup_le_sup (le_inf le_sup_left (linePoint_mono _ m.le_succ))
      (le_inf le_sup_right (line_point_le_hyp_of_ne one_ne_zero 1))
  · rw [sup_comm (splitBlock p m ⊓ _)]
    exact sup_le_sup (le_inf le_sup_left (line_point_le_hyp_of_ne zero_ne_one m))
      (le_inf le_sup_right (linePoint_mono _ (by omega)))

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.FrameEstimates
