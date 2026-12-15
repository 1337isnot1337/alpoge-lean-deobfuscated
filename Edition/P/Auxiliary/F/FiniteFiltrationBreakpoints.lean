/- Reading edition
Extends filtration comparisons from dense sets and represents finite-range filtrations by
strictly increasing breakpoints obtained from the greatest indices supporting nonbottom
steps.
-/

module

public import P.Auxiliary.F.FiltrationTailCriteria

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.FiltrationCriteria
open ValuedLattice CompleteValuedLattice

variable {L : Type*} [CompleteValuedLattice L]

theorem step_le_of_dense {x y : Filtration2 L} {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, x.step a ≤ y.step a) (a : ℝ) :
    x.step a ≤ y.step a := by
  refine le_pointInsertion y fun b hb => ?_
  obtain ⟨d, hd, hBounded3, hda⟩ := hD.exists_between hb
  exact (x.anti hda.le).trans ((h d hd).trans (y.anti hBounded3.le))

theorem exists_step_eq_top_of_finite_range {x : Filtration2 L} (hx : (range x.step).Finite) : ∃ a, x.step a = ⊤ := by
  obtain ⟨a, -, hmax⟩ := Set.Finite.exists_maximalFor' x.step univ (by rwa [image_univ]) univ_nonempty
  refine ⟨a, top_le_iff.1 ?_⟩
  rw [← x.top]
  refine iSup_le fun b => ?_
  rcases le_total a b with h | h
  · exact x.anti h
  · exact hmax (mem_univ b) (x.anti h)

def lastSupportingIndex (x : Filtration2 L) (S : L) : ℝ := sSup {b | S ≤ x.step b}

theorem isGreatest_lastSupportingIndex (x : Filtration2 L) {a : ℝ} (ha : x.step a ≠ ⊥) :
    IsGreatest {b | x.step a ≤ x.step b} (lastSupportingIndex x (x.step a)) := by
  have bdd : BddAbove {b | x.step a ≤ x.step b} := by
    by_contra h
    refine ha (le_bot_iff.1 ?_)
    rw [← x.bot]
    refine le_iInf fun b => ?_
    obtain ⟨c, hc, hbc⟩ := not_bddAbove_iff.1 h b
    exact le_trans hc (x.anti hbc.le)
  have lub := isLUB_csSup ⟨a, le_refl (x.step a)⟩ bdd
  refine ⟨le_pointInsertion x fun b hb => ?_, lub.1⟩
  obtain ⟨c, hc, hbc⟩ := (lt_isLUB_iff lub).1 hb
  exact le_trans hc (x.anti hbc.le)

theorem exists_lp_isometry_of_opposite_pairs {x : Filtration2 L} (hx : (range x.step).Finite) : ∃ B : Finset ℝ, (∃ b ∈ B, x.step b = ⊤) ∧
    ∀ a, x.step a ≠ ⊥ → ∃ b ∈ B, a ≤ b ∧ x.step a ≤ x.step b := by
  obtain ⟨a₀, h₀⟩ := exists_step_eq_top_of_finite_range hx
  refine ⟨insert a₀ (hx.toFinset.image (lastSupportingIndex x)), ⟨a₀, by simp, h₀⟩, fun a ha => ?_⟩
  have h := isGreatest_lastSupportingIndex x ha
  exact ⟨_, by simp, h.2 (le_refl (x.step a)), h.1⟩

theorem exists_finite_step_representation {x : Filtration2 L} (hx : (range x.step).Finite) : ∃ (n : ℕ) (β : Fin (n + 1) → ℝ),
    StrictMono β ∧ x.step (β 0) = ⊤ ∧ ∀ a, x.step a = ⨆ i, ⨆ _ : a ≤ β i, x.step (β i) := by
  obtain ⟨B, ⟨b₀, hb₀, top⟩, hB⟩ := exists_lp_isometry_of_opposite_pairs hx
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2 ⟨b₀, hb₀⟩)
  have jet_block_map_eq_top {b : ℝ} (hb : b ∈ B) : ∃ i, B.orderEmbOfFin hn i = b := by
    rwa [← Finset.mem_coe, ← B.range_orderEmbOfFin hn] at hb
  refine ⟨n, B.orderEmbOfFin hn, (B.orderEmbOfFin hn).strictMono, ?_, fun a => ?_⟩
  · obtain ⟨i, rfl⟩ := jet_block_map_eq_top hb₀
    exact top_le_iff.1 (top.ge.trans (x.anti ((B.orderEmbOfFin hn).monotone (Fin.zero_le i))))
  · refine le_antisymm ?_ (iSup₂_le fun i hi => x.anti hi)
    by_cases ha : x.step a = ⊥
    · exact ha.trans_le bot_le
    · obtain ⟨b, hb, hab, hle⟩ := hB a ha
      obtain ⟨i, rfl⟩ := jet_block_map_eq_top hb
      exact le_iSup₂_of_le i hab hle

end AuxiliaryTheory.FiltrationCriteria
