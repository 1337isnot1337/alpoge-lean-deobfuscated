/- Reading edition
Defines a floor clipped to the interval from −R to R, proves membership and measurability,
and shows grading representations survive shifts, gluing along pieces, and changes on
small measurable sets.
-/

module

public import P.PrimeCoordinates.R.RoundedCellConstruction
public import P.Filtrations.F.FlatRepresentationsAndBlockSums

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
open LocalModels
open Set Filtration2.Flat

def clippedFloor2 (R : ℕ) (x : ℝ) : ℤ := ⌊max (-(R : ℝ)) (min R x)⌋

theorem le_clipped_floor_iff {R : ℕ} {x : ℝ} {k : ℤ} :
    k ≤ clippedFloor2 R x ↔ (k : ℝ) ≤ -R ∨ (k : ℝ) ≤ R ∧ k ≤ x := by
  rw [clippedFloor2, Int.le_floor, le_max_iff, le_min_iff]

theorem clipped_floor_mem_Icc (R : ℕ) (x : ℝ) : clippedFloor2 R x ∈ Finset.Icc (-(R : ℤ)) R := by
  refine Finset.mem_Icc.2 ⟨le_clipped_floor_iff.2 (.inl (by simp)), ?_⟩
  rw [clippedFloor2, Int.floor_le_iff]
  push_cast
  exact (max_le (by linarith [R.cast_nonneg (α := ℝ)]) (min_le_left _ x)).trans_lt (lt_add_one _)

theorem clipped_floor_eq_floor {R : ℕ} {x : ℝ} (h : |x| ≤ R) : clippedFloor2 R x = ⌊x⌋ := by
  rw [clippedFloor2, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

theorem measurable_clipped_floor (R : ℕ) : Measurable fun x => (clippedFloor2 R x : ℝ) :=
  measurable_from_top.comp (measurable_const.max (measurable_const.min measurable_id)).floor

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  [IsFiniteMeasure ν] {Φ : Filtration2.Flat (M.Sub Unit) ν} {f : Ω → ℝ}

theorem rep_normalize_trunc {x : M.F} (hx : Φ.Rep f x) (R : ℕ) :
    Φ.Rep (fun ω => clippedFloor2 R (f ω)) (normalizeTrunc R x) := by
  have hm := (measurable_clipped_floor R).comp (Φ.measurable_coe_real hx)
  refine rep_of_superlevel_steps hm (.of_bound hm.aestronglyMeasurable R (ae_of_all _ fun ω => ?_)) fun a => ?_
  · rw [Real.norm_eq_abs]
    exact_mod_cast abs_le.2 (Finset.mem_Icc.1 (clipped_floor_mem_Icc R (f ω)))
  simp only [normalizeTrunc, Filtration2.step_discretize, Filtration2.step_truncate, zero_add, one_mul, sub_zero, div_one,
    NNReal.coe_natCast]
  split_ifs with h₁ h₂ <;> [refine Φ.consistentBlockSum_univ.congr ?_; refine (consistentBlockSum_superlevel hx _).congr ?_;
    refine Φ.consistentBlockSum_empty.congr ?_] <;> ext <;> simp [*, ← Int.ceil_le, le_clipped_floor_iff]

structure GradingRep (Φ : Filtration2.Flat (M.Sub Unit) ν) (c : LocalModels.CellDecomposition M) (μ : Ω → ℤ) : Prop where
  z : ∀ t : ℝ, Φ.consistentBlockSum {ω | t ≤ μ ω} (c.z.step t)
  z' : ∀ t : ℝ, Φ.consistentBlockSum {ω | t ≤ -μ ω} (c.z'.step t)

theorem IsRoundedCell.grading_rep {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : LocalModels.CellDecomposition M}
    (h : IsRoundedCell n n' κ θ R c) (hn : Φ.Rep f n) (hn' : Φ.Rep (fun ω => -f ω) n') :
    GradingRep Φ c fun ω => clippedFloor2 R (κ * f ω + θ) := by
  have hz : Φ.Rep (fun ω => clippedFloor2 R (κ * f ω + θ)) c.z := by
    rw [h.z]
    exact rep_normalize_trunc (Filtration2.Flat.translate2 (Φ.smul κ hn) θ) R
  obtain ⟨u, hu⟩ := Φ.ex (Φ.measurable_coe_real hz).neg (Φ.memLp hz).neg
  have hz' : c.z' = u := h.zPrime_eq_of_isOpposite (Filtration2.Flat.of_equiv2 hz hu) (Filtration2.Flat.eval_pairing_cancels hn hn' hu)
  exact ⟨Filtration2.Flat.consistentBlockSum_superlevel hz, fun t => hz' ▸ Filtration2.Flat.consistentBlockSum_superlevel hu t⟩

variable {e c c' : LocalModels.CellDecomposition M} {μ φ ψ : Ω → ℤ}
theorem GradingRep.gradedPiece (h : GradingRep Φ e μ) (m : ℤ) : Φ.consistentBlockSum {ω | μ ω = m} (gradedPiece e m) := by
  refine ((h.z m).inf2 (h.z' (-m))).congr ?_
  ext
  simp [le_antisymm_iff, and_comm]

omit [IsFiniteMeasure ν] in
theorem GradingRep.shift (h : GradingRep Φ c φ) (k : ℤ) : GradingRep Φ (shiftCell c k) fun ω => φ ω + k := by
  refine ⟨fun t => (h.z _).congr ?_, fun t => (h.z' _).congr ?_⟩ <;>
    ext <;> simp only [mem_ofPred_eq] <;> push_cast <;> constructor <;> intro <;> linarith

private theorem grading_rep_of_pieces (he : GradingRep Φ e μ) (hμ : ∀ ω, μ ω ∈ pieceRange e) {x : M.F} {xs : ℤ → M.F}
    (hx : Filtration2.CancelsOnSteps e.z e.z' x) {t : ℝ} (eq : ∀ m, x.step t ⊓ gradedPiece e m = (xs m).step t ⊓ gradedPiece e m)
    {g : ℤ → Ω → ℝ} (hg : ∀ m, Φ.consistentBlockSum {ω | t ≤ g m ω} ((xs m).step t)) :
    Φ.consistentBlockSum {ω | t ≤ g (μ ω) ω} (x.step t) := by
  rw [eq_sup_inf_pieces (hx t), Finset.sup_congr rfl fun m _ => eq m]
  refine (consistentBlockSum.finset_sup2 _ fun m _ => (hg m).inf2 (he.gradedPiece m)).congr ?_
  ext ω
  simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop]
  exact ⟨fun ⟨m, _, h₁, h₂⟩ => h₂ ▸ h₁, fun h₁ => ⟨μ ω, hμ ω, h₁, rfl⟩⟩

theorem GluedAlongPieces.grading_rep {cs : ℤ → LocalModels.CellDecomposition M} (h : GluedAlongPieces e c cs) (he : GradingRep Φ e μ) (hμ : ∀ ω, μ ω ∈ pieceRange e)
    {φ : ℤ → Ω → ℤ} (hcs : ∀ m, GradingRep Φ (cs m) (φ m)) : GradingRep Φ c fun ω => φ (μ ω) ω :=
  ⟨fun t => grading_rep_of_pieces he hμ h.eval_pairing_cancels.1 (fun m => (h.eq m t).1) fun m => (hcs m).z t,
    fun t => grading_rep_of_pieces he hμ h.eval_pairing_cancels.2 (fun m => (h.eq m t).2) fun m => (hcs m).z' t⟩

theorem GradingRep.dist_jet_step_le_of_agree_off [Infinite K] {Λ : FrobeniusData K} (h : GradingRep Φ c φ) (h' : GradingRep Φ c' ψ) {B : Set Ω}
    (hB : MeasurableSet B) (eq : ∀ ω ∉ B, φ ω = ψ ω) (ξ : ProjectiveFiltration Λ M) (j : ℕ) (s : OnePoint K)
    (a : ℝ) : ValuedLattice.dist2 ((ξ.gradedJetSpace j s c).step a) ((ξ.gradedJetSpace j s c').step a) ≤ 4 * ν.real B := by
  obtain ⟨S, hS⟩ := Φ.exists_consistentBlockSum hB.compl
  obtain ⟨T, hT⟩ := Φ.exists_consistentBlockSum hB
  have hT' : Φ.consistentBlockSum Bᶜᶜ T := hT.congr (compl_compl B).symm
  have off : ∀ {t : ℝ} {u v : Ω → ℝ} {U V}, Φ.consistentBlockSum {ω | t ≤ u ω} U → Φ.consistentBlockSum {ω | t ≤ v ω} V →
      (∀ ω ∉ B, u ω = v ω) → U ⊓ S = V ⊓ S := fun hU hV huv =>
    (hU.inf2 hS).unique2 ((hV.inf2 hS).congr (by ext ω; simp +contextual [huv ω]))
  refine (ξ.gradedJetSpace_dist_le_four_dim j s c c' (hS.isCompl_step_of_no_atom hT') (fun a => ?_) (fun a => ?_) a).trans_eq ?_
  · exact ⟨hS.split hT' (h.z a), hS.split hT' (h.z' a), hS.split hT' (h'.z a),
      hS.split hT' (h'.z' a)⟩
  · exact ⟨off (h.z a) (h'.z a) fun ω hω => by simp [eq ω hω],
      off (h.z' a) (h'.z' a) fun ω hω => by simp [eq ω hω]⟩
  · rw [← FiniteRankModel.val_eq_dim, hT.val_eq_measure]

end AuxiliaryTheory.PrimeCoordinates
