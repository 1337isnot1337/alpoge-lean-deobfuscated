/- Reading edition
Builds projections onto graded pieces of a cell decomposition and proves that split
subobjects equal the supremum of their graded intersections, with additive valuations and
gram sums over the piece range.
-/

module

public import P.PrimeCoordinates.P.PrimePowerCellsAndGluing
public import P.Auxiliary.O.OppositeFiltrationsAndCellSplits
public import P.Auxiliary.I.InvariantSubspacesAndIdempotents

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (e : LocalModels.CellDecomposition M) {S T : M.Sub Unit}

def pieceRange (e : LocalModels.CellDecomposition M) : Finset ℤ := Finset.Icc (-(e.R : ℤ)) e.R

private theorem map_finset_sup_le (u : M.toSubmoduleModel.endomorphismAlgebra) (s : Finset ℤ) {A : ℤ → M.Sub Unit}
    (h : ∀ m ∈ s, (A m).mapEnd u ≤ T) : SubmoduleModel.Sub.mapEnd u (s.sup A) ≤ T :=
  (SubmoduleModel.Sub.gc_mapEnd_comapEnd u).l_le (Finset.sup_le fun m hm => (SubmoduleModel.Sub.gc_mapEnd_comapEnd u).le_u (h m hm))

private theorem idempotent_apply_eq_self_of_mem_range {f : M.toSubmoduleModel.endomorphismAlgebra} (hf : f * f = f) {x : Unit → M.W}
    (hx : x ∈ (SubmoduleModel.Sub.mapEnd f (⊤ : M.Sub Unit)).1) : (fun i => f.1 (x i)) = x := by
  obtain ⟨y, -, rfl⟩ := hx
  exact funext fun i => LinearMap.congr_fun (congrArg Subtype.val hf) (y i)

private theorem exists_projections : ∃ π : ℤ → M.toSubmoduleModel.endomorphismAlgebra,
    (∀ m (S : M.Sub Unit), S ⊓ gradedPiece e m ≤ S.mapEnd (π m)) ∧
    (∀ m (S : M.Sub Unit), S.mapEnd (π m) ≤ gradedPiece e m) ∧
    (∀ m (S : M.Sub Unit), S ≤ gradedPiece e m → S.mapEnd (π m) ≤ S) ∧
    (∀ m m' (S : M.Sub Unit), m ≠ m' → S ≤ gradedPiece e m' → S.mapEnd (π m) ≤ ⊥) ∧
    (∀ S : M.Sub Unit, S ≤ (pieceRange e).sup fun m => S.mapEnd (π m)) ∧
    ∀ S : M.Sub Unit, Filtration2.IsCellSplit e.z e.z' S ↔ ∀ m, S.mapEnd (π m) ≤ S := by
  obtain ⟨π, idem, trace_zero_on_real_span, sum, commutant_bound_of_pow_sub, -, -, eval_pairing_cancels⟩ := e.exists_idempotent_of_opposite
  have hMapTopGraded : ∀ m, SubmoduleModel.Sub.mapEnd (π m) ⊤ = gradedPiece e m := commutant_bound_of_pow_sub
  have mem : ∀ m x, x ∈ (gradedPiece e m).1 → x ∈ (SubmoduleModel.Sub.mapEnd (π m) (⊤ : M.Sub Unit)).1 :=
    fun m x hx => by rwa [hMapTopGraded]
  refine ⟨π, fun m S x hx => ⟨x, hx.1, idempotent_apply_eq_self_of_mem_range (idem m) (mem m x hx.2)⟩,
    fun m S => (SubmoduleModel.Sub.map_end_mono _ le_top).trans (hMapTopGraded m).le, fun m S hS => ?_,
    fun m m' S hmm hS => ?_, fun S => ?_, eval_pairing_cancels⟩
  · rintro _ ⟨x, hx, rfl⟩
    show (fun i => (π m).1 (x i)) ∈ S.1
    rwa [idempotent_apply_eq_self_of_mem_range (idem m) (mem m x (hS hx))]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, -, rfl⟩ := mem m' x (hS hx)
    refine SubmoduleModel.Sub.mem_bot2.2 (funext fun i => ?_)
    exact LinearMap.congr_fun (congrArg Subtype.val (trace_zero_on_real_span m m' hmm)) (y i)
  · have key (s : Finset ℤ) : S.mapEnd (∑ m ∈ s, π m) ≤ s.sup fun m => S.mapEnd (π m) := by
      induction s using Finset.induction_on with
      | empty => simp [SubmoduleModel.Sub.mapEnd_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sup_insert]
        exact (SubmoduleModel.Sub.mapEnd_add_le _ _ S).trans (sup_le_sup_left ih _)
    simpa only [show ∑ m ∈ pieceRange e, π m = 1 from sum, SubmoduleModel.Sub.mapEnd_one] using key (pieceRange e)

variable {e}
theorem eq_sup_inf_pieces (hS : Filtration2.IsCellSplit e.z e.z' S) :
    S = (pieceRange e).sup fun m => S ⊓ gradedPiece e m := by
  obtain ⟨π, -, commutant_bound_of_pow_sub, -, -, cover, eval_pairing_cancels⟩ := exists_projections e
  exact le_antisymm ((cover S).trans (Finset.sup_mono_fun fun m _ => le_inf ((eval_pairing_cancels S).1 hS m)
    (commutant_bound_of_pow_sub m S))) (Finset.sup_le fun m _ => inf_le_left)

section ScaledLevelEstimates
variable (s : Finset ℤ) {A : ℤ → M.Sub Unit} (hA : ∀ m, A m ≤ gradedPiece e m)
include hA
theorem finset_sup_inf_piece (m : ℤ) : s.sup A ⊓ gradedPiece e m = if m ∈ s then A m else ⊥ := by
  obtain ⟨π, sub, -, self, trace_zero_on_real_span, -, -⟩ := exists_projections e
  refine le_antisymm ((sub m _).trans (map_finset_sup_le _ s fun k hk => ?_)) ?_
  · by_cases hkm2 : k = m
    · subst hkm2; simpa only [hk, ↓reduceIte] using self k _ (hA k)
    · exact (trace_zero_on_real_span m k _ (Ne.symm hkm2) (hA k)).trans bot_le
  · split_ifs with hm
    exacts [le_inf (Finset.le_sup hm) (hA m), bot_le]

theorem isCellSplit_of_le_piece (m : ℤ) : Filtration2.IsCellSplit e.z e.z' (A m) := by
  obtain ⟨π, -, -, self, trace_zero_on_real_span, -, eval_pairing_cancels⟩ := exists_projections e
  refine (eval_pairing_cancels _).2 fun k => ?_
  by_cases hkm2 : k = m
  · exact hkm2 ▸ self k _ (hA k)
  · exact (trace_zero_on_real_span k m _ hkm2 (hA m)).trans bot_le

theorem isCellSplit_finset_sup2 : Filtration2.IsCellSplit e.z e.z' (s.sup A) :=
  e.of_equiv2.isCellSplit_finset_sup s fun m _ => isCellSplit_of_le_piece hA m

theorem val_finset_sup2 : val (s.sup A) = ∑ m ∈ s, val (A m) := by
  induction s using Finset.induction_on with
  | empty => simp [CompleteValuedLattice.val_bot]
  | insert a s ha ih =>
    have meet : A a ⊓ s.sup A = ⊥ := le_bot_iff.1 <| (le_inf inf_le_right
      (inf_le_left.trans (hA a))).trans_eq (by simpa [ha] using finset_sup_inf_piece s hA a)
    have := ValuedLattice.val_sup_add_val_inf2 (A a) (s.sup A)
    rw [meet, CompleteValuedLattice.val_bot] at this
    rw [Finset.sup_insert, Finset.sum_insert ha, ← ih]
    linarith

end ScaledLevelEstimates

theorem sup_gradedPiece_eq_top (e : LocalModels.CellDecomposition M) : (pieceRange e).sup (gradedPiece e) = ⊤ := by
  simpa using (eq_sup_inf_pieces e.of_equiv2.isCellSplit_top).symm

theorem gradedPiece_eq_bot_of_not_mem {m : ℤ} (hm : m ∉ pieceRange e) : gradedPiece e m = ⊥ := by
  simpa [sup_gradedPiece_eq_top, hm] using finset_sup_inf_piece (pieceRange e) (fun k => le_refl (gradedPiece e k)) m

theorem val_eq_sum_pieces (hS : Filtration2.IsCellSplit e.z e.z' S) :
    val S = ∑ m ∈ pieceRange e, val (S ⊓ gradedPiece e m) :=
  (congrArg val (eq_sup_inf_pieces hS)).trans (val_finset_sup2 _ fun m => inf_le_right)

theorem eq_of_pieces_eq (hS : Filtration2.IsCellSplit e.z e.z' S) (hT : Filtration2.IsCellSplit e.z e.z' T)
    (h : ∀ m ∈ pieceRange e, S ⊓ gradedPiece e m = T ⊓ gradedPiece e m) : S = T :=
  (eq_sup_inf_pieces hS).trans ((Finset.sup_congr rfl h).trans (eq_sup_inf_pieces hT).symm)

def combined_hypotheses (e : LocalModels.CellDecomposition M) (m : ℤ) : M.Sub Unit := ((pieceRange e).erase m).sup (gradedPiece e)

theorem piece_inf_complement_eq_bot (e : LocalModels.CellDecomposition M) (m : ℤ) : gradedPiece e m ⊓ combined_hypotheses e m = ⊥ := by
  simpa [combined_hypotheses, inf_comm] using finset_sup_inf_piece ((pieceRange e).erase m) (fun k => le_refl (gradedPiece e k)) m

theorem eq_piece_sup_complement (hS : Filtration2.IsCellSplit e.z e.z' S) (m : ℤ) :
    S = (S ⊓ gradedPiece e m) ⊔ (S ⊓ combined_hypotheses e m) := by
  refine le_antisymm ((eq_sup_inf_pieces hS).le.trans (Finset.sup_le fun k hk => ?_))
    (sup_le inf_le_left inf_le_left)
  by_cases hkm2 : k = m
  · exact hkm2 ▸ le_sup_left
  · exact (inf_le_inf_left S (Finset.le_sup (f := gradedPiece e) (Finset.mem_erase.2 ⟨hkm2, hk⟩))).trans
      le_sup_right

theorem piece_isCellSplit_of_cancels {n n' : M.F} (h : Filtration2.IsOpposite n n') (hz : Filtration2.CancelsOnSteps n n' e.z)
    (hz' : Filtration2.CancelsOnSteps n n' e.z') (m : ℤ) : Filtration2.IsCellSplit n n' (gradedPiece e m) :=
  (h.isCellSplit_sup_inf (hz _) (hz' _)).2

theorem complement_isCellSplit_of_cancels {n n' : M.F} (h : Filtration2.IsOpposite n n') (hz : Filtration2.CancelsOnSteps n n' e.z)
    (hz' : Filtration2.CancelsOnSteps n n' e.z') (m : ℤ) : Filtration2.IsCellSplit n n' (combined_hypotheses e m) :=
  h.isCellSplit_finset_sup _ fun k _ => piece_isCellSplit_of_cancels h hz hz' k

theorem gram_indicator_eq_sum_pieces (hS : Filtration2.IsCellSplit e.z e.z' S) {x : M.F} (hx : Filtration2.CancelsOnSteps e.z e.z' x) :
    pairing2 (Filtration2.indicator2 S) x = ∑ m ∈ pieceRange e, pairing2 (Filtration2.indicator2 (S ⊓ gradedPiece e m)) x := by
  simp only [Filtration2.inner_indicator_eq_integral]
  rw [← integral_finsetSum _ fun m _ => Filtration2.integrable_centered_val_inf_step _ _]
  congr 1 with a
  rw [Finset.sum_sub_distrib, val_eq_sum_pieces (e.of_equiv2.isCellSplit_sup_inf hS (hx a)).2]
  congr 1
  · exact Finset.sum_congr rfl fun m _ => by rw [inf_right_comm]
  · split_ifs
    exacts [val_eq_sum_pieces hS, Finset.sum_const_zero.symm]

theorem gram_indicator_congr {x y : M.F} (h : ∀ a, x.step a ⊓ S = y.step a ⊓ S) :
    pairing2 (Filtration2.indicator2 S) x = pairing2 (Filtration2.indicator2 S) y := by
  simp only [Filtration2.inner_indicator_eq_integral, inf_comm S, h]

end AuxiliaryTheory.PrimeCoordinates
