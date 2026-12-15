/- Reading edition
Embeds a planar grid with signed unit vectors and diagonal corners, bounds line and
diagonal tensor values in flat valuations, and controls grid sums of tensors uniformly up
to a constant.
-/

module

public import P.Auxiliary.L.LabeledTensorValuationGridBounds
public import P.Auxiliary.W.WeightedEdgeDiagonalTensorBounds

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

open TensorWordExpansion

noncomputable def signedBasisVector (l : CellSide) : EuclideanPlane := EuclideanSpace.single l.1 (if l.2 then 1 else -1)

namespace ThreeStepRestriction

variable {m : ℕ}

def diagonalCorner (m : ℕ) (e b : Bool) : ExtendedGridPoint m := gridCorner m (!b) (e != b)

def diagonal2 (m : ℕ) (A : Type) [DecidableEq A] : (ExtendedGridPoint m → Bool → A) → ℚ := edgeDiagonal (diagonalCorner m) fun _ => A

def lineDiagonalTensor (m : ℕ) (A B : Type) [DecidableEq A] [DecidableEq B] : (ExtendedGridPoint m → (Compatibility (2 * m) → A) × (Bool → B)) → ℚ :=
  tensor2 (push boundaryTarget (line_estimates (2 * m) A)) (diagonal2 m B)

section
variable {P A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem val_diagonal [Nonempty A] (F : TensorValuation (ExtendedGridPoint m)) :
    F.val (mkLabeled (diagonal2 m A) id) = diagonalCost F.d * Real.log (Fintype.card A) := by
  rw [diagonal2, F.edgeDiagonal]
  simp only [Fintype.sum_bool, diagonalCorner, diagonalCost, id]
  simp only [Bool.not_false, Bool.not_true, Bool.bne_false, bne_self_eq_false, Bool.bne_true]
  ring

theorem line_estimates_le_val [Nonempty A] {g : ℕ} (F : TensorValuation P) (y : Compatibility g → P) :
    ∑ e : Fin 2 × Fin g, F.d (y (e.1, false, e.2)) (y (e.1, true, e.2)) * Real.log (Fintype.card A) ≤
      F.val (mkLabeled (line_estimates g A) y) := by
  rw [← F.edgeDiagonal (fun (e : Fin 2 × Fin g) b => ((e.1, b, e.2) : Compatibility g)) (fun _ => A) y]
  refine F.upper_companion (RatRestricts.sub' (fun e z => z (e.1, e.2.2)) fun z => ?_) y
  simp only [edgeDiagonal, line_estimates, Prod.forall]
  exact if_congr (forall₂_congr fun _ _ => eq_comm) rfl rfl

theorem dist_line_endpoints (hm : 0 < m) (i : Fin 2) (j : Fin (2 * m)) :
    dist (extendedGridEmbedding (boundaryTarget (i, false, j))) (extendedGridEmbedding (boundaryTarget (i, true, j))) = 2 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  fin_cases i <;> simp [extendedGridEmbedding, boundaryTarget, Real.dist_eq] <;> field_simp <;> ring

theorem dist_diagonal_corners (hm : 0 < m) (a b : Bool) :
    dist (extendedGridEmbedding (gridCorner m a b)) (extendedGridEmbedding (gridCorner m (!a) (!b))) = 4 * √2 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have : 4 * √2 * (4 * √2) = 32 := by nlinarith
  rw [this]
  cases a <;> cases b <;> simp [extendedGridEmbedding, gridCorner, Real.dist_eq, mul_div_assoc, div_self hm'] <;> norm_num

theorem lineDiagonal_lower_bound [Nonempty A] [Nonempty B] (hm : 0 < m) (F : Flat) :
    8 * m * Real.log (Fintype.card A) + 8 * √2 * Real.log (Fintype.card B) ≤
      (F.comap2 extendedGridEmbedding).val (mkLabeled (lineDiagonalTensor m A B) id) := by
  have h1 : line_estimates (2 * m) A ≠ 0 := fun h => by
    simpa [line_estimates] using congrFun h fun _ => Classical.arbitrary A
  have h2 : diagonal2 m B ≠ 0 := fun h => by
    simpa [diagonal2, edgeDiagonal] using congrFun h fun _ _ => Classical.arbitrary B
  rw [lineDiagonalTensor, TensorValuation.mul _ _ _ _ (push_ne_zero h1 _) h2, val_diagonal, TensorValuation.push']
  refine add_le_add (le_trans (le_of_eq ?_) (line_estimates_le_val _ _)) (le_of_eq ?_)
  · simp only [TensorValuation.comap_d, F.distEq, Function.comp, id, dist_line_endpoints hm]
    simp
    ring
  · have h3 := dist_diagonal_corners hm true true
    have h4 := dist_diagonal_corners hm true false
    simp only [Bool.not_true, Bool.not_false] at h3 h4
    simp only [diagonalCost, TensorValuation.comap_d, F.distEq, h3, h4]
    ring

end

section
variable {Q : Type} [Fintype Q]

theorem exists_integral_nonzero_equiv [Nonempty Q] (D : (CellSide → Q) → ℚ) : ∃ D' : (CellSide → Q) → ℚ, Integral D' ∧ D' ≠ 0 ∧
    ∀ (P : Type) (F : TensorValuation P) (y : CellSide → P), F.val (mkLabeled D' y) = F.val (mkLabeled D y) := by
  by_cases hD : D = 0
  · refine ⟨fun _ => 1, fun _ => ⟨1, by simp⟩, fun h => by simpa using congrFun h fun _ => Classical.arbitrary Q,
      fun P F y => ?_⟩
    rw [hD, F.zero]
    refine le_antisymm ?_ (F.nonneg2 _)
    have h := F.upper_companion (S := fun _ : CellSide → Q => 1) (T := diagonalIndicator (A := Unit) univ)
      (RatRestricts.sub' (fun _ _ => ()) fun _ => by simp [diagonalIndicator]) y
    simpa [F.scaleParameter] using h
  · obtain ⟨q, hq, hint⟩ := exists_integral_scaling D
    have hq' : (q : ℚ) ≠ 0 := by positivity
    exact ⟨_, hint, smul_ne_zero hq' hD, fun P F y => F.smul hq' D y⟩

def gradedFamily (m : ℕ) (D : (CellSide → Q) → ℚ) : (ExtendedGridPoint m → Σ _ : ImportedHeightTransferSite (2 * m), CellSide → Q) → ℚ :=
  sigmaTensor (X := fun (_ : ImportedHeightTransferSite (2 * m)) (_ : ExtendedGridPoint m) => CellSide → Q) fun α => push (target α) D

theorem integral_gridSum {D : (CellSide → Q) → ℚ} (h : Integral D) : Integral (gradedFamily m D) :=
  Integral.sigmaTensor fun _ => h.push _

theorem gridSum_ne_zero (hm : 0 < m) {D : (CellSide → Q) → ℚ} (h : D ≠ 0) : gradedFamily m D ≠ 0 :=
  (IntRestricts.le_sigma_component _ fun _ => ⟨0, by omega⟩).upper_companion.ne_zero_of_ne_zero (push_ne_zero h _)

theorem val_le_gridSum (F : TensorValuation (ExtendedGridPoint m)) (D : (CellSide → Q) → ℚ) (α : ImportedHeightTransferSite (2 * m)) :
    F.val (mkLabeled D (target α)) ≤ F.val (mkLabeled (gradedFamily m D) id) := by
  refine le_trans (le_of_eq ?_) (F.val_le_pi _ id α)
  rw [F.push']
  rfl

theorem embed_target (hm : 0 < m) (α : ImportedHeightTransferSite (2 * m)) (l : CellSide) :
    extendedGridEmbedding (target α l) = signedBasisVector l + WithLp.toLp 2 fun i => (α i : ℝ) / m - 1 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  ext i
  obtain ⟨i', b⟩ := l
  by_cases h : i = i'
  · subst h
    cases b <;> simp [extendedGridEmbedding, target, signedBasisVector] <;> field_simp <;> ring
  · simp [extendedGridEmbedding, target, signedBasisVector, h]
    field_simp
    ring

end

def offDiagonalPairs (m : ℕ) : Finset (ExtendedGridPoint m × ExtendedGridPoint m) :=
  {e | e.1 ≠ e.2 ∧ ∀ a b, e ≠ (gridCorner m a b, gridCorner m (!a) (!b))}

noncomputable def pairDist (e : ExtendedGridPoint m × ExtendedGridPoint m) : ℝ := dist (extendedGridEmbedding e.1) (extendedGridEmbedding e.2)

theorem pairDist_pos (hm : 0 < m) : ∀ e ∈ offDiagonalPairs m, 0 < pairDist e := by
  intro e he
  refine dist_pos.2 fun h => (mem_filter.1 he).2.1 (funext fun i => Fin.ext ?_)
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have : (e.1 i : ℝ) / m - 2 = (e.2 i : ℝ) / m - 2 := congrArg (fun p : EuclideanPlane => p i) h
  exact_mod_cast (div_left_inj' hm').1 (sub_left_injective this)

theorem offDiagonalPairs_nonempty (hm : 0 < m) : (offDiagonalPairs m).Nonempty := by
  refine ⟨(fun _ => ⟨1, by omega⟩, fun _ => 0), mem_filter.2 ⟨mem_univ _, fun h => ?_, fun a b h => ?_⟩⟩
  · simpa using congrArg Fin.val (congrFun h 0)
  · have := congrArg Fin.val (congrFun (congrArg Prod.fst h) 0)
    cases a <;> simp [gridCorner] at this
    omega

theorem scaled_bounded_of_pair_le (F : TensorValuation (ExtendedGridPoint m)) {s : ℝ} (hs : 0 < s) (h : ∀ e ∈ offDiagonalPairs m, F.d e.1 e.2 ≤ s * pairDist e) :
    BoundedOffDiagonals (F.scale_transfer_props s⁻¹ (inv_nonneg.2 hs.le)).d := by
  intro p q hpq
  rw [TensorValuation.scale_d, inv_mul_le_iff₀ hs]
  by_cases hp : p = q
  · rw [hp, F.d_self, dist_self, mul_zero]
  · exact h (p, q) (mem_filter.2 ⟨mem_univ _, hp, hpq⟩)

theorem exists_uniform_grid_bounds (hm : 0 < m) : ∃ c : ℝ, ∀ F : Flat,
    (∀ (Q : Type) [Fintype Q] (D : (CellSide → Q) → ℚ),
      (F.comap2 extendedGridEmbedding).val (mkLabeled (gradedFamily m D) id) ≤ F.val (mkLabeled D signedBasisVector) + c) ∧
    ∀ u : ℝ, 0 ≤ u → (F.comap2 extendedGridEmbedding).val (mkLabeled (weightedEdgeTensor (offDiagonalPairs m) pairDist u) id) ≤ u + c := by
  set G : ℝ := ∑ v : ExtendedGridPoint m, dist (extendedGridEmbedding (0 : ExtendedGridPoint m)) (extendedGridEmbedding v)
  set L : ℝ := ∑ e : ExtendedGridPoint m × ExtendedGridPoint m, pairDist e
  have hG : 0 ≤ G := sum_nonneg fun _ _ => dist_nonneg
  have hL : 0 ≤ L := sum_nonneg fun _ _ => dist_nonneg
  have h1 : 0 ≤ Real.log (Fintype.card (ImportedHeightTransferSite (2 * m))) := Real.log_natCast_nonneg _
  have h2 : 0 ≤ Real.log #(offDiagonalPairs m) := Real.log_natCast_nonneg _
  refine ⟨G * Real.log (Fintype.card (ImportedHeightTransferSite (2 * m))) + (L + G * Real.log #(offDiagonalPairs m)), fun F => ?_⟩
  have hg : (F.comap2 extendedGridEmbedding).g (id : ExtendedGridPoint m → ExtendedGridPoint m) ≤ G := by
    simpa [F.distEq] using (F.comap2 extendedGridEmbedding).g_le_sum_d (id : ExtendedGridPoint m → ExtendedGridPoint m) 0
  refine ⟨fun Q _ D => ?_, fun u hu => ?_⟩
  · refine ((F.comap2 extendedGridEmbedding).val_pi_le _ id (F.nonneg2 (mkLabeled D signedBasisVector)) fun α => le_of_eq ?_).trans ?_
    · rw [TensorValuation.push', TensorValuation.comap_val,
        ← F.val_translate (mkLabeled D signedBasisVector) (WithLp.toLp 2 fun i => (α i : ℝ) / m - 1)]
      congr 2
      exact funext fun l => embed_target hm α l
    · have := mul_le_mul_of_nonneg_right hg h1
      have := mul_nonneg hG h2
      linarith
  · refine ((F.comap2 extendedGridEmbedding).weighted_edge_tensor_val_le hu hL fun e he => ⟨pairDist_pos hm e he, ?_, ?_⟩).trans ?_
    · exact single_le_sum (f := pairDist) (fun _ _ => dist_nonneg) (mem_univ e)
    · rw [TensorValuation.comap_d, F.distEq]
      rfl
    · have := mul_le_mul_of_nonneg_right hg h2
      have := mul_nonneg hG h1
      linarith

end ThreeStepRestriction

end AuxiliaryTheory
