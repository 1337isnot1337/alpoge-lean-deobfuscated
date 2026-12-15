/- Reading edition
Embeds a finite grid in the Euclidean plane and bounds flat valuations of line and
diagonal tensors from below via edge lengths 2 and corner distances 4√2, plus gadget
comparisons.
-/

module

public import P.Auxiliary.T.TensorWordAndGridValuationBoundsPart2
public import P.Auxiliary.W.WeightedEdgeTensorEntropyBoundsPart2

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

open TensorWordExpansion

noncomputable def signedBasisVector (l : CellSide) : EuclideanPlane := EuclideanSpace.single l.1 (if l.2 then 1 else -1)

namespace AuxiliaryBounds9

variable {m : ℕ}

def diagonalCorner (m : ℕ) (e b : Bool) : ExtendedGridPoint m := gridCorner m (!b) (e != b)

def diagonal2 (m : ℕ) (A : Type) [DecidableEq A] : (ExtendedGridPoint m → Bool → A) → ℚ :=
  edgeDiagonal (diagonalCorner m) fun _ => A

def lineDiagonalTensor (m : ℕ) (A B : Type) [DecidableEq A] [DecidableEq B] :
    (ExtendedGridPoint m → (Compatibility (2 * m) → A) × (Bool → B)) → ℚ :=
  tensor2 (push boundaryTarget (line_estimates (2 * m) A)) (diagonal2 m B)

section
variable {P A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem val_diagonal [Nonempty A] (F : TensorValuation (ExtendedGridPoint m)) :
    F.val (mkLabeled (diagonal2 m A) id) = diagonalCost F.d * Real.log (Fintype.card A) := by
  simp [diagonal2, F.edgeDiagonal, Fintype.sum_bool, diagonalCorner, diagonalCost, add_mul]

theorem line_estimates_le_val [Nonempty A] {g : ℕ} (F : TensorValuation P) (y : Compatibility g → P) :
    ∑ e : Fin 2 × Fin g,
        F.d (y (e.1, false, e.2)) (y (e.1, true, e.2)) * Real.log (Fintype.card A) ≤
      F.val (mkLabeled (line_estimates g A) y) := by
  have h :=
    F.edgeDiagonal (fun (e : Fin 2 × Fin g) (b : Bool) => ((e.1, b, e.2) : Compatibility g)) (fun _ => A) y
  exact h.symm.trans_le <| F.upper_companion (RatRestricts.sub' (fun (v : Compatibility g) x => x (v.1, v.2.2)) fun x =>
    if_congr ⟨fun h i j => (h (i, j)).symm, fun h (e : Fin 2 × Fin g) => (h e.1 e.2).symm⟩
      rfl rfl) y

theorem dist_line_endpoints (hm : 0 < m) (i : Fin 2) (j : Fin (2 * m)) :
    dist (extendedGridEmbedding (boundaryTarget (i, false, j))) (extendedGridEmbedding (boundaryTarget (i, true, j))) = 2 := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]
  fin_cases i <;> simp [Fin.sum_univ_two, extendedGridEmbedding, boundaryTarget, Real.dist_eq] <;> field_simp <;> norm_num

theorem dist_diagonal_corners (hm : 0 < m) (a b : Bool) :
    dist (extendedGridEmbedding (gridCorner m a b)) (extendedGridEmbedding (gridCorner m (!a) (!b))) = 4 * √2 := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have h2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  cases a <;> cases b <;> simp [Fin.sum_univ_two, extendedGridEmbedding, gridCorner, Real.dist_eq] <;> field_simp <;>
    norm_num <;> nlinarith

theorem lineDiagonal_lower_bound [Nonempty A] [Nonempty B] (hm : 0 < m) (F : Flat) :
    8 * m * Real.log (Fintype.card A) + 8 * √2 * Real.log (Fintype.card B) ≤
      (F.comap2 extendedGridEmbedding).val (mkLabeled (lineDiagonalTensor m A B) id) := by
  have hl : line_estimates (2 * m) A ≠ 0 := fun h => by
    simpa [line_estimates] using congrFun h fun _ => Classical.arbitrary A
  have hd : diagonal2 m B ≠ 0 := fun h => by
    simpa [diagonal2, edgeDiagonal] using congrFun h fun _ _ => Classical.arbitrary B
  rw [lineDiagonalTensor, (F.comap2 extendedGridEmbedding).mul _ _ _ (push_ne_zero hl boundaryTarget) hd, TensorValuation.push', val_diagonal]
  refine add_le_add ((le_of_eq ?_).trans (line_estimates_le_val _ _)) (le_of_eq ?_)
  · simp [F.distEq, dist_line_endpoints hm]
    ring
  · have h1 := dist_diagonal_corners hm true true
    have h2 := dist_diagonal_corners hm true false
    simp only [Bool.not_true, Bool.not_false] at h1 h2
    simp only [diagonalCost, TensorValuation.comap_d, F.distEq, h1, h2]
    ring

end

section
variable {Q : Type} [Fintype Q]

theorem exists_integral_nonzero_equiv [Nonempty Q] (D : (CellSide → Q) → ℚ) :
    ∃ D' : (CellSide → Q) → ℚ, Integral D' ∧ D' ≠ 0 ∧
    ∀ (P : Type) (F : TensorValuation P) (y : CellSide → P), F.val (mkLabeled D' y) = F.val (mkLabeled D y) := by
  by_cases hD : D = 0
  · subst hD
    refine ⟨fun _ => 1, fun _ => ⟨1, by simp⟩,
      fun h => by simpa using congrFun h fun _ => Classical.arbitrary Q, fun P F y => ?_⟩
    rw [F.zero]
    refine le_antisymm ?_ (F.nonneg2 _)
    have := F.upper_companion (RatRestricts.sub' (S := (fun _ => 1 : (CellSide → Q) → ℚ))
      (T := diagonalIndicator (A := Unit) (univ : Finset CellSide)) (fun _ _ => ()) fun x => by simp [diagonalIndicator]) y
    rw [F.scaleParameter] at this
    simpa using this
  · obtain ⟨q, hq, hi⟩ := exists_integral_scaling D
    have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
    exact ⟨_, hi, smul_ne_zero hq' hD, fun P F y => F.smul hq' D y⟩

def gradedFamily (m : ℕ) (D : (CellSide → Q) → ℚ) : (ExtendedGridPoint m → Σ _ : ImportedHeightTransferSite (2 * m), CellSide → Q) → ℚ :=
  sigmaTensor (X := fun (_ : ImportedHeightTransferSite (2 * m)) (_ : ExtendedGridPoint m) => CellSide → Q) fun α => push (target α) D

theorem integral_gridSum {D : (CellSide → Q) → ℚ} (h : Integral D) : Integral (gradedFamily m D) := by
  exact Integral.sigmaTensor fun α => h.push (target α)

theorem gridSum_ne_zero (hm : 0 < m) {D : (CellSide → Q) → ℚ} (h : D ≠ 0) : gradedFamily m D ≠ 0 := by
  have α : ImportedHeightTransferSite (2 * m) := fun _ => ⟨0, by omega⟩
  exact (IntRestricts.le_sigma_component _ α).upper_companion.ne_zero_of_ne_zero (push_ne_zero h _)

theorem val_le_gridSum (F : TensorValuation (ExtendedGridPoint m)) (D : (CellSide → Q) → ℚ) (α : ImportedHeightTransferSite (2 * m)) :
    F.val (mkLabeled D (target α)) ≤ F.val (mkLabeled (gradedFamily m D) id) := by
  exact (F.push' _ _ _).symm.trans_le (F.val_le_pi (fun α : ImportedHeightTransferSite (2 * m) => push (target α) D) id α)

theorem embed_target (hm : 0 < m) (α : ImportedHeightTransferSite (2 * m)) (l : CellSide) :
    extendedGridEmbedding (target α l) = signedBasisVector l + WithLp.toLp 2 fun i => (α i : ℝ) / m - 1 := by
  rcases l with ⟨j, _ | _⟩ <;> ext i <;> by_cases hi : i = j <;>
    simp [extendedGridEmbedding, target, signedBasisVector, hi, EuclideanSpace.single_apply] <;> field_simp <;> ring

end

def offDiagonalPairs (m : ℕ) : Finset (ExtendedGridPoint m × ExtendedGridPoint m) :=
  {e | e.1 ≠ e.2 ∧ ∀ a b, e ≠ (gridCorner m a b, gridCorner m (!a) (!b))}

noncomputable def pairDist (e : ExtendedGridPoint m × ExtendedGridPoint m) : ℝ := dist (extendedGridEmbedding e.1) (extendedGridEmbedding e.2)

theorem pairDist_pos (hm : 0 < m) : ∀ e ∈ offDiagonalPairs m, 0 < pairDist e := by
  intro e he
  simp only [offDiagonalPairs, Finset.mem_filter, Finset.mem_univ, true_and] at he
  refine dist_pos.2 fun h => he.1 (funext fun i => Fin.ext ?_)
  have := congrArg (fun v : EuclideanPlane => v i) h
  simp [extendedGridEmbedding, hm.ne'] at this
  exact_mod_cast this

theorem offDiagonalPairs_nonempty (hm : 0 < m) : (offDiagonalPairs m).Nonempty := by
  refine ⟨(fun _ => ⟨1, by omega⟩, fun _ => ⟨0, by omega⟩), ?_⟩
  simp only [offDiagonalPairs, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h => by simpa [Fin.ext_iff] using congrFun h 0, fun a b h => ?_⟩
  have := congrFun (congrArg Prod.fst h) 0
  cases a <;> simp [gridCorner, Fin.ext_iff] at this <;> omega

theorem scaled_bounded_of_pair_le (F : TensorValuation (ExtendedGridPoint m)) {s : ℝ} (hs : 0 < s)
    (h : ∀ e ∈ offDiagonalPairs m, F.d e.1 e.2 ≤ s * pairDist e) :
    BoundedOffDiagonals (F.scale_transfer_props s⁻¹ (inv_nonneg.2 hs.le)).d := by
  intro p q hpq
  rw [TensorValuation.scale_d, inv_mul_le_iff₀ hs]
  by_cases he : p = q
  · subst he
    simp [F.d_self]
  · exact h (p, q) (by simpa [offDiagonalPairs, he] using hpq)

theorem exists_uniform_grid_bounds (hm : 0 < m) : ∃ c : ℝ, ∀ F : Flat,
    (∀ (Q : Type) [Fintype Q] (D : (CellSide → Q) → ℚ),
      (F.comap2 extendedGridEmbedding).val (mkLabeled (gradedFamily m D) id) ≤ F.val (mkLabeled D signedBasisVector) + c) ∧
    ∀ u : ℝ, 0 ≤ u → (F.comap2 extendedGridEmbedding).val (mkLabeled (edgeSigmaTensor (offDiagonalPairs m) pairDist u) id) ≤ u + c := by
  set K := ∑ v : ExtendedGridPoint m, dist (extendedGridEmbedding (gridCorner m false false)) (extendedGridEmbedding v)
  set L := ∑ e ∈ offDiagonalPairs m, pairDist e
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hLNonneg : 0 ≤ L := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hS := Real.log_natCast_nonneg (Fintype.card (ImportedHeightTransferSite (2 * m)))
  have hO := Real.log_natCast_nonneg (offDiagonalPairs m).card
  refine ⟨K * Real.log (Fintype.card (ImportedHeightTransferSite (2 * m))) + L + K * Real.log (offDiagonalPairs m).card,
    fun F => ?_⟩
  have hg : (F.comap2 extendedGridEmbedding).g id ≤ K :=
    ((F.comap2 extendedGridEmbedding).g_le_sum_d id (gridCorner m false false)).trans (le_of_eq (by simp [F.distEq, K]))
  have hKONonneg := mul_nonneg hK0 hO
  have hKSNonneg := mul_nonneg hK0 hS
  refine ⟨fun Q _ D => ?_, fun u hu => ?_⟩
  · have hα : ∀ α : ImportedHeightTransferSite (2 * m),
        (F.comap2 extendedGridEmbedding).val (mkLabeled (push (target α) D) id) ≤ F.val (mkLabeled D signedBasisVector) := fun α => by
      rw [TensorValuation.push', TensorValuation.comap_val]
      simp only [Function.comp_def, id_eq, embed_target hm]
      exact (F.val_translate (mkLabeled D signedBasisVector) _).le
    have h1 := (F.comap2 extendedGridEmbedding).val_pi_le _ id (F.nonneg2 (mkLabeled D signedBasisVector)) hα
    have := mul_le_mul_of_nonneg_right hg hS
    rw [gradedFamily]
    linarith
  · have h2 := (F.comap2 extendedGridEmbedding).weighted_edge_tensor_val_le hu hLNonneg (E := offDiagonalPairs m) (len := pairDist) fun e he =>
      ⟨pairDist_pos hm e he, Finset.single_le_sum (f := pairDist) (fun _ _ => dist_nonneg) he,
        by simp [F.distEq, pairDist]⟩
    have := mul_le_mul_of_nonneg_right hg hO
    linarith

end AuxiliaryBounds9

end AuxiliaryTheory
