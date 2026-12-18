/- Reading edition
Shows limit relations are invariant under admissible local renamings, positive on shifted
configurations, and that weighted values of scheme tensors minus a log correction converge
to L times the log scheme value.
-/

module

public import P.Auxiliary.P.PartitionPathApproximationsAndRankLimitsPart2
public import P.Auxiliary.S.SchemeTensorsAndDimensionLimitsPart2
import P.Auxiliary.L.LimitRelationGaussianRealizabilityPart2
import P.Auxiliary.M.MinimalBreakpointsAndDyadicScalePart2
import P.Auxiliary.M.MoveInvariantBreakpointCountsPart2
import P.Auxiliary.S.SchemeMatrixExponentComparisonPart2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

private theorem eventually_adapted_family {ι : Type} [Finite ι] {x : ι → PartitionPath BinaryIndex}
    (hx : ∀ i, (x i).IsPosAdapted) : ∀ᶠ I in atTop, ∀ i, IsAdmissible I (x i) :=
  eventually_all.2 fun i => (hx i).1.elim fun J hIndexJ =>
    (eventually_ge_atTop J).mono fun _ hJI => IsAdmissible.mono ⟨hx i, hIndexJ⟩ hJI

variable {F : Flat} {r : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (h : IsLimitRelation F r)
include h

theorem IsLimitRelation.move {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (PartitionPath BinaryIndex))
    (a : ι → Tag (PartitionPath BinaryIndex)) (m : Matrix κ ι ℚ) (g : Equiv.Perm (Config BinaryIndex))
    (hb : ∀ k, (b k).c.IsPosAdapted) (ha : ∀ i, (a i).c.IsPosAdapted) (hg : IsLocalRenaming g) :
    r.N (Tag.map (PartitionPath.move g) ∘ b) (Tag.map (PartitionPath.move g) ∘ a) m = r.N b a m := by
  obtain ⟨J, hIndexJ⟩ := hg
  obtain ⟨I, hJI, hBAdapted, haI⟩ :=
    ((eventually_ge_atTop J).and ((eventually_adapted_family hb).and (eventually_adapted_family ha))).exists
  have hg := renaming_mono hIndexJ hJI
  refine NNReal.coe_injective (tendsto_nhds_unique (h I _ _ m (fun k => (hBAdapted k).move hg)
    fun i => (haI i).move hg) ((h I b a m hBAdapted haI).congr fun j => ?_))
  obtain ⟨e, he⟩ := exists_word_equiv_of_renaming hg j
  have hp := fun x => Interp.comap_move_eqv (I := I) (j := j) he x
  refine Eq.trans (le_antisymm ?_ ?_) (ex_matrix_pair_comap_equiv F e ..)
  · exact (matrix_pair_mono (fun _ => (hp _).2.up le_rfl) (fun _ => (hp _).2.up le_rfl) m).ex_le F
      one_pos
  · exact (matrix_pair_mono (fun _ => (hp _).1.up le_rfl) (fun _ => (hp _).1.up le_rfl) m).ex_le F
      one_pos

private theorem IsLimitRelation.one_top_scaled_path_pos {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} (hx : IsAdmissible I x) (y : ℝ≥0)
    (β : ℝ) : 0 < r.one2 ⟨PartitionPath.zeroPath, 0⟩ ⟨shift3 x y, β⟩ := by
  obtain ⟨q, ξ, r', hr', -, hN⟩ := h.chain_of_normal I (fun _ => x) (fun _ => hx.1) hx.comparable_self
  have hz : shift3 x ((0 : ℝ≥0) : ℝ) = PartitionPath.zeroPath := ite_eq_left le_rfl
  have hcol := hr'.symmetry2.col (fun _ : Unit => ⟨((0 : ℝ≥0) : ℝ) • ξ true, 0⟩)
    (fun _ : Unit => ⟨(y : ℝ) • ξ true, 0⟩) 1 β
  simp only [Function.comp_def, Tag.up, zero_add] at hcol
  rw [OrderedMatrixRank.one2, ← hz, hN (fun _ : Unit => (true, 0, 0)) (fun _ => (true, y, β)) 1, hcol]
  exact mul_pos (Real.exp_pos _)
    ((Real.exp_pos _).trans_eq (hr'.pair ((y : ℝ) • ξ true) ((0 : ℝ≥0) • ξ true)).symm)

private theorem IsLimitRelation.scheme_evaluation_pos {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Nonempty ρ]
    [Fintype κ] {s : PathScheme BinaryIndex ρ κ} {I : Finset BinaryIndex} (hs : s.IsStandard (IsAdmissible I)) {a : ℝ} (ha : 0 ≤ a) :
    0 < schemeValue r s a := by
  classical
  obtain ⟨k⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 k
  let p : Matrix Unit ρ ℚ := .of fun _ k' => if k' = k then 1 else 0
  let q : Matrix κ Unit ℚ := .of fun i' _ => if i' = i then 1 else 0
  have hpq : (1 : Matrix Unit Unit ℚ) = p * (s.v.map (↑) : Matrix ρ κ ℚ) * q := by
    ext; simp [p, q, Matrix.mul_apply, hi]
  refine (h.one_top_scaled_path_pos (hs.1 i) ⟨a, ha⟩ (a * s.β i)).trans_le ?_
  rw [OrderedMatrixRank.one2, hpq]
  refine NNReal.coe_le_coe.2 ((r.col _ (fun i => ⟨shift3 (s.x i) a, a * s.β i⟩) _ _ q
    fun i' _ hq => ?_).trans (r.row _ _ _ _ p fun _ _ _ => le_rfl))
  cases (ite_ne_right_iff.1 hq).1
  exact le_rfl

theorem IsLimitRelation.schemeTensor (hF : F.PositivelyHomogeneous) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Nonempty ρ]
    [Fintype κ] (s : PathScheme BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ) (hs : s.IsStandard (Local2 I E))
    {L : ℝ} (hL : 0 < L) : Tendsto (fun j => (ofFlat F.toTensorValuation (schemeLabels E j L)).weightedValue
      (schemeTensor s I E j) (schemeWeights s I E j) - L * logBalancedWordCount I j) hyperUltrafilter
      (𝓝 (L * Real.log (schemeValue r s (1 / L)))) := by
  have hon (i) : IsAdmissible I (s.x i) := ⟨(hs.1 i).1, (hs.1 i).2.1⟩
  have hpos := h.scheme_evaluation_pos ⟨hon, hs.2⟩ (one_div_pos.2 hL).le
  have hE : ∀ e ∈ E, 0 < e := (hs.1 (hs.2 (Classical.arbitrary ρ)).choose).2.2.1
  have hP : Tendsto (fun j => (Interp.matrixExpression s I j L fun i => minimalBreakpoints (s.x i)).ex F L) hyperUltrafilter
      (𝓝 (schemeValue r s (1 / L))) :=
    (h I (fun _ : ρ => ⟨PartitionPath.zeroPath, 0⟩) (fun i => ⟨shift3 (s.x i) (1 / L), 1 / L * s.β i⟩) _
      (fun _ => adapted_chain_top_path I) fun i => (hon i).shift3 _).congr
      fun j => (Interp.matrix_ex_eq_unit_scale I j F hL hF fun i => (hon i).1.1).symm
  have hw : Tendsto (fun j => (∑ e ∈ E, e) * dyadicScale j) hyperUltrafilter (𝓝 0) := by
    simpa using (Transfer2.tendsto_variance_zero.const_mul (∑ e ∈ E, e)).mono_left Nat.hyperfilter_le_atTop
  have hProductEstimate := hP.mul ((hw.mul_const (7 * (Real.log (Fintype.card κ) + Real.log (Fintype.card ρ)) +
    Real.pi * Real.log (Fintype.card κ))).div_const L).rexp
  rw [zero_mul, zero_div, Real.exp_zero, mul_one] at hProductEstimate
  have hW : Tendsto (fun j => (Interp.schemeExpression s I E j L).ex F L) hyperUltrafilter
      (𝓝 (schemeValue r s (1 / L))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hP hProductEstimate
      (fun j => Interp.matrix_ex_le_scheme_ex I j F hL fun i => (hs.1 i).2.2) fun j =>
      Interp.scheme_ex_le_matrix_ex_mul_exp I j F hL (fun i => (hon i).1.1) hE
        (mul_nonneg (sum_nonneg fun e he => (hE e he).le) (Transfer2.variance_pos j).le) fun e he =>
        mul_le_mul_of_nonneg_right (single_le_sum (fun e he => (hE e he).le) he)
          (Transfer2.variance_pos j).le
  refine ((hW.log hpos.ne').const_mul L).congr' ?_
  filter_upwards [hW.eventually_const_lt hpos] with j hj
  rw [WeightedTensor.ex_eq_exp_of_ne_zero F L fun h0 => hj.ne' (WeightedTensor.ex_eq_zero_of_eq_zero F L h0), Real.log_exp,
    mul_div_cancel₀ _ hL.ne']
  rfl

end AuxiliaryTheory.PlanarValuation
