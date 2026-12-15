/- Reading edition
Defines tensors expressible as short sums of edge-diagonal pieces on cell sides and
derives, assuming an undefined negated hypothesis, existence of such decompositions with
height-restricted bounds and logarithmic size estimates.
-/

module

public import P.Auxiliary.S.SignTableDiagonalApproxHardness
public import P.Auxiliary.G.GridContractionTensorExpansion
public import P.Auxiliary.C.CellSideEmbeddingConstruction
public import P.Auxiliary.A.AsymptoticRestrictionClosurePropertiesPart2
import P.Auxiliary.S.SignTableSumsAndTensorRestrictions
import P.Auxiliary.T.ThreeColourSplitExpansionBounds
import P.Auxiliary.T.TensorWordGridContraction

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

namespace TensorWordExpansion

def HasSplitDecomposition (u J : ℕ) (D : (CellSide → Fin (2 ^ u)) → ℚ) : Prop :=
  ∃ R : Fin J → (CellSide → Fin (2 ^ u)) → ℚ, D = ∑ j, R j ∧ ∀ j, ∃ p ≤ u,
    RatRestricts (R j) (edgeDiagonal pairedCellSide fun i => Fin (2 ^ ![p, p, u - p, u - p] i))

theorem eventually_split_of_not_hardFineApprox (h : ¬ hardFineApprox) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (C₀ : ℕ) :
    ∀ᶠ u : ℕ in atTop, ∃ (L : Fin 3 → (CellSide → Fin (2 ^ u)) → ℚ) (J : ℕ), 0 < J ∧
      (J : ℝ) ≤ 2 ^ (δ * u) ∧
      HasSplitDecomposition u J (L 0) ∧ Split2 L (1 / 2 ^ (C₀ * u)) (2 ^ (8 * u)) := by
  filter_upwards [not_frequently.1 fun H => h (hardHalfApprox.implies_hardFineApprox ⟨δ, C₀ + 5, hδ.1, H⟩),
    eventually_ge_atTop 2] with u hu hu2
  push_neg at hu
  obtain ⟨J, hIndexJ, hR⟩ := hu
  have hJLeTwoPow : (J : ℝ) ≤ 2 ^ u := hIndexJ.trans <| by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_of_le_one_left u.cast_nonneg hδ.2)
  obtain ⟨L, t, hLtSpec, hS⟩ := exists_split_of_approxBySignTables hu2 hJLeTwoPow hR
  rcases Nat.eq_zero_or_pos J with rfl | hJNonneg
  · exact ⟨L, 1, one_pos,
      by exact_mod_cast Real.one_le_rpow one_le_two (mul_nonneg hδ.1.le u.cast_nonneg),
      ⟨fun _ => 0, by simpa using hLtSpec, fun _ => ⟨0, u.zero_le, EdgeDimensionBound.topPath.upper_companion⟩⟩, hS⟩
  · exact ⟨L, J, hJNonneg, hIndexJ, ⟨_, hLtSpec, fun j => ⟨(t j).p, (t j).hp,
      (RatRestricts.smul _ _).trans (intRestricts_signTableSum (t j)).upper_companion⟩⟩, hS⟩

private theorem intRestricts_smul_of_dvd {Q : Type} [Fintype Q] {a q : ℕ} (h : a ∣ q) (T : (CellSide → Q) → ℚ) :
    IntRestricts ((q : ℚ) • T) ((a : ℚ) • T) := by
  obtain ⟨c, rfl⟩ := h
  simpa [smul_smul, mul_comm] using IntRestricts.intSmul_self (c : ℤ) ((a : ℚ) • T)

theorem fixedMultiplicityTensor_expansion {u J : ℕ} (hIndexJ : 0 < J) (L : Fin 3 → (CellSide → Fin (2 ^ u)) → ℚ)
    (hL : HasSplitDecomposition u J (L 0)) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (k : ℕ) (τ : Fin 3 → ℕ), τ 0 ≤ k →
      ∃ (R : Fin (u * k + 1) → (CellSide → Fin k → Fin (2 ^ u)) → ℚ) (sz : Fin (u * k + 1) → Fin 4 → ℕ),
        fixedMultiplicityTensor L k τ = ∑ P, R P ∧ ∀ P, (∀ i, 0 < sz P i) ∧
          HeightRestricts (H ^ k) (R P) (edgeDiagonal pairedCellSide fun i => Fin (sz P i)) ∧
          ∑ z, |(R P z : ℝ)| ≤ H ^ k ∧
          ∑ i, Real.log (sz P i) ≤
            (2 * u * k + 2 * u * (k - τ 0) + 3 * k) * Real.log 2 + 3 * k * Real.log J := by
  obtain ⟨R₀, hR₀, hp⟩ := hL
  choose p hpu hPrime15 using hp
  choose H a ha0 hHomogeneous3 haMem6 using fun j => (hPrime15 j).exists_height
  choose b hNonneg6 hb using fun c => exists_integral_scaling (L c)
  obtain ⟨q, hqa, hqb, hQNonneg2⟩ : ∃ q : ℕ, (∀ j, a j ∣ q) ∧ (∀ c, b c ∣ q) ∧ 0 < q :=
    ⟨_, fun j => (dvd_prod_of_mem a (mem_univ j)).mul_right _,
      fun c => (dvd_prod_of_mem b (mem_univ c)).mul_left _,
      Nat.mul_pos (prod_pos fun j _ => ha0 j) (prod_pos fun c _ => hNonneg6 c)⟩
  set B : ℝ := ∑ o, ∑ c, ∑ z, |(coordinateSubmodule L R₀ c o z : ℝ)|
  have hB0 : 0 ≤ B := by positivity
  refine ⟨q + B, le_add_of_le_of_nonneg (by exact_mod_cast hQNonneg2) hB0, fun k τ hτ =>
    ⟨fun P => ∑ ν : Fin k → Option (Fin J),
      if ∑ i, (ν i).elim 0 p = (P : ℕ) then of_groundRelation L R₀ τ ν else 0,
    fun P i => ((J + 1) ^ k) ^ ![1, 1, 1, 0] i * 2 ^ (![min (P : ℕ) (u * τ 0),
      min (P : ℕ) (u * τ 0), u * τ 0 - P, u * τ 0 - P] i + u * (k - τ 0) * ![1, 1, 2, 0] i),
    ?_, fun P => ⟨fun i => by positivity,
      ⟨q ^ k, pow_pos hQNonneg2 k, by push_cast; gcongr; linarith, ?_⟩, ?_, sum_log_le hIndexJ hτ P⟩⟩⟩
  · rw [tensor_sum_eq_sum_refinements hR₀ τ, sum_comm]
    refine sum_congr rfl fun ν _ => ?_
    rw [Fintype.sum_eq_single ⟨∑ i, (ν i).elim 0 p, (sum_le_card_nsmul _ _ u
      fun i _ => by cases ν i <;> simp [hpu]).trans_lt (by simp [mul_comm])⟩ fun P hP =>
      ite_eq_right_iff.2 fun h => (hP (Fin.ext h.symm)).elim]
    simp
  · push_cast
    simpa only [refinement_smul, smul_sum, smul_ite, smul_zero] using grouped_refinement_factor_bounds (k := k)
      (L := (q : ℚ) • L) (R := (q : ℚ) • R₀) (Fintype.card_fin _)
      (fun c => (intRestricts_smul_of_dvd (hqb c) (L c)).curve_coordinates_integral_over_x (hb c)) hpu
      (fun j => (intRestricts_smul_of_dvd (hqa j) (R₀ j)).trans (haMem6 j)) τ P
  · refine (sum_le_sum fun z _ => ?_).trans (sum_comm.trans_le ((sum_abs_refinements_le τ).trans
      (pow_le_pow_left₀ hB0 (by linarith) k)))
    simp only [Finset.sum_apply, Rat.cast_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ν _ => by split_ifs <;> simp)

theorem heightRestricts_push_gridContraction {g : ℕ} {Q Λ : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype Λ]
    [DecidableEq Λ] (R : ImportedHeightTransferSite g → (CellSide → Q) → ℚ) (sz : ImportedHeightTransferSite g → Fin 4 → ℕ) (hAtomCount2 : ∀ s i, 0 < sz s i)
    {H : ℝ} (hR : ∀ s, HeightRestricts H (R s) (edgeDiagonal pairedCellSide fun i => Fin (sz s i))) (π : GridEdge g → Λ)
    (hm : Compatibility g → Λ) :
    HeightRestricts (H ^ g ^ 2) (push hm (gridContraction2 R))
      (edgeDiagonal (E := ImportedHeightTransferSite g × Fin 4 ⊕ Compatibility g)
        (Sum.elim (fun w b => π (cellEdge w.1 (pairedCellSide w.2 b))) fun e b => cond b (hm e) (π (boundaryEdge e)))
        fun w => Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
  choose q hQNonneg2 hLe18 hq using hR
  refine ⟨∏ s, q s, prod_pos fun s _ => hQNonneg2 s, ?_, ?_⟩ <;> push_cast
  · exact (prod_le_prod₀ (fun s _ => by positivity) fun s _ => hLe18 s).trans_eq (by simp)
  · have hz := intRestricts_push_gridContraction pairedCellSide (fun s => (q s : ℚ) • R s) sz hAtomCount2 hq π hm
    simp only [gridContraction_smul_prod] at hz
    exact hz

end TensorWordExpansion

end AuxiliaryTheory
