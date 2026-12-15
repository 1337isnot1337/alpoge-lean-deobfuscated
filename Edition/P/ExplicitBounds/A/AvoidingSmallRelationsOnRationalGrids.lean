/- Reading edition
Bounds the number of candidate integer polynomials and their grid zeros to find a tuple
from a sufficiently large rational set avoiding every prescribed small relation.
-/

import P.ExplicitBounds.P.ProjectiveFrameCountingReductions
import P.ExplicitBounds.B.BoundedIntegerPolynomialFamilies

section

noncomputable section
namespace ArithBounds.CountingFieldsBounds2.TowerConstants2.SmallRelationAvoidance
open MvPolynomial Finset

theorem card_grid_zeros_mul_card_le {k : ℕ} {P : MvPolynomial (Fin k) ℤ} (hP : P ≠ 0) (T : Finset ℚ)
    (hT : T.Nonempty) :
    #{t ∈ Fintype.piFinset fun _ : Fin k => T | aeval t P = 0} * #T ≤ P.totalDegree * #T ^ k := by
  classical
  set Q : MvPolynomial (Fin k) ℚ := map (algebraMap ℤ ℚ) P with hQ
  have hQNeZero : Q ≠ 0 := by
    intro h
    apply hP
    apply map_injective (algebraMap ℤ ℚ) (RingHom.injective_int (algebraMap ℤ ℚ))
    rw [← hQ, h, map_zero]
  have hIndexWeightEq : Q.totalDegree ≤ P.totalDegree := Finset.sup_mono (support_map_subset _ _)
  have hZeroSetEq : ({t ∈ Fintype.piFinset fun _ : Fin k => T | aeval t P = 0} : Finset (Fin k → ℚ)) =
      {t ∈ Fintype.piFinset fun _ : Fin k => T | eval t Q = 0} := by
    refine Finset.filter_congr fun t _ => ?_
    rw [hQ, eval_map, aeval_def]
  rw [hZeroSetEq]
  have hSchwartzZippel := schwartz_zippel_totalDegree hQNeZero T
  have hCardPos5 : (0 : ℚ≥0) < #T := by exact_mod_cast hT.card_pos
  have hCardPowPos : (0 : ℚ≥0) < (#T : ℚ≥0) ^ k := pow_pos hCardPos5 k
  rw [div_le_div_iff₀ hCardPowPos hCardPos5] at hSchwartzZippel
  have : (#{t ∈ Fintype.piFinset fun _ : Fin k => T | eval t Q = 0} * #T : ℚ≥0) ≤
      (P.totalDegree * #T ^ k : ℚ≥0) :=
    hSchwartzZippel.trans (by gcongr)
  exact_mod_cast this

theorem coeff_natAbs_le_sum_natAbs {σ : Type} (P : MvPolynomial σ ℤ) (s : σ →₀ ℕ) :
    (P.coeff s).natAbs ≤ coeffL1Norm P := by
  unfold coeffL1Norm
  by_cases h : P.coeff s = 0
  · simp [h]
  · exact Finset.single_le_sum (f := fun s => (P.coeff s).natAbs) (fun _ _ => Nat.zero_le _)
      (MvPolynomial.mem_support_iff.mpr h)

def floorExpScaled (m E : ℕ) (J : ℝ) : ℤ := ⌊Real.exp (E * J / m)⌋

theorem exists_vanishing_candidate {m E k : ℕ} {J : ℝ} (hm : 0 < m) {t : Fin k → ℚ}
    (h : HasSmallRelation m E J t) :
    ∃ P ∈ FieldCounting.Choice.boundedPolys k E (floorExpScaled m E J), P ≠ 0 ∧ P.totalDegree ≤ E ∧ aeval
        t P = 0 := by
  obtain ⟨X, hX, hLogLt, H, hHNonneg, ⟨hIndexWeightEq, hLamBound⟩, hVanish⟩ := h
  refine ⟨H, FieldCounting.Choice.mem_bounded_polys hIndexWeightEq fun s => ?_, hHNonneg, hIndexWeightEq, hVanish⟩
  have hXRealPos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hmCastPos : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : |H.coeff s| ≤ ((X ^ E : ℕ) : ℤ) := by
    have := (coeff_natAbs_le_sum_natAbs H s).trans hLamBound
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this
  have hcR : ((|H.coeff s| : ℤ) : ℝ) ≤ (X : ℝ) ^ E := by exact_mod_cast hc
  have hLogXLe : Real.log X ≤ J / m := by
    rw [le_div_iff₀ hmCastPos]
    linarith
  have hXE : (X : ℝ) ^ E ≤ Real.exp (E * J / m) := by
    calc (X : ℝ) ^ E = Real.exp (E * Real.log X) := by rw [Real.exp_nat_mul, Real.exp_log hXRealPos]
      _ ≤ Real.exp (E * (J / m)) := Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_left hLogXLe (Nat.cast_nonneg _))
      _ = Real.exp (E * J / m) := by rw [mul_div_assoc]
  unfold floorExpScaled
  rw [Int.le_floor]
  exact hcR.trans hXE

theorem candidate_card_le_exp {m E k : ℕ} {J : ℝ} (hIndexJ : 0 ≤ J) :
    (#(FieldCounting.Choice.boundedPolys k E (floorExpScaled m E J)) : ℝ) ≤
        3 ^ ((E + 1) ^ k) * Real.exp ((E + 1) ^ k * E * J / m) := by
  have hnn : 0 ≤ (E : ℝ) * J / m := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hIndexJ)
      (Nat.cast_nonneg _)
  have hH : 1 ≤ Real.exp (E * J / m) := Real.one_le_exp hnn
  have hExpPowEq : Real.exp (E * J / m) ^ ((E + 1) ^ k) = Real.exp ((E + 1) ^ k * E * J / m) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hB0 : 0 ≤ floorExpScaled m E J := Int.floor_nonneg.2 (by linarith)
  have hSelectionIndexLeExp : ((floorExpScaled m E J : ℤ) : ℝ) ≤ Real.exp (E * J / m) := Int.floor_le _
  have hIntervalCardLe : (#(Icc (-floorExpScaled m E J) (floorExpScaled m E J)) : ℝ) ≤ 3 * Real.exp (E * J / m) := by
    have h1 := Int.card_Icc_of_le (a := -floorExpScaled m E J) (b := floorExpScaled m E J) (by linarith)
    have h2 : (#(Icc (-floorExpScaled m E J) (floorExpScaled m E J)) : ℝ) =
        (((floorExpScaled m E J + 1 - -floorExpScaled m E J : ℤ)) : ℝ) := by
      rw [← h1]; norm_cast
    rw [h2]; push_cast; linarith
  calc (#(FieldCounting.Choice.boundedPolys k E (floorExpScaled m E J)) : ℝ)
      ≤ ((#(Icc (-floorExpScaled m E J) (floorExpScaled m E J)) ^ ((E + 1) ^ k) : ℕ) : ℝ) := by
        exact_mod_cast FieldCounting.Choice.card_bounded_polys_le k E _
    _ = (#(Icc (-floorExpScaled m E J) (floorExpScaled m E J)) : ℝ) ^ ((E + 1) ^ k) := by push_cast; rfl
    _ ≤ (3 * Real.exp (E * J / m)) ^ ((E + 1) ^ k) := by gcongr
    _ = 3 ^ ((E + 1) ^ k) * Real.exp ((E + 1) ^ k * E * J / m) := by rw [mul_pow, hExpPowEq]

theorem candidate_card_mul_degree_lt_exp {a k E m : ℕ} {J : ℝ} (ha : 0 < a)
    (hmEq : 4 * a * (E + 2) ^ (k + 1) = m)
    (hIndexJ : (m : ℝ) ≤ J) : (#(FieldCounting.Choice.boundedPolys k E (floorExpScaled m E J)) : ℝ) * E <
             Real.exp (J / a) := by
  have hARealPos : (0 : ℝ) < a := by exact_mod_cast ha
  have hMRealEq : (m : ℝ) = 4 * a * ((E : ℝ) + 2) ^ (k + 1) := by rw [← hmEq]; push_cast; ring
  have hN1 : (1 : ℝ) ≤ ((E : ℝ) + 2) ^ (k + 1) :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg E : (0 : ℝ) ≤ E)])
  have hmCastPos : (0 : ℝ) < m := by rw [hMRealEq]; positivity
  have hJNonneg : 0 ≤ J := by linarith
  have hL : ((E : ℝ) + 2) ^ (k + 1) ≤ J / (4 * a) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hPowMulELe : ((E : ℝ) + 1) ^ k * E ≤ ((E : ℝ) + 2) ^ (k + 1) := by
    rw [pow_succ]
    have h1 : ((E : ℝ) + 1) ^ k ≤ ((E : ℝ) + 2) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) k
    exact mul_le_mul h1 (by linarith) (Nat.cast_nonneg _) (by positivity)
  have hExponentLe : ((E : ℝ) + 1) ^ k * E * J / m ≤ J / (4 * a) := by
    calc ((E : ℝ) + 1) ^ k * E * J / m ≤ ((E : ℝ) + 2) ^ (k + 1) * J / m := by
          rw [div_le_div_iff_of_pos_right hmCastPos]
          exact mul_le_mul_of_nonneg_right hPowMulELe hJNonneg
      _ = J / (4 * a) := by
          rw [hMRealEq]
          field_simp
  have hChoiceCardBound := candidate_card_le_exp (m := m) (E := E) (k := k) hJNonneg
  have hcast : ((((E + 1) ^ k : ℕ)) : ℝ) = ((E : ℝ) + 1) ^ k := by push_cast; ring
  have hELeThreePow : (E : ℝ) ≤ 3 ^ E := by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 3)).le
  have hSizeBound27 : E + (E + 1) ^ k ≤ (E + 2) ^ (k + 1) := by
    have h1 : (E + 1) ^ k ≤ (E + 2) ^ k := Nat.pow_le_pow_left (by omega) k
    have h2 : 1 ≤ (E + 1) ^ k := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    nlinarith
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hThreePowLeExp : (3 : ℝ) ^ (E + (E + 1) ^ k) ≤ Real.exp (2 * ((E : ℝ) + 2) ^ (k + 1)) := by
    calc (3 : ℝ) ^ (E + (E + 1) ^ k) ≤ 3 ^ ((E + 2) ^ (k + 1)) :=
          pow_le_pow_right₀ (by norm_num) hSizeBound27
      _ ≤ Real.exp 2 ^ ((E + 2) ^ (k + 1)) := pow_le_pow_left₀ (by norm_num) h3 _
      _ = Real.exp (2 * ((E : ℝ) + 2) ^ (k + 1)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
  have hFourMulDivEq : 4 * (J / (4 * a)) = J / a := by field_simp
  calc (#(FieldCounting.Choice.boundedPolys k E (floorExpScaled m E J)) : ℝ) * E
      ≤ (3 ^ ((E + 1) ^ k) * Real.exp ((E + 1) ^ k * E * J / m)) * 3 ^ E :=
        mul_le_mul hChoiceCardBound hELeThreePow (Nat.cast_nonneg _) (by positivity)
    _ = 3 ^ (E + (E + 1) ^ k) * Real.exp ((E + 1) ^ k * E * J / m) := by rw [pow_add]; ring
    _ ≤ Real.exp (2 * ((E : ℝ) + 2) ^ (k + 1)) * Real.exp (J / (4 * a)) := by
        refine mul_le_mul hThreePowLeExp (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (Real.exp_pos _).le
        exact_mod_cast hExponentLe
    _ = Real.exp (2 * ((E : ℝ) + 2) ^ (k + 1) + J / (4 * a)) := by rw [Real.exp_add]
    _ < Real.exp (J / a) := by
        rw [Real.exp_lt_exp, ← hFourMulDivEq]
        linarith

theorem exists_point_of_bounded {a k E m : ℕ} {J : ℝ} {T : Finset ℚ} (ha : 0 < a)
    (hmEq : 4 * a * (E + 2) ^ (k + 1) = m)
    (hIndexJ : (m : ℝ) ≤ J) (hT : Real.exp (J / a) ≤ #T) :
    ∃ t : Fin k → ℚ, (∀ j, t j ∈ T) ∧ ¬ HasSmallRelation m E J t := by
  classical
  have hm0 : 0 < m := by rw [← hmEq]; positivity
  let Qs : Finset (MvPolynomial (Fin k) ℤ) :=
    (FieldCounting.Choice.boundedPolys k E (floorExpScaled m E J)).filter
        fun P => P ≠ 0 ∧ P.totalDegree ≤ E
  let badPoints : Finset (Fin k → ℚ) := Qs.biUnion fun P =>
      {t ∈ Fintype.piFinset fun _ : Fin k => T | aeval t P = 0}
  have hCardPos5 : 0 < #T := by
    have : (0 : ℝ) < #T := lt_of_lt_of_le (Real.exp_pos _) hT
    exact_mod_cast this
  have hTNonempty : T.Nonempty := card_pos.1 hCardPos5
  have hChoiceBoundLtCard := (candidate_card_mul_degree_lt_exp ha hmEq hIndexJ).trans_le hT
  have hSizeBound27 : #(FieldCounting.Choice.boundedPolys k E (floorExpScaled m E J)) * E < #T :=
      by exact_mod_cast hChoiceBoundLtCard
  have hBadCardMulLe : #badPoints * #T ≤ #(FieldCounting.Choice.boundedPolys k E (floorExpScaled m E J)) * E * #T ^ k :=
      by
    calc #badPoints * #T ≤ (∑ P ∈ Qs, #{t ∈ Fintype.piFinset fun _ : Fin k => T | aeval t P = 0}) * #T :=
          Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ P ∈ Qs, #{t ∈ Fintype.piFinset fun _ : Fin k => T | aeval t P = 0} * #T := sum_mul _ _ _
      _ ≤ ∑ P ∈ Qs, E * #T ^ k := sum_le_sum fun P hP => by
          obtain ⟨-, h0, hd⟩ := mem_filter.1 hP
          exact (card_grid_zeros_mul_card_le h0 T hTNonempty).trans (Nat.mul_le_mul_right _ hd)
      _ = #Qs * (E * #T ^ k) := by rw [sum_const, smul_eq_mul]
      _ ≤ #(FieldCounting.Choice.boundedPolys k E (floorExpScaled m E J)) * (E * #T ^ k) :=
          Nat.mul_le_mul_right _ (card_filter_le _ _)
      _ = #(FieldCounting.Choice.boundedPolys k E (floorExpScaled m E J)) * E * #T ^ k := by ring
  have hCardPowPos : 0 < #T ^ k := pow_pos hCardPos5 k
  have hlt : #badPoints < #T ^ k := by
    by_contra hc
    rw [not_lt] at hc
    have h1 : #T ^ k * #T ≤ #badPoints * #T := Nat.mul_le_mul_right _ hc
    have h2 : #(FieldCounting.Choice.boundedPolys k E (floorExpScaled m E J)) * E * #T ^ k < #T * #T ^
        k :=
        Nat.mul_lt_mul_of_pos_right hSizeBound27 hCardPowPos
    nlinarith
  obtain ⟨t, ht, hNotBad⟩ := exists_mem_notMem_of_card_lt_card (s := badPoints)
      (t := Fintype.piFinset fun _ : Fin k => T)
    (by rw [Fintype.card_piFinset_const]; exact hlt)
  refine ⟨t, fun j => Fintype.mem_piFinset.1 ht j, fun h => hNotBad ?_⟩
  obtain ⟨P, hPProp, hP0, hPFilter, hPz⟩ := exists_vanishing_candidate hm0 h
  exact mem_biUnion.2 ⟨P, mem_filter.2 ⟨hPProp, hP0, hPFilter⟩, mem_filter.2 ⟨ht, hPz⟩⟩

end ArithBounds.CountingFieldsBounds2.TowerConstants2.SmallRelationAvoidance

namespace ArithBounds.CountingFieldsBounds2.TowerConstants2

theorem small_relation_avoidance : SmallRelationAvoidance := by
  intro a k E J T ha hIndexJ hT
  exact SmallRelationAvoidance.exists_point_of_bounded ha rfl hIndexJ hT

end ArithBounds.CountingFieldsBounds2.TowerConstants2
