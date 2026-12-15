import EffectiveSubspace.SubspaceFiltrationCore
import Mathlib.Tactic.LinearCombination

/-!
# Subspace Separation: General-Position Proximity and Unit-Sum Height Reductions

Reading edition of project 11:
- `P.M64674` (lines 10–441): `generalPositionOverheadConst` and `general_position_proximity_reduction`
- `P.M24328` (lines 11–269): `unit_sum_reduction : UnitSumReductionSpec`
- `P.M08104` (lines 12–148): `unit_sum_tail_height : UnitSumTailHeightSpec`
- `P.M43398` (lines 9–57): `general_position_proximity_of_subspace_log`
- `P.M56208` (lines 9–79): `unit_sum_height_of_unit_sum_log`
- `P.M10590` (lines 11–38): `truncated_proximity_nonneg : TruncatedProximityNonnegSpec`
- `P.M03347` (lines 11–46): `unit_sum_overhead : UnitSumOverheadSpec`
- `P.M53338` (lines 9–15): `general_position_nonzero : GeneralPositionNonzeroSpec`
-/

open scoped BigOperators
open Matrix NumberField

noncomputable section

namespace EffectiveSubspaceReading

/-! ## General-Position Proximity Reduction (`P.M64674`) -/

section GeneralPositionReduction

-- Project 11 · P.M64674 · lines 10–10
def generalPositionOverheadConst (n q : ℕ) : ℕ := 2 * (n + 1).factorial * q ^ (n + 2)

-- Project 11 · P.M64674 · lines 12–79
private theorem generalPositionOverhead_ineq {n q : ℕ} (hn : 1 ≤ n) (hnq : n ≤ q) {h : ℝ} (hh : 0 ≤ h) :
    ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (q * h) +
      ((q - n : ℕ) : ℝ) * Real.log ((n : ℝ) * n.factorial) +
      ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * (Real.log n.factorial + n * (q * h))) ≤
    (generalPositionOverheadConst n q : ℝ) * (1 + h) := by
  have hm : ((q - n : ℕ) : ℝ) = q - n := Nat.cast_sub hnq
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hn.trans hnq
  have hnqR : (n : ℝ) ≤ q := by exact_mod_cast hnq
  have hqn1 : (1 : ℝ) ≤ (q : ℝ) ^ n := one_le_pow₀ hq1
  have hnf1 : (1 : ℝ) ≤ n.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hF : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * n.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  set F : ℝ := ((n + 1).factorial : ℝ) with hF_def
  set Q : ℝ := (q : ℝ) ^ n with hQ_def
  have hC : (generalPositionOverheadConst n q : ℝ) = 2 * F * (Q * (q : ℝ) ^ 2) := by
    simp only [generalPositionOverheadConst, hF_def, hQ_def]
    push_cast
    ring
  have hn1_le_F : (n : ℝ) + 1 ≤ F := by rw [hF]; nlinarith
  have hn_le_F : (n : ℝ) ≤ F := by linarith
  have hnf_le_F : (n.factorial : ℝ) ≤ F := by rw [hF]; nlinarith
  have hnnf_le_F : (n : ℝ) * n.factorial ≤ F := by rw [hF]; nlinarith
  have hF0 : 0 ≤ F := by linarith
  have hlog_nnf : Real.log ((n : ℝ) * n.factorial) ≤ F := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) * n.factorial)
    linarith
  have hlog_nnf_nonneg : 0 ≤ Real.log ((n : ℝ) * n.factorial) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hn1 hnf1)
  have hlog_nf : Real.log n.factorial ≤ F := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n.factorial)
    linarith
  have hlog_nf_nonneg : 0 ≤ Real.log n.factorial := Real.log_nonneg hnf1
  have hm0 : 0 ≤ ((q - n : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm_le_q : ((q - n : ℕ) : ℝ) ≤ q := by rw [hm]; linarith
  have hq_le_q2 : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have hqh0 : 0 ≤ (q : ℝ) * h := mul_nonneg (by linarith) hh
  have hQq : (q : ℝ) ≤ Q * (q : ℝ) ^ 2 := by nlinarith
  have hterm1 : ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (q * h) ≤
      F * (Q * (q : ℝ) ^ 2) * h := by
    have ha : (n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1) ≤ q * ((n : ℝ) + 1) := by
      rw [hm]; nlinarith
    have hn1_le_FQ : (n : ℝ) + 1 ≤ F * Q := by nlinarith
    calc _ ≤ (q * ((n : ℝ) + 1)) * (q * h) := mul_le_mul_of_nonneg_right ha hqh0
      _ = ((n : ℝ) + 1) * ((q : ℝ) ^ 2 * h) := by ring
      _ ≤ (F * Q) * ((q : ℝ) ^ 2 * h) :=
          mul_le_mul_of_nonneg_right hn1_le_FQ (mul_nonneg (sq_nonneg _) hh)
      _ = F * (Q * (q : ℝ) ^ 2) * h := by ring
  have hterm2 : ((q - n : ℕ) : ℝ) * Real.log ((n : ℝ) * n.factorial) ≤ F * (Q * (q : ℝ) ^ 2) := by
    calc _ ≤ (q : ℝ) * F := mul_le_mul hm_le_q hlog_nnf hlog_nnf_nonneg (by linarith)
      _ = F * q := by ring
      _ ≤ F * (Q * (q : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hQq hF0
  have hterm3 : ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * (Real.log n.factorial + n * (q * h))) ≤
      F * (Q * (q : ℝ) ^ 2) + F * (Q * (q : ℝ) ^ 2) * h := by
    have hsum_le : Real.log n.factorial + n * (q * h) ≤ F + F * (q * h) :=
      add_le_add hlog_nf (mul_le_mul_of_nonneg_right hn_le_F hqh0)
    have hsum_nonneg : 0 ≤ Real.log n.factorial + n * (q * h) :=
      add_nonneg hlog_nf_nonneg (mul_nonneg (by linarith) hqh0)
    calc _ ≤ (q : ℝ) * (Q * (F + F * (q * h))) :=
          mul_le_mul hm_le_q (mul_le_mul_of_nonneg_left hsum_le (by linarith))
            (mul_nonneg (by linarith) hsum_nonneg) (by linarith)
      _ = F * (Q * q) + F * (Q * q ^ 2) * h := by ring
      _ ≤ F * (Q * (q : ℝ) ^ 2) + F * (Q * (q : ℝ) ^ 2) * h := by
          have : Q * q ≤ Q * (q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hq_le_q2 (by linarith)
          nlinarith
  rw [hC]
  nlinarith

-- Project 11 · P.M64674 · lines 81–441
theorem general_position_proximity_reduction :
    GeneralPositionProximityReductionSpec generalPositionOverheadConst := by
  classical
  intro K _ _ n q L hn hnq hgen x hx hLx
  have hd_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  have hnq_le : n ≤ q := le_of_lt hnq
  have hL_ne : ∀ j, L j ≠ 0 := fun j h => hLx j (by rw [h, zero_dotProduct])
  have hmult : ∑ w : InfinitePlace K, (w.mult : ℝ) = (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hdet_ne : ∀ s : Fin n → Fin q, Function.Injective s →
      (Matrix.of fun i j => L (s i) j).det ≠ 0 := by
    intro s hs
    have h : IsUnit (Matrix.of fun i j => L (s i) j) :=
      Matrix.linearIndependent_rows_iff_isUnit.mp (hgen s hs)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp h).ne_zero
  set E : Finset K := Finset.univ.image x ∪ Finset.univ.image (fun p : Fin q × Fin n => L p.1 p.2) ∪
    Finset.univ.image (fun j => L j ⬝ᵥ x) ∪
    Finset.univ.image (fun (s : Fin n → Fin q) => (Matrix.of fun i j => L (s i) j).det) with hE
  have hfinU : (⋃ z ∈ ((E.filter (· ≠ 0) : Finset K) : Set K),
      Function.mulSupport fun v : FinitePlace K => v z).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun z hz =>
      FinitePlace.hasFiniteMulSupport (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
  set U : Finset (FinitePlace K) := hfinU.toFinset with hU
  have hUE : ∀ z ∈ E, z ≠ 0 → ∀ v, v ∉ U → v z = 1 := by
    intro z hz hz0 v hv
    by_contra h
    exact hv (hfinU.mem_toFinset.mpr
      (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hz, hz0⟩)) h))
  have hUx : ∀ i, x i ≠ 0 → ∀ v, v ∉ U → v (x i) = 1 := fun i =>
    hUE _ (by
      rw [hE]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem x (Finset.mem_univ i)))))
  have hUL : ∀ j i, L j i ≠ 0 → ∀ v, v ∉ U → v (L j i) = 1 := fun j i =>
    hUE _ (by
      rw [hE]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun p : Fin q × Fin n => L p.1 p.2) (Finset.mem_univ (j, i))))))
  have hULx : ∀ j, ∀ v, v ∉ U → v (L j ⬝ᵥ x) = 1 := fun j =>
    hUE _ (by
      rw [hE]; exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun j => L j ⬝ᵥ x) (Finset.mem_univ j)))) (hLx j)
  have hUdet : ∀ s : Fin n → Fin q, (Matrix.of fun i j => L (s i) j).det ≠ 0 → ∀ v, v ∉ U →
      v (Matrix.of fun i j => L (s i) j).det = 1 := fun s =>
    hUE _ (by
      rw [hE]
      exact Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun (s : Fin n → Fin q) => (Matrix.of fun i j => L (s i) j).det)
          (Finset.mem_univ s)))
  have hI_pos : ∀ {m : ℕ} (y : Fin m → K), y ≠ 0 → ∀ w : InfinitePlace K, 0 < infiniteNorm w y := by
    intro m y hy w
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact (InfinitePlace.pos_iff.mpr hi).trans_le (le_ciSup (Finite.bddAbove_range (fun i => w (y i))) i)
  have hF_pos : ∀ {m : ℕ} (y : Fin m → K), y ≠ 0 → ∀ v : FinitePlace K, 0 < finiteNorm v y := by
    intro m y hy v
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact (FinitePlace.pos_iff.mpr hi).trans_le (le_ciSup (Finite.bddAbove_range (fun i => v (y i))) i)
  have hxU : ∀ v, v ∉ U → finiteNorm v x = 1 := fun v hv =>
    finiteNorm_eq_one_of_eq_one hx v fun i h => hUx i h v hv
  have hLU : ∀ v, v ∉ U → ∀ j, finiteNorm v (L j) = 1 := fun v hv j =>
    finiteNorm_eq_one_of_eq_one (hL_ne j) v fun i h => hUL j i h v hv
  have hthresh_nonneg : ∀ v : FinitePlace K,
      0 ≤ (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := fun v =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr
        v.maximalIdeal.ne_bot)))
  have hsum_zero_outside_U : ∀ v, v ∉ U →
      ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)) = 0 := by
    intro v hv
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hxU v hv, hLU v hv j, hULx j v hv]
    norm_num
  set T : Finset (FinitePlace K) := U.filter fun v =>
    (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) <
      ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)) with hT
  have htrunc_eq : truncatedProximitySum L x * (Module.finrank ℚ K : ℝ) =
      ∑ v ∈ U, min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
        (∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x))) := by
    unfold truncatedProximitySum
    rw [div_mul_cancel₀ _ hd_pos.ne']
    refine finsum_eq_sum_of_support_subset _ fun v hv => ?_
    by_contra h
    apply hv
    show min _ _ = 0
    rw [hsum_zero_outside_U v fun h' => h (Finset.mem_coe.mpr h'), min_eq_right (hthresh_nonneg v)]
  have hlog_prodT : Real.log (placeNormProduct T) =
      ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    unfold placeNormProduct
    exact Real.log_prod fun v _ => Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr
      v.maximalIdeal.ne_bot)
  have hU_split : ∑ v ∈ U, ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)) =
      ∑ v ∈ T, ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)) +
        (truncatedProximitySum L x * (Module.finrank ℚ K : ℝ) -
          (n.choose 2 : ℝ) * Real.log (placeNormProduct T)) := by
    rw [htrunc_eq, hlog_prodT, Finset.mul_sum]
    have h1 := Finset.sum_filter_add_sum_filter_not U (fun v =>
      (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)))
      (fun v => ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)))
    have h2 := Finset.sum_filter_add_sum_filter_not U (fun v =>
      (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)))
      (fun v => min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
        (∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x))))
    rw [← hT] at h1 h2
    have h3 : ∑ v ∈ T, min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
        (∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x))) =
        ∑ v ∈ T, (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
      Finset.sum_congr rfl fun v hv => by
        rw [hT] at hv
        exact min_eq_left (le_of_lt (Finset.mem_filter.mp hv).2)
    have h4 : ∑ v ∈ U.filter (fun v => ¬ ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm
        v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)))),
        min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
          (∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x))) =
        ∑ v ∈ U.filter (fun v => ¬ ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm
            v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)))),
          ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)) :=
      Finset.sum_congr rfl fun v hv => min_eq_right (not_lt.mp (Finset.mem_filter.mp hv).2)
    linarith
  have hI_ex : ∀ w : InfinitePlace K, ∃ fr : Fin n → Fin q, Function.Injective fr ∧
      ∀ j, j ∉ Set.range fr → ∀ i, w (L (fr i) ⬝ᵥ x) ≤ w (L j ⬝ᵥ x) := fun w =>
    exists_injective_sort_le hnq_le (fun j => w (L j ⬝ᵥ x))
  have hF_ex : ∀ v : FinitePlace K, ∃ fr : Fin n → Fin q, Function.Injective fr ∧
      ∀ j, j ∉ Set.range fr → ∀ i, v (L (fr i) ⬝ᵥ x) ≤ v (L j ⬝ᵥ x) := fun v =>
    exists_injective_sort_le hnq_le (fun j => v (L j ⬝ᵥ x))
  choose fI hfI_inj hfI_min using hI_ex
  choose fF hfF_inj hfF_min using hF_ex
  refine ⟨T, fI, fF, ⟨fun w => hgen _ (hfI_inj w), fun v _ => hgen _ (hfF_inj v)⟩, ?_⟩
  have hlocI : ∀ w : InfinitePlace K,
      ∑ j, Real.log (infiniteNorm w x * infiniteNorm w (L j) / w (L j ⬝ᵥ x)) ≤
        ∑ i, Real.log (infiniteNorm w x / w (L (fI w i) ⬝ᵥ x)) +
          ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
            Real.log (w (Matrix.of fun i j => L (fI w i) j).det)) := fun w =>
    local_proximity_sum_le_frame w.1 (fun m => (m : ℝ)) (fun m => Nat.cast_nonneg m)
      (fun t f B hB h => infinitePlace_sum_le w t f B hB h) hn L x hx hLx (fI w) (hfI_inj w)
      (hfI_min w) (InfinitePlace.pos_iff.mpr (hdet_ne _ (hfI_inj w)))
      (mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr (Nat.factorial_pos n)))
  have hlocF : ∀ v : FinitePlace K,
      ∑ j, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)) ≤
        ∑ i, Real.log (finiteNorm v x / v (L (fF v i) ⬝ᵥ x)) +
          ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, finiteNorm v (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((1 : ℝ) * 1) -
            Real.log (v (Matrix.of fun i j => L (fF v i) j).det)) := fun v =>
    local_proximity_sum_le_frame v.1 (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      (fun t f B hB h => finitePlace_sum_le v t f B hB h) hn L x hx hLx (fF v) (hfF_inj v)
      (hfF_min v) (FinitePlace.pos_iff.mpr (hdet_ne _ (hfF_inj v))) (mul_pos one_pos one_pos)
  have hlogHx : Real.log (relativeLogHeight x) =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x) +
        ∑ v ∈ U, Real.log (finiteNorm v x) :=
    log_relativeLogHeight_eq_sum x U (hI_pos x hx) (hF_pos x hx) hxU
  have hG : ∀ j, Real.log (relativeLogHeight x) ≤
      ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x * infiniteNorm w (L j) / w (L j ⬝ᵥ x)) +
        ∑ v ∈ U, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)) := by
    intro j
    have hpf := product_formula_log_sum (hLx j) U (hULx j)
    have hnn := sum_log_norm_nonneg (hL_ne j) U (fun i h v hv => hUL j i h v hv)
    have hsplitI : ∀ w : InfinitePlace K,
        Real.log (infiniteNorm w x * infiniteNorm w (L j) / w (L j ⬝ᵥ x)) =
          Real.log (infiniteNorm w x) + Real.log (infiniteNorm w (L j)) - Real.log (w (L j ⬝ᵥ x)) := fun w => by
      rw [Real.log_div (mul_pos (hI_pos x hx w) (hI_pos (L j) (hL_ne j) w)).ne'
        (InfinitePlace.pos_iff.mpr (hLx j)).ne',
        Real.log_mul (hI_pos x hx w).ne' (hI_pos (L j) (hL_ne j) w).ne']
    have hsplitF : ∀ v : FinitePlace K,
        Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)) =
          Real.log (finiteNorm v x) + Real.log (finiteNorm v (L j)) - Real.log (v (L j ⬝ᵥ x)) := fun v => by
      rw [Real.log_div (mul_pos (hF_pos x hx v) (hF_pos (L j) (hL_ne j) v)).ne'
        (FinitePlace.pos_iff.mpr (hLx j)).ne',
        Real.log_mul (hF_pos x hx v).ne' (hF_pos (L j) (hL_ne j) v).ne']
    rw [hlogHx]
    simp only [hsplitI, hsplitF, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  have hA : (q : ℝ) * Real.log (relativeLogHeight x) ≤
      ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, Real.log (infiniteNorm w x * infiniteNorm w (L j) / w (L j ⬝ᵥ x)) +
        ∑ v ∈ U, ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)) := by
    calc (q : ℝ) * Real.log (relativeLogHeight x) = ∑ _j : Fin q, Real.log (relativeLogHeight x) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j : Fin q, (∑ w : InfinitePlace K, (w.mult : ℝ) *
            Real.log (infiniteNorm w x * infiniteNorm w (L j) / w (L j ⬝ᵥ x)) +
            ∑ v ∈ U, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x))) :=
          Finset.sum_le_sum fun j _ => hG j
      _ = _ := by
          rw [Finset.sum_add_distrib]
          simp only [Finset.mul_sum]
          congr 1 <;> exact Finset.sum_comm
  have hI2 : ∑ w : InfinitePlace K, (w.mult : ℝ) *
        ∑ j, Real.log (infiniteNorm w x * infiniteNorm w (L j) / w (L j ⬝ᵥ x)) ≤
      ∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (infiniteNorm w x / w (L (fI w i) ⬝ᵥ x)) +
        ∑ w : InfinitePlace K, (w.mult : ℝ) *
          (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) +
            ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
              Real.log (w (Matrix.of fun i j => L (fI w i) j).det))) := by
    calc _ ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) *
          (∑ i, Real.log (infiniteNorm w x / w (L (fI w i) ⬝ᵥ x)) +
            (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) +
              ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
                Real.log (w (Matrix.of fun i j => L (fI w i) j).det)))) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (by linarith [hlocI w]) (Nat.cast_nonneg _)
      _ = _ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [mul_add, Finset.mul_sum]
  have hF2 : ∑ v ∈ T, ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)) ≤
      ∑ v ∈ T, ∑ i, Real.log (finiteNorm v x / v (L (fF v i) ⬝ᵥ x)) +
        ∑ v ∈ T, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, finiteNorm v (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((1 : ℝ) * 1) - Real.log (v (Matrix.of fun i j => L (fF v i) j).det))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => by linarith [hlocF v]
  have ha0 : 0 ≤ (n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1) := by positivity
  have hqn0 : 0 ≤ ((q - n : ℕ) : ℝ) := Nat.cast_nonneg _
  have hDI : ∀ w : InfinitePlace K, -Real.log (w (Matrix.of fun i j => L (fI w i) j).det) ≤
      ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ := by
    intro w
    have h0 := Real.posLog_sub_posLog_inv (x := w (Matrix.of fun i j => L (fI w i) j).det)
    have h1 := Real.posLog_nonneg (x := w (Matrix.of fun i j => L (fI w i) j).det)
    have h2 : Real.posLog (w (Matrix.of fun i j => L (fI w i) j).det)⁻¹ ≤
        ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ :=
      Finset.single_le_sum (f := fun (s : Fin n → Fin q) => Real.posLog (w (Matrix.of fun i j => L
        (s i) j).det)⁻¹)
        (fun s _ => Real.posLog_nonneg) (Finset.mem_univ (fI w))
    linarith
  have hDF : ∀ v : FinitePlace K, -Real.log (v (Matrix.of fun i j => L (fF v i) j).det) ≤
      ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ := by
    intro v
    have h0 := Real.posLog_sub_posLog_inv (x := v (Matrix.of fun i j => L (fF v i) j).det)
    have h1 := Real.posLog_nonneg (x := v (Matrix.of fun i j => L (fF v i) j).det)
    have h2 : Real.posLog (v (Matrix.of fun i j => L (fF v i) j).det)⁻¹ ≤
        ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ :=
      Finset.single_le_sum (f := fun (s : Fin n → Fin q) => Real.posLog (v (Matrix.of fun i j => L
        (s i) j).det)⁻¹)
        (fun s _ => Real.posLog_nonneg) (Finset.mem_univ (fF v))
    linarith
  have htailI : ∑ w : InfinitePlace K, (w.mult : ℝ) *
        (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
            Real.log (w (Matrix.of fun i j => L (fI w i) j).det))) ≤
      ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) *
          ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) +
        ((q - n : ℕ) : ℝ) * ((Module.finrank ℚ K : ℝ) * Real.log ((n : ℝ) * n.factorial)) +
        ((q - n : ℕ) : ℝ) * ∑ w : InfinitePlace K, (w.mult : ℝ) *
          ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ := by
    calc _ ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) *
          (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) +
            ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) +
              ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹)) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
            (by linarith [mul_le_mul_of_nonneg_left (hDI w) hqn0]) (Nat.cast_nonneg _)
      _ = _ := by
          have e : ∀ w : InfinitePlace K, (w.mult : ℝ) *
              (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) +
                ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) +
                  ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹)) =
              ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * ((w.mult : ℝ) * Real.log (max 1 (⨆ j, infiniteNorm w (L j)))) +
                ((q - n : ℕ) : ℝ) * Real.log ((n : ℝ) * n.factorial) * (w.mult : ℝ) +
                ((q - n : ℕ) : ℝ) * ((w.mult : ℝ) *
                  ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹) := fun w => by ring
          rw [Finset.sum_congr rfl fun w _ => e w, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hmult]
          ring
  have htailF : ∑ v ∈ T, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, finiteNorm v (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((1 : ℝ) * 1) - Real.log (v (Matrix.of fun i j => L (fF v i) j).det))) ≤
      ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * ∑ v ∈ U, Real.log (max 1 (⨆ j, finiteNorm v (L j))) +
        ((q - n : ℕ) : ℝ) * ∑ v ∈ U, ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ := by
    have hlog11 : Real.log ((1 : ℝ) * 1) = 0 := by norm_num
    calc _ ≤ ∑ v ∈ T, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, finiteNorm v (L j))) +
          ((q - n : ℕ) : ℝ) * ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹) :=
          Finset.sum_le_sum fun v _ => by
            rw [hlog11]; linarith [mul_le_mul_of_nonneg_left (hDF v) hqn0]
      _ ≤ ∑ v ∈ U, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, finiteNorm v (L j))) +
          ((q - n : ℕ) : ℝ) * ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (by
              rw [hT]; exact Finset.filter_subset _ _) fun v _ _ => ?_
          exact add_nonneg (mul_nonneg ha0 (Real.log_nonneg (le_max_left _ _)))
            (mul_nonneg hqn0 (Finset.sum_nonneg fun s _ => Real.posLog_nonneg))
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hSM := sum_log_max_one_iSup_le_listHeight hn L U hUL
  have hP : ∑ w : InfinitePlace K, (w.mult : ℝ) *
        ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ +
      ∑ v ∈ U, ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ ≤
      (q : ℝ) ^ n * ((Module.finrank ℚ K : ℝ) * Real.log n.factorial +
        n * (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) +
          ∑ v ∈ U, Real.log (max 1 (⨆ j, finiteNorm v (L j))))) := by
    have hswap : ∑ w : InfinitePlace K, (w.mult : ℝ) *
          ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ +
        ∑ v ∈ U, ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ =
        ∑ s : Fin n → Fin q, (∑ w : InfinitePlace K, (w.mult : ℝ) *
          Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ +
          ∑ v ∈ U, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹) := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.mul_sum]
      congr 1 <;> exact Finset.sum_comm
    rw [hswap]
    calc _ ≤ ∑ _s : Fin n → Fin q, ((Module.finrank ℚ K : ℝ) * Real.log n.factorial +
          n * (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) +
            ∑ v ∈ U, Real.log (max 1 (⨆ j, finiteNorm v (L j))))) :=
          Finset.sum_le_sum fun s _ => sum_posLog_det_inv_le L s U (hUdet s)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  obtain ⟨hL0, _, _, _⟩ := overhead_nonneg_spec K n q L ∅
  have hineq := generalPositionOverhead_ineq hn hnq_le hL0
  have hov_le : 1 + listHeight L ≤ archimedeanOverhead L := by
    unfold archimedeanOverhead
    have : 0 ≤ Real.log |(discr K : ℝ)| := (overhead_nonneg_spec K n q L ∅).2.1
    linarith
  have hC0 : (0 : ℝ) ≤ generalPositionOverheadConst n q := Nat.cast_nonneg _
  set SI := ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) with hSI
  set SF := ∑ v ∈ U, Real.log (max 1 (⨆ j, finiteNorm v (L j))) with hSF
  have hS_nonneg : 0 ≤ SI + SF := by
    rw [hSI, hSF]
    exact add_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg
        (le_max_left _ _)))
      (Finset.sum_nonneg fun v _ => Real.log_nonneg (le_max_left _ _))
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hqn_nonneg : (0 : ℝ) ≤ (q : ℝ) ^ n := by positivity
  have h1 : ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (SI + SF) ≤
      ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (q * ((Module.finrank ℚ K : ℝ) * listHeight L)) :=
    mul_le_mul_of_nonneg_left hSM ha0
  have h3 : ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * ((Module.finrank ℚ K : ℝ) * Real.log n.factorial +
      n * (SI + SF))) ≤
      ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * ((Module.finrank ℚ K : ℝ) * Real.log n.factorial +
        n * (q * ((Module.finrank ℚ K : ℝ) * listHeight L)))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_left hSM hn0)) hqn_nonneg) hqn0
  have h2 := mul_le_mul_of_nonneg_left hP hqn0
  have h4 := mul_le_mul_of_nonneg_left (hineq.trans (mul_le_mul_of_nonneg_left hov_le hC0)) hd_pos.le
  have hfinal_num : (q : ℝ) * Real.log (relativeLogHeight x) ≤
      ((∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (infiniteNorm w x / w (L (fI w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, Real.log (finiteNorm v x / v (L (fF v i) ⬝ᵥ x))) +
      truncatedProximitySum L x * (Module.finrank ℚ K : ℝ) - (n.choose 2 : ℝ) * Real.log (placeNormProduct T) +
      (generalPositionOverheadConst n q : ℝ) * archimedeanOverhead L * (Module.finrank ℚ K : ℝ) := by
    linarith [hA, hU_split, hI2, hF2, htailI, htailF, h1, h2, h3, h4]
  have hd_mul_inv : (Module.finrank ℚ K : ℝ) * (Module.finrank ℚ K : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hd_pos.ne'
  show (q : ℝ) * (Real.log (relativeLogHeight x) / (Module.finrank ℚ K : ℝ)) ≤
    ((∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (infiniteNorm w x / w (L (fI w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, Real.log (finiteNorm v x / v (L (fF v i) ⬝ᵥ x))) / (Module.finrank ℚ K : ℝ) +
      truncatedProximitySum L x - (n.choose 2 : ℝ) * (Real.log (placeNormProduct T) / (Module.finrank ℚ K : ℝ)) +
      (generalPositionOverheadConst n q : ℝ) * archimedeanOverhead L
  calc (q : ℝ) * (Real.log (relativeLogHeight x) / (Module.finrank ℚ K : ℝ)) =
        (q : ℝ) * Real.log (relativeLogHeight x) * (Module.finrank ℚ K : ℝ)⁻¹ := by ring
    _ ≤ (((∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (infiniteNorm w x / w (L (fI w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, Real.log (finiteNorm v x / v (L (fF v i) ⬝ᵥ x))) +
      truncatedProximitySum L x * (Module.finrank ℚ K : ℝ) - (n.choose 2 : ℝ) * Real.log (placeNormProduct T) +
      (generalPositionOverheadConst n q : ℝ) * archimedeanOverhead L * (Module.finrank ℚ K : ℝ)) * (Module.finrank ℚ K : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right hfinal_num (inv_nonneg.mpr hd_pos.le)
    _ = _ := by
        rw [show ∀ a b c e : ℝ, (a + b * (Module.finrank ℚ K : ℝ) - c + e * (Module.finrank ℚ K : ℝ)) *
            (Module.finrank ℚ K : ℝ)⁻¹ = a * (Module.finrank ℚ K : ℝ)⁻¹ +
              b * ((Module.finrank ℚ K : ℝ) * (Module.finrank ℚ K : ℝ)⁻¹) - c * (Module.finrank ℚ K : ℝ)⁻¹ +
              e * ((Module.finrank ℚ K : ℝ) * (Module.finrank ℚ K : ℝ)⁻¹) from fun a b c e => by ring,
          hd_mul_inv]
        ring

end GeneralPositionReduction

/-! ## Unit-Sum Reduction (`P.M24328`) -/

section UnitSumReduction

variable {K : Type} [Field K] [NumberField K]

-- Project 11 · P.M24328 · lines 11–27
private theorem sum_log_sub_le_sum_log_div {n : ℕ} (f : Fin (n + 1) → ℝ) (hf : ∀ r, 0 < f r)
    (k : Fin (n + 1)) {a c : ℝ} (hc : 0 < c) (ha : f k ≤ c * a) :
    ((n : ℝ) + 1) * Real.log (f k) - ∑ r, Real.log (f r) - n * Real.log c ≤
      ∑ i : Fin n, Real.log (a / f (k.succAbove i)) := by
  have ha0 : 0 < a := pos_of_mul_pos_right ((hf k).trans_le ha) hc.le
  have hlog_le : Real.log (f k) ≤ Real.log c + Real.log a := by
    rw [← Real.log_mul hc.ne' ha0.ne']
    exact Real.log_le_log (hf k) ha
  have hsplit : ∑ r, Real.log (f r) = Real.log (f k) + ∑ i : Fin n, Real.log (f (k.succAbove i)) :=
    Fin.sum_univ_succAbove _ k
  have hdiv_sum : ∑ i : Fin n, Real.log (a / f (k.succAbove i)) =
      n * Real.log a - ∑ i : Fin n, Real.log (f (k.succAbove i)) := by
    rw [Finset.sum_congr rfl fun i _ => Real.log_div ha0.ne' (hf (k.succAbove i)).ne',
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [hdiv_sum, hsplit]
  nlinarith [mul_le_mul_of_nonneg_left hlog_le hn]

-- Project 11 · P.M24328 · lines 29–58
omit [NumberField K] in
private theorem unitSumForms_succAbove_linearIndependent (n : ℕ) (k : Fin (n + 1)) :
    LinearIndependent K fun i => unitSumForms (K := K) n (k.succAbove i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨G, hGk, hGsucc⟩ : ∃ G : Fin (n + 1) → K, G k = 0 ∧ ∀ i, G (k.succAbove i) = g i :=
    ⟨Fin.insertNth k 0 g, Fin.insertNth_apply_same _ _ _, Fin.insertNth_apply_succAbove _ _ _⟩
  have hsum : ∑ r, G r • unitSumForms (K := K) n r = 0 := by
    rw [Fin.sum_univ_succAbove _ k, hGk, zero_smul, zero_add]
    simpa only [hGsucc] using hg
  have hpair : ∀ j : Fin n, G 0 + G j.succ = 0 := by
    intro j
    have h := congrFun hsum j
    simpa [Finset.sum_apply, unitSumForms, Fin.sum_univ_succ, Fin.succ_ne_zero, Fin.succ_inj] using h
  have h0 : G 0 = 0 := by
    by_cases hk : k = 0
    · exact hk ▸ hGk
    · obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.mpr hk
      have := hpair s
      rw [hGk, add_zero] at this
      exact this
  have hG : ∀ r, G r = 0 := by
    intro r
    refine Fin.cases h0 (fun j => ?_) r
    have := hpair j
    rw [h0, zero_add] at this
    exact this
  intro i
  rw [← hGsucc i]
  exact hG _

-- Project 11 · P.M24328 · lines 60–68
omit [NumberField K] in
private theorem unitSumForms_dotProduct_tail {n : ℕ} (x : Fin (n + 1) → K) (hx : ∑ i, x i = 0)
    (r : Fin (n + 1)) :
    unitSumForms n r ⬝ᵥ (fun j : Fin n => x j.succ) = if r = 0 then -x 0 else x r := by
  rw [Fin.sum_univ_succ] at hx
  refine Fin.cases ?_ (fun s => ?_) r
  · simp [dotProduct, unitSumForms]
    linear_combination hx
  · simp [dotProduct, unitSumForms, Fin.succ_ne_zero, Fin.succ_inj]

-- Project 11 · P.M24328 · lines 70–269
theorem unit_sum_reduction : UnitSumReductionSpec := by
  classical
  intro K _ _ n hn x hsum hx_sub
  have hx0 : ∀ r, x r ≠ 0 := by
    intro r
    have h := hx_sub {r} (Finset.singleton_nonempty r) (by
      intro h
      have := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this
      omega)
    simpa using h
  have hdot := unitSumForms_dotProduct_tail x hsum
  have hdotI : ∀ (w : InfinitePlace K) r,
      w (unitSumForms n r ⬝ᵥ (fun j : Fin n => x j.succ)) = w (x r) := by
    intro w r
    rw [hdot r]
    split_ifs with h
    · rw [h, InfinitePlace.coe_apply, InfinitePlace.coe_apply, AbsoluteValue.map_neg]
    · rfl
  have hdotF : ∀ (v : FinitePlace K) r,
      v (unitSumForms n r ⬝ᵥ (fun j : Fin n => x j.succ)) = v (x r) := by
    intro v r
    rw [hdot r]
    split_ifs with h
    · rw [h, FinitePlace.coe_apply, FinitePlace.coe_apply, AbsoluteValue.map_neg]
    · rfl
  have hx_zero : x 0 = -∑ j : Fin n, x j.succ := by
    rw [Fin.sum_univ_succ] at hsum
    linear_combination hsum
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hmaxI : ∀ w : InfinitePlace K, ∃ k, w (x k) = infiniteNorm w x := fun w => exists_eq_ciSup_of_finite
  have hmaxF : ∀ v : FinitePlace K, ∃ k, v (x k) = finiteNorm v x := fun v => exists_eq_ciSup_of_finite
  choose kI hkI using hmaxI
  choose kF hkF using hmaxF
  have hIx_pos : ∀ w : InfinitePlace K, 0 < infiniteNorm w x := fun w => by
    rw [← hkI w]; exact InfinitePlace.pos_iff.mpr (hx0 _)
  have hFx_pos : ∀ v : FinitePlace K, 0 < finiteNorm v x := fun v => by
    rw [← hkF v]; exact FinitePlace.pos_iff.mpr (hx0 _)
  have hI_bound : ∀ w : InfinitePlace K, infiniteNorm w x ≤ n * infiniteNorm w (fun j : Fin n => x j.succ) := by
    intro w
    have hy : ∀ j : Fin n, w (x j.succ) ≤ infiniteNorm w (fun j : Fin n => x j.succ) := fun j =>
      le_ciSup (Finite.bddAbove_range (fun j : Fin n => w (x j.succ))) j
    have hy0 : 0 ≤ infiniteNorm w (fun j : Fin n => x j.succ) :=
      (apply_nonneg w _).trans (hy ⟨0, by omega⟩)
    change (⨆ i, w (x i)) ≤ _
    refine ciSup_le fun r => ?_
    refine Fin.cases ?_ (fun s => ?_) r
    · change w (x 0) ≤ _
      rw [hx_zero, InfinitePlace.coe_apply, AbsoluteValue.map_neg]
      refine (AbsoluteValue.sum_le _ _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ => hy j).trans ?_
      simp
    · exact (hy s).trans (le_mul_of_one_le_left hy0 hn1)
  have hF_bound : ∀ v : FinitePlace K, finiteNorm v x ≤ 1 * finiteNorm v (fun j : Fin n => x j.succ) := by
    intro v
    rw [one_mul]
    have hy : ∀ j : Fin n, v (x j.succ) ≤ finiteNorm v (fun j : Fin n => x j.succ) := fun j =>
      le_ciSup (Finite.bddAbove_range (fun j : Fin n => v (x j.succ))) j
    have hy0 : 0 ≤ finiteNorm v (fun j : Fin n => x j.succ) :=
      (apply_nonneg v _).trans (hy ⟨0, by omega⟩)
    change (⨆ i, v (x i)) ≤ _
    refine ciSup_le fun r => ?_
    refine Fin.cases ?_ (fun s => hy s) r
    change v (x 0) ≤ _
    rw [hx_zero, FinitePlace.coe_apply, AbsoluteValue.map_neg, ← FinitePlace.coe_apply]
    exact Finset.sum_induction _ (fun z => v z ≤ finiteNorm v (fun j : Fin n => x j.succ))
      (fun a b ha hb => (FinitePlace.add_le v a b).trans (max_le ha hb)) (by simpa using hy0)
      (fun j _ => hy j)
  have hU : (⋃ r, Function.mulSupport fun v : FinitePlace K => v (x r)).Finite :=
    Set.finite_iUnion fun r => FinitePlace.hasFiniteMulSupport (hx0 r)
  set U := hU.toFinset
  have hsupp_sub : ∀ r, Function.mulSupport (fun v : FinitePlace K => v (x r)) ⊆ (U : Set (FinitePlace K)) :=
    fun r v hv => Finset.mem_coe.mpr (hU.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨r, hv⟩))
  have hU_outside : ∀ v, v ∉ U → ∀ r, v (x r) = 1 := by
    intro v hv r
    by_contra h
    exact hv (Finset.mem_coe.mp (hsupp_sub r (Function.mem_mulSupport.mpr h)))
  set P : FinitePlace K → Prop := fun v => ∃ i j, v (x i) ≠ v (x j) with hP_def
  have hnotP_eq : ∀ v, ¬ P v → ∀ r, finiteNorm v x = v (x r) := by
    intro v hv r
    simp only [hP_def, not_exists, not_not] at hv
    unfold finiteNorm
    rw [show (fun i => v (x i)) = fun _ => v (x r) from funext fun i => hv i r]
    exact ciSup_const
  have hP_in_U : ∀ v, P v → v ∈ U := by
    intro v hv
    by_contra h
    obtain ⟨i, j, hij⟩ := hv
    exact hij (by rw [hU_outside v h i, hU_outside v h j])
  set T := U.filter P with hT_def
  refine ⟨T, fun w => (kI w).succAbove, fun v => (kF v).succAbove,
    And.intro (fun w => unitSumForms_succAbove_linearIndependent n _)
      (fun v _ => unitSumForms_succAbove_linearIndependent n _), ?_, ?_⟩
  · unfold placeNormProduct variationLogHeight
    congr 1
    rw [Real.log_prod fun v _ => Nat.cast_ne_zero.mpr
      (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot)]
    rw [finsum_eq_sum_of_support_subset (s := U), hT_def, Finset.sum_filter]
    intro v hv
    rw [Function.mem_support] at hv
    refine Finset.mem_coe.mpr (hP_in_U v ?_)
    by_contra h
    exact hv (ite_eq_right_of_eq_false _ _ (eq_false h))
  · set d : ℝ := (Module.finrank ℚ K : ℝ) with hd
    have hd_pos : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
    have hmult : ∑ w : InfinitePlace K, (w.mult : ℝ) = d := by
      rw [hd]; exact_mod_cast InfinitePlace.sum_mult_eq
    have hF_supp : Function.mulSupport (fun v : FinitePlace K => finiteNorm v x) ⊆ (U : Set (FinitePlace K)) := by
      intro v hv
      by_contra h
      apply Function.mem_mulSupport.mp hv
      have hP : ¬ P v := fun hp => h (Finset.mem_coe.mpr (hP_in_U v hp))
      rw [hnotP_eq v hP 0, hU_outside v (fun h' => h (Finset.mem_coe.mpr h')) 0]
    have hlogHx : Real.log (relativeLogHeight x) = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x) +
        ∑ v ∈ U, Real.log (finiteNorm v x) := by
      unfold relativeLogHeight
      rw [finprod_eq_prod_of_mulSupport_subset _ hF_supp]
      rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ => (pow_pos (hIx_pos w) _).ne')
        (Finset.prod_ne_zero_iff.mpr fun v _ => (hFx_pos v).ne'),
        Real.log_prod fun w _ => (pow_pos (hIx_pos w) _).ne', Real.log_prod fun v _ => (hFx_pos v).ne']
      simp only [Real.log_pow]
    have hpf : ∀ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) +
        ∑ v ∈ U, Real.log (v (x r)) = 0 := by
      intro r
      have h := prod_abs_eq_one (hx0 r)
      rw [finprod_eq_prod_of_mulSupport_subset _ (hsupp_sub r)] at h
      have h' := congrArg Real.log h
      rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ =>
          (pow_pos (InfinitePlace.pos_iff.mpr (hx0 r)) _).ne')
        (Finset.prod_ne_zero_iff.mpr fun v _ => (FinitePlace.pos_iff.mpr (hx0 r)).ne'),
        Real.log_prod fun w _ => (pow_pos (InfinitePlace.pos_iff.mpr (hx0 r)) _).ne',
        Real.log_prod fun v _ => (FinitePlace.pos_iff.mpr (hx0 r)).ne'] at h'
      simpa only [Real.log_pow] using h'
    set e : ℝ := ∑ v ∈ U.filter (fun v => ¬ P v), Real.log (finiteNorm v x) with he
    have hU_F_split : ∑ v ∈ U, Real.log (finiteNorm v x) = ∑ v ∈ T, Real.log (finiteNorm v x) + e := by
      rw [he, hT_def, Finset.sum_filter_add_sum_filter_not]
    have hU_val_split : ∀ r, ∑ v ∈ U, Real.log (v (x r)) = ∑ v ∈ T, Real.log (v (x r)) + e := by
      intro r
      rw [← Finset.sum_filter_add_sum_filter_not U P, he, ← hT_def]
      congr 1
      exact Finset.sum_congr rfl fun v hv => by rw [hnotP_eq v (Finset.mem_filter.mp hv).2 r]
    have hA : ∀ w : InfinitePlace K, ((n : ℝ) + 1) * Real.log (infiniteNorm w x) -
        ∑ r, Real.log (w (x r)) - n * Real.log n ≤
        ∑ i : Fin n, Real.log (infiniteNorm w (fun j : Fin n => x j.succ) /
          w (unitSumForms n ((kI w).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      intro w
      simp only [hdotI]
      rw [← hkI w]
      exact sum_log_sub_le_sum_log_div (fun r => w (x r)) (fun r => InfinitePlace.pos_iff.mpr (hx0 r))
        (kI w) hn_pos (by show w (x (kI w)) ≤ _; rw [hkI w]; exact hI_bound w)
    have hB : ∀ v : FinitePlace K, ((n : ℝ) + 1) * Real.log (finiteNorm v x) - ∑ r, Real.log (v (x r)) ≤
        ∑ i : Fin n, Real.log (finiteNorm v (fun j : Fin n => x j.succ) /
          v (unitSumForms n ((kF v).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      intro v
      simp only [hdotF]
      rw [← hkF v]
      have := sum_log_sub_le_sum_log_div (fun r => v (x r)) (fun r => FinitePlace.pos_iff.mpr (hx0 r))
        (kF v) one_pos (by show v (x (kF v)) ≤ _; rw [hkF v]; exact hF_bound v)
      simpa only [Real.log_one, mul_zero, sub_zero] using this
    have hsumI : ((n : ℝ) + 1) * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x) -
        ∑ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) - d * (n * Real.log n) ≤
        ∑ w : InfinitePlace K, ∑ i : Fin n, (w.mult : ℝ) *
          Real.log (infiniteNorm w (fun j : Fin n => x j.succ) /
            w (unitSumForms n ((kI w).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      have hle := Finset.sum_le_sum fun (w : InfinitePlace K) (_ : w ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (hA w) (Nat.cast_nonneg (w.mult))
      refine le_of_eq_of_le ?_ (hle.trans_eq (Finset.sum_congr rfl fun w _ => by rw [Finset.mul_sum]))
      rw [← hmult, Finset.mul_sum, Finset.sum_comm, Finset.sum_mul, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.mul_sum]
      ring
    have hsumF : ((n : ℝ) + 1) * ∑ v ∈ T, Real.log (finiteNorm v x) - ∑ r, ∑ v ∈ T, Real.log (v (x r)) ≤
        ∑ v ∈ T, ∑ i : Fin n, Real.log (finiteNorm v (fun j : Fin n => x j.succ) /
          v (unitSumForms n ((kF v).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      refine le_of_eq_of_le ?_ (Finset.sum_le_sum fun v (_ : v ∈ T) => hB v)
      rw [Finset.mul_sum, Finset.sum_comm, ← Finset.sum_sub_distrib]
    have hcancel : ∑ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) +
        ∑ r, ∑ v ∈ T, Real.log (v (x r)) = -(((n : ℝ) + 1) * e) := by
      rw [← Finset.sum_add_distrib]
      have : ∀ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) +
          ∑ v ∈ T, Real.log (v (x r)) = -e := fun r => by linarith [hpf r, hU_val_split r]
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    unfold subspaceLogDefect affineHeight
    beta_reduce
    rw [← hd, le_div_iff₀ hd_pos]
    have hgoal : (((n : ℝ) + 1) * (Real.log (relativeLogHeight x) / d) - n * Real.log n) * d =
        ((n : ℝ) + 1) * Real.log (relativeLogHeight x) - d * (n * Real.log n) := by
      field_simp
    rw [hgoal, hlogHx, hU_F_split]
    linarith [hsumI, hsumF, hcancel]

end UnitSumReduction

/-! ## Unit-Sum Tail Height Comparison (`P.M08104`) -/

section UnitSumTailHeight

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

-- Project 11 · P.M08104 · lines 12–61
omit [NumberField K] in
private theorem infiniteNorm_pos_of_ne_zero (w : InfinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < infiniteNorm w x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (InfinitePlace.pos_iff.mpr hi)
    (le_ciSup (Finite.bddAbove_range fun j => w (x j)) i)

private theorem finiteNorm_pos_of_ne_zero (v : FinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < finiteNorm v x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (FinitePlace.pos_iff.mpr hi)
    (le_ciSup (Finite.bddAbove_range fun j => v (x j)) i)

private theorem finprod_pos_of_pos {f : FinitePlace K → ℝ} (h : ∀ v, 0 < f v) :
    0 < ∏ᶠ v, f v := by
  by_cases hf : Function.HasFiniteMulSupport f
  · rw [finprod_eq_prod f hf]
    exact Finset.prod_pos fun v _ => h v
  · rw [finprod_of_infinite_mulSupport hf]
    exact one_pos

private theorem relativeLogHeight_pos_of_ne_zero {y : Fin n → K} (hy : y ≠ 0) :
    0 < relativeLogHeight y :=
  mul_pos (Finset.prod_pos fun w _ => pow_pos (infiniteNorm_pos_of_ne_zero w hy) _)
    (finprod_pos_of_pos fun v => finiteNorm_pos_of_ne_zero v hy)

private theorem finitePlace_sum_le_max (v : FinitePlace K) {ι : Type} (s : Finset ι) (f : ι → K)
    {M : ℝ} (hM : 0 ≤ M) : (∀ i ∈ s, v (f i) ≤ M) → v (∑ i ∈ s, f i) ≤ M := by
  classical
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using hM
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    exact (FinitePlace.add_le v _ _).trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

omit [NumberField K] in
private theorem tail_ne_zero_of_noVanishingSubsum (hn : 1 ≤ n) {x : Fin (n + 1) → K}
    (hx : NoVanishingSubsum x) : (fun j : Fin n => x j.succ) ≠ 0 := by
  intro h
  have hne : ({(⟨0, hn⟩ : Fin n).succ} : Finset (Fin (n + 1))) ≠ Finset.univ := by
    intro hu
    have h0 : (0 : Fin (n + 1)) ∈ ({(⟨0, hn⟩ : Fin n).succ} : Finset (Fin (n + 1))) := by
      rw [hu]
      exact Finset.mem_univ _
    exact Fin.succ_ne_zero _ (Finset.mem_singleton.mp h0).symm
  have h1 := hx {(⟨0, hn⟩ : Fin n).succ} (Finset.singleton_nonempty _) hne
  rw [Finset.sum_singleton] at h1
  exact h1 (congrFun h ⟨0, hn⟩)

-- Project 11 · P.M08104 · lines 63–148
theorem unit_sum_tail_height : UnitSumTailHeightSpec := by
  intro K _ _ n hn x hs hx
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hy0 : (fun j : Fin n => x j.succ) ≠ 0 := tail_ne_zero_of_noVanishingSubsum hn hx
  have hx_ne : x ≠ 0 := fun h => hy0 (by funext j; simp [h])
  have hx0 : x 0 = -∑ j : Fin n, x j.succ := by
    rw [Fin.sum_univ_succ] at hs
    exact eq_neg_of_add_eq_zero_left hs
  have hd : (0 : ℝ) < Module.finrank ℚ K := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hI1 : ∀ w : InfinitePlace K, infiniteNorm w (fun j : Fin n => x j.succ) ≤ infiniteNorm w x := by
    intro w
    simp only [infiniteNorm]
    exact ciSup_le fun j => le_ciSup (Finite.bddAbove_range fun i => w (x i)) j.succ
  have hI2 : ∀ w : InfinitePlace K, infiniteNorm w x ≤ n * infiniteNorm w (fun j : Fin n => x j.succ) := by
    intro w
    simp only [infiniteNorm]
    have hb := Finite.bddAbove_range fun j : Fin n => w (x j.succ)
    have h0 : 0 ≤ ⨆ j : Fin n, w (x j.succ) := le_ciSup_of_le hb ⟨0, hn⟩ (w.1.nonneg _)
    refine ciSup_le fun i => ?_
    induction i using Fin.cases with
    | zero =>
      rw [hx0, show w (-∑ j : Fin n, x j.succ) = w (∑ j : Fin n, x j.succ) from w.1.map_neg _]
      calc w (∑ j : Fin n, x j.succ) ≤ ∑ j : Fin n, w (x j.succ) := w.1.sum_le _ _
        _ ≤ ∑ _j : Fin n, ⨆ j : Fin n, w (x j.succ) :=
          Finset.sum_le_sum fun j _ => le_ciSup hb j
        _ = n * ⨆ j : Fin n, w (x j.succ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    | succ j =>
      exact (le_ciSup hb j).trans (le_mul_of_one_le_left h0 (by exact_mod_cast hn))
  have hF : ∀ v : FinitePlace K, finiteNorm v x = finiteNorm v (fun j : Fin n => x j.succ) := by
    intro v
    simp only [finiteNorm]
    have hb := Finite.bddAbove_range fun j : Fin n => v (x j.succ)
    have h0 : 0 ≤ ⨆ j : Fin n, v (x j.succ) := le_ciSup_of_le hb ⟨0, hn⟩ (v.1.nonneg _)
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      induction i using Fin.cases with
      | zero =>
        rw [hx0, show v (-∑ j : Fin n, x j.succ) = v (∑ j : Fin n, x j.succ) from v.1.map_neg _]
        exact finitePlace_sum_le_max v _ _ h0 fun j _ => le_ciSup hb j
      | succ j => exact le_ciSup hb j
    · exact ciSup_le fun j => le_ciSup (Finite.bddAbove_range fun i => v (x i)) j.succ
  have hP1 : ∏ w : InfinitePlace K, infiniteNorm w (fun j : Fin n => x j.succ) ^ w.mult ≤
      ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult :=
    Finset.prod_le_prod₀ (fun w _ => pow_nonneg (infiniteNorm_pos_of_ne_zero w hy0).le _)
      (fun w _ => pow_le_pow_left₀ (infiniteNorm_pos_of_ne_zero w hy0).le (hI1 w) _)
  have hP2 : ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult ≤
      (n : ℝ) ^ Module.finrank ℚ K * ∏ w : InfinitePlace K, infiniteNorm w (fun j : Fin n => x j.succ) ^ w.mult := by
    calc ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult
        ≤ ∏ w : InfinitePlace K, ((n : ℝ) * infiniteNorm w (fun j : Fin n => x j.succ)) ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (infiniteNorm_pos_of_ne_zero w hx_ne).le _)
            (fun w _ => pow_le_pow_left₀ (infiniteNorm_pos_of_ne_zero w hx_ne).le (hI2 w) _)
      _ = _ := by
          simp only [mul_pow]
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hF_prod_pos : 0 < ∏ᶠ v : FinitePlace K, finiteNorm v (fun j : Fin n => x j.succ) :=
    finprod_pos_of_pos fun v => finiteNorm_pos_of_ne_zero v hy0
  have hR : relativeLogHeight x = (∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult) *
      ∏ᶠ v : FinitePlace K, finiteNorm v (fun j : Fin n => x j.succ) := by
    unfold relativeLogHeight
    rw [finprod_congr hF]
  have hHy : relativeLogHeight (fun j : Fin n => x j.succ) =
      (∏ w : InfinitePlace K, infiniteNorm w (fun j : Fin n => x j.succ) ^ w.mult) *
        ∏ᶠ v : FinitePlace K, finiteNorm v (fun j : Fin n => x j.succ) := rfl
  have hy_pos := relativeLogHeight_pos_of_ne_zero hy0
  have hy_le_x : relativeLogHeight (fun j : Fin n => x j.succ) ≤ relativeLogHeight x := by
    rw [hR, hHy]
    exact mul_le_mul_of_nonneg_right hP1 hF_prod_pos.le
  have hx_le_mul : relativeLogHeight x ≤ (n : ℝ) ^ Module.finrank ℚ K * relativeLogHeight (fun j : Fin n => x j.succ) := by
    rw [hR, hHy, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hP2 hF_prod_pos.le
  constructor
  · unfold affineHeight
    exact div_le_div_of_nonneg_right (Real.log_le_log hy_pos hy_le_x) hd.le
  · unfold affineHeight
    have hlog_le : Real.log (relativeLogHeight x) ≤
        (Module.finrank ℚ K : ℝ) * Real.log n + Real.log (relativeLogHeight (fun j : Fin n => x j.succ)) := by
      calc Real.log (relativeLogHeight x)
          ≤ Real.log ((n : ℝ) ^ Module.finrank ℚ K * relativeLogHeight (fun j : Fin n => x j.succ)) :=
            Real.log_le_log (hy_pos.trans_le hy_le_x) hx_le_mul
        _ = _ := by rw [Real.log_mul (pow_pos hn' _).ne' hy_pos.ne', Real.log_pow]
    rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
    linarith

end UnitSumTailHeight

/-! ## General-Position Proximity from Logarithmic Subspace Bounds (`P.M43398`) -/

-- Project 11 · P.M43398 · lines 9–57
theorem general_position_proximity_of_subspace_log {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hS : SubspaceLogExplicitBound A) (hP : GeneralPositionProximityReductionSpec C)
    (hProx : TruncatedProximityNonnegSpec) (hNe : GeneralPositionNonzeroSpec)
    (hOv : OverheadNonnegSpec) :
    GeneralPositionProximityExplicitBound (generalPositionParam A C) := by
  intro n q d t hn K _ _ hd L hgen x hx hOrtho hx_large
  obtain ⟨_, hD0, _, hLr⟩ := hOv K n q L ∅
  have hov1 : 1 ≤ archimedeanOverhead L := by simp only [archimedeanOverhead]; linarith
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hC0 : (0 : ℝ) ≤ C n q := Nat.cast_nonneg _
  have hB2 : ((2 * (t + 1) * C n q + 1 : ℕ) : ℝ) ≤ generalPositionParam A C n q d t := by
    exact_mod_cast le_max_right _ _
  have hA_le : ((A n q d (2 * t + 1) : ℕ) : ℝ) ≤ generalPositionParam A C n q d t := by
    exact_mod_cast le_max_left _ _
  push_cast at hB2
  have hparam1 : (1 : ℝ) ≤ generalPositionParam A C n q d t := by nlinarith
  have hpos : 0 ≤ (generalPositionParam A C n q d t : ℝ) * archimedeanOverhead L := by positivity
  have hx0 : 0 ≤ affineHeight x := by linarith
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have hprox_nn := hProx K n q L x
  by_cases hq : q ≤ n
  · have hqR : (q : ℝ) ≤ n := by exact_mod_cast hq
    have : ((q : ℝ) - n - 1 / ((t : ℝ) + 1)) * affineHeight x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hx0
    linarith
  push Not at hq
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hL_le : listHeight L ≤ (generalPositionParam A C n q d t : ℝ) * archimedeanOverhead L := by
    have : listHeight L ≤ archimedeanOverhead L := by simp only [archimedeanOverhead]; linarith
    nlinarith
  have hLx : ∀ j, L j ⬝ᵥ x ≠ 0 := fun j =>
    hOrtho (L j) (hNe K n q L hn1 hq.le hgen j) ((hLr j).trans hL_le)
  obtain ⟨T, fI, fF, hfr, hineq⟩ := hP K n q L hn1 hq hgen x hx hLx
  have hA_mul : (A n q d (2 * t + 1) : ℝ) * archimedeanOverhead L ≤
      (generalPositionParam A C n q d t : ℝ) * archimedeanOverhead L :=
    mul_le_mul_of_nonneg_right hA_le (by linarith)
  have hOrtho' : ∀ y : Fin n → K, y ≠ 0 →
      affineHeight y ≤ (A n q d (2 * t + 1) : ℝ) * archimedeanOverhead L → y ⬝ᵥ x ≠ 0 :=
    fun y hy h => hOrtho y hy (h.trans hA_mul)
  have hx_large' : (A n q d (2 * t + 1) : ℝ) * archimedeanOverhead L < affineHeight x :=
    lt_of_le_of_lt hA_mul hx_large
  have key := hS n q d (2 * t + 1) hn K hd L x hx hOrtho' hx_large' T fI fF hfr
  have hcast : (((2 * t + 1 : ℕ) : ℝ) + 1) = 2 * ((t : ℝ) + 1) := by push_cast; ring
  rw [hcast] at key
  have hC_bound : (C n q : ℝ) * archimedeanOverhead L * (2 * ((t : ℝ) + 1)) ≤ affineHeight x := by
    have : (2 * ((t : ℝ) + 1) * C n q + 1) * archimedeanOverhead L ≤
        (generalPositionParam A C n q d t : ℝ) * archimedeanOverhead L :=
      mul_le_mul_of_nonneg_right hB2 (by linarith)
    nlinarith
  have hC_eps : (C n q : ℝ) * archimedeanOverhead L ≤
      (1 / ((t : ℝ) + 1) - 1 / (2 * ((t : ℝ) + 1))) * affineHeight x := by
    have hdiff : 1 / ((t : ℝ) + 1) - 1 / (2 * ((t : ℝ) + 1)) = 1 / (2 * ((t : ℝ) + 1)) := by
      field_simp; ring
    rw [hdiff, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    exact hC_bound
  nlinarith

/-! ## Unit-Sum Height Bound from Unit-Sum Logarithmic Bound (`P.M56208`) -/

-- Project 11 · P.M56208 · lines 9–79
theorem unit_sum_height_of_unit_sum_log {A : ℕ → ℕ → ℕ → ℕ} (hS : UnitSumLogExplicitBound A)
    (hSP : UnitSumReductionSpec) (hT : UnitSumTailHeightSpec) (h0 : UnitSumOverheadSpec)
    (hOv : OverheadNonnegSpec) : UnitSumHeightExplicitBound (unitSumBoundParam A) := by
  intro n d t hn K _ _ hd x hsum hx_sub
  obtain ⟨T, fI, fF, hfr, hN1, hdefect⟩ := hSP K n hn x hsum hx_sub
  obtain ⟨htail_le, _⟩ := hT K n (by omega) x hsum hx_sub
  obtain ⟨_, hD0, hT0, _⟩ := hOv K n 0 (fun _ => 0) T
  have hd_pos : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hvar_nn : 0 ≤ variationLogHeight x := by rw [← hN1]; positivity
  have hov_eq : archimedeanOverhead (unitSumForms (K := K) n) = 1 + Real.log |(discr K : ℝ)| := h0 K n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hlogn_le : Real.log n ≤ n := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hcast : (unitSumBoundParam A n d t : ℝ) = (A n d ((t + 1) * (n.choose 2 + 1)) : ℝ) + 2 * n * n := by
    simp only [unitSumBoundParam]; push_cast; ring
  rw [hcast, ← hN1]
  set t' : ℕ := (t + 1) * (n.choose 2 + 1) with ht'
  have ha0 : (0 : ℝ) ≤ (A n d t' : ℝ) := Nat.cast_nonneg _
  have hdisc1 : (1 : ℝ) ≤ 1 + Real.log |(discr K : ℝ)| := by linarith
  have hch0 : (0 : ℝ) ≤ (n.choose 2 : ℝ) := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have hT_div_nn : 0 ≤ Real.log (placeNormProduct T) / (Module.finrank ℚ K : ℝ) := by positivity
  have hnn : (n : ℝ) * n ≤ (n : ℝ) * n * (1 + Real.log |(discr K : ℝ)|) :=
    le_mul_of_one_le_right (by positivity) hdisc1
  have hnlogn_le : (n : ℝ) * Real.log n ≤ (n : ℝ) * n :=
    mul_le_mul_of_nonneg_left hlogn_le (by positivity)
  have hright : 0 ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) *
      (Real.log (placeNormProduct T) / (Module.finrank ℚ K : ℝ)) := by positivity
  have hA_nn : 0 ≤ (A n d t' : ℝ) * (1 + Real.log |(discr K : ℝ)|) := by positivity
  have hnlogn_nn : (0 : ℝ) ≤ n * Real.log n := by positivity
  by_cases hbig : (A n d t' : ℝ) * archimedeanOverhead (unitSumForms (K := K) n) <
      affineHeight (fun j : Fin n => x j.succ)
  · have key := hS n d t' hn K hd x hsum hx_sub hbig T fI fF hfr
    have he'0 : (0 : ℝ) ≤ 1 / ((t' : ℝ) + 1) := by positivity
    have hmono : ((n : ℝ) + 1 / ((t' : ℝ) + 1)) * affineHeight (fun j : Fin n => x j.succ) ≤
        ((n : ℝ) + 1 / ((t' : ℝ) + 1)) * affineHeight x := mul_le_mul_of_nonneg_left htail_le (by positivity)
    have hcomb : ((n : ℝ) + 1) * affineHeight x - n * Real.log n ≤ ((n : ℝ) + 1 / ((t' : ℝ) + 1)) * affineHeight x +
        (n.choose 2 : ℝ) * (Real.log (placeNormProduct T) / (Module.finrank ℚ K : ℝ)) := by linarith
    have ht'1 : (1 : ℝ) ≤ t' := by
      have : 1 ≤ t' := by rw [ht']; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      exact_mod_cast this
    have hinv : ((t' : ℝ) + 1) * (1 / ((t' : ℝ) + 1)) = 1 := by field_simp
    have hmul_inv : ((t' : ℝ) + 1) * (1 / ((t' : ℝ) + 1)) * affineHeight x = affineHeight x := by
      rw [hinv, one_mul]
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ (t' : ℝ) + 1)
    have ht'_bound : (t' : ℝ) * affineHeight x ≤ ((t' : ℝ) + 1) * ((n.choose 2 : ℝ) *
        (Real.log (placeNormProduct T) / (Module.finrank ℚ K : ℝ))) + ((t' : ℝ) + 1) * (n * Real.log n) := by
      linarith
    have hte : (t' : ℝ) * (1 / ((t : ℝ) + 1)) = (n.choose 2 : ℝ) + 1 := by
      rw [ht']; push_cast; field_simp
    have hb1 : ((t' : ℝ) + 1) * (n.choose 2 : ℝ) ≤ (t' : ℝ) * ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) := by
      linarith
    have h1 := mul_le_mul_of_nonneg_right hb1 hT_div_nn
    have h3 := mul_le_mul_of_nonneg_right ht'1 hnlogn_nn
    have hfin : (t' : ℝ) * affineHeight x ≤ (t' : ℝ) * (((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) *
        (Real.log (placeNormProduct T) / (Module.finrank ℚ K : ℝ)) + 2 * (n * Real.log n)) := by
      linarith
    have hh' : affineHeight x ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) *
        (Real.log (placeNormProduct T) / (Module.finrank ℚ K : ℝ)) + 2 * (n * Real.log n) :=
      le_of_mul_le_mul_left hfin (by linarith)
    have : ((A n d t' : ℝ) + 2 * n * n) * (1 + Real.log |(discr K : ℝ)|) =
        (A n d t' : ℝ) * (1 + Real.log |(discr K : ℝ)|) +
          2 * ((n : ℝ) * n * (1 + Real.log |(discr K : ℝ)|)) := by
      ring
    linarith
  · push Not at hbig
    rw [hov_eq] at hbig
    have hn2 : (n : ℝ) ≤ n * n := le_mul_of_one_le_right (by positivity) hn1
    have : ((A n d t' : ℝ) + 2 * n * n) * (1 + Real.log |(discr K : ℝ)|) =
        (A n d t' : ℝ) * (1 + Real.log |(discr K : ℝ)|) +
          2 * ((n : ℝ) * n * (1 + Real.log |(discr K : ℝ)|)) := by
      ring
    linarith

/-! ## Truncated Proximity Nonnegativity (`P.M10590`) -/

section TruncatedProximityNonneg

variable {K : Type} [Field K] [NumberField K]

-- Project 11 · P.M10590 · lines 14–38
private theorem finitePlace_le_finiteNorm {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (i : Fin n) :
    v (x i) ≤ finiteNorm v x :=
  le_ciSup (Set.finite_range fun i => v (x i)).bddAbove i

private theorem finitePlace_dotProduct_le {n : ℕ} (v : FinitePlace K) (y x : Fin n → K) :
    v (y ⬝ᵥ x) ≤ finiteNorm v x * finiteNorm v y := by
  unfold dotProduct
  refine Finset.sum_induction _ (fun z => v z ≤ finiteNorm v x * finiteNorm v y)
    (fun a b ha hb => (v.add_le a b).trans (max_le ha hb))
    (by simpa using mul_nonneg (finiteNorm_nonneg v x) (finiteNorm_nonneg v y)) fun i _ => ?_
  rw [map_mul, mul_comm]
  exact mul_le_mul (finitePlace_le_finiteNorm v x i) (finitePlace_le_finiteNorm v y i)
    (apply_nonneg v _) (finiteNorm_nonneg v x)

private theorem log_finiteNorm_mul_div_nonneg {n : ℕ} (v : FinitePlace K) (y x : Fin n → K) :
    0 ≤ Real.log (finiteNorm v x * finiteNorm v y / v (y ⬝ᵥ x)) := by
  rcases (apply_nonneg v (y ⬝ᵥ x)).eq_or_lt with h | h
  · rw [← h, div_zero, Real.log_zero]
  · exact Real.log_nonneg ((one_le_div h).2 (finitePlace_dotProduct_le v y x))

theorem truncated_proximity_nonneg : TruncatedProximityNonnegSpec := by
  intro K _ _ n q L x
  unfold truncatedProximitySum
  refine div_nonneg (finsum_nonneg fun v => le_min ?_ ?_) (Nat.cast_nonneg _)
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  · exact Finset.sum_nonneg fun j _ => log_finiteNorm_mul_div_nonneg v (L j) x

end TruncatedProximityNonneg

/-! ## Unit-Sum Overhead (`P.M03347`) -/

section UnitSumOverhead

variable {K : Type} [Field K] [NumberField K]

-- Project 11 · P.M03347 · lines 11–46
private theorem unitSumForms_zero_or_one (n : ℕ) (r : Fin (n + 1)) (j : Fin n) :
    unitSumForms (K := K) n r j = 0 ∨ unitSumForms (K := K) n r j = 1 := by
  unfold unitSumForms
  split_ifs <;> simp

omit [NumberField K] in
private theorem infiniteNorm_cons_one_of_zero_or_one (w : InfinitePlace K) {m : ℕ} (y : Fin m → K)
    (hy : ∀ j, y j = 0 ∨ y j = 1) : infiniteNorm w (Fin.cons 1 y : Fin (m + 1) → K) = 1 := by
  unfold infiniteNorm
  refine le_antisymm (ciSup_le fun i => ?_)
    (Finite.le_ciSup_of_le (f := fun i => w ((Fin.cons 1 y : Fin (m + 1) → K) i)) 0 (by simp))
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · rcases hy k with h | h <;> simp [h]

private theorem finiteNorm_cons_one_of_zero_or_one (v : FinitePlace K) {m : ℕ} (y : Fin m → K)
    (hy : ∀ j, y j = 0 ∨ y j = 1) : finiteNorm v (Fin.cons 1 y : Fin (m + 1) → K) = 1 := by
  unfold finiteNorm
  refine le_antisymm (ciSup_le fun i => ?_)
    (Finite.le_ciSup_of_le (f := fun i => v ((Fin.cons 1 y : Fin (m + 1) → K) i)) 0 (by simp))
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · rcases hy k with h | h <;> simp [h]

private theorem formHeight_unitSumForms_eq_zero (n : ℕ) (r : Fin (n + 1)) :
    formHeight (unitSumForms (K := K) n r) = 0 := by
  unfold formHeight affineHeight relativeLogHeight
  simp [infiniteNorm_cons_one_of_zero_or_one _ _ (unitSumForms_zero_or_one (K := K) n r),
    finiteNorm_cons_one_of_zero_or_one _ _ (unitSumForms_zero_or_one (K := K) n r)]

theorem unit_sum_overhead : UnitSumOverheadSpec := by
  intro K _ _ n
  have h : listHeight (unitSumForms (K := K) n) = 0 := by
    unfold listHeight
    simp [formHeight_unitSumForms_eq_zero]
  unfold archimedeanOverhead
  rw [h, add_zero]

end UnitSumOverhead

/-! ## General-Position Nonzero Forms (`P.M53338`) -/

-- Project 11 · P.M53338 · lines 9–15
theorem general_position_nonzero : GeneralPositionNonzeroSpec := by
  intro K _ _ n q L hn hnq hL j
  have hs : Function.Injective fun i : Fin n =>
      Equiv.swap (Fin.castLE hnq ⟨0, hn⟩) j (Fin.castLE hnq i) :=
    (Equiv.injective _).comp (Fin.castLE_injective hnq)
  have h := (hL _ hs).ne_zero ⟨0, hn⟩
  simpa using h

end EffectiveSubspaceReading
