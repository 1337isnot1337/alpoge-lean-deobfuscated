/- Reading edition
Constructs local trace scaling data at a maximal degree-four basis weight exceeding an
exponential threshold, with uniform parameters bounded by five growth jumps.
-/

module
public import P.Arithmetic.B.BoundedRationalBasisRepresentations
public import P.Arithmetic.W.WeightedBasisCombinatorialBounds
public import P.Arithmetic.W.WeightedSetupConstantBounds
public import P.Vojta.C.ComputableGrowthJumps
public import P.Arithmetic.T.TraceScalingAndHeightApproximation
import all P.Arithmetic.T.TraceScalingAndHeightApproximation

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open ArithmeticCore.V.Vojta
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {G : ℕ → ℕ} {hT : ChartTreeHypotheses} {s : WeightedBasisSetup} {d b : ℕ} {Ω : Type}

private theorem ReducedBasisFamily.local_trace_scaling_of_explicit_bounds (V : ReducedBasisFamily hT s d Ω) {δ C₀ c₁ c' : ℝ} (hδ : 0 < δ)
    (hCZeroNonneg3 : 0 ≤ C₀) (hC₀ : V.patchState ≤ C₀) (hcNonneg4 : 0 ≤ c')
    (hCoordBound18 : ∀ Q x : ℝ, 0 ≤ Q → 1 ≤ x → Q ≤ Real.exp (2 * V.transferCost * x) → s.scaledTraceBound Q ≤ Real.exp (c' * x))
    (hCOne4 : 0 ≤ c₁)
    (hc₁ : Real.log (s.σ.chartDegree2 * s.β.d).factorial + (s.σ.chartDegree2 * s.β.d : ℕ) * (2 * V.transferCost + d) ≤ c₁)
    (o : Ω) (pivot : Fin (weightSpaceDimension s.σ.g 4))
    (hmax : ∀ a, V.lam o ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, a⟩ ≤ V.lam o ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, pivot⟩)
    (hExpLe30 : Real.exp (δ * V.J o) ≤ V.lam o ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, pivot⟩) :
    Nonempty (LocalTraceScalingData V pivot ⌈2 * ((4 : ℕ) : ℝ) * C₀ / δ⌉₊ (C₀ + c₁ + c' + 7) δ o) := by
  have hOneLeJ : 1 ≤ V.J o := V.one_le_bound3 o
  have hSizeLe : (V.X o).size ≤ V.J o := V.size_le o
  have hs : 1 ≤ (V.X o).size := (V.X o).one_le_size
  have hLamBound : ∀ i, V.lam o i ≤ Real.exp (C₀ * V.J o) := fun i => by
    rw [← Real.log_le_iff_le_exp (V.coeffMem2 o i)]
    have h1 := V.valuePos o i
    have h2 := le_abs_self (Real.log (V.lam o i))
    have h3 : V.patchState * V.J o ≤ C₀ * V.J o := mul_le_mul_of_nonneg_right hC₀ (by linarith)
    linarith
  obtain ⟨q, hqPos, hQGe, hQLeExp, hqEstimate, hqSpec⟩ :=
    hT.depthCase.1 4 (V.lam o ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, pivot⟩) δ (V.J o) (by norm_num) hδ (by linarith) hExpLe30
  have hqApply := hqSpec C₀ hCZeroNonneg3
  set A := ⌈2 * ((4 : ℕ) : ℝ) * C₀ / δ⌉₊ with hA
  have hqPosReal : (0 : ℝ) < q := by exact_mod_cast hqPos
  norm_num at hQGe hQLeExp hqEstimate
  choose t hScalarCondition hIndexBound15 htv using fun i => exists_element_with_place_sizes (F := (V.X o).F) (V.coeffMem2 o i)
  have hCostNonneg : (0 : ℝ) ≤ V.transferCost * ((discr (V.X o).F).natAbs : ℝ) ^ V.transferCost := by positivity
  have hEstimate := log_le_of_le_exp hCostNonneg (by positivity) (V.transferCost_discr_le_exp o)
  obtain ⟨U, hU, hNormBound, hUSpec⟩ := (V.C o).exists_uniform_matrix_denominator (V.admissible o) hT (V.reduced o)
  choose hInitialData5 hLocalCondition6 using hUSpec
  have hUc : Real.log U ≤ c₁ * (V.X o).size := by
    have hf : 0 ≤ Real.log (s.σ.chartDegree2 * s.β.d).factorial := Real.log_natCast_nonneg _
    have hm : (0 : ℝ) ≤ (s.σ.chartDegree2 * s.β.d : ℕ) := Nat.cast_nonneg _
    refine hNormBound.trans ?_
    calc Real.log (s.σ.chartDegree2 * s.β.d).factorial + (s.σ.chartDegree2 * s.β.d : ℕ) *
          (Real.log (V.transferCost * ((discr (V.X o).F).natAbs : ℝ) ^ V.transferCost) + d * (V.X o).size)
        ≤ Real.log (s.σ.chartDegree2 * s.β.d).factorial * (V.X o).size + (s.σ.chartDegree2 * s.β.d : ℕ) *
          ((2 * V.transferCost + d) * (V.X o).size) := by
          gcongr
          · nlinarith
          · linarith
      _ ≤ c₁ * (V.X o).size := by nlinarith
  have hUBound : (U : ℝ) ≤ Real.exp (c₁ * (V.X o).size) := by
    rw [← Real.log_le_iff_le_exp (by exact_mod_cast hU)]
    exact hUc
  have hExistsT : ∀ v : InfinitePlace (V.X o).F, ∃ T : TraceMatrixPattern s, (V.C o).InfinitePlaceMatrixBounds (V.f o) T
      (T.scale_transfer_props A (fun i => (t i)⁻¹) (q : (V.X o).F)⁻¹) (U * (q : (V.X o).F) ^ 8) pivot v
      (Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size)) := fun v => by
    have hvPow : ∀ n : ℕ, v ((q : (V.X o).F) ^ n) = (q : ℝ) ^ n := fun n => by
      rw [map_pow, v.map_natCast]
    refine (V.C o).exists_pattern_pivot_bound hT (V.reduced o) hScalarCondition (fun i => (htv i v).1) (fun i => (htv i v).2)
      (fun i => ?_) (V.coeffMem2 o _) ?_
    · rw [inv_pow, map_inv₀, hvPow, inv_mul_le_iff₀ (pow_pos hqPosReal _), mul_one]
      exact (hLamBound i).trans hqApply
    · rw [map_mul, hvPow, v.map_natCast]
      have hd := hCoordBound18 _ _ hCostNonneg hs (V.transferCost_discr_le_exp o)
      have hp := V.coeffMem2 o ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, pivot⟩
      have hE : Real.exp (c₁ * (V.X o).size) * 256 * Real.exp (c' * (V.X o).size) ≤
          Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size) := by
        calc Real.exp (c₁ * (V.X o).size) * 256 * Real.exp (c' * (V.X o).size)
            ≤ Real.exp (c₁ * (V.X o).size) * Real.exp (6 * (V.X o).size) * Real.exp (c' * (V.X o).size) := by
              gcongr
              exact two_fifty_six_le_exp_six.trans (Real.exp_le_exp.2 (by linarith))
          _ = Real.exp ((c₁ + 6 + c') * (V.X o).size) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
          _ ≤ Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size) := Real.exp_le_exp.2 (by nlinarith)
      calc (U : ℝ) * (q : ℝ) ^ 8 * s.scaledTraceBound (V.transferCost * ((discr (V.X o).F).natAbs : ℝ) ^ V.transferCost)
          ≤ (U : ℝ) * (q : ℝ) ^ 8 * Real.exp (c' * (V.X o).size) := by gcongr
        _ ≤ Real.exp (c₁ * (V.X o).size) * (256 * V.lam o ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, pivot⟩) *
            Real.exp (c' * (V.X o).size) := by gcongr
        _ = Real.exp (c₁ * (V.X o).size) * 256 * Real.exp (c' * (V.X o).size) *
            V.lam o ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, pivot⟩ := by ring
        _ ≤ _ := by gcongr
  choose qFun hFinalEstimate5 using hExistsT
  refine ⟨{
      q := q
      U := U
      t := t
      initialData6 := hInitialData5
      parameterData := qFun
      q_pos := hqPos
      uCondition := hU
      base_cond := hScalarCondition
      index_bound2 := ?_
      range_cond := ?_
      indexCondition := fun i => ?_
      globalCondition := ?_
      valuation_cond := fun v a => ?_
      localCondition := fun l => hLocalCondition6 l _ _ _ _
      finalEstimate := hFinalEstimate5 }⟩
  · have hEightLe8 : (q : ℝ) ^ 8 ≤ Real.exp (6 + C₀ * V.J o) := by
      rw [Real.exp_add]
      calc (q : ℝ) ^ 8 ≤ 256 * V.lam o ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, pivot⟩ := hQLeExp
        _ ≤ Real.exp 6 * Real.exp (C₀ * V.J o) := mul_le_mul two_fifty_six_le_exp_six (hLamBound _)
            (V.coeffMem2 o _).le (Real.exp_pos _).le
    have := Real.log_le_log (pow_pos hqPosReal 8) hEightLe8
    rw [Real.log_pow, Real.log_exp] at this
    push_cast at this
    nlinarith
  · nlinarith
  · have h1 := V.valuePos o i
    have h3 : V.patchState * V.J o ≤ C₀ * V.J o := mul_le_mul_of_nonneg_right hC₀ (by linarith)
    have := hIndexBound15 i
    nlinarith
  · linarith
  · have hTv := (htv ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, a⟩ v).2
    rw [map_mul, inv_pow, map_inv₀, map_pow, v.map_natCast, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hqPosReal _)]
    linarith [hmax a]

theorem ReducedBasisFamily.PolynomialSizeBound.exists_local_trace_scaling_data (hG : Good G) (hs : s.PolynomialSizeBound b) (hd : d ≤ b)
    {V : ReducedBasisFamily hT s d Ω} (hV : V.PolynomialSizeBound b) {m : ℕ} (hm : 0 < m) (hmb : m ≤ b) :
    ∃ A c : ℕ, A ≤ jump2^[5] G b ∧ c ≤ jump2^[5] G b ∧ ∀ o pivot,
      (∀ a, V.lam o ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, a⟩ ≤ V.lam o ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, pivot⟩) →
      Real.exp ((m : ℝ)⁻¹ * V.J o) ≤ V.lam o ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, pivot⟩ →
      Nonempty (LocalTraceScalingData V pivot A c (m : ℝ)⁻¹ o) := by
  set n := s.σ.chartDegree2 * s.β.d
  have hs0 : s.PolynomialSizeBound (G^[0] b) := hs
  have hs1 : s.PolynomialSizeBound (G^[1] b) := hs.mono (hG.le_growth_iterate 1 b)
  have hn : n ≤ G^[4] b := hG.val_prod_le_add (hG.up (hs0.model.plane_degree_le_iterate hG) (by norm_num)) (hG.of_le2 3 hs.branch.degree)
  have hL : 2 * V.transferCost ≤ G^[1] b := by
    rw [two_mul]
    exact hG.val_add_le (hG.of_le2 0 hV.transferCost) (hG.of_le2 0 hV.transferCost)
  have hThreeLe : 3 * b ≤ G^[5] b := hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (i := 2) (by norm_num)) (hG.of_le2 4 le_rfl)
  have hFactorialLe : n.factorial + n * (3 * b) ≤ G^[7] b :=
    hG.val_add_le (hG.up (hG.factorial_le_growth hn) (by norm_num)) (hG.val_prod_le_add (hG.up hn (by norm_num)) hThreeLe)
  have hc₁ : Real.log n.factorial + (n : ℝ) * (2 * V.transferCost + d) ≤ ((n.factorial + n * (3 * b) : ℕ) : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (x := (n.factorial : ℝ)) (by exact_mod_cast n.factorial_pos)
    have h2 : (V.transferCost : ℝ) ≤ b := by exact_mod_cast hV.transferCost
    have h3 : (d : ℝ) ≤ b := by exact_mod_cast hd
    have h4 := mul_le_mul_of_nonneg_left (show 2 * (V.transferCost : ℝ) + d ≤ 3 * b by linarith) (Nat.cast_nonneg n)
    push_cast
    linarith
  have hA : 2 * ((4 : ℕ) : ℝ) * (b : ℝ) / (m : ℝ)⁻¹ ≤ (G^[5] b : ℕ) := by
    have hEightLe8 : 8 * b * m ≤ G^[5] b :=
      hG.val_prod_le_add (hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (i := 1) (by norm_num)) (hG.of_le2 3 le_rfl)) (hG.of_le2 4 hmb)
    rw [div_inv_eq_mul]
    exact_mod_cast (show (2 * ((4 : ℕ) : ℝ) * b * m : ℝ) = ((8 * b * m : ℕ) : ℝ) by push_cast; ring).le.trans
      (Nat.cast_le.2 hEightLe8)
  have hc : b + (n.factorial + n * (3 * b)) + G^[1 + 40] b + 7 ≤ G^[44] b :=
    hG.val_add_le (hG.val_add_le (hG.val_add_le (hG.of_le2 41 le_rfl) (hG.up hFactorialLe (by norm_num))) (hG.up le_rfl (by norm_num)))
      (hG.le_iterate_add_two_of_le_thousand2 (i := 41) (by norm_num))
  have hIterMono : ∀ {x : ℕ} {i : ℕ}, i ≤ 10 ^ 9 → x ≤ G^[i] b → x ≤ jump2^[5] G b := fun hi hx =>
    hG.le_jump_iterate_of_le_count (k := 1) (hG.le_jump_of_billion_iterates hi hx) (by norm_num)
  refine ⟨⌈2 * ((4 : ℕ) : ℝ) * (b : ℝ) / (m : ℝ)⁻¹⌉₊, b + (n.factorial + n * (3 * b)) + G^[1 + 40] b + 7,
    hIterMono (by norm_num) (hG.eventually_ceil_mul_lambda_le hA), hIterMono (by norm_num) hc, fun o pivot hmax hExpLe30 => ?_⟩
  have h := V.local_trace_scaling_of_explicit_bounds (C₀ := b) (c' := (G^[1 + 40] b : ℕ)) (by positivity) (Nat.cast_nonneg _) hV.patchState
    (Nat.cast_nonneg _) (fun Q x hQ hx hQx => hs1.scaled_trace_bound_le_exp hG (c := 2 * V.transferCost) (by exact_mod_cast hL) hQ hx hQx)
    (Nat.cast_nonneg _) hc₁ o pivot hmax hExpLe30
  have hcast : ((b + (n.factorial + n * (3 * b)) + G^[1 + 40] b + 7 : ℕ) : ℝ) =
      (b : ℝ) + ((n.factorial + n * (3 * b) : ℕ) : ℝ) + ((G^[1 + 40] b : ℕ) : ℝ) + 7 := by push_cast; ring
  rw [hcast]
  exact h

end ArithmeticCore.FrobeniusProjectiveFiltration
