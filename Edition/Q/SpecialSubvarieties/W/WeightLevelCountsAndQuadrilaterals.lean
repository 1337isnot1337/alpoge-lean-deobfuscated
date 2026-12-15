/- Reading edition
Bounds the number of weighted level sets by exponentials in the square root of the weight,
shows matching lower growth, and proves a quadrilateral distance inequality for special
metrics.
-/

module
public import Q.Analytic.L.LowRankTensorSplitting
public import Q.SpecialSubvarieties.S.SpecialMetricsClassDuplicate
public import Mathlib.Topology.Instances.RealVectorSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
namespace Place2
open Finset TensorRestrictions Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section
lemma card_weightLevel_le_pow (n m l k : ℕ) (hK6 : 0 < k) (hk : m ≤ k * k) : (#(weightLevelSet n m l) : ℝ) ≤ 2 ^ (6 * k) := by
  have hKRealPos : (0:ℝ) < k := by exact_mod_cast hK6
  set P : ℕ → ℝ := fun r => (r + 1 + k : ℝ) ^ 2 / ((r + 1) * (r + 1 + 2 * k)) with hP
  have hProdMulChoose : ∀ N : ℕ, (∏ r ∈ range N, P r) * (N + 2 * k).choose k =
      ((N + k).choose k * (2 * k).choose k : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have c1 := Nat.choose_mul_succ_eq (N + k) k; have c2 := Nat.choose_mul_succ_eq (N + 2 * k) k
      rw [show N + k + 1 - k = N + 1 by omega, Nat.add_right_comm] at c1
      rw [show N + 2 * k + 1 - k = N + 1 + k by omega, Nat.add_right_comm] at c2
      rify at c1 c2
      rw [prod_range_succ, hP]
      generalize Finset.prod (M := ℝ) (range N) _ = Q at *
      field_simp
      linear_combination (N + 1 + k) * (N + 1 + 2 * k) * ih - Q * (N + 1 + k) * c2 +
        ((2 * k).choose k) * (N + 1 + 2 * k) * c1
  have hProdLeTwoPow : (∏ r ∈ range n, P r) ≤ 2 ^ (2 * k) := le_of_mul_le_mul_right ((hProdMulChoose n).trans_le (by
      rw [mul_comm]
      exact_mod_cast Nat.mul_le_mul (Nat.choose_le_two_pow ..) (Nat.choose_le_choose k (by omega))))
    (by exact_mod_cast Nat.choose_pos (by omega))
  obtain ⟨x, hx⟩ : ∃ x, x = Real.exp (1 / k) := ⟨_, rfl⟩
  have x1 : 1 < x := hx ▸ Real.one_lt_exp_iff.2 (by positivity)
  have gen : #(weightLevelSet n m l) • x⁻¹ ^ m ≤
      ∏ r : Fin n, ∑ i ∈ range (m + 1), (x⁻¹ ^ (2 * r.1 + 1)) ^ i := by
    rw [prod_univ_sum]
    refine (card_nsmul_le_sum _ _ _ fun S hS => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => by positivity)
    simp only [← pow_mul, prod_pow_eq_pow_sum, ← (mem_filter.1 hS).2.1, wt, mul_comm, le_refl]
  have fac := gen.trans (prod_le_prod₀ (fun _ _ => by positivity) (g := fun r : Fin n => P r ^ 2)
      fun r _ => by
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u * k = r + 1 := ⟨_, div_mul_cancel₀ _ hKRealPos.ne'⟩
    have u0 : 0 < u := by by_contra q; nlinarith [r.1.cast_nonneg (α := ℝ)]
    have ex : 1 + u + u ^ 2 / 2 ≤ x ^ (2 * r.1 + 1) :=
      (Real.quadratic_le_exp_of_nonneg u0.le).trans (by
      rw [hx, ← Real.exp_nat_mul]; gcongr; rw [mul_one_div, le_div_iff₀ hKRealPos]; push_cast
      linarith [r.1.cast_nonneg (α := ℝ)])
    simp only [hP]
    rw [inv_pow, ← hu, show (u * k + k) ^ 2 / (u * k * (u * k + 2 * k)) = (u + 1) ^ 2 / (u *
        (u + 2))
      by field_simp, div_pow, le_div_iff₀ (by positivity)]
    generalize x ^ _ = y at *
    have hyPos : 0 < y := by nlinarith
    have hMulGeomSum := congrArg (y * ·) (mul_neg_geom_sum y⁻¹ (m + 1))
    simp only [← mul_assoc, mul_sub, mul_inv_cancel₀ hyPos.ne'] at hMulGeomSum
    have s1 : 1 ≤ ∑ i ∈ range (m + 1), y⁻¹ ^ i := by rw [sum_range_succ']; simp; positivity
    generalize ∑ i ∈ range (m + 1), y⁻¹ ^ i = σ at *
    have : (σ - 1) * (u * (u + 2)) ≤ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left ex (sub_nonneg.2 s1),
        (by positivity : 0 < y * y⁻¹ ^ (m + 1))]
    nlinarith [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ u * (u + 2))])
  rw [prod_pow, ← prod_range P, nsmul_eq_mul, inv_pow, ← div_eq_mul_inv,
    div_le_iff₀ (by positivity)] at fac
  refine fac.trans ((mul_le_mul (pow_le_pow_left₀ (by positivity) hProdLeTwoPow 2) (?_ : _ ≤ (2 ^ 2 : ℝ) ^ k)
    (by positivity) (by positivity)).trans_eq (by rw [← pow_mul 2 2 k]; ring))
  refine (pow_le_pow_right₀ x1.le hk).trans ?_
  rw [pow_mul, hx, ← Real.exp_nat_mul, mul_one_div_cancel hKRealPos.ne']; gcongr
  have h1 := Real.add_one_le_exp (-(1/2)); have h2 := Real.exp_pos (1/2)
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) h2] at h1
  rw [← add_halves 1, Real.exp_add]; nlinarith
lemma card_pow_le_card_scaled (n m l k : ℕ) : #(weightLevelSet n m l) ^ k ≤ #(weightLevelSet (n * k) (k * k * m) (k * l)) := by
  have odd : ∀ k : ℕ, ∑ i : Fin k, (2 * (i : ℕ) + 1) = k * k := fun k => by
    induction k <;> simp [Fin.sum_univ_castSucc, *] <;> ring
  calc #(weightLevelSet n m l) ^ k = #(Fintype.piFinset fun _ : Fin k => weightLevelSet n m l) := by simp
    _ ≤ _ := card_le_card_of_injOn
        (fun f r => f (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm r).1) ?_
        fun f _ g _ h => funext fun i => funext fun r => by
          simpa using congr_fun h (finProdFinEquiv (r, i))
  intro f hf
  simp only [mem_coe, Fintype.mem_piFinset, weightLevelSet, mem_filter] at hf
  have e : ∀ i, ∑ r, f i r * (2 * (i + k * r : ℕ) + 1) + k * l = (2 * i + 1) * l + k * m :=
      fun i => by
    rw [← (hf i).2.1, ← (hf i).2.2, wt]; simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun r _ => by ring
  have := Fintype.sum_congr _ _ e
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul, odd] at this
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
  have hFlattenedWeight : wt (fun r => f (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm r).1) = k * k * m := by
    rw [wt, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type_right]
    simp only [Equiv.symm_apply_apply, finProdFinEquiv_apply_val]
    linarith
  exact mem_filter.2 ⟨mem_boxFinset_of_wt_le hFlattenedWeight.le, hFlattenedWeight, by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type_right]; simp [fun i => (hf i).2.2]⟩

lemma card_weightLevel_sqrt_growth : ∃ c : ℝ, 0 < c ∧ (∀ n m l, (#(weightLevelSet n m l) : ℝ) ≤ 2 ^ (c * √m)) ∧
    (∀ n j, (#(weightPairs n j) : ℝ) ≤ (j + 1) ^ 4 * 2 ^ (c * √(2 * j))) ∧
    ∀ c' < c, 0 < c' → ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ, ∃ n l, 2 ^ (c' * √m * k) ≤ (#(weightLevelSet n
        (k * k * m) l) : ℝ) := by
  let F : ℕ × ℕ × ℕ → ℝ := fun p => Real.logb 2 #(weightLevelSet p.1 p.2.1 p.2.2) / √p.2.1
  have hLogLeIff : ∀ (N : ℕ) (r : ℝ), 0 ≤ r → (Real.logb 2 N ≤ r ↔ (N:ℝ) ≤ 2 ^ r) := fun N r hRNonneg => by
    rcases N with _ | N
    · simp [hRNonneg]; positivity
    · exact Real.logb_le_iff_le_rpow one_lt_two (by positivity)
  have hRangeBddAbove : BddAbove (Set.range F) := ⟨12, by
    rintro _ ⟨⟨n, m, l⟩, rfl⟩
    rcases m.eq_zero_or_pos with rfl | m0
    · simp [F]
    refine div_le_of_le_mul₀ (by positivity) (by positivity) ((hLogLeIff _ _ (by positivity)).2
      ((card_weightLevel_le_pow n m l _ m.sqrt.succ_pos m.lt_succ_sqrt.le).trans ?_))
    rw [← Real.rpow_natCast]; gcongr; · norm_num
    have := Real.nat_sqrt_le_real_sqrt (a := m)
    have := Real.one_le_sqrt.2 (show (1:ℝ) ≤ m by exact_mod_cast m0)
    push_cast; linarith⟩
  have c0 : 0 < iSup F := lt_of_lt_of_le (div_pos (Real.logb_pos one_lt_two (by
    exact_mod_cast one_lt_card.2 ⟨![1, 0, 1], by simp [weightLevelSet, boxFinset, wt, Fin.sum_univ_succ,
        Fin.forall_fin_succ],
      ![0, 2, 0], by simp [weightLevelSet, boxFinset, wt, Fin.sum_univ_succ,
          Fin.forall_fin_succ], by simp⟩)) (by simp))
    (le_ciSup hRangeBddAbove (3, 6, 2))
  have up : ∀ n m l, (#(weightLevelSet n m l) : ℝ) ≤ 2 ^ (iSup F * √m) := fun n m l => by
    rcases m.eq_zero_or_pos with rfl | m0
    · simpa using (show #(weightLevelSet n 0 l) ≤ _ from card_filter_le ..).trans (by simp [boxFinset] : #(boxFinset
        (n := n) 0) ≤ 1)
    exact (hLogLeIff _ _ (by positivity)).1 ((div_le_iff₀ (by positivity)).1 (le_ciSup hRangeBddAbove (n, m, l)))
  refine ⟨_, c0, up, fun n j => ?_, fun c' hc c1 => ?_⟩
  · have hSumLeWeight : ∀ S : Fin n → ℕ, ∑ r, S r ≤ wt S := fun S => sum_le_sum fun r _ => by nlinarith
    refine (Nat.cast_le.2 ((card_le_card (t := ({p ∈ (range (j + 1) ×ˢ range (j + 1))     ×ˢ range
        (j + 1) ×ˢ
      range (j + 1) | p.1.1 + p.2.1 ≤ j}).biUnion fun p => weightLevelSet n p.1.1 p.1.2 ×ˢ weightLevelSet n p.2.1 p.2.2)
      fun p hp => ?_).trans card_biUnion_le)).trans ?_
    · have := (mem_filter.1 hp).2; have := hSumLeWeight p.1; have := hSumLeWeight p.2
      exact mem_biUnion.2 ⟨((wt p.1, ∑ r, p.1 r), wt p.2, ∑ r, p.2 r), by simp; omega,
          by simp [weightLevelSet, mem_boxFinset_of_wt_le]⟩
    rw [Nat.cast_sum]
    refine (sum_le_card_nsmul _ _ (2 ^ (iSup F * √(2 * j))) fun p hp => ?_).trans ?_
    · have : (p.1.1 + p.2.1 : ℝ) ≤ j := by exact_mod_cast (mem_filter.1 hp).2
      rw [card_product, Nat.cast_mul]
      refine (mul_le_mul (up ..) (up ..) (by positivity) (by positivity)).trans ?_
      rw [← Real.rpow_add two_pos, ← mul_add]; gcongr; · norm_num
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [Real.sq_sqrt p.1.1.cast_nonneg, Real.sq_sqrt p.2.1.cast_nonneg,
          sq_nonneg (√p.1.1 - √p.2.1)]
    · rw [nsmul_eq_mul]; gcongr
      exact_mod_cast (card_filter_le ..).trans_eq (by simp; ring)
  obtain ⟨⟨n, m, l⟩, hm⟩ := exists_lt_of_lt_ciSup hc
  have m0 : 0 < m := m.eq_zero_or_pos.resolve_left (by rintro rfl; simp [F] at hm; linarith)
  refine ⟨m, m0, fun k => ⟨_, _, le_trans ?_ (Nat.cast_le.2 (card_pow_le_card_scaled n m l k))⟩⟩
  rw [Real.rpow_mul_natCast two_pos.le, Nat.cast_pow]; gcongr
  exact le_of_not_ge fun e => hm.not_ge (div_le_of_le_mul₀ (by positivity) c1.le ((hLogLeIff _ _
      (by positivity)).2 e))

variable {K V X Y ι : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V]
  {φ : FiniteTensor K V → ℝ} [Fintype X]
  [Fintype Y] [Fintype ι]
lemma eval_low_rank_bound (h : SubFamily φ) {l m r : ℝ} (hl : (Fintype.card X : ℝ) ≤ 2 ^ l) (hm :
    (Fintype.card Y : ℝ) ≤ 2 ^ m)
    (hr : (Fintype.card ι : ℝ) ≤ 2 ^ r) (a b c e p q : V) (α β : X × Y → ι → K) :
    φ (ofFunction (fourCoordinateTensor a b c e fun x y z w => ∑ i, α (x, y) i * β (z, w) i)) ≤
      2 ^ (l * d φ a p + m * d φ b p + l * d φ c q + m * d φ e q + r * d φ p q) := by
  simp only [Real.rpow_add two_pos, mul_assoc]
  refine (h.move_first_fourCoordinateTensor hl a b c e p _).trans ?_; gcongr
  refine (h.move_first_fourCoordinateTensor hm _ _ _ _ p _).trans ?_; gcongr
  refine (h.move_first_fourCoordinateTensor hl _ _ _ _ q _).trans ?_; gcongr
  refine (h.move_first_fourCoordinateTensor hm _ _ _ _ q _).trans ?_; gcongr
  exact h.exists_basis_rank_le_card_sq hr p q (fun s : X × Y × X × Y => α (s.1, s.2.1)) fun s => β s.2.2

def QuadrilateralBound {Y : Type} (d : Y → Y → ℝ) (x y θ : ℝ) (a b c e p p' q q' : Y) : Prop :=
  θ * (2 * (x * d a c + y * d e b)) ≤ θ * (x * (d a p + d c p' + d a q + d c q') + y *
      (d b p + d e p' + d e q + d b q'))
    + x ^ 2 + y ^ 2 + θ ^ 2 * (d p p' ^ 2 + d q q' ^ 2) / 2
set_option maxHeartbeats 600000 in
lemma quadrilateralBound_of_point (h : SubFamily φ) (x y : ℕ) {θ : ℝ} (hThetaPos13 : 0 < θ) (a b c e p p' q q') :
    QuadrilateralBound (d φ) x y θ a b c e p p' q q' := by
  obtain ⟨κ, hKappaPos, hGrowthLower, G2, ValuationFieldModels⟩ := card_weightLevel_sqrt_growth
  refine le_of_mul_le_mul_left (le_of_tendsto (x := 𝓝[<] κ)
      ((tendsto_id.mul_const _).mono_left nhdsWithin_le_nhds)
    (mem_of_superset (Ioo_mem_nhdsLT hKappaPos) fun κ' hκ => ?_)) hKappaPos
  obtain ⟨m, m0, ValuationFieldModels⟩ := ValuationFieldModels κ' hκ.2 hκ.1
  have s0 : 0 < √m := by positivity
  refine le_of_mul_le_mul_left (le_of_two_rpow_le_two_rpow (le_of_pow_le_poly_mul_pow (C := (4 *
      ((x * x + y * y) * m) + 1) ^ 12) 24 (by positivity)
    fun t => ?_)) (by positivity : 0 < 2 * √m / θ)
  obtain ⟨n, l, A1⟩ := ValuationFieldModels (t * x); obtain ⟨n', l', A2⟩ := ValuationFieldModels (t * y)
  obtain ⟨Ψ, H1, H2⟩ := exists_low_rank_identity_split K n (t * x * (t * x) * m) l n' (t * y * (t * y) * m) l'
  have cd : ∀ {n l} {k : ℕ}, 2 ^ (κ' * √m * k) ≤ (#(weightLevelSet n (k * k * m) l) : ℝ) →
      2 ^ (κ' * √m * k * 2) ≤ (Fintype.card (weightLevelSet n (k * k * m) l × weightLevelSet n (k * k * m) l) : ℝ) ∧
      (Fintype.card (weightLevelSet n (k * k * m) l × weightLevelSet n (k * k * m) l) : ℝ) ≤ 2 ^ (κ *
          (k * √m) * 2) := fun {n l k} hb => by
    have := hGrowthLower n (k * k * m) l
    rw [Nat.cast_mul, Real.sqrt_mul (by positivity), Nat.cast_mul,
        Real.sqrt_mul_self k.cast_nonneg] at this
    simp only [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, mul_two, Real.rpow_add two_pos]
    constructor <;> gcongr
  have hD : ((4 * (t * x * (t * x) * m + t * y *
      (t * y) * m) : ℕ) : ℝ) = 4 * ((x * x + y * y) * m) * t ^ 2 := by
    push_cast; ring
  generalize 4 * (_ + _) = D at *
  obtain ⟨L, hL⟩ : ∃ L : ℝ, (D + 1 : ℝ) = 2 ^ L := ⟨_,
      (Real.rpow_logb two_pos (by norm_num) (by positivity)).symm⟩
  have hLNonneg : 0 ≤ L := le_of_two_rpow_le_two_rpow (by rw [← hL]; simp)
  have cr : ∀ n, ∀ j ≤ D, (Fintype.card (weightPairs n j × Fin (j + 1)) : ℝ) ≤ 2 ^ (L *
      (5:ℕ) + κ * √(2 * j)) :=
    fun n j hj => by
      rw [Real.rpow_add two_pos, Real.rpow_mul_natCast two_pos.le, ← hL, Fintype.card_prod,
          Fintype.card_coe,
        Fintype.card_fin, pow_succ, mul_right_comm]
      push_cast; gcongr; refine (G2 n j).trans ?_; gcongr
  obtain ⟨j, hMaxAtJ⟩ := Finite.exists_max fun j : Fin (D + 1) => φ (ofFunction (fourCoordinateTensor a e c b fun x y z w => Ψ j
      (x, y) (z, w)))
  have lo := mul_le_mul (h.two_rpow_le_triple_eq (cd A1).1 a c c) (h.two_rpow_le_triple_eq
      (cd A2).1 e b b) (by positivity) (h.nonneg2 _)
  rw [← h.mul', ← Real.rpow_add two_pos] at lo
  have lo := lo.trans (le_trans (h.sub2 (fun _ s => (s.1, s.2, s.1, s.2)) fun z => by
    simp [tensor2, wittVariables, fourCoordinateTensor, indicator2, ← ite_and, and_comm]) (h.val_sum_le_log_card (G := fourCoordinateTensor a e c b
    fun x y z w => if (x, y) = (z, w) then 1 else 0) _ (fun z => by simp only [fourCoordinateTensor, ← H1,
        sum_range]) hMaxAtJ))
  obtain ⟨⟨leftIndex, α, β, hLeftEq⟩, rightIndex, α', β', E2⟩ := H2 j j.is_le
  have hNeg := eval_low_rank_bound h (cd A1).2 (cd A2).2 (cr leftIndex j j.is_le) a e c b q q' α β
  have MatrixInvDetDerivative := le_trans (h.sub2 (S := fourCoordinateTensor a e c b fun x y z w => Ψ j (x, y) (z, w)) (fun _ s => (s.1,
      s.2.2.2, s.2.2.1,
    s.2.1)) fun z => by exact E2 (_, _) (_, _))
    (eval_low_rank_bound h (cd A1).2 (cd A2).2 (cr rightIndex _ (D.sub_le j)) a b c e p p' α' β')
  simp only [← hLeftEq] at hNeg
  rw [Fintype.card_fin, Nat.cast_succ, hL] at lo
  have hNeg := lo.trans (mul_le_mul_of_nonneg_left hNeg (by positivity))
  have MatrixInvDetDerivative := lo.trans (mul_le_mul_of_nonneg_left MatrixInvDetDerivative (by positivity))
  rw [← Real.rpow_add two_pos] at hNeg MatrixInvDetDerivative
  have U := add_le_add (le_of_two_rpow_le_two_rpow hNeg) (le_of_two_rpow_le_two_rpow MatrixInvDetDerivative)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (?_ : (2:ℝ) ^ (L * (12:ℕ)) ≤ _) (by positivity))
  swap
  · rw [Real.rpow_mul_natCast two_pos.le, ← hL, hD, pow_mul _ 2 12, ← mul_pow]; gcongr
    nlinarith [(by positivity : (0:ℝ) ≤ (x * x + y * y) * m * (2 * t + 1)), t.cast_nonneg (α := ℝ)]
  rw [← Real.rpow_mul_natCast two_pos.le, ← Real.rpow_mul_natCast two_pos.le,
      ← Real.rpow_add two_pos]
  gcongr; · norm_num
  rcases t.eq_zero_or_pos with rfl | t0
  · simpa
  have R := add_le_add (Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2 * j)).le
    (Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2 * (D - j : ℕ))).le
  rw [← mul_add, ← Nat.cast_add, Nat.add_sub_cancel' j.is_le, hD,
      ← Real.mul_self_sqrt m.cast_nonneg] at R
  have hScaledDistP := mul_le_mul_of_nonneg_left (h.d_le_one p p') hLNonneg
  have hScaledDistQ := mul_le_mul_of_nonneg_left (h.d_le_one q q') hLNonneg
  change _ * d φ a c + _ * d φ e b + (_ * d φ a c + _ * d φ e b) ≤ _ at U
  generalize √(2 * j : ℝ) = r1, √(2 * (D - j : ℕ) : ℝ) = r2, √m = s at *
  have : r1 * d φ q q' + r2 * d φ p p' ≤ 2 * s / θ * t * (x ^ 2 + y ^ 2 + θ ^ 2 *
      (d φ p p' ^ 2 + d φ q q' ^ 2) / 2) := by
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 4 * s * t * θ)
    rw [← mul_assoc, show 4 * s * t * θ * (2 * s / θ * t) = 8 * s ^ 2 * t ^ 2 by field_simp; ring]
    linarith [sq_nonneg (r1 - 2 * s * t * θ * d φ q q'), sq_nonneg (r2 - 2 * s * t * θ * d φ p p')]
  have := mul_le_mul_of_nonneg_left this hKappaPos.le
  have E : ∀ u v, 2 * s / θ * (u * (θ * v)) = 2 * s * u * v := fun u v => by field_simp
  simp only [id, mul_add κ, mul_add (2 * s / θ), E]; push_cast at U ⊢
  linarith
theorem quadrilateralBound_spec {Y D} (h : Spec K Y D) {x y : ℝ} (x0 : 0 ≤ x) (hyPos : 0 ≤ y) (a b c e p p' q q') :
    QuadrilateralBound D x y 1 a b c e p p' q q' := by
  have key : ∀ t : ℝ, 0 < t →
      QuadrilateralBound D (⌊x * t⌋₊ / t) (⌊y * t⌋₊ / t) 1 a b c e p p' q q' := fun t t0 => by
    refine closure_minimal (t := {D | QuadrilateralBound D (⌊x * t⌋₊ / t) (⌊y * t⌋₊ / t) 1 a b c e p p' q q'})
      (fun D hD => ?_) (by unfold QuadrilateralBound; exact isClosed_le (by fun_prop) (by fun_prop)) h
    obtain ⟨V, _, _, _, φ, s, f, hφ, s0, rfl⟩ := hD
    have := quadrilateralBound_of_point hφ ⌊x * t⌋₊ ⌊y * t⌋₊ (mul_pos t0 s0) (f a) (f b) (f c) (f e)
      (f p) (f p') (f q) (f q')
    unfold QuadrilateralBound at this ⊢
    refine le_of_mul_le_mul_right ?_ (pow_pos t0 2)
    convert this using 1 <;> field_simp <;> ring
  have hc : IsClosed {z : ℝ × ℝ | QuadrilateralBound D z.1 z.2 1 a b c e p p' q q'} := by
    unfold QuadrilateralBound; exact isClosed_le (by fun_prop) (by fun_prop)
  exact hc.mem_of_tendsto ((tendsto_nat_floor_mul_div_atTop x0).prodMk_nhds
    (tendsto_nat_floor_mul_div_atTop hyPos)) ((eventually_gt_atTop 0).mono key)

variable {N : ℝ × ℝ → ℝ} (n : M.IsPlaneNorm (Spec K) N)
include n
theorem parallelogram_law (u v) : N (u + v) ^ 2 + N (u - v) ^ 2 = 2 * N u ^ 2 + 2 * N v ^ 2 := by
  have I := metricClass_spec K
  have n0 : ∀ u, 0 ≤ N u := fun u => by simpa using I.dist_nonneg n.1 u 0
  have hNormDouble : ∀ u, N (u + u) = 2 * N u := fun u => by rw [← two_smul ℝ, n.2.1 _ two_pos.le]
  have hExistsShift : ∀ s δ (k : ℕ), 0 < k → ∃ z, k * (N (z + δ) + N (z - δ) + 2 * N s) ≤ k * (2 * N
      (z + s)) + 6 * N δ :=
    fun s δ k hK6 => by
      let g : ℕ → ℝ × ℝ := fun j => (k * k : ℝ) • s + (j:ℝ) • δ
      have g1 : ∀ j, g (j + 1) = g j + δ := fun j => by simp only [g]; push_cast; module
      obtain ⟨j, hj, hTermLeDoubleNorm⟩ := exists_le_of_sum_le (s := range k) (g := fun _ => 2 * N δ)
        (f := fun j =>
        k * ((N (g (j + 1 + 1)) - N (g (j + 1))) - (N (g (j + 1)) - N
            (g j)))) (by simp [hK6.ne']) (by
          rw [← mul_sum, sum_range_sub fun j => N (g (j + 1)) - N (g j), sum_const, card_range,
              nsmul_eq_mul, g1, g1]
          have := n.add I (g 0 + δ) (-δ); rw [n.neg2 I, add_neg_cancel_right] at this
          gcongr; linarith [n.add I (g k) δ])
      refine ⟨g (j + 1), ?_⟩
      rw [← g1, sub_eq_of_eq_add (g1 j)]
      have h1 := n.add I ((k * k : ℝ) • (g (j + 1) + s)) ((j + 1 : ℝ) • δ)
      have h2 := n.add I (g (j + 1)) (-((j + 1 : ℝ) • δ))
      rw [show _ + _ = (k * k + 1 : ℝ) • g (j + 1) by simp only [g]; push_cast; module] at h1
      rw [n.neg2 I, show _ + _ = (k * k : ℝ) • s by simp only [g]; push_cast; module] at h2
      simp (disch := positivity) only [n.2.1] at h1 h2
      have h3 := mul_le_mul_of_nonneg_right (show
          (j + 1 : ℝ) ≤ k by exact_mod_cast mem_range.1 hj) (n0 δ)
      have : k * (N (g (j + 1)) + N s) ≤ k * N (g (j + 1) + s) + 2 * N δ :=
        le_of_mul_le_mul_left (by linarith) (by positivity : (0:ℝ) < k)
      linarith
  have key : ∀ s δ, 2 * N s ^ 2 + 2 * N δ ^ 2 ≤ N (s + δ) ^ 2 + N (s - δ) ^ 2 := fun s δ => by
    by_contra hq
    have hq := sub_pos.2 (not_le.1 hq)
    obtain ⟨k, hk⟩ := exists_nat_gt (24 * N s * N δ / _)
    have hK6 : 0 < k := by exact_mod_cast (div_nonneg
        (by have := n0 s; have  := n0 δ; positivity) hq.le).trans_lt hk
    rw [div_lt_iff₀ hq] at hk
    obtain ⟨z, hz⟩ := hExistsShift s δ k hK6; obtain ⟨w, hw⟩ := hExistsShift δ s k hK6
    have := quadrilateralBound_spec n.1 (n0 (s + s)) (n0
        (δ + δ)) (z + s) (w + δ) (-(z + s)) (-(w + δ)) (s + δ) (-(s + δ)) (s - δ)
      (-(s - δ))
    have e1 : ∀ a b, N (-a - b) = N (a + b) := fun a b => by rw [← n.neg2 I]; congr 1; abel
    have e2 : ∀ a b, N (-a - -b) = N (a - b) := fun a b => by rw [← n.neg2 I]; congr 1; abel
    simp only [QuadrilateralBound, e2] at this
    simp only [e1, sub_neg_eq_add, hNormDouble] at this
    rw [show z + s - (s + δ) = z - δ by abel, show z + s - (s - δ) = z + δ by abel,
      show w + δ - (s + δ) = w - s by abel, show w + δ + (s - δ) = w + s by abel] at this
    linarith [mul_le_mul_of_nonneg_left this k.cast_nonneg, mul_le_mul_of_nonneg_left hz (n0 s),
      mul_le_mul_of_nonneg_left hw (n0 δ)]
  have := key (u + v) (u - v)
  rw [show u + v + (u - v) = u + u by abel, show u + v - (u - v) = v + v by abel, hNormDouble, hNormDouble] at this
  linarith [key u v]
omit n
end
end Place2
