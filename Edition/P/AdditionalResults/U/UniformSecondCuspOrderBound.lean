/- Reading edition
Combines weight transport, a bound on represented singular directions and a chart order
estimate to bound the invariant second cusp order by 10⁸pN0.
-/

module
public import P.AdditionalResults.A.AuxiliaryFunctionVanishingLowerBound
public import P.AdditionalResults.M.MatrixOrthogonalityAndOrbitCounts
public import P.AdditionalResults.D.DiscriminantProductsAndLevelWeights


@[expose] public section

namespace LargeGaloisImages.E
open ArithmeticResults hiding CoeffFamily IsAdmissibleData triangularCoeff finiteProduct logTail singleLogTail exponentSum2 normalizedProduct partialProduct
  jExponent modularRatio firstCuspOrder secondCuspOrder truncatedSeries fourierTransformRow latticeCoeff summedCoeff AuxiliaryData
open UpperHalfPlane Matrix Real Function.Periodic Filter Topology Asymptotics
open scoped MatrixGroups Manifold ModularForm

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : CoeffFamily p} {F : LevelSubspace p → ModMatrix p → ℍ → ℂ} {ψ : LevelSubspace p}
  {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomicIntegers p}
  {m : LevelSubspace p → Fin r → Fin r → cyclotomicIntegers p} {R : LevelSubspace p → ℍ → ℍ → ℂ}

open Finset Module
open scoped Classical
variable {U W : Sub p} {i y : ℕ}

theorem wt_inv_mul_mul (g h : SL(2, ZMod p)) (X : ModMatrix p) (x : ℝ) : wt i y ((g⁻¹).1 * ψ * h.1 : LevelSubspace p) X x = wt i y ψ (g.1 * X * (h⁻¹).1) x := by
  have e : X = (g⁻¹).1 * (g.1 * X * (h⁻¹).1) * h.1 := by
    simp [Matrix.mul_assoc, ← Matrix.mul_assoc g.1.adjugate, adjugate_mul]
  have a := (g⁻¹).2.trans_ne one_ne_zero
  have b := h.2.trans_ne one_ne_zero
  conv_lhs => rw [e, LevelSubspace.mul_mul_eq_action, wt, H.mul_mul_mem_modularAction_iff (U := ψ) a b, H.isOrthoToGenerators_action_iff (U := ψ) a b]
  rfl

theorem card_levelWeight_directions_le_four (h : (#{A | A ∈ W ∧ A.det = 0} : ℝ) ≤ 2 * p) : #{l | ∃ u ≠ 0, cuspRankOne 0 l u ∈ W} ≤ 4 := by
  choose! u h1 h2 using fun l (a : l ∈ ({l | ∃ u ≠ 0, cuspRankOne 0 l u ∈ W} : Finset _)) => (mem_filter.1 a).2
  have := card_le_card_of_injOn (s := ({l | ∃ u ≠ 0, cuspRankOne 0 l u ∈ W} : Finset _) ×ˢ (univ.erase (0 : ZMod p)))
    (t := {A | A ∈ W ∧ A.det = 0}) (fun z => z.2 • cuspRankOne 0 z.1 (u z.1)) (fun z a => mem_filter.2 ⟨mem_univ _,
      W.smul_mem _ (h2 _ (mem_product.1 a).1), by simp [(rank_one_kernel_determines_chart (h1 _ (mem_product.1 a).1) z.1).1.2]⟩) fun ⟨l, k⟩ a ⟨l', k'⟩ a' e => by
    have s := rank_one_kernel_determines_chart (h1 _ (mem_product.1 a).1) l
    obtain rfl := s.2 l' (u l') fun v b => by
      simpa [smul_mulVec, b, show k ≠ 0 from (mem_erase.1 (mem_product.1 a).2).1] using congrArg (· *ᵥ v) e
    exact Prod.ext rfl (smul_left_injective _ s.1.1 e)
  rw [card_product, card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at this
  have := this.trans (show _ ≤ 2 * p by exact_mod_cast h)
  have p2 := (Fact.out : p.Prime).two_le
  exact Nat.le_of_mul_le_mul_right (this.trans (by omega)) (show 0 < p - 1 by omega)

theorem chartOrder_lower_bound (n : Option (ZMod p) → ℕ) : (n none * p ^ 2 - p * ∑ l, (n l : ℝ) : ℝ) ≤ discriminantProductOrder n := by
  simp only [discriminantProductOrder, mul_sub, sum_sub_distrib, ← sum_mul]
  push_cast
  rw [mul_comm (p : ℝ)]
  gcongr
  exact le_of_eq_of_le (by simp [levelFactor, cuspMatrix]) (single_le_sum (fun _ _ => by positivity) (mem_univ none))

set_option maxHeartbeats 800000 in
theorem secondCuspOrder_zero_le (E : ∀ g : SL(2, ZMod p), secondCuspOrder 0 c (g.1 * ψ) m₀ N₀ = secondCuspOrder 0 c ψ m₀ N₀)
    (H : IsAdmissibleData (i, y) N₀ m₀ c F) (hImPos12 : 1 ≤ y) (hy : y ≤ p ^ (4 - i)) (hψ : ψ.IsAdmissible13 (i, y)) :
    secondCuspOrder 0 c ψ m₀ N₀ ≤ (10 ^ 8 * p * N₀ : ℕ) := by
  have p2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have e1 : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := by simp
  have one : ∀ g : SL(2, ZMod p), (secondCuspOrder 0 c ψ m₀ N₀ : ℝ) ≤ 48 * N₀ * ∑ a ∈ Icc 1 m₀, ∑ d ∈ Icc 1 m₀, ∑ b,
      (a : ℝ) * wt i y ψ (g.1 * upperTriangular a b d) (a * d) + p * N₀ * ∑ l, wt i y ψ (g.1 * cuspRankOne 0 l ![1, 0]) 0 +
      (p * ∑ l, (ext 0 ψ N₀ l : ℝ) - ext 0 ψ N₀ none * p ^ 2) := fun g => by
    have a := (g⁻¹).2.trans_ne one_ne_zero
    have w : ∀ X x, wt i y ((g⁻¹).1 * ψ : LevelSubspace p) X x = wt i y ψ (g.1 * X) x := fun X x => by simpa using wt_inv_mul_mul (ψ := ψ) g 1 X x
    have h1 := chartOrder_lower_bound (cuspOrder 0 c ((g⁻¹).1 * ψ))
    have h2 := chartOrder_lower_bound (ext 0 ψ N₀)
    have h3 : (0 : ℝ) ≤ p * jExponent c ((g⁻¹).1 * ψ) m₀ := mul_nonneg (by positivity) (Int.cast_nonneg (mul_nonneg (by norm_num)
      (sum_nonneg fun k hk => (H.negative_coeff_bounds (hψ.left a) (k := (p * k) ^ 2) (pow_pos (Nat.mul_pos (Fact.out : p.Prime).pos
        (mem_Icc.1 hk).1) 2) 0).1)))
    have h4 : ∑ l, (cuspOrder 0 c ((g⁻¹).1 * ψ) l : ℝ) = N₀ * ∑ l, wt i y ψ (g.1 * cuspRankOne 0 l ![1, 0]) 0 := by
      refine (sum_congr rfl fun l _ => ?_).trans (mul_sum _ _ _).symm
      have := (H.2.2 _ (hψ.left a)).2.2.2.2.2.1 _ (rank_one_kernel_determines_chart e1 l).1.2 (rank_one_kernel_determines_chart e1 l).1.1
      rw [← w, ← this, cuspOrder, ← Int.cast_natCast, Int.toNat_of_nonneg ((Int.cast_nonneg_iff (R := ℝ)).1
        (this ▸ mul_nonneg (Nat.cast_nonneg _) (weight_nonneg3 _ _ _ _ _)))]
    have h5 : (exponentSum2 0 c ((g⁻¹).1 * ψ) m₀ : ℝ) ≤ 2 * N₀ * ∑ a ∈ Icc 1 m₀, ∑ d ∈ Icc 1 m₀, ∑ b,
        (a : ℝ) * wt i y ψ (g.1 * upperTriangular a b d) (a * d) := by
      simp only [exponentSum2, if_true, mul_sum, mul_left_comm (2 * N₀ : ℝ), ← w]
      push_cast
      gcongr with a' ha d hd b
      exact_mod_cast (H.negative_coeff_bounds (hψ.left a) (Nat.mul_pos (mem_Icc.1 ha).1 (mem_Icc.1 hd).1) (upperTriangular a' b d)).2
    rw [← E g⁻¹, secondCuspOrder, ext_mul_left a, chartOrder_add]
    push_cast
    rw [h4] at h1
    linarith [show (0 : ℝ) ≤ cuspOrder 0 c ((g⁻¹).1 * ψ) none * p ^ 2 by positivity]
  have all := card_nsmul_le_sum _ _ _ fun g (_ : g ∈ univ) => one g
  simp only [sum_add_distrib, ← mul_sum _ _ (_ * N₀ : ℝ), sum_comm (s := (univ : Finset SL(2, ZMod p)))] at all
  simp only [sum_add_distrib, ← mul_sum (univ : Finset
    SL(2, ZMod p)), sum_weight_eq (U := ψ), mul_add, mul_left_comm _ (y / p ^ (4 - i) : ℝ), ← mul_sum _ _ (y / p ^ (4 - i) : ℝ), mul_zero, neg_zero,
    exp_zero, one_mul, sum_const, card_univ, nsmul_eq_mul] at all
  obtain ⟨β, hBetaNonneg, hExtEq, hTagCapacity, hFirstIndexCard⟩ : ∃ β : ℝ, 0 ≤ β ∧ ext 0 ψ N₀ none = 10 ^ 6 * N₀ * β ∧ (∀ u ≠ 0, countSL2MapsInto ψ (cuspRankOne 0 none u) ≤
      Fintype.card SL(2, ZMod p) * if i = 2 then β else 1) ∧ ∀ u ≠ 0, countSL2MapsInto (SubmoduleModel ψ) (cuspRankOne 0 none u) ≤
      Fintype.card SL(2, ZMod p) * (2 * p ^ (4 - i) / p ^ 2 * β) := by
    rw [ext]
    by_cases k : ∃ u ≠ 0, LevelSubspace.IsOrthoOrMem ψ (cuspRankOne 0 none u)
    · refine ⟨1, zero_le_one, by rw [if_pos k]; push_cast; ring, fun u _ => by simpa using orbitCount_le_card_SL2 _ _, fun u a => le_trans (by simp)
        ((sum_orbitCount_singular_le (W := SubmoduleModel ψ) (fun _ : Unit => cuspRankOne 0 none u) (fun _ => (rank_one_kernel_determines_chart a _).1) fun _ _ _ => rfl).trans
        ((mul_le_mul_of_nonneg_right (det_fiber_card_le_pow_finrank _ _) (by positivity)).trans_eq (by rw [finrank_orthogonal2 ψ, hψ.1]; ring)))⟩
    · have z : ∀ W : Sub p, (∀ X ∈ W, LevelSubspace.IsOrthoOrMem ψ X) → ∀ u ≠ 0, countSL2MapsInto W (cuspRankOne 0 none u) = 0 := fun W a u b => by
        rw [countSL2MapsInto, filter_false_of_mem, card_empty, Nat.cast_zero]
        exact fun g _ e => k ⟨_, mt (eq_zero_of_mulVec_eq_zero (g.2.trans_ne one_ne_zero)) b,
          a _ (by simpa only [cuspRankOne, if_true, mul_vecMulVec] using e)⟩
      refine ⟨0, le_rfl, by simp [if_neg k], fun u a => ?_, fun u a => by simp [z (SubmoduleModel ψ) (fun _ => .inl) u a]⟩
      split_ifs with e
      exacts [by simp [z ψ (fun _ b => .inr ⟨hψ.1.trans e, b⟩) u a], by simpa using orbitCount_le_card_SL2 _ _]
  have hImPos12 : (1 : ℝ) ≤ y := Nat.one_le_cast.2 hImPos12
  have hy : (y : ℝ) ≤ p ^ (4 - i) := by exact_mod_cast hy
  have a1 := weighted_triangular_orbit_sum_le (v := 2 * π / √y) (by positivity) (by positivity) m₀ hTagCapacity
  have a2 := weighted_triangular_orbit_sum_le (v := 2 * π * √y / p ^ 2) (by positivity) (by positivity) m₀ hFirstIndexCard
  have d1 := det_fiber_card_mul_prime_le 0 (.inr (exists_det_ne_zero_of_schemeClass hψ).1)
  have d2 := det_fiber_card_le_pow_finrank (SubmoduleModel ψ) 0
  have d3 := fun e => det_fiber_card_mul_prime_le 0 (.inr ((exists_det_ne_zero_of_schemeClass hψ).2 e))
  have f := fun W : Sub p => sum_orbitCount_singular_le (W := W) _ (fun l => (rank_one_kernel_determines_chart e1 l).1) fun l l' => (rank_one_kernel_determines_chart e1 l').2 l _
  have f1 := (f ψ).trans (mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).2 d1) (by positivity))
  have f2 := (f (SubmoduleModel ψ)).trans (mul_le_mul_of_nonneg_right d2 (by positivity))
  simp only [finrank_orthogonal2 ψ, hψ.1, countSL2MapsInto, div_pow, mul_pow _ (√y), sq_sqrt (zero_le_one.trans hImPos12)] at a1 a2 d1 d2 d3 f1 f2
  have hi : i = 3 ∨ i = 2 := hψ.2.imp And.left And.left
  have x : ∑ l, (ext 0 ψ N₀ l : ℝ) ≤ 8 * (10 ^ 6 * N₀) := by
    have : #{l | ∃ u ≠ 0, LevelSubspace.IsOrthoOrMem ψ (cuspRankOne 0 l u)} ≤ 8 := by
      rcases hi with rfl | rfl
      · exact ((card_le_card (monotone_filter_right _ fun l _ ⟨u, a, b⟩ => ⟨u, a, b.resolve_right fun e =>
          absurd (hψ.1.symm.trans e.1) (by simp)⟩)).trans (card_levelWeight_directions_le_four (W := SubmoduleModel ψ) (d2.trans (by norm_num; linarith)))).trans (by omega)
      · exact (card_le_card fun l a => let ⟨u, a, b⟩ := (mem_filter.1 a).2; mem_union.2 (b.imp
          (fun b => mem_filter.2 ⟨mem_univ _, u, a, b⟩) fun b => mem_filter.2 ⟨mem_univ _, u, a, b.2⟩)).trans
          ((card_union_le _ _).trans (add_le_add (card_levelWeight_directions_le_four (W := SubmoduleModel ψ) (le_of_mul_le_mul_right ((d3 rfl).trans_eq (by ring)) (by positivity)))
            (card_levelWeight_directions_le_four (W := ψ) (le_of_mul_le_mul_right (d1.trans_eq (by ring)) (by positivity)))))
    simp only [ext, ← Nat.cast_sum, ← sum_filter, sum_const, smul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_right _ (by convert this)
  have hCardPos : (0 : ℝ) < Fintype.card SL(2, ZMod p) := Nat.cast_pos.2 Fintype.card_pos
  generalize (Fintype.card SL(2, ZMod p) : ℝ) = G at *
  have hOneLePiSq : 1 ≤ (2 * π) ^ 2 := one_le_pow₀ (by linarith [pi_gt_three])
  have q := fun n => one_le_pow₀ (n := n) (one_le_two.trans p2)
  replace a1 := a1.trans (show _ ≤ G * (16 * p + 2 * p ^ 2 * β) from (mul_le_mul_of_nonneg_right (show _ ≤ G * p ^ (4 - i) by
    rw [div_div_eq_mul_div]; exact (div_le_self (by positivity) hOneLePiSq).trans (by gcongr)) (by positivity)).trans (by
      rcases hi with rfl | rfl <;> norm_num <;> field_simp <;> nlinarith [q 2, q 3, mul_nonneg hBetaNonneg ((q 4).trans' zero_le_one)]))
  replace a2 := (mul_le_mul_of_nonneg_left a2 (show (0 : ℝ) ≤ y / p ^ (4 - i) by positivity)).trans
    (show _ ≤ G * (14 * p + 4 * p ^ 2 * β) from (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (show _ ≤ G * p ^ 4 / y by
      rw [div_div_eq_mul_div, ← pow_mul]; gcongr; exact le_mul_of_one_le_left (by positivity) hOneLePiSq) (by positivity)) (by positivity)).trans
      (by rcases hi with rfl | rfl <;> norm_num <;> field_simp <;> nlinarith [q 2]))
  replace f1 := f1.trans (show _ ≤ G * 4 by rcases hi with rfl | rfl <;> field_simp <;> linarith)
  replace f2 := (mul_le_of_le_one_left (sum_nonneg fun _ _ => Nat.cast_nonneg _) (div_le_one_of_le₀ hy (by positivity))).trans
    (f2.trans (show _ ≤ G * 2 by rcases hi with rfl | rfl <;> norm_num <;> field_simp <;> linarith))
  rw [← Int.cast_le (R := ℝ)]
  push_cast
  refine le_of_mul_le_mul_left (all.trans ?_) hCardPos
  have hNZeroNonneg : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  have hPNNonneg : (0 : ℝ) ≤ p * N₀ := by positivity
  rw [hExtEq]
  linarith [mul_le_mul_of_nonneg_left a1 hNZeroNonneg, mul_le_mul_of_nonneg_left a2 hNZeroNonneg, mul_le_mul_of_nonneg_left f1 hPNNonneg,
    mul_le_mul_of_nonneg_left f2 hPNNonneg, mul_le_mul_of_nonneg_left x (show 0 ≤ G * p by positivity), mul_nonneg hCardPos.le hPNNonneg,
    show 0 ≤ G * N₀ * β * p ^ 2 by positivity]

end LargeGaloisImages.E
