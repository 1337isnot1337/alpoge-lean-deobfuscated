/- Reading edition
Combines the higher genus estimate with genus one cubic presentations, common zero bounds
and controlled number field realizations to count points on monic models.
-/

module
public import P.Consequences.P.PositiveGenusPointCountingFramework

public section

noncomputable section
namespace ArithmeticResults.IntegralPointCounting.QuotientClosure
open Polynomial Real IntermediateField ArithmeticCore.V.Vojta ArithmeticResults.Curves2

namespace MonicPointBounds

private theorem natDegree_le_of_monic_root {k K : Type} [Field k] [Field K] [Algebra k K] {P q : k[X][X]} {x y : K}
    (h : importedIsModel P x y) (hq : q.Monic) (hy : q.eval₂ (aeval x : k[X] →ₐ[k] K).toRingHom y = 0) :
    P.natDegree ≤ q.natDegree := by
  let ψ : k[X] →+* k⟮x⟯ := (aeval (AdjoinSimple.gen k x)).toRingHom
  have hψ : (algebraMap k⟮x⟯ K).comp ψ = (aeval x : k[X] →ₐ[k] K).toRingHom := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [ψ]
    · simp [ψ]
  have hq' : (q.map ψ).Monic := hq.map ψ
  have hAevalZero25 : aeval y (q.map ψ) = 0 := by rw [aeval_def, eval₂_map, hψ]; exact hy
  have hint : IsIntegral k⟮x⟯ y := ⟨q.map ψ, hq', hAevalZero25⟩
  have hle : (minpoly k⟮x⟯ y).natDegree ≤ q.natDegree := by
    rw [← hq.natDegree_map ψ]
    exact natDegree_le_of_dvd (minpoly.dvd _ y hAevalZero25) hq'.ne_zero
  have htop : k⟮x⟯⟮y⟯ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ (k⟮x⟯⟮y⟯).restrictScalars k := by
      rw [adjoin_simple_adjoin_simple, h.adjoin_eq]
      trivial
    exact hz
  have hfin := adjoin.finrank hint
  rw [htop, IntermediateField.finrank_top'] at hfin
  rw [h.natDegree_eq, hfin]
  exact hle

private theorem irreducible {k K : Type} [Field k] [Field K] [Algebra k K] {P : k[X][X]} {x y : K} (hP : P.Monic)
    (h : importedIsModel P x y) : Irreducible P := by
  rw [hP.irreducible_iff_natDegree]
  refine ⟨fun h1 => ?_, fun f g hf hg hfg => ?_⟩
  · have := h.natDegree_pos
    rw [h1, natDegree_one] at this
    omega
  · have hsum : f.natDegree + g.natDegree = P.natDegree := by rw [← hfg, hf.natDegree_mul hg]
    have hAevalZero25 := h.root
    rw [← hfg, eval₂_mul, mul_eq_zero] at hAevalZero25
    rcases hAevalZero25 with hr | hr
    · have := natDegree_le_of_monic_root h hf hr
      omega
    · have := natDegree_le_of_monic_root h hg hr
      omega

private theorem planePointsInBox_mono {P : ℚ[X][X]} {J J' : ℝ} {T : Finset (ℚ × ℚ)} (h : PlanePointsInBox P J T) (hIndexJ : J ≤ J') :
    PlanePointsInBox P J' T :=
  fun z hz => ⟨(h z hz).1.trans hIndexJ, (h z hz).2.1.trans hIndexJ, (h z hz).2.2⟩

private theorem degreeLe_mono {P : ℚ[X][X]} {n m : ℕ} (h : DegreeLe2 P n) (hnm : n ≤ m) : DegreeLe2 P m :=
  ⟨h.1.trans hnm, fun i => (h.2 i).trans hnm⟩

private theorem fractionBounds_mono {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {A : k[X][X]} {B : k[X]}
    (hab : a ≤ b) (h : FractionBounds S d a A B) : FractionBounds S d b A B :=
  ⟨h.1, fun i => (h.2.1 i).trans hab, h.2.2.1, h.2.2.2.1.trans hab, h.2.2.2.2⟩

private theorem splitCubicData_mono {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {T : Finset (ℚ × ℚ)}
    (hab : a ≤ b) (h : SplitCubicData S d a T) : SplitCubicData S d b T := by
  obtain ⟨A, A', B, e, E, hf, hf', h1, h2, h3, h4, h5⟩ := h
  exact ⟨A, A', B, e, E, fractionBounds_mono hab hf, fractionBounds_mono hab hf', h1, h2, h3, h4.trans hab, h5⟩

private theorem le_add_two_pow_four (n : ℕ) : n ≤ (n + 2) ^ 4 :=
  (Nat.le_add_right n 2).trans (Nat.le_self_pow (by norm_num) _)

private theorem add_two_pow_four_le_growth_twice {G : ℕ → ℕ} (hG : Good G) (n : ℕ) : (n + 2) ^ 4 ≤ G^[2] n :=
  hG.mul_le_next_iterate2 (i := 1) (by simpa using (hG.lowerTail n).le)
    (by have := hG.add_two_le_growth n; simp only [Function.iterate_one]; omega)

private theorem sixteen_mul_cube_le_iterate_two {G : ℕ → ℕ} (hG : Good G) (n : ℕ) : 16 * n ^ 3 ≤ G^[2] n := by
  have h0 : (16 * n ^ 3 : ℤ) ≤ ((n : ℤ) + 2) ^ 4 := by
    nlinarith [sq_nonneg ((n : ℤ) * ((n : ℤ) - 4)), sq_nonneg (n : ℤ), (Int.natCast_nonneg n)]
  have h1 : 16 * n ^ 3 ≤ (n + 2) ^ 4 := by exact_mod_cast h0
  exact h1.trans (add_two_pow_four_le_growth_twice hG n)

private theorem growth_mul_le_iterate_four {G : ℕ → ℕ} (hG : Good G) (n : ℕ) : G ((n + 2) ^ 4) * (n + 1) ≤ G^[4] n := by
  have a2 : G ((n + 2) ^ 4) ≤ G^[3] n := hG.growth_le_step (add_two_pow_four_le_growth_twice hG n)
  have a3 : n + 1 ≤ G^[3] n := by have := hG.add_le_iterate 3 n; omega
  exact hG.val_prod_le_add a2 a3

private theorem growth_triple_le_iterate_six {G : ℕ → ℕ} (hG : Good G) (n : ℕ) : 3 * G (G ((n + 2) ^ 4) * (n + 1)) ≤ G^[6] n := by
  have hIterLe : G (G ((n + 2) ^ 4) * (n + 1)) ≤ G^[5] n := hG.growth_le_step (growth_mul_le_iterate_four hG n)
  have a3 : 3 ≤ G^[5] n := by have := hG.add_le_iterate 5 n; omega
  exact hG.val_prod_le_add a3 hIterLe

private theorem exp_ratio_le_three_mul_exp {a J : ℝ} (n : ℕ) (ha : 1 ≤ a) (hIndexJ : 0 ≤ J) :
    exp (a * max 1 J / (a * (n + 1) + 1)) ≤ 3 * exp (J / (n + 1)) := by
  have hJ' : 0 < max 1 J := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hmax : max 1 J ≤ J + 1 := max_le (by linarith) (by linarith)
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h1 : a * max 1 J / (a * (n + 1) + 1) ≤ max 1 J / (n + 1) := by
    rw [div_le_div_iff₀ (by positivity) hn]
    nlinarith
  have h2 : max 1 J / (n + 1) ≤ J / (n + 1) + 1 := by
    rw [div_add_one hn.ne', div_le_div_iff_of_pos_right hn]
    have : (1 : ℝ) ≤ n + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
    linarith
  calc exp (a * max 1 J / (a * (n + 1) + 1)) ≤ exp (J / (n + 1) + 1) := exp_le_exp.2 (h1.trans h2)
    _ = exp 1 * exp (J / (n + 1)) := by rw [exp_add, mul_comm]
    _ ≤ 3 * exp (J / (n + 1)) := mul_le_mul_of_nonneg_right exp_one_lt_three.le (exp_pos _).le

private theorem card_le_of_monic_irreducible {G : ℕ → ℕ} (hG : Good G) (scaled : NumberFieldDescendable G) (cubic_point_bound_of_line : PlaneDataCountingBound G) {n : ℕ} {J : ℝ}
    (hIndexJ : 0 ≤ J) {P : ℚ[X][X]} {T : Finset (ℚ × ℚ)} (hm : P.Monic) (hi : Irreducible P) (hd : DegreeLe2 P n)
    (hz : PlanePointsInBox P J T) (hD : SplitCubicData (k := AlgebraicClosure ℚ) (fun _ => True) P.natDegree ((n + 2) ^ 4) T) :
    (T.card : ℝ) ≤ (3 * G (G ((n + 2) ^ 4) * (n + 1)) : ℕ) * exp (J / (n + 1)) := by
  have hJ1 : (1 : ℝ) ≤ max 1 J := le_max_left _ _
  obtain ⟨F, _, _, hF, hDF⟩ := scaled P.natDegree ((n + 2) ^ 4) (max 1 J) T (hd.1.trans (le_add_two_pow_four n)) hJ1
    (fun z hzMem51 => ⟨(hz z hzMem51).1.trans (le_max_right _ _), (hz z hzMem51).2.1.trans (le_max_right _ _)⟩) hD
  have hPowLe : (n + 2) ^ 4 ≤ G ((n + 2) ^ 4) := (hG.lowerTail _).le
  have hF' : G ((n + 2) ^ 4) ≤ G ((n + 2) ^ 4) * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  have hTwicePowLe : 2 * (n + 2) ^ 4 ≤ G ((n + 2) ^ 4) := by
    have := hG.val_add_le (i := 0) (b := (n + 2) ^ 4) (x := (n + 2) ^ 4) (y := (n + 2) ^ 4) le_rfl le_rfl
    exact (by omega : 2 * (n + 2) ^ 4 = (n + 2) ^ 4 + (n + 2) ^ 4) ▸ this
  have h1 : (1 : ℝ) ≤ G ((n + 2) ^ 4) := by
    have := hG.add_two_le_growth ((n + 2) ^ 4)
    exact_mod_cast (by omega : 1 ≤ G ((n + 2) ^ 4))
  have hGMaxOne : (1 : ℝ) ≤ G ((n + 2) ^ 4) * max 1 J := by nlinarith
  have hJLe : J ≤ G ((n + 2) ^ 4) * max 1 J := by nlinarith [le_max_right 1 J]
  have hn : n ≤ G ((n + 2) ^ 4) * (n + 1) := ((le_add_two_pow_four n).trans hPowLe).trans hF'
  have hc := cubic_point_bound_of_line (G ((n + 2) ^ 4) * (n + 1)) (G ((n + 2) ^ 4) * max 1 J) P T F hGMaxOne hm hi
    (degreeLe_mono hd hn) (planePointsInBox_mono hz hJLe) ⟨hF.1.trans hF', hF.2⟩ (splitCubicData_mono (hTwicePowLe.trans hF') hDF)
  have he := exp_ratio_le_three_mul_exp n h1 hIndexJ
  push_cast at hc ⊢
  calc (T.card : ℝ) ≤ _ := hc
    _ ≤ G (G ((n + 2) ^ 4) * (n + 1)) * (3 * exp (J / (n + 1))) :=
        mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
    _ = _ := by ring

end MonicPointBounds

open MonicPointBounds in
theorem monic_bound_of_genus_estimates (model : GenusOneCubicPresentation) (common : CommonZeroBound) (G G' : ℕ → ℕ) (hG : ArithmeticCore.V.Vojta.Lift G G')
    (high : ArithmeticResults.Curves2.UniformAffineZeroCountBound G) (scaled : ArithmeticResults.IntegralPointCounting.QuotientClosure.NumberFieldDescendable G)
    (cubic_point_bound_of_line : PlaneDataCountingBound G) : PointBoundWithCondition Polynomial.Monic G' := by
  intro n J K _ _ P x y T hIndexJ hReduction hGenusAux hMinConjHeight hd hprim hm hz
  have hi : Irreducible P := irreducible hm hMinConjHeight
  have hExpGe : 1 ≤ exp (J / (n + 1)) := one_le_exp (by positivity)
  have hCardBound : ∀ B : ℕ, T.card ≤ B → B ≤ G' n → (T.card : ℝ) ≤ G' n * exp (J / (n + 1)) := fun B h1 h2 =>
    calc (T.card : ℝ) ≤ G' n := by exact_mod_cast h1.trans h2
      _ ≤ G' n * exp (J / (n + 1)) := le_mul_of_one_le_right (Nat.cast_nonneg _) hExpGe
  by_cases hg : 2 ≤ genus2 ℚ K
  · refine hCardBound (G (n + 1)) ?_ (hG.le (hG.1.growth_le_step (i := 1) (by simpa using hG.1.add_le_iterate 1 n)) (by norm_num))
    have hHigh := high n ℚ K P x y hReduction hg hMinConjHeight hd hprim
    rw [Module.finrank_self] at hHigh
    have hsub : (↑T : Set (ℚ × ℚ)) ⊆ {p : ℚ × ℚ | P.evalEval p.1 p.2 = 0} := fun z hzMem51 => (hz z hzMem51).2.2
    have h := (Set.encard_le_encard hsub).trans hHigh
    rw [Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  have hg1 : genus2 ℚ K = 1 := by omega
  have hpos : 0 < P.natDegree := hMinConjHeight.natDegree_pos
  by_cases hDerivVanish4 : ∀ z ∈ T, (derivative P).evalEval z.1 z.2 = 0
  · refine hCardBound (16 * n ^ 3) ?_ (hG.le (sixteen_mul_cube_le_iterate_two hG.1 n) (by norm_num))
    have hDerivNe : derivative P ≠ 0 := fun h => hpos.ne' (derivative_eq_zero.1 h)
    have hlt : (derivative P).natDegree < P.natDegree := natDegree_derivative_lt hpos.ne'
    have hcoeff : ∀ i, ((derivative P).coeff i).natDegree ≤ n := by
      intro i
      rw [coeff_derivative, show ((i : ℚ[X]) + 1) = C ((i : ℚ) + 1) by simp]
      exact (natDegree_mul_C_le _ _).trans (hd.2 (i + 1))
    have hsub : (↑T : Set (ℚ × ℚ)) ⊆ {z : ℚ × ℚ | P.evalEval z.1 z.2 = 0 ∧
        (derivative P).evalEval (z.1 : ℚ) (z.2 : ℚ) = 0} := fun z hzMem51 => ⟨(hz z hzMem51).2.2, by simpa using hDerivVanish4 z hzMem51⟩
    have h := (Set.encard_le_encard hsub).trans (common ℚ n P (derivative P) hm hi hd hDerivNe hlt hcoeff)
    rw [Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  simp only [not_forall] at hDerivVanish4
  obtain ⟨z, hzMem51, hzSpec⟩ := hDerivVanish4
  have hD := model K P x y z.1 z.2 n J T hm hMinConjHeight hg1 hd (hz z hzMem51).2.2 hzSpec hz
  refine (card_le_of_monic_irreducible hG.1 scaled cubic_point_bound_of_line hIndexJ hm hi hd hz hD).trans
    (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
  exact_mod_cast hG.le (growth_triple_le_iterate_six hG.1 n) (by norm_num)

end ArithmeticResults.IntegralPointCounting.QuotientClosure
