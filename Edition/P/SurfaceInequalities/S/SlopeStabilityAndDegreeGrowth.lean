/- Reading edition
Develops slope bounds for subspaces, shift-stable divisors and quadratic growth constants,
combining them to show 4(g−1)·a ≤ g·b for the frame degree data.
-/

import P.SurfaceInequalities.R.RiemannRochBasePointsAndClifford
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas
import P.Arithmetic.S.SubmultiplicativeStepProof

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded

open Module ValuedFunctionFields

namespace WittWeightAtLeast

theorem le_of_quadratic_growth {s u c : ℝ} (h : ∀ n : ℕ, s * n ^ 2 ≤ u * n ^ 2 + c * (n + 1)) : s ≤ u := by
  by_contra hs
  have hd : 0 < s - u := sub_pos.mpr (not_le.mp hs)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * |c| / (s - u))
  rw [div_lt_iff₀ hd] at hn
  have h1 := h (n + 1)
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have h2 : c * (n + 1 + 1) ≤ |c| * (2 * (n + 1)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c))
  have h3 := mul_lt_mul_of_pos_right (show 2 * |c| < (n + 1) * (s - u) by linarith) (show (0 : ℝ) < n + 1 by linarith)
  push_cast at h1
  linarith

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem controlled_approx_of_same_point {ν : NormalizedPlace L t → F → NNReal} {V : Submodule Ω F} (h0 : avgLogCovolume ν (⊥ : Submodule Ω F) = 0)
    (hV : 0 < finrank Ω V) {η a₀ : ℝ} (hη : 0 < η) (h : IsSlopeBounded ν V a₀) : ∃ a ≤ a₀, IsSlopeBounded ν V a ∧ ¬IsSlopeBounded ν V (a - η) := by
  by_contra hc
  push Not at hc
  have all : ∀ n : ℕ, IsSlopeBounded ν V (a₀ - n * η) := fun n => by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have := hc _ (sub_le_self _ (by positivity)) ih
      convert this using 1
      push_cast
      ring
  have r : (0 : ℝ) < η * finrank Ω V := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((avgLogCovolume ν V + a₀ * finrank Ω V) / (η * finrank Ω V))
  have := all n ⊥ bot_le
  rw [div_lt_iff₀ r] at hn
  rw [h0, finrank_bot] at this
  push_cast at this
  linarith

theorem slope_bound_mono {ν : NormalizedPlace L t → F → NNReal} {V : Submodule Ω F} [FiniteDimensional Ω V] {a a' : ℝ} (h : IsSlopeBounded ν V a)
    (ha : a ≤ a') : IsSlopeBounded ν V a' := fun W hW => by
  have r : (finrank Ω W : ℝ) ≤ finrank Ω V := by exact_mod_cast Submodule.finrank_mono hW
  have := h W hW
  nlinarith

theorem slope_bound_of_subspace {ν : NormalizedPlace L t → F → NNReal} {U V : Submodule Ω F} [FiniteDimensional Ω V] {a η : ℝ} (hη : 0 ≤ η)
    (h : IsSlopeBounded ν V a) (hU : U ≤ V) (hd : avgLogCovolume ν V - avgLogCovolume ν U ≤ -((a - η) * (finrank Ω V - finrank Ω U))) :
    IsSlopeBounded ν U (a + η * finrank Ω V) := fun W hW => by
  have := Submodule.finiteDimensional_of_le hU
  rcases hW.eq_or_lt with rfl | hW'
  · simp
  have r : (finrank Ω W : ℝ) + 1 ≤ finrank Ω U := by exact_mod_cast Submodule.finrank_lt_finrank_of_lt hW'
  have h1 := h W (hW.trans hU)
  have h2 : 0 ≤ η * finrank Ω U := by positivity
  have h3 := mul_le_mul_of_nonneg_left r (show 0 ≤ η * finrank Ω V by positivity)
  linarith

variable (C : WeightedCopyFamily L F t)

structure CanonicalGrowthHypotheses : Prop where
  cl : FunctionFieldInputs
  two : 2 ≤ genus2 Ω F
  dl : AdelicNormProperties L t F F F
  ad : ∀ n ≥ (1 : ℤ), HasGaloisOrthonormalBasis (C.ν n) (riemannRochSpace2 Ω (n • C.X.K))
  bot : ∀ n ≥ (1 : ℤ), avgLogCovolume (C.ν n) (⊥ : Submodule Ω F) = 0
  mul : ∀ b, ∀ n ≥ (0 : ℤ), ∀ q ∈ riemannRochSpace2 Ω C.X.K, ∀ q' ∈ riemannRochSpace2 Ω (n • C.X.K),
    C.ν (n + 1) b (q * q') ≤ C.ν 1 b q * C.ν n b q'
  deg : ∀ n ≥ (1 : ℤ), avgLogCovolume (C.ν n) (riemannRochSpace2 Ω (n • C.X.K)) = C.la + n * (n - 1) / 2 * C.twelveLambdaSubMeanDelta

structure Good (m : ℤ) (B : Divisor2 Ω F) (c : ℝ) : Prop where
  one : 1 ≤ m
  le : B ≤ m • C.X.K
  deg : 6 * (genus2 Ω F : ℤ) - 6 ≤ B.indexWeight
  hNonneg61 : IsSlopeBounded (C.ν m) (riemannRochSpace2 Ω B) c

def PreservesGrowthUnderAddition (D : Divisor2 Ω F) (a : ℝ) : Prop := ∀ m B c, Good C m B c → Good C (m + 1) (B + D) (c + a)

def QuadraticDegreeLowerBound (D : Divisor2 Ω F) (s : ℝ) : Prop :=
  ∃ c : ℝ, ∀ n : ℕ, s * n ^ 2 ≤ 2 * avgLogCovolume (C.ν (3 + n)) (riemannRochSpace2 Ω ((3 : ℤ) • C.X.K + (n : ℤ) • D)) + c * (n + 1)

variable {C}

theorem QuadraticDegreeLowerBound.mono {D : Divisor2 Ω F} {s s' : ℝ} (h : QuadraticDegreeLowerBound C D s) (hs : s' ≤ s) : QuadraticDegreeLowerBound C D s' :=
  h.imp fun _ hc n => (mul_le_mul_of_nonneg_right hs (by positivity)).trans (hc n)

theorem PreservesGrowthUnderAddition.growth_function_add_nsmul {D B : Divisor2 Ω F} {a c : ℝ} {m : ℤ} (h : PreservesGrowthUnderAddition C D a) (hB : Good C m B c) (n : ℕ) :
    Good C (m + n) (B + (n : ℤ) • D) (c + n * a) := by
  induction n with
  | zero => simpa using hB
  | succ n ih =>
    convert h _ _ _ ih using 1
    · push_cast
      ring
    · push_cast
      module
    · push_cast
      ring

variable [IsCurveFunctionField Ω F] (h : CanonicalGrowthHypotheses C)
include h

theorem CanonicalGrowthHypotheses.mul13 {V : Submodule Ω F} {D : Divisor2 Ω F} {a : ℝ} (hV : V ≠ ⊥) (hF : BasePointFree V D) (hD : D ≤ C.X.K)
    (hN : IsSlopeBounded (C.ν 1) V a) : PreservesGrowthUnderAddition C D a := fun m B c hB => by
  have d0 := degree_nonneg_of_divisor_space_ne_bot h.cl (ne_bot_of_le_ne_bot hV hF.1)
  have d1 := divisor_degree_mono hD
  have d2 := hB.deg
  have d3 := h.two
  have m1 := hB.one
  rw [h.cl.degreeAdd] at d1
  have le : B + D ≤ (m + 1) • C.X.K := by
    rw [add_smul, one_smul]
    exact add_le_add hB.le hD
  refine ⟨by omega, le, by rw [Divisor2.degree_add3]; omega, ?_⟩
  have e : Submodule.map₂ (LinearMap.mul Ω F) V (riemannRochSpace2 Ω B) = riemannRochSpace2 Ω (B + D) := by
    rw [← Submodule.mul_eq_map₂, hF.mul h.cl C.X (by omega), add_comm]
  have hK := hF.1.trans (riemann_roch_space_mono h.cl.spaceMono hD)
  have hm := riemann_roch_space_mono h.cl.spaceMono hB.le
  rw [← e, add_comm c]
  exact h.dl.tensor _ _ _ _ _ _ _ _ (h.dl.sub _ _ _ (h.ad 1 le_rfl) (by rwa [one_smul])) (h.dl.sub _ _ _ (h.ad m m1) hm)
    (h.dl.sub _ _ _ (h.ad (m + 1) (by omega)) (e ▸ riemann_roch_space_mono h.cl.spaceMono le))
    (fun b v hvMem v' hv' => h.mul b m (by omega) v (hK hvMem) v' (hm hv')) hN hB.hNonneg61

theorem CanonicalGrowthHypotheses.exists_tricanonical_growth_function : ∃ c, Good C 3 ((3 : ℤ) • C.X.K) c :=
  (h.dl.bounded _ _ (h.ad 3 (by norm_num))).imp fun _ hc =>
    ⟨by norm_num, le_rfl, by rw [Divisor2.degree_zsmul, h.cl.degreeAdd]; omega, hc⟩

theorem CanonicalGrowthHypotheses.finrank_eq_degree_add_one_sub_genus {B : Divisor2 Ω F} (hB : 6 * (genus2 Ω F : ℤ) - 6 ≤ B.indexWeight) :
    (finrank Ω (riemannRochSpace2 Ω B) : ℝ) = B.indexWeight + 1 - genus2 Ω F := by
  have := h.two
  exact_mod_cast h.cl.weightData Ω F B (by omega)

theorem CanonicalGrowthHypotheses.base_proof {D : Divisor2 Ω F} {a : ℝ} (hD : PreservesGrowthUnderAddition C D a) : QuadraticDegreeLowerBound C D (-(2 * D.indexWeight * a)) := by
  obtain ⟨c, hc⟩ := h.exists_tricanonical_growth_function
  refine ⟨2 * (|c * D.indexWeight + a * (5 * genus2 Ω F - 5)| + |c * (5 * genus2 Ω F - 5)|), fun n => ?_⟩
  have g := hD.growth_function_add_nsmul hc n
  have k := g.hNonneg61 ⊥ bot_le
  rw [h.bot _ g.one, finrank_bot, h.finrank_eq_degree_add_one_sub_genus g.deg, Divisor2.degree_add3, Divisor2.degree_zsmul, Divisor2.degree_zsmul, h.cl.degreeAdd] at k
  push_cast at k
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith [mul_le_mul_of_nonneg_right (le_abs_self (c * D.indexWeight + a * (5 * genus2 Ω F - 5))) n0,
    le_abs_self (c * (5 * genus2 Ω F - 5)), abs_nonneg (c * D.indexWeight + a * (5 * genus2 Ω F - 5)),
    mul_nonneg (abs_nonneg (c * (5 * genus2 Ω F - 5))) n0]

theorem CanonicalGrowthHypotheses.quadratic_bound_of_divisor_le {D D' : Divisor2 Ω F} {a a' s : ℝ} (hD : PreservesGrowthUnderAddition C D a) (hD' : PreservesGrowthUnderAddition C D' a') (le : D ≤ D')
    (hs : QuadraticDegreeLowerBound C D s) : QuadraticDegreeLowerBound C D' (s - (D'.indexWeight - D.indexWeight) * (a + a')) := by
  obtain ⟨c, hc⟩ := h.exists_tricanonical_growth_function
  obtain ⟨c', hs⟩ := hs
  have key : ∀ (j i n : ℕ), n = i + j → avgLogCovolume (C.ν (3 + n)) (riemannRochSpace2 Ω ((3 : ℤ) • C.X.K + (n : ℤ) • D)) -
      (D'.indexWeight - D.indexWeight) * (c * j + a * (i * j + j * (j - 1) / 2) + a' * (j * (j + 1) / 2)) ≤
      avgLogCovolume (C.ν (3 + n)) (riemannRochSpace2 Ω ((3 : ℤ) • C.X.K + (i : ℤ) • D + (j : ℤ) • D')) := fun j => by
    induction j with
    | zero =>
      rintro i n rfl
      simp
    | succ j ih =>
      intro i n hn
      have k := ih (i + 1) n (by omega)
      have g := hD'.growth_function_add_nsmul (hD.growth_function_add_nsmul hc i) (j + 1)
      have g' := hD'.growth_function_add_nsmul (hD.growth_function_add_nsmul hc (i + 1)) j
      have k' := g.hNonneg61 _ (riemann_roch_space_mono h.cl.spaceMono (D := (3 : ℤ) • C.X.K + ((i + 1 : ℕ) : ℤ) • D + (j : ℤ) • D') (by
        rw [← sub_nonneg]
        convert sub_nonneg.mpr le using 1
        push_cast
        module))
      rw [h.finrank_eq_degree_add_one_sub_genus g.deg, h.finrank_eq_degree_add_one_sub_genus g'.deg, show (3 : ℤ) + i + (j + 1 : ℕ) = 3 + n by omega] at k'
      simp only [Divisor2.degree_add3, Divisor2.degree_zsmul] at k'
      generalize avgLogCovolume (C.ν (3 + n)) (riemannRochSpace2 Ω ((3 : ℤ) • C.X.K + ((i + 1 : ℕ) : ℤ) • D + (j : ℤ) • D')) = x at k k'
      generalize avgLogCovolume (C.ν (3 + n)) (riemannRochSpace2 Ω ((3 : ℤ) • C.X.K + (i : ℤ) • D + ((j + 1 : ℕ) : ℤ) • D')) = y at k' ⊢
      push_cast at k k' ⊢
      linarith
  refine ⟨c' + |(D'.indexWeight - D.indexWeight) * (2 * c - a + a')|, fun n => ?_⟩
  have k := key n 0 n (by omega)
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  simp only [Nat.cast_zero, zero_smul, add_zero] at k
  linarith [hs n, mul_le_mul_of_nonneg_right (le_abs_self ((D'.indexWeight - D.indexWeight) * (2 * c - a + a'))) n0,
    abs_nonneg ((D'.indexWeight - D.indexWeight) * (2 * c - a + a'))]

omit [IsCurveFunctionField Ω F] in
theorem CanonicalGrowthHypotheses.top {s : ℝ} (hs : QuadraticDegreeLowerBound C C.X.K s) : s ≤ C.twelveLambdaSubMeanDelta := by
  obtain ⟨c, hs⟩ := hs
  refine le_of_quadratic_growth (c := c + |5 * C.twelveLambdaSubMeanDelta| + |2 * C.la + 6 * C.twelveLambdaSubMeanDelta|) fun n => ?_
  have k := hs n
  rw [← add_smul, h.deg _ (by omega)] at k
  push_cast at k
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith [mul_le_mul_of_nonneg_right (le_abs_self (5 * C.twelveLambdaSubMeanDelta)) n0, le_abs_self (2 * C.la + 6 * C.twelveLambdaSubMeanDelta),
    abs_nonneg (5 * C.twelveLambdaSubMeanDelta), mul_nonneg (abs_nonneg (2 * C.la + 6 * C.twelveLambdaSubMeanDelta)) n0]

theorem CanonicalGrowthHypotheses.chain_of_normal (r : ℕ) : ∀ (V : Submodule Ω F) (D : Divisor2 Ω F), finrank Ω V = r → V ≠ ⊥ → BasePointFree V D → D ≤ C.X.K →
    ∀ η > (0 : ℝ), ∀ a₀, IsSlopeBounded (C.ν 1) V a₀ → ∃ a ≤ a₀ + η, IsSlopeBounded (C.ν 1) V a ∧ ∃ D₁ ≤ D, ∃ a₁ ≤ a, 0 ≤ D₁.indexWeight ∧
      PreservesGrowthUnderAddition C D₁ a₁ ∧ QuadraticDegreeLowerBound C D (-(2 * D.indexWeight * a) + 4 * (avgLogCovolume (C.ν 1) V + r * a) - 2 * (a - a₁) - η) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro V D hr hV hF hD η hη a₀ h₀
  have := h.cl.finiteDim Ω F D
  have := Submodule.finiteDimensional_of_le hF.1
  have hrNonneg : (0 : ℝ) ≤ r := r.cast_nonneg
  obtain ⟨e, e0, he⟩ : ∃ e > (0 : ℝ), η = e * (4 * r * (r + 2) + r + 1) :=
    ⟨η / (4 * r * (r + 2) + r + 1), by positivity, by field_simp⟩
  have e1 : 0 ≤ e * r := by positivity
  have e2 : 0 ≤ e * r ^ 2 := by positivity
  obtain ⟨a, a0, a1, a2⟩ := controlled_approx_of_same_point (h.bot 1 le_rfl)
    (Nat.pos_of_ne_zero fun e => hV (Submodule.finrank_eq_zero.mp e)) e0 h₀
  unfold IsSlopeBounded at a2
  push Not at a2
  obtain ⟨U, u1, hUProp⟩ := a2
  by_cases hU : U = ⊥
  · have m := h.mul13 hV hF hD a1
    refine ⟨a, by linarith, a1, D, le_rfl, a, le_rfl, degree_nonneg_of_divisor_space_ne_bot h.cl (ne_bot_of_le_ne_bot hV hF.1), m,
      (h.base_proof m).mono ?_⟩
    rw [hU, h.bot 1 le_rfl, finrank_bot, hr] at hUProp
    push_cast at hUProp
    linarith
  have lt : finrank Ω U < r :=
    hr ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne u1 (by rintro rfl; simp at hUProp))
  obtain ⟨E, hESub, hESpec⟩ := exists_base_point_free_subdivisor h.cl hU (u1.trans hF.1)
  obtain ⟨b, hbLe, hScaledLe, D₁, d1, a₁, d2, d3, hChain20, hChainBound⟩ :=
    ih _ lt U E rfl hU hESpec (hESub.trans hD) e e0 _ (slope_bound_of_subspace e0.le a1 u1 hUProp.le)
  rw [hr] at hbLe hUProp
  have n := slope_bound_mono a1 (show a ≤ a + e * r + e by linarith)
  refine ⟨a + e * r + e, by linarith, n, D₁, d1.trans hESub, a₁, d2.trans hbLe, d3, hChain20,
    (h.quadratic_bound_of_divisor_le (h.mul13 hU hESpec (hESub.trans hD) hScaledLe) (h.mul13 hV hF hD n) hESub hChainBound).mono ?_⟩
  have c1 := clifford_bound h.cl C.X hV hF.1 hD
  have c2 := clifford_bound h.cl C.X hU hESpec.1 (hESub.trans hD)
  have hWeightSum : (4 * finrank Ω U - 2 : ℝ) ≤ D.indexWeight + E.indexWeight := by
    have : 4 * (finrank Ω U : ℤ) - 2 ≤ D.indexWeight + E.indexWeight := by omega
    exact_mod_cast this
  have hMulLe := mul_le_mul_of_nonneg_right hWeightSum (sub_nonneg.mpr hbLe)
  have hProdNonneg : 0 ≤ e * (r + 2) * finrank Ω U := by positivity
  linarith

theorem CanonicalGrowthHypotheses.four_mul_genus_sub_one_mul_la_le : 4 * (genus2 Ω F - 1) * C.la ≤ genus2 Ω F * C.twelveLambdaSubMeanDelta := by
  have g2 : (2 : ℝ) ≤ genus2 Ω F := by exact_mod_cast h.two
  have hr := finrank_canonical_eq_genus h.cl C.X
  have hV : riemannRochSpace2 Ω C.X.K ≠ ⊥ := (space_ne_bot_iff_finrank_pos h.cl).mpr (by have := h.two; omega)
  obtain ⟨D, hD, hF⟩ := exists_base_point_free_subdivisor h.cl hV le_rfl
  obtain rfl : C.X.K = D := by
    by_contra hn
    obtain ⟨P, hP⟩ := not_forall.mp fun hp => hn (le_antisymm (Finsupp.le_def.mpr hp) hD)
    have c1 := clifford_bound h.cl C.X hV hF.1 hD
    have c2 := divisor_degree_mono (A := D) (B := C.X.K - Finsupp.single P 1) (Finsupp.le_def.mpr fun Q => by
      classical
      have := Finsupp.le_def.mp hD Q
      rw [Finsupp.sub_apply, Finsupp.single_apply]
      split_ifs with e
      · subst e
        omega
      · omega)
    rw [degree_sub_single, h.cl.degreeAdd] at c2
    omega
  have ad := h.ad 1 le_rfl
  have dg := h.deg 1 le_rfl
  rw [one_smul] at ad dg
  obtain ⟨a₀, h₀⟩ := h.dl.bounded _ _ ad
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨e, e0, he⟩ : ∃ e > (0 : ℝ), η = e * (genus2 Ω F - 1) :=
    ⟨η / (genus2 Ω F - 1), div_pos hη (by linarith), by rw [div_mul_cancel₀ _ (by linarith)]⟩
  obtain ⟨a, -, a1, D₁, d1, a₁, d2, d3, hChain20, hChainBound⟩ := h.chain_of_normal _ _ _ hr hV hF le_rfl e e0 a₀ h₀
  have hTopCost := h.top hChainBound
  have hTopWidth := h.top (h.quadratic_bound_of_divisor_le hChain20 (h.mul13 hV hF le_rfl a1) d1 (h.base_proof hChain20))
  rw [h.cl.degreeAdd] at hTopCost hTopWidth
  rw [dg] at hTopCost
  push_cast at hTopCost hTopWidth
  have hMulLeLeft := mul_le_mul_of_nonneg_left hTopCost (show (0 : ℝ) ≤ genus2 Ω F - 1 by linarith)
  have hWeightNonneg := mul_nonneg (show (0 : ℝ) ≤ D₁.indexWeight by exact_mod_cast d3) (sub_nonneg.mpr d2)
  linarith

end WittWeightAtLeast

theorem bmy_inequality_of_norm_comparable (point_bound_inputs : GaloisBasis) (hN : DimensionFormula2) : FrameSlopeInequality := by
  intro L Ω F _ _ _ _ _ _ t hB hg C
  obtain ⟨n1, hn1Prop, hn1Spec⟩ := hN L Ω F t hB hg C
  have R : ∀ n : ℤ, C.X.R n 0 = riemannRochSpace2 Ω (n • C.X.K) := fun n => by rw [Frame.R, add_zero]
  have ad : ∀ n ≥ (1 : ℤ), HasGaloisOrthonormalBasis (C.ν n) (riemannRochSpace2 Ω (n • C.X.K)) := fun n hn => by
    rw [← R]
    rcases hn.eq_or_lt with rfl | hn
    exacts [n1, (point_bound_inputs.elimination4 L Ω F t hB hg C n hn).1]
  refine WittWeightAtLeast.CanonicalGrowthHypotheses.four_mul_genus_sub_one_mul_la_le ⟨point_bound_inputs.saturated_of_lift_base, hg, point_bound_inputs.degreeSub.degree L Ω t hB F F F, ad,
    fun n hn => (point_bound_inputs.heights2 L Ω t hB F _ _ 0 (ad n hn)).1, fun b n hn q hq q' hq' => ?_, fun n hn => ?_⟩
  · rw [add_comm]
    exact ((Statements3.submultiplicative_weights ⟨point_bound_inputs.saturated_of_lift_base, point_bound_inputs.degreeSub, point_bound_inputs.taylorGaussNorm⟩ point_bound_inputs.loc point_bound_inputs.nodal point_bound_inputs.form.gaussSupNorm L Ω F t hB hg C b 1
      zero_le_one).2 n hn q (by rwa [R, one_smul]) q' (by rwa [R])).2
  · rw [← R, hn1Spec n hn, hn1Prop, WeightedCopyFamily.twelveLambdaSubMeanDelta]
    ring

end ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded
