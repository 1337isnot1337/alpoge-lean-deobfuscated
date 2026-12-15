/- Reading edition
Proves an elementary real inequality chaining several power bounds, and derives a kernel
condition for theta functions under principal congruence subgroups of level divisible by
three.
-/

import P.SpecialSubvarieties.T.ThetaDataAxiomsAndReductions
import P.PureShimura.F.FramedFormsAndHolomorphicFunctions
import P.PureShimura.C.CuspShiftMovedPoints
import P.PureShimura.P.PolynomialGrowthHolomorphicAlgebra
import P.PureShimura.P.PeakingSeriesAndChartCoverHypotheses
import P.PureShimura.P.ProductsOfThetaBases

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.SpecialSubvarietyBounds
open Matrix Complex PureShimura2 MixedShimura3 Filter
open PureShimura2.EntrywiseAnalyticAt (blockMinGram domainActionMatrix)
open PureShimura2.EntrywiseAnalyticAt.P (finite_coord_valuations_below_one relMatrix)

theorem discriminant_estimates_le_bound {ε J F A T G g C : ℝ} {j k : ℕ} (hJCastNonneg : j ≠ 0) (ε0 : 0 < ε) (hJ8 : 0 ≤ J) (hStepAux5 : 0 ≤ g) (hG7 : 0 ≤ G) (h1 : ε * J ^ j ≤ F)
    (h2 : F ^ k ≤ A * T ^ j) (h3 : 1 ≤ G * (g * J ^ 2)) (h4 : 1 + G ^ (j * k) * A ^ 2 / (ε ^ k) ^ 2 ≤ C) : 1 ≤ C * (T ^ 2 * g ^ k) := by
  have a := pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity) h1 k).trans h2) 2
  have c : 1 ≤ G ^ (j * k) * A ^ 2 / (ε ^ k) ^ 2 * (T ^ 2 * g ^ k) ^ j := by
    rw [div_mul_eq_mul_div, one_le_div (by positivity)]
    calc (ε ^ k) ^ 2 ≤ (ε ^ k) ^ 2 * (G * (g * J ^ 2)) ^ (j * k) := le_mul_of_one_le_right (by positivity) (one_le_pow₀ h3)
      _ = (G * g) ^ (j * k) * ((ε * J ^ j) ^ k) ^ 2 := by ring
      _ ≤ (G * g) ^ (j * k) * (A * T ^ j) ^ 2 := mul_le_mul_of_nonneg_left a (by positivity)
      _ = _ := by ring
  have hTgNonneg : 0 ≤ T ^ 2 * g ^ k := by positivity
  have K0 : 0 ≤ G ^ (j * k) * A ^ 2 / (ε ^ k) ^ 2 := by positivity
  rcases le_total 1 (T ^ 2 * g ^ k) with n | n
  · exact one_le_mul_of_one_le_of_one_le (by linarith) n
  · exact c.trans (mul_le_mul (by linarith) (pow_le_of_le_one hTgNonneg n hJCastNonneg) (pow_nonneg hTgNonneg j) (by linarith))

theorem filteredWindow (x : LieAndAnalyticInputs) (intCast_mulVec_eq : EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.FiniteMonomialChartCover) {D : Datum2} {M k b r : ℕ} {θ : Vec2 D.n ℝ → Fin r → ℂ} (M0 : 0 < M) (base_ad_cube_mul_vec : 3 ∣ M) (b1 : 1 ≤ b)
    (h : scaleFactor5.ExpansionTermIndex M k θ) : IsProductDecomp.coefficientSpace D θ (D.level2 M) 1 k b 1 := by
  obtain ⟨⟨𝒯, hTSpec, one⟩, hTraceLift, hTCond, -, full⟩ := h
  have hCongrProp : ∀ γ ∈ D.level2 M, PureShimura2.IsAut2 D.L D.y₀ γ := fun γ u => (((x.lv D M).1 γ).1 u).1
  have ta : ∀ γ ∈ D.level2 M, ∀ y ∈ D.X, θ (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ k • θ y := fun γ u y v => funext fun i => (hTCond i).2 γ u y v
  obtain ⟨C₀, c, hcSpec, -⟩ := (x.cone D).2.2.2.2
  refine ⟨⟨one_pos, hTraceLift, (one_mem (relMatrix D)).1, fun i => (hTSpec.holomorphic i).1⟩, fun δ u => ⟨hCongrProp δ u, fun y v => ⟨_, ta δ u y v, by simp⟩⟩, ?_,
    fun y₁ u => ?_⟩
  · obtain ⟨𝒞, hCMem, hCSpec, H⟩ := intCast_mulVec_eq D M M0 base_ad_cube_mul_vec
    obtain ⟨C, hC⟩ := ((eventually_all_finite (l := atTop) (p := fun (a : D.NilpotentConeData) (C : ℝ) => ∀ y ∈ a.set,
      1 ≤ C * (‖θ y‖ ^ 2 * blockMinGram D y ^ k)) hCMem).2 fun a u => by
      obtain ⟨j, f, hJCastNonneg, hfMem, ε, ε0, l⟩ := H a u
      obtain ⟨P, p, e⟩ := full j (f ^ k) ⟨(relMatrix D).pow_mem hfMem.1 k, fun γ g y v => by
        rw [Pi.pow_apply, hfMem.2 γ g y v, mul_pow, ← pow_mul, mul_comm j, Pi.pow_apply]⟩
      obtain ⟨A, -, hA⟩ := LinearGroup.ThetaProductConstruction.pow_bound_le_counting_bound p
      obtain ⟨R, hR⟩ := a.hCompact2.1.isBounded.exists_norm_le
      filter_upwards [eventually_ge_atTop (1 + (|C₀| * (1 + R) ^ c) ^ (j * k) * A ^ 2 / (ε ^ k) ^ 2)] with C hC
      rintro y ⟨t, t0, z, m, tr⟩
      have hz := a.hCompact2.2 m
      have hRNonneg := (norm_nonneg z).trans (hR z m)
      have i : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
      exact discriminant_estimates_le_bound hJCastNonneg.ne' ε0 (norm_nonneg _) (hcSpec y tr.1).1.le (by positivity) (l z m _ y i tr)
        (((norm_pow _ _).symm.trans (congrArg norm (e y tr.1))).trans_le (hA _)) ((hcSpec z hz).2.2.2.1.trans (mul_le_mul (mul_le_mul
          (le_abs_self _) (pow_le_pow_left₀ (by positivity) (by linarith [hR z m]) c) (by positivity) (abs_nonneg _))
          (EntrywiseAnalyticAt.Y.low x.aut a x.cone i hz tr) (hcSpec z hz).1.le (by positivity))) hC).exists
    refine ⟨C, fun y v => ?_⟩
    obtain ⟨γ, g, a, u, m⟩ := hCSpec y v
    have := hC a u _ m
    rw [ta γ g y v, norm_smul, norm_pow] at this
    rw [← (finite_coord_valuations_below_one x.cone (hCongrProp γ g) v).2.2, Pi.one_apply, norm_one]
    exact this.trans_eq (by ring)
  · obtain ⟨T, t, n⟩ := hTSpec.model.ratIndicator y₁ u
    obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.1 (one T t)
    refine ⟨1, b1, MvPolynomial.X i₀, MvPolynomial.isHomogeneous_X _ _, by simpa using n, fun m => ?_⟩
    choose C hC using fun i => HasLocalProductExpansion.termModel.cusp_of_orders_11223 x.lv x.estimateData (HasLocalProductExpansion.discriminant_estimates_le_bound x.lv x.cone x.height_condition_of_subgroup_vanishing) M0 hTSpec t (h := (θ · i) ^ m)
      ((HasLocalProductExpansion.polynomialGrowthSubring D.X ℂ).pow_mem (hTSpec.holomorphic i).2 m) (w := k * (1 + m)) (f := fun y => θ y i₀ * θ y i ^ m)
      (fun γ g y v => by simp only [ta γ g y v, Pi.smul_apply, smul_eq_mul]; ring) fun _ => by simp
    refine ⟨∑ i, |C i|, fun y v => ?_⟩
    have : Nonempty (Fin r) := ⟨i₀⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖θ y i‖
    have := hC i y v
    rw [norm_mul, norm_pow] at this
    rw [MvPolynomial.eval_X, ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi).antisymm (norm_le_pi_norm _ i), Pi.one_apply, norm_one]
    exact le_of_eq_of_le (by ring) (this.trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))))
end ShimuraComponentBounds.SpecialSubvarietyBounds
