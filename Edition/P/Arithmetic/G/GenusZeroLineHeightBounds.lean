/- Reading edition
Uses affine relations between functions with a single simple pole to bound the height of
marked values by the field degree times h + 2 log(2N).
-/

import P.Arithmetic.C.CurveHeightHypothesisChain
import P.Arithmetic.N.NumberFieldEmbeddingDescent

namespace ArithmeticCore.Pipeline.CurveHeightHypotheses
open coordinateData.V NumberField Module Height SmoothCurveData SmoothCurveData.WeightedCopyFamily Localization5 ScaledFactorizations WithZero MilnorWood2
namespace LineHeightBounds
variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [hasGraphSizeBound K L]

theorem const (x : Place2 K L) {w : L} (h : ∀ P : Place2 K L, P.1 w ≤ 1) : w = algebraMap K L (x.ev w) := by
  classical
  have : w - algebraMap K L (x.ev w) ∈ combinedStageValue (-point2 x) := mem_riemann_roch_iff_valuation_le.2 fun P => by
    by_cases e : P = x
    · subst e
      simpa using valuation_le_exp_pred_of_lt (n := 0) (P.valuation_sub_ev_lt_one (h P))
    · simpa [Finsupp.single_apply, e, Ne.symm e] using P.1.map_sub_le (h P) (valuation_constant_le_one P _)
  rwa [riemann_roch_eq_bot_of_degree_neg (by simp), Submodule.mem_bot, sub_eq_zero] at this

omit [IsAlgClosed K] [hasGraphSizeBound K L] in
theorem le_one_of_ne_pole3 {x P : Place2 K L} {t : L} (h : t ∈ combinedStageValue (point2 x)) (e : P ≠ x) : P.1 t ≤ 1 := by
  classical
  simpa [Finsupp.single_apply, e, Ne.symm e] using mem_riemann_roch_iff_valuation_le.1 h P

omit [IsAlgClosed K] [hasGraphSizeBound K L] in
theorem ev_algebraMap3 (P : Place2 K L) (a : K) : P.ev (algebraMap K L a) = a := P.ev_eq_of_residue (by simp)

theorem wittForm {x : Place2 K L} {t z u : L} (ht : t ∈ combinedStageValue (point2 x)) (hValNeg4 : x.ord2 t = -1) (hz : z ∈ combinedStageValue (point2 x))
    (ou : x.ord2 u = 1) (e : x.ev (z * u) = 1) : x.ev (t⁻¹ / u) ≠ 0 ∧
      ∃ c, ∀ P ≠ x, P.ev z = x.ev (t⁻¹ / u) * P.ev t + c := by
  have t0 : t ≠ 0 := fun h => by simp [h, Place2.ord2] at hValNeg4
  have u0 : u ≠ 0 := fun h => by simp [h, Place2.ord2] at ou
  have hTeichT := x.v_eq_sum_V t0
  have hShiftedTeich := x.v_eq_sum_V u0
  rw [hValNeg4, neg_neg] at hTeichT
  rw [ou] at hShiftedTeich
  have hZLeExpOne : x.1 z ≤ exp 1 := by simpa using mem_riemann_roch_iff_valuation_le.1 hz x
  have hTUEqOne : x.1 (t * u) = 1 := by rw [map_mul, hTeichT, hShiftedTeich, ← exp_add]; simp
  have hZULeOne : x.1 (z * u) ≤ 1 := le_of_le_of_eq (by rw [map_mul, map_mul, hTeichT]; gcongr) hTUEqOne
  have inv : t⁻¹ / u = (t * u)⁻¹ := by rw [mul_inv, div_eq_mul_inv]
  have one : x.ev (t⁻¹ / u) * x.ev (t * u) = 1 := by
    rw [← x.ev_mul (by rw [inv, map_inv₀, hTUEqOne, inv_one]) hTUEqOne.le, inv, inv_mul_cancel₀ (mul_ne_zero t0 u0),
      ← map_one (algebraMap K L), ev_algebraMap3]
  generalize x.ev (t⁻¹ / u) = μ at one ⊢
  have reg : ∀ (P : Place2 K L) a f, P.1 f ≤ 1 → P.1 (algebraMap K L a * f) ≤ 1 := fun P a f h =>
    (map_mul P.1 _ _).trans_le (mul_le_one' (valuation_constant_le_one P a) h)
  have all : ∀ P : Place2 K L, P.1 (z + algebraMap K L (-μ) * t) ≤ 1 := fun P => by
    by_cases p : P = x
    · subst p
      have : P.1 (z * u + algebraMap K L (-μ) * (t * u)) < 1 := by
        rw [← P.ev_eq_zero_iff_lt_one (P.1.map_add_le hZULeOne (reg _ _ _ hTUEqOne.le)), P.ev_add hZULeOne (reg _ _ _ hTUEqOne.le),
          P.ev_mul (valuation_constant_le_one _ _) hTUEqOne.le, ev_algebraMap3, e, neg_mul, one, add_neg_cancel]
      rw [← mul_assoc, ← add_mul, map_mul, hShiftedTeich, exp_neg, mul_inv_lt_iff₀ exp_pos, one_mul] at this
      simpa using valuation_le_exp_pred_of_lt this
    · exact P.1.map_add_le (le_one_of_ne_pole3 hz p) (reg _ _ _ (le_one_of_ne_pole3 ht p))
  refine ⟨left_ne_zero_of_mul_eq_one one, x.ev (z + algebraMap K L (-μ) * t), fun P p => ?_⟩
  have := congrArg P.ev (const x all)
  rw [ev_algebraMap3, P.ev_add (le_one_of_ne_pole3 hz p) (reg _ _ _ (le_one_of_ne_pole3 ht p)), P.ev_mul (valuation_constant_le_one _ _) (le_one_of_ne_pole3 ht p), ev_algebraMap3] at this
  rw [← this]
  ring

theorem ev_ne_zero_and_differences {m : ℕ} {x : Place2 K L} {y : Fin m → Place2 K L} {t : L} {Δ : QuadraticRecursion K L} {b : Set K} (ht : t ∈ combinedStageValue (point2 x))
    (hValNeg4 : x.ord2 t = -1) (ap : IsDistinctPoints x y) (G : Δ.Good 0 x) (w : Δ.SupportedIn 0 x y b) : x.ev (t⁻¹ / Δ.u) ≠ 0 ∧
      ∀ j j', ∃ p ∈ b, ∃ q ∈ b, x.ev (t⁻¹ / Δ.u) * ((y j).ev t - (y j').ev t) = p - q := by
  obtain ⟨hz, -, e⟩ := G.pole 1 (by simp)
  rw [one_smul] at hz
  rw [pow_one] at e
  obtain ⟨n, c, hc⟩ := wittForm ht hValNeg4 hz G.ord e
  refine ⟨n, fun j j' => ⟨_, w.2.2 1 (by simp) j, _, w.2.2 1 (by simp) j', ?_⟩⟩
  rw [hc _ fun h => ap.1 ⟨j, h⟩, hc _ fun h => ap.1 ⟨j', h⟩]
  ring

end LineHeightBounds

theorem line_family_estimates (_h : WithDivisorHeight) : CurveHeightHypotheses.HeightBound2 := by
  intro N hN
  refine ⟨2 * Real.log (2 * N : ℕ), ?_⟩
  intro K L _ _ _ _ _ _ F _ _ _ _ m n x y t T h α ht hValNeg4 ap ⟨i₀, i₁, ne⟩ hα hT ⟨s, hs⟩
  obtain ⟨E, _, _, _, σ, sub⟩ := exists_numberField_containing F s
  obtain ⟨μ, μ', hμ, hμ', le⟩ := hs E σ sub
  choose j hj using hα
  let a : Fin (n * n) → F := (fun p : Fin n × Fin n => α p.1 - α p.2) ∘ finProdFinEquiv.symm
  have ha : a ≠ 0 := Function.ne_iff.2 ⟨finProdFinEquiv (i₀, i₁), by simpa [a, sub_eq_zero] using ne⟩
  have key : ∀ (ν : E) (b : Set K), ∀ Δ ∈ T, σ ν = x.ev (t⁻¹ / Δ.u) → Δ.SupportedIn 0 x y b → ν⁻¹ ≠ 0 ∧ ∀ i, ∃ G : E,
      (∃ p ∈ b, ∃ q ∈ b, σ G = p - q) ∧ 1 * (algebraMap F E ∘ a) i ^ 1 = G * 1 ^ 1 * ν⁻¹ ^ 1 := fun ν b Δ hDelta33 e w => by
    obtain ⟨n0, d⟩ := LineHeightBounds.ev_ne_zero_and_differences ht hValNeg4 ap (hT Δ hDelta33) w
    rw [← e] at n0 d
    have n1 : ν ≠ 0 := (map_ne_zero σ).1 n0
    refine ⟨inv_ne_zero n1, fun i => ⟨ν * algebraMap F E (a i), ?_, by simp only [Function.comp_apply]; field_simp⟩⟩
    rw [map_mul, σ.commutes]
    simp only [a, Function.comp_apply, map_sub, hj]
    exact d _ _
  have := copy_family_assembly.comparison9 E _ 1 1 1 (2 * N) (algebraMap F E ∘ a) 1 1 (fun v => (μ v)⁻¹) (fun v => (μ' v)⁻¹) one_pos
    (by omega) (WeightedHeightComparison.comp_ringHom_ne_zero _ ha) one_ne_zero one_ne_zero (finite_range_of_finset (σ : E →+* K) T
      (fun Δ => (x.ev (t⁻¹ / Δ.u))⁻¹) fun v => (hμ' v).imp fun _ h => ⟨h.1, by rw [map_inv₀, h.2.1]⟩)
    (fun v => ?_) fun v => ?_
  · simp only [WeightedHeightComparison.logHeight_comp_embedding, Nat.cast_one, one_mul, logHeight_one, sub_zero, map_inv₀, Real.log_inv, mul_neg,
      Finset.sum_neg_distrib, finsum_neg_distrib, a, logHeight_comp_equiv] at this
    have p : (0 : ℝ) < finrank ℚ E := Nat.cast_pos.2 finrank_pos
    have p' : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
    rw [← div_le_iff₀' p']
    refine le_of_mul_le_mul_left ?_ p
    unfold diffHeight2
    linarith
  · obtain ⟨Δ, hDelta33, e, χ, hχ, w⟩ := hμ v
    obtain ⟨n0, d⟩ := key _ _ Δ hDelta33 e w
    refine ⟨n0, 0, fun i => (d i).imp fun G ⟨⟨p, hp, q, hq, e⟩, e'⟩ => ⟨?_, e'⟩⟩
    rw [← hχ, RingHom.coe_coe, e, map_sub, Nat.cast_mul, Nat.cast_two, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hp hq)
  · obtain ⟨Δ, hDelta33, e, W, hW, w⟩ := hμ' v
    obtain ⟨n0, d⟩ := key _ _ Δ hDelta33 e w
    refine ⟨n0, 0, fun i => (d i).imp fun G ⟨⟨p, hp, q, hq, e⟩, e'⟩ => ⟨?_, e'⟩⟩
    rw [← hW, RingHom.coe_coe, map_mul, map_natCast, e, Nat.cast_mul, mul_assoc, mul_sub]
    exact mul_mem (natCast_mem W 2) (sub_mem hp hq)

end ArithmeticCore.Pipeline.CurveHeightHypotheses
