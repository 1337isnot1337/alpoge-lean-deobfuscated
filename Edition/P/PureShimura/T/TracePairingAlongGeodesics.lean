/- Reading edition
Studies the trace pairing of involution matrices along exponential geodesics, proving
symmetry, the diagonal value n, a Chebyshev-type trace inequality and a product bound
along segments.
-/

import P.PureShimura.G.GaloisConjugationAxiomsForThetaModels
import P.PureShimura.C.CayleyParametrizationOfDomain
import P.PureShimura.L.LieDomainTransportUnderIsomorphism
import P.PureShimura.M.MatrixExponentialProperties
import P.PureShimura.T.TensorPowerMatrixMinors
set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.ContractibleTraceBalls
open Matrix Filter Topology PureShimura2.L NormedSpace
variable {n : ℕ} {L : LieLattice2 n} {x y Y Y' : Fin n → ℝ} {Q T : SquareMatrix n ℝ} {s t : ℝ}
theorem trace_mul_neg (h : Q.PosDef) (h' : (Q * T).PosSemidef) : 0 ≤ T.trace := by
  obtain ⟨c⟩ := nonempty_of_posDef_selfAdjoint h (T := T) (by
    have : (Q * T)ᵀ = Q * T := h'.1
    rwa [transpose_mul, show Qᵀ = Q from h.1] at this)
  refine (c.tr id fun a m => ?_).trans_eq (congrArg trace c.id)
  obtain ⟨v, z, e⟩ := c.norm_charpoly_root_le a m
  have := h'.dotProduct_mulVec_nonneg v
  rw [← mulVec_mulVec, e, mulVec_smul, dotProduct_smul] at this
  exact (mul_nonneg_iff_of_pos_right (h.dotProduct_mulVec_pos z)).1 this
theorem hStep19 (c : RestIndex Q T) {u v : ℝ → ℝ} (h : ∀ a b, 0 ≤ (u a - u b) * (v a - v b)) :
    (c.F u).trace * (c.F v).trace ≤ n * (c.F (u * v)).trace := by
  have k : ∀ p q r s : ℝ, (∀ a, 0 ≤ p * (u a * v a) - q * u a - r * v a + s * 1) →
      0 ≤ p * (c.F (u * v)).trace - q * (c.F u).trace - r * (c.F v).trace + s * n := fun p q r s h => by
    simpa only [map_add, map_sub, map_smul, map_one, trace_add, trace_sub, trace_smul, trace_one, Fintype.card_fin,
      smul_eq_mul] using c.tr (p • (u * v) - q • u - r • v + s • 1) fun a _ => h a
  linarith [k n (c.F v).trace (c.F u).trace (c.F (u * v)).trace fun a => by
    linarith [k 1 (v a) (u a) (u a * v a) fun b => by linarith [h a b]]]
theorem eventually_posDef_of_continuous {X : Type} [TopologicalSpace X] {M : X → SquareMatrix n ℝ} (c : Continuous M) {a : X} (h : (M a).PosDef) :
    ∀ᶠ b in 𝓝 a, (M b).IsHermitian → (M b).PosDef := by
  refine ((isCompact_sphere (0 : Vec2 n ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun x v => 0 < v ⬝ᵥ M x *ᵥ v) fun v s => (isOpen_lt continuous_const (by fun_prop)).mem_nhds
      (h.dotProduct_mulVec_pos (Metric.ne_of_mem_sphere s one_ne_zero))).mono fun x a p =>
        .of_dotProduct_mulVec_pos p fun v d => ?_
  have := a _ (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) d))
  have k : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 d)
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul] at this
  exact (mul_pos_iff_of_pos_left k).1 ((mul_pos_iff_of_pos_left k).1 this)
theorem exp_pi_ad_mulVec_eq_involution (h : y ∈ periodPoints2 L) (v : Vec2 n ℝ) : exp (ad L ℝ (Real.pi • y)) *ᵥ v = twistMatrix L y *ᵥ v := by
  have h1 := congrArg (· *ᵥ v) h.1
  simp only [pow_three, ← mulVec_mulVec, neg_mulVec] at h1
  rw [ad_smul, twistMatrix, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
  generalize ad L ℝ y = A at h1
  refine dotProduct_eq _ _ fun u => ?_
  have d := fun t => ((EntrywiseAnalyticAt.G.hasDerivAt_bilinear_exp_smul A u v t).fun_add (((Real.hasDerivAt_sin t).fun_mul
    (EntrywiseAnalyticAt.G.hasDerivAt_bilinear_exp_smul A u (A *ᵥ v) t)).fun_add (((Real.hasDerivAt_cos t).const_add 1).fun_mul
      (EntrywiseAnalyticAt.G.hasDerivAt_bilinear_exp_smul A u (A *ᵥ A *ᵥ v) t)))).congr_deriv (g' := 0) (by rw [h1, mulVec_neg, dotProduct_neg]; ring)
  have := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) Real.pi 0
  simp only [Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero, zero_smul, NormedSpace.exp_zero, one_mulVec] at this
  rw [dotProduct_comm _ u, dotProduct_comm _ u, dotProduct_add, dotProduct_smul, smul_eq_mul]
  linarith
variable (L) in
def traceForm6 (x y : Vec2 n ℝ) : ℝ := (twistMatrix L x * twistMatrix L y).trace
variable (L) in
def upperTail (y Y : Vec2 n ℝ) : Vec2 n ℝ := exp (ad L ℝ Y) *ᵥ y
def hIdem4 (t a : ℝ) : ℝ := Real.exp (-2 * t * a)
theorem expTwoPiI_mul (s t : ℝ) : hIdem4 s * hIdem4 t = hIdem4 (s + t) := funext fun a => (Real.exp_add _ _).symm.trans (by
  unfold hIdem4
  ring_nf)
theorem upperTail_zero : upperTail L y 0 = y := by rw [upperTail, ad_zero, NormedSpace.exp_zero, one_mulVec]
theorem pairing_comm5 : traceForm6 L x y = traceForm6 L y x := trace_mul_comm _ _
theorem weightAt_smul (p : weightAt L y Y) (t : ℝ) : weightAt L y (t • Y) := by rw [weightAt, mulVec_smul, p, smul_neg]
theorem extend_mul_twist (h : x ∈ periodPoints2 L) : extendModuli L x * (twistMatrix L x * twistMatrix L y) = extendModuli L y := by
  rw [extendModuli, extendModuli, neg_mul, mul_assoc, ← mul_assoc (twistMatrix L x), involution_mul_self h.1, one_mul]
variable (h : y ∈ periodPoints2 L) (p : weightAt L y Y)
include h
theorem pairing_self_eq_dim : traceForm6 L y y = n := by rw [traceForm6, involution_mul_self h.1, trace_one, Fintype.card_fin]
include p
theorem interp (c : RestIndex (extendModuli L y) (ad L ℝ Y)) (t : ℝ) : twistMatrix L (upperTail L y (t • Y)) = twistMatrix L y * c.F (hIdem4 t) := by
  have := (weightAt_smul p t).exists_lattice_matrix_factorization h rfl
  rw [show -ad L ℝ (t • Y) = c.F ((-t) • id) by rw [map_smul, c.id, ad_smul, neg_smul], c.exp, ← map_mul] at this
  rw [← one_mul (twistMatrix L _), ← involution_mul_self h.1, mul_assoc, upperTail, this]
  exact congrArg (fun f => twistMatrix L y * c.F f) (funext fun a => (Real.exp_add _ _).symm.trans (congrArg Real.exp (by
    simp only [Pi.smul_apply, id, smul_eq_mul]
    ring)))
theorem main_assembly_holds (c : RestIndex (extendModuli L y) (ad L ℝ Y)) (s t : ℝ) : traceForm6 L (upperTail L y (s • Y)) (upperTail L y (t • Y)) = (c.F (hIdem4 (t - s))).trace := by
  rw [traceForm6, interp h p c t, show hIdem4 t = hIdem4 s * hIdem4 (t - s) by rw [expTwoPiI_mul, add_sub_cancel], map_mul, ← mul_assoc (twistMatrix L y),
    ← interp h p, ← mul_assoc, show twistMatrix L (upperTail L y (s • Y)) * _ = 1 from involution_mul_self ((weightAt_smul p s).exp_mulVec_mem_periods h).1, one_mul]
theorem conv (hx : x ∈ periodPoints2 L) {r : ℝ} (a : traceForm6 L x y < r) (b : traceForm6 L x (upperTail L y Y) < r) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    traceForm6 L x (upperTail L y (t • Y)) < r := by
  obtain ⟨c⟩ := nonempty_of_posDef_selfAdjoint (hodgeMetric_posDef2 h) (p.sym h)
  have h1 : ∀ f : ℝ → ℝ, (∀ a, 0 ≤ f a) → 0 ≤ (twistMatrix L x * twistMatrix L y * c.F f).trace := fun f hf => trace_mul_neg (hodgeMetric_posDef2 hx) (by
    convert (hodgeMetric_posDef2 h).posSemidef.conjTranspose_mul_mul_same (c.F (Real.sqrt ∘ f)) using 1
    rw [conjTranspose_eq_transpose_of_trivial, c.sym, mul_assoc (extendModuli L y), ← map_mul, ← mul_assoc, extend_mul_twist hx]
    exact congrArg (fun f => extendModuli L y * c.F f) (funext fun a => (Real.mul_self_sqrt (hf a)).symm))
  have h2 := h1 ((1 - t) • 1 + t • hIdem4 1 - hIdem4 t) fun a => by
    have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-2 * 1 * a)) (sub_nonneg.2 t1) t0 (sub_add_cancel _ _)
    rw [Real.exp_zero, show (1 - t) • (0 : ℝ) + t • (-2 * 1 * a) = -2 * t * a by simp only [smul_eq_mul]; ring] at this
    exact sub_nonneg.2 this
  simp only [map_add, map_sub, map_smul, map_one, mul_add, mul_sub, mul_smul_comm, mul_one, mul_assoc, ← interp h p c,
    trace_add, trace_sub, trace_smul, one_smul] at h2
  exact (sub_nonneg.1 h2).trans_lt (convex_Iio r a b (sub_nonneg.2 t1) t0 (sub_add_cancel _ _))
theorem pairing_mul_le_along_segment (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    traceForm6 L y (upperTail L y (s • Y)) * traceForm6 L (upperTail L y (s • Y)) (upperTail L y Y) ≤ n * traceForm6 L y (upperTail L y Y) := by
  obtain ⟨c⟩ := nonempty_of_posDef_selfAdjoint (hodgeMetric_posDef2 h) (p.sym h)
  have k : ∀ t, 0 ≤ t → Antitone (hIdem4 t) := fun t t0 a b l =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left l (by linarith))
  have := hStep19 c (u := hIdem4 (s - 0)) (v := hIdem4 (1 - s)) fun a b => (le_total a b).elim
    (fun l => mul_nonneg (sub_nonneg.2 (k _ (by linarith) l)) (sub_nonneg.2 (k _ (by linarith) l)))
    fun l => mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (k _ (by linarith) l)) (sub_nonpos.2 (k _ (by linarith) l))
  rwa [expTwoPiI_mul, show s - 0 + (1 - s) = 1 - 0 by ring, ← main_assembly_holds h p, ← main_assembly_holds h p, ← main_assembly_holds h p, zero_smul, one_smul, upperTail_zero] at this
theorem low : n + Y ⬝ᵥ extendModuli L y *ᵥ Y ≤ traceForm6 L y (upperTail L y Y) := by
  obtain ⟨c⟩ := nonempty_of_posDef_selfAdjoint (hodgeMetric_posDef2 h) (p.sym h)
  have k : ∀ x : ℝ, 0 ≤ x → 2 + x ^ 2 / 2 ≤ Real.exp x + Real.exp (-x) := fun x x0 => by
    linarith [Real.quadratic_le_exp_of_nonneg x0, Real.add_one_le_exp (-x)]
  have := c.tr (hIdem4 (1 - 0) + hIdem4 (0 - 1) - (2 : ℝ) • 1 - (2 : ℝ) • (id * id)) fun a _ => by
    show 0 ≤ Real.exp _ + Real.exp _ - 2 * 1 - 2 * (a * a)
    rw [show -2 * (1 - 0) * a = -(2 * a) by ring, show -2 * (0 - 1) * a = 2 * a by ring]
    rcases le_total 0 a with l | l
    · linarith [k (2 * a) (by linarith)]
    · have := k (-(2 * a)) (by linarith)
      rw [neg_neg] at this
      linarith
  simp only [map_add, map_sub, map_smul, map_one, map_mul, c.id, trace_add, trace_sub, trace_smul, trace_one,
    Fintype.card_fin, smul_eq_mul, ← main_assembly_holds h p c, zero_smul, one_smul, upperTail_zero, ← killing_eq_trace_ad_mul] at this
  rw [pairing_comm5 (y := y)] at this
  rw [extendModuli, neg_mulVec, ← mulVec_mulVec, p, mulVec_neg, neg_neg]
  linarith
theorem inj (p' : weightAt L y Y') (e : upperTail L y Y = upperTail L y Y') : Y = Y' := by
  obtain ⟨d⟩ := nonempty_of_posDef_selfAdjoint (hodgeMetric_posDef2 h) (T := twistMatrix L y * twistMatrix L (upperTail L y Y)) (by
    rw [← show (extendModuli L y)ᵀ = extendModuli L y from (hodgeMetric_posDef2 h).1, ← transpose_mul, extend_mul_twist h, show (extendModuli L y)ᵀ = extendModuli L y from (hodgeMetric_posDef2 h).1, extend_mul_twist h]
    exact (hodgeMetric_posDef2 (p.exp_mulVec_mem_periods h)).1)
  have k : ∀ Z, weightAt L y Z → upperTail L y Y = upperTail L y Z → d.F Real.log = ad L ℝ ((-2 : ℝ) • Z) := fun Z q e => by
    obtain ⟨c⟩ := nonempty_of_posDef_selfAdjoint (hodgeMetric_posDef2 h) (q.sym h)
    have := interp h q c 1
    rw [one_smul] at this
    refine c.ext' fun a _ v hv => ?_
    rw [d.map_mem2 (a := hIdem4 1 a) (by rw [e, this, ← mul_assoc, involution_mul_self h.1, one_mul, c.map_mem2 hv]), hIdem4, Real.log_exp, ad_smul,
      smul_mulVec, hv, smul_smul, mul_one]
  exact smul_right_injective _ (by norm_num) (ad_injective h ((k Y p rfl).symm.trans (k Y' p' e)))
end PureShimura2.scaleFactor5.ContractibleTraceBalls
