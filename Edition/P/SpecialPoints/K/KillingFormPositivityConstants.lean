/- Reading edition
Bounds the twisted Killing form and its inverse polynomially in the point norm, uses
positive definiteness to bound coordinates, and derives scheduled positivity and analytic
constants.
-/

import P.SpecialPoints.S.ScheduledMatrixGrowthBounds
import P.PureShimura.P.PeriodDomainEquivalence

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.H.G
open PureShimura2 PureShimura2.H PureShimura2.FinitenessEstimates Matrix PureShimuraBounds2.K
open Siegel2.uniformHeightOrSubspace (Control)
variable {s : Sc} {i j n : ℕ} {D : Datum2}
theorem isLinearApproach_twistedKillingForm (z : Z s D) (y : Vec2 D.n ℝ) (B : ℝ) (b : 2 ≤ B) (q : ‖y‖ ≤ B) :
    Control (B ^ s.affineLineGrading 7) (D.twistedKillingForm y) ∧ (y ∈ D.X → Control (B ^ s.affineLineGrading 7) (D.twistedKillingForm y)⁻¹) := by
  have := z.levelPowerOperator_dim
  have a : matrixGrowthAtLevel s (fun (y : Vec2 D.n ℝ) B => ‖y‖ ≤ B) 1 3 fun y => ad D.L ℝ y := .adjoin_eq_ev z fun _ _ _ => Or.inr
  have t : matrixGrowthAtLevel s (fun (y : Vec2 D.n ℝ) B => ‖y‖ ≤ B) 1 6 fun y => L.twistMatrix D.L y := by
    simp only [L.twistMatrix, pow_two]
    exact matrixGrowthAtLevel.one2.add ((a.mul19 a).smul 2)
  have h := ((matrixGrowthAtLevel.const z.tensor2.1).mul19 t).neg2 y B b q
  have h' := (t.mul19 (.const z.tensor2.2)).neg2 y B b q
  rw [Pi.one_apply, abs_one, mul_one] at h h'
  exact ⟨h, fun m => Ab.inv_twistedKilling_eq m ▸ h'⟩
theorem sq_le_inv_diag_mul_quadForm {M : SquareMatrix n ℝ} (h : M.PosDef) (x : Vec2 n ℝ) (i : Fin n) : x i ^ 2 ≤ M⁻¹ i i * (x ⬝ᵥ M *ᵥ x) := by
  have e : M *ᵥ M⁻¹ *ᵥ Pi.single i 1 = Pi.single i 1 := by rw [mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec]
  have e' : (M⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ M *ᵥ x = x i := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Mᵀ = M from h.1, e, single_one_dotProduct]
  rw [show M⁻¹ i i = (M⁻¹ *ᵥ Pi.single i 1) i by rw [mulVec_single_one]; rfl]
  generalize M⁻¹ *ᵥ Pi.single i 1 = u at e e'
  have := discrim_le_zero (a := u i) (b := 2 * x i) (c := x ⬝ᵥ M *ᵥ x) fun t => by
    have := h.posSemidef.dotProduct_mulVec_nonneg (x + t • u)
    simp only [star_trivial, mulVec_add, mulVec_smul, e, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, e',
      dotProduct_single_one, smul_eq_mul, Pi.add_apply, Pi.smul_apply] at this
    exact this.trans_eq (by ring)
  rw [discrim] at this
  linarith
end PureShimuraBounds2.H.G

namespace PureShimura2.FinitenessEstimates.encodedChartWitness
open Matrix Complex PureShimura2.Datum2 PureShimura2.H Filter Topology Metric PureShimuraBounds2.H PureShimuraBounds2.H.G
open PureShimuraBounds2.K (Sc levelPowerOperator le_affineLineGrading_of_le)
open Siegel2.uniformHeightOrSubspace (Control RelChain IsShortProduct chain_zero_iff chain_succ_iff chain_one_iff)
open PureShimura2.FunctionalTranscendence (ActionDatum ParameterFiberPair StepFiber IsEquivariantSheetCover actFiber act5 SubFamily Point3)
open PureShimura2.N (isAutomorphismMatrix)
open PureShimura2.L (hgZero2)
variable {s : Sc} {D : Datum2}
theorem killing_positivity_const_bound (z : Z s D) : ExponentVector s 15 (killingPositivityConst D) := by
  have := z.levelPowerOperator_dim
  have lo : ∀ y ∈ D.X, ∀ B : ℝ, 2 ≤ B → ‖y‖ ≤ B → ∀ x i, x i ^ 2 ≤ B ^ s.affineLineGrading 7 * (x ⬝ᵥ D.twistedKillingForm y *ᵥ x) := fun y m B b q x i =>
    (sq_le_inv_diag_mul_quadForm (posDef_succ_smul_sub_of_form_le m) x i).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((isLinearApproach_twistedKillingForm z y B b q).2 m i i)) (twistedKillingForm_nonneg m x))
  have en : ∀ a, isAutomorphismMatrix D a → ∀ y, a *ᵥ y ∈ D.X → ∀ B : ℝ, 2 ≤ B → ‖y‖ ≤ B → ‖a *ᵥ y‖ ≤ B → ∀ i j, |a i j| ≤ B ^ s.affineLineGrading 7 :=
    fun a h y m B b q q' i j => by
      have := lo _ m B b q' (a *ᵥ Pi.single j 1) i
      rw [twistedKillingForm_action_invariant h, (inv_mulVec_mulVec_cancel h _).1, mulVec_single_one, mulVec_single_one, single_one_dotProduct] at this
      exact abs_le_of_sq_le_sq (this.trans ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((isLinearApproach_twistedKillingForm z y B b q).1 j j))
        (by positivity)).trans_eq (sq _).symm)) (by positivity)
  have hBasePointSpec := twistedKillingForm_nonneg (D := D) FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.basePoint_mem D.y₀
  have hyPos := fun i => (norm_le_pi_norm D.y₀ i).trans z.hyPos
  obtain ⟨c, _, hc⟩ := dominanceTransferBound s (D.y₀ ⬝ᵥ D.twistedKillingForm D.y₀ *ᵥ D.y₀) (D.n * (s.affineLineGrading 0 * (D.n * (s.affineLineGrading 0 ^ s.affineLineGrading 7 * s.affineLineGrading 0)))) (s.affineLineGrading 7 + 1)
    (by push_cast; exact (le_abs_self _).trans (abs_dotProduct_le_card_mul2 hyPos fun i => abs_dotProduct_le_card_mul2
      ((isLinearApproach_twistedKillingForm z _ _ (by exact_mod_cast le_affineLineGrading_of_le s 2 0) z.hyPos).1 i) hyPos))
  refine ⟨(c + 1) * s.affineLineGrading 7, ⟨le_affineLineGrading_of_le s _ _⟩, fun y m => ⟨posDef_succ_smul_sub_of_form_le m, fun y' m' => ⟨mul_eq_smul_one_of_reverse m m', fun κ e => ⟨fun γ h => eqv_arithmeticAction ⟨γ, h⟩ e,
    fun B h1 h2 h3 => ?_⟩⟩⟩⟩
  have hOneLeB : 1 ≤ B := one_le_two.trans h1
  have hOneLeBPow := one_le_pow₀ hOneLeB (n := c + 1)
  have hBLePow : B ≤ B ^ (c + 1) := le_self_pow₀ hOneLeB c.succ_ne_zero
  have n1 : ‖y'‖ ≤ B ^ (c + 1) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    obtain ⟨b, hb, rfl⟩ := translateWitt m'
    have := (e (b *ᵥ D.y₀)).2
    rw [twistedKillingForm_action_invariant hb.1, (inv_mulVec_mulVec_cancel hb.1 _).1] at this
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    calc _ ≤ _ := lo y m B h1 h3 _ i
      _ ≤ B ^ s.affineLineGrading 7 * (B * (D.y₀ ⬝ᵥ D.twistedKillingForm D.y₀ *ᵥ D.y₀)) :=
        mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_right h2 hBasePointSpec)) (by positivity)
      _ ≤ B ^ c := le_trans (le_of_eq (by ring)) (hc B h1)
      _ ≤ B ^ (c + 1) := pow_le_pow_right₀ hOneLeB c.le_succ
      _ ≤ _ := le_self_pow₀ hOneLeBPow two_ne_zero
  rw [pow_mul]
  refine ⟨n1.trans (le_self_pow₀ hOneLeBPow (Nat.one_le_iff_ne_zero.1 (le_affineLineGrading_of_le s 1 7))), fun γ h e' => ⟨fun i j => ?_, fun i j => ?_⟩⟩
  · subst e'
    exact en _ (isAutomorphism_of_mem_congruence h).1 y m' _ (h1.trans hBLePow) (h3.trans hBLePow) n1 i j
  · have r : hgZero2 ℝ γ⁻¹ *ᵥ y' = y := e' ▸ arithmetic_action_inv_apply2 γ y
    exact en _ (isAutomorphism_of_mem_congruence (inv_mem h)).1 y' (r.symm ▸ m) _ (h1.trans hBLePow) n1 (r.symm ▸ h3.trans hBLePow) i j
end PureShimura2.FinitenessEstimates.encodedChartWitness

namespace PureShimura2.FinitenessEstimates.Ab
open Matrix PureShimura2.L PureShimura2.Datum2 PureShimura2.LinearGroup.EffectiveHeightBounds4 Filter PureShimuraBounds2.H.G
open PureShimuraBounds2.K (Sc levelPowerOperator le_affineLineGrading_of_le)
open PureShimura2.PrimeFiltrationFamily (int_cast_mulVec_rat)
open Siegel2 (intMatrixToReal2)
open Siegel2.uniformHeightOrSubspace (Control placeDividesInt)
open Siegel2.uniformHeightOrSubspace.G (bound_mono8 coeff_degree_bound_mul isLinearApproach_add isLinearApproach_neg entryBound_transpose entryBound_intCast_iff exists_pow_bound_const_mul abs_trace_le_card_mul_bound transpose_eq_of_posSemidef trace_mul_pos trace_pairing_symm2 shiftedVertexProduct commutator_bound_of_quadratic dvdEntries_mul_left
  dvdEntries_mul_right)
variable {s : Sc} {D : Datum2}
theorem of_level (lv : F.CanonicalHeights2) (z : Z s D) : ExponentVector s 15 (analyticConst D) := by
  have := z.levelPowerOperator_dim
  obtain ⟨k, _, hk⟩ := dominanceTransferBound s (Fintype.card (Fin D.n)) _ (s.affineLineGrading 7 * 2) le_rfl
  refine ⟨k, ⟨le_affineLineGrading_of_le s _ _⟩, fun U y N v o p => ⟨fun B b q => ?_, diffOp_self_eq_zero_iff p o, fun γ m => cellProjection_conj (((lv D 3).1 γ).1 m).1 p⟩⟩
  refine bound_mono8 (entryBound_intCast_iff.1 ((commutator_bound_of_quadratic (PrimeFiltrationFamily.twisted_killing_posDef o.1) (projection_zero_of_neg_eigenvector p) (transpose_mul_killingForm_comm p o) (projection_mul_identity p o)).2 _ (isLinearApproach_twistedKillingForm z y B b q).1
    ((isLinearApproach_twistedKillingForm z y B b q).2 o.1))) (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hk B b) (projection_zero_of_neg_eigenvector p).le))
  ring
end PureShimura2.FinitenessEstimates.Ab
