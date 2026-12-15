/- Reading edition
Studies elements whose adjoint satisfies ad³ = ad, proving that automorphisms, negation
and exponentials of ad preserve this condition, the Killing trace and the chain relation
used to connect orbits.
-/

import P.PureShimura.G.GaloisOrbitTorusClosureFramework
import P.PureShimura.M.MatrixDiagonalizationToolkit
import P.PureShimura.E.ExponentialAdjointAutomorphisms
import P.PureShimura.C.ComplexStructureProjectors

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura2.HasPairedFlagTransfer.K
open Matrix Polynomial PureShimura2.L
open Lie (monoElt isAutomorphismMatrix)
open NormedSpace (exp)
variable {D : Datum2} {x x' y h Z : Vec2 D.n ℂ} {g g' P P' : SquareMatrix D.n ℂ}

theorem ad_mul_ad_of_eigenvector {c : ℂ} (e : ad D.L ℂ x *ᵥ Z = c • Z) : ad D.L ℂ x * ad D.L ℂ Z = ad D.L ℂ Z * (ad D.L ℂ x + c • 1) := by
  rw [mul_add, mul_smul_comm, mul_one, ← ad_smul, ← e, ad_bracket_eq_commutator, add_sub_cancel]
theorem hWeightPow (a : ValuationFieldModels D.L x) (e : ad D.L ℂ x *ᵥ Z = Z) :
    ad D.L ℂ Z ^ 3 = 0 ∧ ad D.L ℂ Z * bracket2 (ad D.L ℂ x) = 0 ∧ bracket2 (-ad D.L ℂ x) * ad D.L ℂ Z = 0 :=
  ResidueVector a (by simpa using ad_mul_ad_of_eigenvector (c := 1) (e.trans (one_smul _ _).symm))
theorem tripotentAd_neg (a : ValuationFieldModels D.L x) : ValuationFieldModels D.L (-x) := by rw [ValuationFieldModels, ad_neg]; exact neg_pow_three_of_tripotent a
theorem exists_integral_conjugate (a : harm D.L g) (e : g * g' = 1) (j : ℕ) : ad D.L ℂ (g *ᵥ x) ^ j = g * ad D.L ℂ x ^ j * g' :=
  (congrArg (· ^ j) (a.ad_mulVec_eq_conj e x)).trans (Units.conj_pow ⟨g, g', e, mul_eq_one_comm.1 e⟩ _ j)
theorem automorphism_preserves_cube_and_trace (a : harm D.L g) (e : g * g' = 1) :
    (ValuationFieldModels D.L x → ValuationFieldModels D.L (g *ᵥ x)) ∧ (ad D.L ℂ (g *ᵥ x) ^ 2).trace = (ad D.L ℂ x ^ 2).trace :=
  ⟨fun b => (exists_integral_conjugate a e 3).trans (by rw [b, a.ad_mulVec_eq_conj e]), by rw [exists_integral_conjugate a e, trace_mul_cycle, mul_eq_one_comm.1 e, one_mul]⟩
theorem e2_mul_e2_neg (e : ad D.L ℂ Z ^ 3 = 0) : D.e2 Z * D.e2 (-Z) = 1 := by
  have : ad D.L ℂ Z * (ad D.L ℂ Z * ad D.L ℂ Z) = 0 := (pow_three _).symm.trans e
  simp only [Datum2.e2, ad_neg, mul_add, add_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, sq, mul_assoc, this, mul_one,
    one_mul, mul_zero]
  module
theorem modularAction (a : ValuationFieldModels D.L x) (e : monoElt D.L ℂ x y = y - x ∨ monoElt D.L ℂ x y = x - y) :
    ∃ Z, (Z = x - y ∨ Z = y - x) ∧ ad D.L ℂ Z ^ 3 = 0 ∧ y = D.e2 Z *ᵥ x := by
  have k : ∀ Z (c : ℂ), ad D.L ℂ x *ᵥ Z = c • Z → D.e2 Z *ᵥ x = x - c • Z := fun Z c b => by
    simp only [Datum2.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, ad_mul_vec_antisymm Z x, b, mulVec_neg, mulVec_smul, ad_mulVec_self,
      smul_zero, neg_zero, add_zero, sub_eq_add_neg]
  unfold monoElt at e
  rcases e with e | e
  · have : ad D.L ℂ x *ᵥ (x - y) = x - y := by rw [mulVec_sub, ad_mulVec_self, e, zero_sub, neg_sub]
    exact ⟨_, .inl rfl, (hWeightPow a this).1, by rw [k _ 1 (by rwa [one_smul]), one_smul, sub_sub_cancel]⟩
  have : ad D.L ℂ x *ᵥ (y - x) = -(y - x) := by rw [mulVec_sub, ad_mulVec_self, e, sub_zero, neg_sub]
  exact ⟨_, .inr rfl, (hWeightPow (tripotentAd_neg a) (by rw [ad_neg, neg_mulVec, this, neg_neg])).1, by
    rw [k _ (-1) (by rwa [neg_one_smul]), neg_one_smul, sub_neg_eq_add, add_sub_cancel]⟩
theorem chainRelated_preserves_cube_and_trace (c : HasBoundedDuplicationModel (monoElt D.L ℂ) x x') (a : ValuationFieldModels D.L x) : ValuationFieldModels D.L x' ∧ (ad D.L ℂ x' ^ 2).trace = (ad D.L ℂ x ^ 2).trace := by
  induction c with
  | refl => exact ⟨a, rfl⟩
  | tail _ e i =>
    obtain ⟨Z, -, b, rfl⟩ := modularAction i.1 e
    exact (automorphism_preserves_cube_and_trace (isAut_exp_of_ad_cube_zero b) (e2_mul_e2_neg b)).imp (· i.1) (·.trans i.2)
theorem duplicationModel_symm (c : HasBoundedDuplicationModel (monoElt D.L ℂ) x x') : HasBoundedDuplicationModel (monoElt D.L ℂ) x' x := by
  induction c with
  | refl => exact .refl
  | tail _ e i => exact .head (e.imp (fun e => (ad_mul_vec_antisymm _ _).trans ((congrArg _ e).trans (neg_sub _ _)))
      fun e => (ad_mul_vec_antisymm _ _).trans ((congrArg _ e).trans (neg_sub _ _))) i
theorem hasBoundedDuplicationModel_map {V W : Type} [Sub V] [Sub W] {B : V → V → V} {B' : W → W → W} (f : V → W) (φ : V → W) (s : ∀ a b, f a - f b = φ (a - b))
    (b : ∀ a b, B' (f a) (f b) = φ (B a b)) {x y : V} (c : HasBoundedDuplicationModel B x y) : HasBoundedDuplicationModel B' (f x) (f y) :=
  c.lift f fun _ _ e => by rw [Function.onFun, b, s, s]; exact e.imp (congrArg φ) (congrArg φ)
theorem chainRelated_automorphism (a : harm D.L g) (c : HasBoundedDuplicationModel (monoElt D.L ℂ) x y) : HasBoundedDuplicationModel (monoElt D.L ℂ) (g *ᵥ x) (g *ᵥ y) :=
  hasBoundedDuplicationModel_map _ _ (fun _ _ => (mulVec_sub _ _ _).symm) (fun _ _ => (a.monoElt _ _).symm) c
theorem chainRelated_neg (c : HasBoundedDuplicationModel (monoElt D.L ℂ) x y) : HasBoundedDuplicationModel (monoElt D.L ℂ) (-x) (-y) := c.lift (- ·) fun _ _ e => by
  simpa only [Function.onFun, monoElt, ad_neg, neg_mulVec, mulVec_neg, neg_neg, neg_sub_neg] using e.symm
theorem projection_transpose_mul_killingMatrix (x : Vec2 D.n ℂ) : (bracket2 (ad D.L ℂ x))ᵀ * killingMatrix2 D.L ℂ = killingMatrix2 D.L ℂ * bracket2 (-ad D.L ℂ x) :=
  .trans (by rw [bracket2, bracket2, transpose_smul, transpose_add, transpose_pow]) (posProj_mul_intertwine ((ad_transpose_killing x).trans (mul_neg _ _).symm))

theorem hasBoundedDuplicationModel_of_trace_eq (a : ValuationFieldModels D.L x) (a' : ValuationFieldModels D.L x') (t : (ad D.L ℂ x ^ 2).trace = (ad D.L ℂ x' ^ 2).trace) {S : SquareMatrix D.n ℂ}
    (s : bracket2 (ad D.L ℂ x') = S * (bracket2 (ad D.L ℂ x) * bracket2 (ad D.L ℂ x'))) : HasBoundedDuplicationModel (monoElt D.L ℂ) x x' := by
  have u := (isUnit_iff_isUnit_det _).2 (killing_det_ne_zero (R := ℂ) D.mem).isUnit
  obtain ⟨w, e⟩ := mulVec_surjective_iff_isUnit.2 u (Sᵀ *ᵥ killingMatrix2 D.L ℂ *ᵥ x)
  obtain ⟨ξ, e1, e2⟩ : ∃ ξ, ad D.L ℂ (-x) *ᵥ ξ = ξ ∧ bracket2 (-ad D.L ℂ x') *ᵥ (x - ξ) = 0 := by
    refine ⟨bracket2 (-ad D.L ℂ x) *ᵥ w, by rw [ad_neg, mulVec_mulVec, mul_posProj_of_cube (neg_pow_three_of_tripotent a)], mulVec_injective_iff_isUnit.2 u ?_⟩
    rw [mulVec_zero, mulVec_mulVec, ← projection_transpose_mul_killingMatrix, mulVec_sub, mulVec_mulVec, mul_assoc, ← projection_transpose_mul_killingMatrix, ← mul_assoc, ← mulVec_mulVec w, e,
      mulVec_mulVec, ← transpose_mul, ← transpose_mul, ← s, mulVec_mulVec, sub_self]
  have p := (hWeightPow (tripotentAd_neg a) e1).2.2
  rw [ad_neg, neg_neg] at p
  rw [ad_neg, neg_mulVec, neg_eq_iff_eq_neg] at e1
  have c1 : HasBoundedDuplicationModel (monoElt D.L ℂ) x (x - ξ) := .single (.inr (by rw [monoElt, mulVec_sub, ad_mulVec_self, e1]; simp))
  replace p : bracket2 (ad D.L ℂ x) * ad D.L ℂ (x - ξ) = bracket2 (ad D.L ℂ x) := by rw [ad_sub, mul_sub, p, sub_zero, posProj_mul_self_of_cube a]
  generalize x - ξ = y at e2 c1 p
  obtain ⟨Z, z⟩ : ∃ Z, bracket2 (ad D.L ℂ x') *ᵥ y = Z := ⟨_, rfl⟩
  have hAdFix : ad D.L ℂ x' *ᵥ Z = Z := by rw [← z, mulVec_mulVec, mul_posProj_of_cube a']
  have cm := ad_mul_ad_of_eigenvector (x := x') (Z := y - Z) (c := 0) (by
    rw [mulVec_sub, hAdFix, ← posProj_sub_posProj_neg (ad D.L ℂ x'), sub_mulVec, e2, z, sub_zero, sub_self, zero_smul])
  rw [zero_smul, add_zero] at cm
  have q : ad D.L ℂ (y - Z) * bracket2 (ad D.L ℂ x') = ad D.L ℂ y * bracket2 (ad D.L ℂ x') := by rw [ad_sub, sub_mul, (hWeightPow a' hAdFix).2.1, sub_zero]
  have hDigitMul : bracket2 (ad D.L ℂ x') * ad D.L ℂ (y - Z) = bracket2 (ad D.L ℂ x') := (congrArg (· * _) s).trans (by
    rw [mul_assoc, mul_assoc, posProj_mul_intertwine cm, q, ← mul_assoc (bracket2 _), p, ← s])
  have c2 : HasBoundedDuplicationModel (monoElt D.L ℂ) x (y - Z) := c1.tail (.inl (by
    rw [monoElt, mulVec_sub, ad_mulVec_self, ← congrArg (_ *ᵥ ·) z, mulVec_mulVec, ← q, ← posProj_mul_intertwine cm, hDigitMul, z]; simp))
  obtain ⟨b, t'⟩ := chainRelated_preserves_cube_and_trace c2 a
  have hMulDigitNeg : ad D.L ℂ (y - Z) * bracket2 (-ad D.L ℂ x') = -bracket2 (-ad D.L ℂ x') := u.mul_left_cancel (by
    rw [← mul_assoc, neg_eq_iff_eq_neg.1 (ad_transpose_killing (L := D.L) (y - Z)).symm, neg_mul,
      mul_assoc, mul_neg, ← projection_transpose_mul_killingMatrix, ← mul_assoc, ← transpose_mul, hDigitMul])
  rw [posProj_mul_intertwine cm] at hDigitMul
  have hAdComm : ad D.L ℂ (y - Z) * ad D.L ℂ x' = ad D.L ℂ x' * ad D.L ℂ x' := by
    linear_combination (norm := noncomm_ring) hDigitMul - hMulDigitNeg - mul_posProj_of_cube a' - mul_posProj_of_cube (neg_pow_three_of_tripotent a') -
      (ad D.L ℂ (y - Z) - ad D.L ℂ x') * posProj_sub_posProj_neg (ad D.L ℂ x')
  refine ad_injective D.mem (sub_eq_zero.1 ?_ : ad D.L ℂ (y - Z) = ad D.L ℂ x') ▸ c2
  rw [← t'] at t
  unfold ValuationFieldModels at b a'
  generalize ad D.L ℂ (y - Z) = A, ad D.L ℂ x' = B at *
  have hDiffSq : (A - B) ^ 2 = A ^ 2 - B ^ 2 := by linear_combination (norm := noncomm_ring) -(2 * hAdComm + cm)
  have hDiffCube : (A - B) * (A - B) ^ 2 = A - B := by
    rw [hDiffSq]
    linear_combination (norm := noncomm_ring) b - a' - hAdComm * B - (cm + hAdComm) * A - B * (cm + hAdComm)
  have := trace_eq_rank_of_idempotent5 (A := (A - B) ^ 2) (by linear_combination (norm := noncomm_ring) (A - B) * hDiffCube)
  rw [congrArg trace hDiffSq, trace_sub, t, sub_self, eq_comm, Nat.cast_eq_zero, rank, Submodule.finrank_eq_zero,
    LinearMap.range_eq_bot] at this
  rw [← hDiffCube, toLin'.injective (this.trans (map_zero _).symm), mul_zero]

theorem exp_ad_mem_expMonoid (a : Vec2 D.n ℂ) : exp (ad D.L ℂ a) ∈ expAdSubmonoid D.L := by
  unfold expAdSubmonoid; exact Submonoid.subset_closure (Set.mem_range_self a)
theorem exp_ad_mul_exp_ad_neg (a : Vec2 D.n ℂ) : exp (ad D.L ℂ a) * exp (ad D.L ℂ (-a)) = 1 := by
  rw [ad_neg, ← Matrix.exp_add_of_commute _ _ (Commute.refl (ad D.L ℂ a)).neg_right, add_neg_cancel, NormedSpace.exp_zero]
theorem chainRelated_exp_ad (a : ValuationFieldModels D.L x) (y : Vec2 D.n ℂ) : HasBoundedDuplicationModel (monoElt D.L ℂ) x (exp (ad D.L ℂ y) *ᵥ x) := by
  obtain ⟨k, t, e, T, u⟩ := small (ad D.L ℂ y) (bracket2 (ad D.L ℂ x))
  rw [← one_smul ℂ (ad D.L ℂ y), ← e, smul_assoc, Matrix.exp_nsmul]
  rw [← ad_smul] at u ⊢
  have b := exp_ad_intertwines_ad (L := D.L) (t • y)
  have i := exp_ad_mul_exp_ad_neg (t • y)
  generalize exp (ad D.L ℂ (t • y)) = g, exp (ad D.L ℂ (-(t • y))) = g' at *
  have c : HasBoundedDuplicationModel (monoElt D.L ℂ) x (g *ᵥ x) := hasBoundedDuplicationModel_of_trace_eq a ((automorphism_preserves_cube_and_trace b i).1 a) (automorphism_preserves_cube_and_trace (x := x) b i).2.symm (S := g * T⁻¹.1) (by
    rw [show bracket2 (ad D.L ℂ (g *ᵥ x)) = g * bracket2 (ad D.L ℂ x) * g' by rw [← posProj_mul_intertwine (b x).symm, mul_assoc, i, mul_one]]
    have := digitLinearCombo_mul_self a
    generalize bracket2 (ad D.L ℂ x) = π at u this
    linear_combination (norm := noncomm_ring) g * T⁻¹.1 * (u * π - this) * g' - g * T.inv_mul * π * g')
  induction k + 1 with
  | zero => rw [pow_zero, one_mulVec]; exact .refl
  | succ j i => rw [pow_succ', ← mulVec_mulVec]; exact c.trans (chainRelated_automorphism b i)
theorem inner_frame_apply_eq_matrix_sum (m : g ∈ expAdSubmonoid D.L) : harm D.L g ∧ (∃ g' ∈ expAdSubmonoid D.L, g * g' = 1) ∧ ∀ x, ValuationFieldModels D.L x → HasBoundedDuplicationModel (monoElt D.L ℂ) x (g *ᵥ x) := by
  induction m using Submonoid.closure_induction with
  | mem _ m => obtain ⟨a, rfl⟩ := m; exact ⟨exp_ad_intertwines_ad a, ⟨_, exp_ad_mem_expMonoid _, exp_ad_mul_exp_ad_neg a⟩, fun x b => chainRelated_exp_ad b a⟩
  | one => exact ⟨fun x => by simp, ⟨1, one_mem _, mul_one _⟩, fun x _ => (one_mulVec x).symm ▸ .refl⟩
  | mul g h _ _ a b =>
    obtain ⟨a1, ⟨g', a2, a3⟩, hCostLeSize⟩ := a
    obtain ⟨hScaledNLeK, ⟨h', hTagCapacity, hFirstCardLe⟩, hFirstCostLe⟩ := b
    exact ⟨a1.mul hScaledNLeK, ⟨_, mul_mem hTagCapacity a2, by rw [mul_assoc, ← mul_assoc h, hFirstCardLe, one_mul, a3]⟩, fun x c =>
      mulVec_mulVec x g h ▸ (hCostLeSize x c).trans (chainRelated_automorphism a1 (hFirstCostLe x c))⟩
theorem ad_complexify (y : Vec2 D.n ℝ) : ad D.L ℂ (permutationTags y) = Complex.ofRealHom.mapMatrix (ad D.L ℝ y) := by
  ext i j; simp [ad, permutationTags, Matrix.sum_apply]
theorem cube_condition_of_real_mem {y : Vec2 D.n ℝ} (m : y ∈ periodPoints2 D.L) : ValuationFieldModels D.L (segmentProfile y) := by
  rw [ValuationFieldModels, segmentProfile, ad_smul, _root_.smul_pow, ad_complexify, ← map_pow, m.1, map_neg, smul_neg, ← neg_smul, Odd.neg_pow (by decide), neg_neg,
    Complex.I_pow_three]

theorem lieComparison_holds (hc : Lie.Comparison2) : expMonoidOrbitConnectivity := fun D => ⟨fun g m => let ⟨a, ⟨_, b, c⟩, d⟩ := inner_frame_apply_eq_matrix_sum m
  ⟨⟨.of_mul_eq_one _ c, a⟩, (inv_eq_right_inv c).symm ▸ b, d⟩, fun y m => ⟨cube_condition_of_real_mem (connectedComponentIn_subset _ _ m), by
    obtain ⟨Y, -, -, rfl⟩ := (hc _ _ _ D.mem).2.2.2.2.2.1 y m
    convert chainRelated_exp_ad (cube_condition_of_real_mem D.mem) (permutationTags Y) using 1
    open scoped Matrix.Norms.Operator in
    rw [segmentProfile, segmentProfile, mulVec_smul, ad_complexify, ← show _ = exp (Complex.ofRealHom.mapMatrix (ad D.L ℝ Y)) from
      NormedSpace.map_exp _ (continuous_id.matrix_map Complex.continuous_ofReal) _]
    exact congrArg _ (funext fun i => Complex.ofRealHom.map_mulVec _ _ i)⟩, fun _ _ c => ⟨duplicationModel_symm c, fun a => (chainRelated_preserves_cube_and_trace c a).1⟩⟩

theorem tor (u : P' * P = 1) {b c : Vec2 D.n ℂ} (a : harm D.L (P * diagonal b * P')) (r : ∀ i j l, b i * b j = b l → c i + c j = c l) :
    ∃ h, P * diagonal c * P' = ad D.L ℂ h := by
  have k : ∀ (c : Vec2 D.n ℂ) i, (P * diagonal c * P') *ᵥ P *ᵥ Pi.single i 1 = c i • P *ᵥ Pi.single i 1 := fun c i => by
    rw [mulVec_mulVec, mul_assoc, u, mul_one, ← mulVec_mulVec, diagonal_mulVec_single, ← mulVec_smul, ← Pi.single_smul']; rfl
  have k' : ∀ c w : Vec2 D.n ℂ, P' *ᵥ (P * diagonal c * P') *ᵥ w = fun l => c l * (P' *ᵥ w) l := fun c w => by
    rw [mulVec_mulVec, ← mul_assoc, ← mul_assoc, u, one_mul, ← mulVec_mulVec]; exact funext (mulVec_diagonal _ _)
  refine exists_ad_of_derivation D.mem fun x => ?_
  obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 (.of_mul_eq_one_right _ u) x
  refine LinearMap.congr_fun (f := adLinear D.L ℂ ∘ₗ mulVecLin _ ∘ₗ mulVecLin P) (g := (LinearMap.mulLeft ℂ _ - LinearMap.mulRight ℂ _) ∘ₗ
    adLinear D.L ℂ ∘ₗ mulVecLin P) (LinearMap.pi_ext' fun i => LinearMap.ext_ring ((IsUnit.of_mul_eq_one_right _ u).mul_right_cancel
      (toLin'.injective (LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_)))) x
  change (ad D.L ℂ (_ *ᵥ P *ᵥ Pi.single i 1) * P) *ᵥ Pi.single j 1 =
    ((_ * ad D.L ℂ (P *ᵥ Pi.single i 1) - ad D.L ℂ (P *ᵥ Pi.single i 1) * _) * P) *ᵥ Pi.single j 1
  have e := congrArg (P' *ᵥ ·) (a.monoElt (P *ᵥ Pi.single i 1) (P *ᵥ Pi.single j 1))
  simp only [k, k', ad_smul, smul_mulVec, mulVec_smul] at e
  rw [← mulVec_mulVec, ← mulVec_mulVec _ _ P, sub_mulVec, ← mulVec_mulVec _ _ (ad _ _ _), ← mulVec_mulVec _ (ad _ _ _), k, k, ad_smul,
    smul_mulVec, mulVec_smul, eq_sub_iff_add_eq, ← add_smul]
  refine mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ u) ((mulVec_smul _ _ _).trans (.trans (funext fun l => ?_) (k' _ _).symm))
  exact mul_eq_mul_right_iff.2 ((mul_eq_mul_right_iff.1 (show b i * b j * _ = b l * _ by
    linear_combination (norm := skip) -congrFun e l; simp; ring)).imp_left (r i j l))

theorem neat_mem_expSubmonoid (padicMatrixToComplex : FiniteGrowthAlgebra.JordanSl2Decomposition) : NeatGeneratedByExp := fun D g a t => by
  obtain ⟨s, e, -, -, b, c, -, d, rfl, f, -⟩ := padicMatrixToComplex _ D.L ℂ (killing_det_ne_zero D.mem) g a
  refine mul_mem ?_ (isNilpotent_exp_eq_exp d ▸ exp_ad_mem_expMonoid e)
  obtain ⟨P, P', v, u, rfl, -⟩ := hDiagPrime (A := s) (PerfectField.separable_iff_squarefree.2 c.minpoly_squarefree)
    (by rw [minpoly_toLin', minpoly.aeval])
  have v0 : ∀ i, v i ≠ 0 := fun i z => spectrum.zero_notMem ℂ b.1 ((spectrum_conj_diagonal u v).ge ⟨i, z⟩)
  have cm : Commute (P * diagonal v * P') (IsNilpotent.exp (ad D.L ℂ e) - 1) := .sub_right (isNilpotent_exp_eq_exp d ▸ Commute.exp_right
    (show Commute _ _ from (b.2 e).trans (by rw [f]))) (.one_right _)
  obtain ⟨w, hWMem, hWSpec⟩ := size2 (fun i => .mk0 _ (v0 i)) fun z m => t z (Subgroup.closure_mono (by
    rintro _ ⟨i, rfl⟩ k
    refine (spectrum_conj_diagonal u v).ge ⟨i, rfl⟩ (spectrum.mem_resolventSet_iff.2 ?_)
    have := ((Commute.refl _).mul_left cm.symm).add_right (.refl _)
    rw [← mul_one_add, add_sub_cancel] at this
    convert (cm.isNilpotent_mul_left d.isNilpotent_exp_sub_one).isUnit_add_left_of_commute k (.sub_right
      (Algebra.commute_algebraMap_right _ _) this) using 1
    simp [mul_sub]) m)
  obtain ⟨h, k⟩ := tor u b.2 fun i j l k => hWSpec i j l (Units.ext k)
  exact (congrArg exp k).symm.trans ((exp_conj_diagonal u w).trans (congrArg (P * diagonal · * P') (funext hWMem))) ▸ exp_ad_mem_expMonoid h

end PureShimura2.HasPairedFlagTransfer.K
