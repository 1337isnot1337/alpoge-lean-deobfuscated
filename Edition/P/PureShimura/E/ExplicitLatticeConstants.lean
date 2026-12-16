/- Reading edition
Provides explicit constants for lattice data in terms of a determinant of an integral
matrix and the dimension, verifying two auxiliary bounded constant statements for every
datum.
-/

import P.SpecialPoints.S.ScheduledMatrixGrowthBounds
import P.PureShimura.K.KillingFormGradingEigenvalueBounds
import P.PureShimura.U.UnipotenceAndSpanAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.GradingEigenBounds
open Matrix PureShimura2.L PureShimura2.LinearGroup.IntegralAdjointCasts PureShimuraBounds2.H.G
theorem det_based_constant_holds (D : Datum2) : latticeIndexConst D (((killingMatrix2 D.L ℤ).det.natAbs + 3) * D.n) := fun U V y N hUSpec hVSpec le id pf hPointInput => by
  obtain ⟨v, hVectorSpec⟩ := LinearGroup.exists_cell_projection hPointInput
  obtain ⟨M, w, hMatrixRepresentation⟩ := exists_cell_projection2 hVSpec
  have M0 : (M : ℝ) ≠ 0 := (LinearGroup.EffectiveHeightBounds4.projection_zero_of_neg_eigenvector hMatrixRepresentation).ne'
  have E : HasIntegralGrading D (project2 U) N (frameZeroSet v) := ⟨LinearGroup.EffectiveHeightBounds4.weight_polynomial_matrix_bound hVectorSpec, fun a _ m => LinearGroup.EffectiveHeightBounds4.two_pow_mono hVectorSpec a m, killing_nondegenerate_on_real_span hUSpec⟩
  have P0 : HasIntegralGrading D (project2 V) M (frameZeroSet w) := ⟨LinearGroup.EffectiveHeightBounds4.weight_polynomial_matrix_bound hMatrixRepresentation, fun a _ m => LinearGroup.EffectiveHeightBounds4.two_pow_mono hMatrixRepresentation a m, killing_nondegenerate_on_real_span hVSpec⟩
  have P : HasIntegralGrading D (project2 V) 1 ((M : ℝ)⁻¹ • frameZeroSet w) := ⟨fun a => by rw [smul_mulVec]; exact Submodule.smul_mem _ _ (P0.mem a),
    fun a z m => by rw [smul_mulVec, smul_dotProduct, P0.kernel_iff_of_simple_factors a z m, smul_eq_mul, inv_mul_cancel_left₀ M0, one_mul], P0.nd⟩
  have hTraceCastEq : ∀ S : SquareMatrix D.n ℤ, (frameZeroSet S * ((M : ℝ)⁻¹ • frameZeroSet w)).trace = ((M : ℚ)⁻¹ * (S * w).trace : ℚ) := fun S => by
    rw [mul_smul_comm, trace_smul, ← map_mul, smul_eq_mul, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_intCast]
    exact congrArg _ (LinearGroup.EffectiveHeightBounds4.int_to_real_trace _)
  generalize (M : ℝ)⁻¹ • frameZeroSet w = p at P hTraceCastEq
  replace id : ∀ x ∈ project2 U, ∀ z ∈ project2 V, ad D.L ℝ x *ᵥ z ∈ project2 V := bracket_mem_of_generators fun x a z b => cast_mem_realSpan (id x a z b)
  obtain ⟨G, hG⟩ : ∃ G : SquareMatrix D.n ℝ, ∀ a b, a ⬝ᵥ G *ᵥ b = (ad D.L ℝ (frameZeroSet v *ᵥ a) * ad D.L ℝ (frameZeroSet v *ᵥ b) * p).trace :=
    ⟨toBilin'.symm (((LinearMap.mul ℝ _).compl₁₂ (adLinear D.L ℝ ∘ₗ (frameZeroSet v).mulVecLin) (adLinear D.L ℝ ∘ₗ (frameZeroSet v).mulVecLin)).compr₂
      (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulRight ℝ p)), fun a b => by
        rw [← toBilin'_apply', LinearEquiv.apply_symm_apply]; rfl⟩
  have gi : ∀ i j, ∃ g : ℤ, (g : ℝ) = G i j := fun i j => by
    have s : ∀ i, ad D.L ℝ (frameZeroSet v *ᵥ Pi.single i 1) = frameZeroSet (ad D.L ℤ (v *ᵥ Pi.single i 1)) := fun i => by
      rw [cast_ad_int]
      exact congrArg _ (funext fun j => by simp [countable_algebraicClosure_rat, matrixCentralizer])
    have k := hG (Pi.single i 1) (Pi.single j 1)
    have c : p * (ad D.L ℝ (frameZeroSet v *ᵥ Pi.single i 1) * ad D.L ℝ (frameZeroSet v *ᵥ Pi.single j 1) * p) = _ * _ * p :=
      ext_iff_mulVec.2 fun a => by
        rw [← mulVec_mulVec a p, P.perm_apply_eq_of_fixes_torsion, one_smul]
        rw [← mulVec_mulVec, ← mulVec_mulVec]
        exact id _ (E.mem _) _ (id _ (E.mem _) _ (P.mem a))
    rw [s, s, ← map_mul] at c k
    rw [mulVec_single_one, single_one_dotProduct] at k
    exact (Siegel2.LatticeIndexProof.trace_isInteger_of_idempotent _ p _ c (hTraceCastEq _)).imp fun _ e => e.trans k.symm
  choose g hg using gi
  have hKillingCast : frameZeroSet (killingMatrix2 D.L ℤ) = killingMatrix2 D.L ℝ := rfl
  obtain ⟨t1, t2, hTraceRelation, hTraceBound⟩ := proj_mul_and_eigenvalue_bound_of_integral_grading hUSpec hVSpec le id pf (T := frameZeroSet ((killingMatrix2 D.L ℤ).adjugate * of g)) (d := (killingMatrix2 D.L ℤ).det)
    (LinearGroup.EffectiveHeightBounds4.projection_zero_of_neg_eigenvector hVectorSpec).ne' (((Int.castRingHom ℝ).map_det _).trans_ne (killing_det_ne_zero D.mem)) E P fun a b => by
      rw [mulVec_mulVec, ← hKillingCast, ← map_mul, ← mul_assoc, mul_adjugate, smul_mul_assoc, one_mul, map_zsmul,
        show frameZeroSet (of g) = G from Matrix.ext hg, smul_mulVec, dotProduct_smul, hG, zsmul_eq_mul]
  generalize (killingMatrix2 D.L ℤ).adjugate * of g = T, (killingMatrix2 D.L ℤ).det = d at t1 t2 hTraceRelation hTraceBound ⊢
  have hTwoLeNAddTwo : (2 : ℝ) ≤ N + 2 := le_add_of_nonneg_left N.cast_nonneg
  obtain ⟨N', k, S, n0, n1, -, hSSpec⟩ := Siegel2.LatticeIndexProof.exists_quasi_inverse_of_bounded_eigenvalues T ((N + 2) ^ (d.natAbs + 2)) (one_le_pow₀ (one_le_two.trans hTwoLeNAddTwo))
    fun z hz => by
      obtain ⟨x, x0, hx⟩ := (Siegel2.LatticeIndexProof.norm_charpoly_root_le _ z).1 hz
      obtain ⟨A, A', δ, e1, -, e2⟩ := exists_simultaneous_diagonalization4 (hodgeMetric_posDef2 (connectedComponentIn_subset _ _ hUSpec.1)) hTraceRelation
      have hReverseMulEqOne := mul_eq_one_comm.1 e1
      obtain ⟨i, hi⟩ := Function.ne_iff.1 (show Complex.ofRealHom.mapMatrix A' *ᵥ x ≠ 0 from fun e => x0 (by
        rw [← one_mulVec x, ← map_one Complex.ofRealHom.mapMatrix, ← e1, map_mul, ← mulVec_mulVec, e, mulVec_zero]))
      have hCoordinateEq := congrArg (fun x => (Complex.ofRealHom.mapMatrix A' *ᵥ x) i) hx
      simp only [show T.map (Int.castRingHom ℂ) = Complex.ofRealHom.mapMatrix (frameZeroSet T) from
        Matrix.ext fun i j => (Complex.ofReal_intCast _).symm] at hCoordinateEq
      rw [mulVec_mulVec, ← map_mul, e2, ← mul_assoc, ← mul_assoc, hReverseMulEqOne, one_mul, map_mul, ← mulVec_mulVec, mulVec_smul,
        RingHom.mapMatrix_apply _ (diagonal δ), diagonal_map (map_zero _), mulVec_diagonal] at hCoordinateEq
      rw [← mul_right_cancel₀ hi hCoordinateEq, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs, pow_add]
      refine (hTraceBound _ (A *ᵥ Pi.single i 1) (fun e => ?_) ?_).trans (mul_le_mul ?_ (by gcongr; linarith) (by positivity)
        (by positivity))
      · simpa [mulVec_mulVec, hReverseMulEqOne, -mulVec_single] using congrArg (A' *ᵥ ·) e
      · rw [e2, mulVec_mulVec, mul_assoc, hReverseMulEqOne, mul_one, ← mulVec_mulVec, ← mulVec_smul, diagonal_mulVec_single,
          ← Pi.single_smul, smul_eq_mul]
      · rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact (by exact_mod_cast Nat.lt_two_pow_self.le : _ ≤ (2 : ℝ) ^ d.natAbs).trans (by gcongr)
  have hPowKernelLe : ∀ k c, frameZeroSet T ^ k *ᵥ c = 0 → p *ᵥ c = 0 := fun k => by
    induction k with
    | zero => exact fun c e => by rw [← one_mulVec c, ← pow_zero (frameZeroSet T), e, mulVec_zero]
    | succ k ih => exact fun c e => t2 c (by rw [← t1, ← mulVec_mulVec, ih _ (by rw [mulVec_mulVec, ← pow_succ, e])])
  refine ⟨N', (Nat.cast_le (α := ℝ)).1 (n1.trans ?_), n0, fun a => ⟨(T * S) *ᵥ a, cast_mem_realSpan_iff.1 ?_, fun x m => ?_⟩⟩
  · rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_two, pow_mul, pow_succ' _ (d.natAbs + 2)]
    gcongr
  · rw [intMatrixToRat_mul, map_mul, ← t1, mul_assoc, ← mulVec_mulVec]
    exact P.mem _
  · have e := P.kernel_iff_of_simple_factors (countable_algebraicClosure_rat (matrixCentralizer (((N' : ℤ) • (1 : SquareMatrix D.n ℤ) - T * S) *ᵥ a))) _ (cast_mem_realSpan m)
    rw [hPowKernelLe k _ (by rw [intMatrixToRat_mul, mulVec_mulVec, ← map_pow, ← map_mul, hSSpec, map_zero, zero_mulVec]), zero_dotProduct, one_mul,
      PrimeFiltrationFamily.killing_pairing_rat_cast_real, sub_mulVec, smul_mulVec, one_mulVec] at e
    exact (congrArg (· ⬝ᵥ _) (funext fun i => by simp [matrixCentralizer])).trans (Rat.cast_eq_zero.1 e.symm)
end PureShimura2.H.GradingEigenBounds

namespace PureShimura2.FinitenessEstimates.encodedChartWitness
open Matrix Complex PureShimura2.Datum2 PureShimura2.H Filter Topology Metric PureShimuraBounds2.H PureShimuraBounds2.H.G
open MvPolynomial (eval)
open Siegel2.uniformHeightOrSubspace (Control RelChain IsWellSeparated hPrimeCase valuation_condition_algebraic_iff IsMaximalFiber IsHeightBounded3 complexify2 upperRay IsShortProduct IsSpanQuotient IsAffineModFour placeDividesInt entry_bound_mul bound_mono7 exists_stable_of_increasing_chain)
theorem gram_reduction {n c₀ : ℕ} (hc₀ : heightOrSubspaceConst n c₀) : let p := Fin n × Fin n
    dimensionConst n ((Fintype.card p + 1) * Fintype.card p + 1 + c₀ + Fintype.card p) := by
  classical
  intro p G _ y A K B hA hy hB hb
  let u : SquareMatrix n ℤ →+ (p → ℤ) := AddMonoidHom.mk' (fun z x => z x.1 x.2) fun _ _ => rfl
  let u' : (p → ℤ) →+ SquareMatrix n ℤ := AddMonoidHom.mk' (fun z => Matrix.of fun a b => z (a, b)) fun _ _ => rfl
  have hu : ∀ z, u' (u z) = z := fun _ => rfl
  have hy' : IsAffineModFour fun γ => u (y γ) := by
    intro γ
    obtain ⟨M, hM⟩ := hy γ
    refine ⟨u.comp (M.comp u'), fun δ => ?_⟩
    simp only [AddMonoidHom.comp_apply, hu, hM, map_add, map_nsmul]
  obtain ⟨w, hw, hs⟩ := Siegel2.uniformHeightOrSubspace.scaled_adjoint_product_nonneg Siegel2.uniformHeightOrSubspace.nonvanishing_short_word Siegel2.uniformHeightOrSubspace.exists_torsion_mul_eval_ne_zero G p _ A K hA hy'
  set ℓ := ((K + 1) ^ Fintype.card p + 1) ^ Fintype.card p with hℓ
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB' : 2 ≤ B ^ (ℓ + 1) := hB.trans (le_self_pow₀ hB1 (Nat.succ_ne_zero _))
  have h1 := fun s : Finset (Fin K) => (hc₀ _ hB').2 ((fun j => u (y (w j))) '' s) (by
    rintro _ ⟨j, _, rfl⟩ a
    have := hb _ _ (hw j) a.1 a.2
    rwa [Int.norm_eq_abs] at this)
  choose Δ h0 hle hΔ using h1
  refine ⟨∏ s ∈ Finset.univ.powersetCard (Fintype.card p), Δ s, Finset.prod_pos fun s _ => h0 s, ?_, ?_⟩
  · rw [Nat.cast_prod]
    refine le_trans (b := ∏ _s ∈ (Finset.univ : Finset (Fin K)).powersetCard (Fintype.card p), (B ^ (ℓ + 1)) ^ c₀)
      (by gcongr with s; exact hle s) ?_
    rw [Finset.prod_const, ← pow_mul, ← pow_mul, ← mul_assoc]
    refine pow_le_pow_right₀ hB1 (le_trans (Nat.mul_le_mul_left _ ?_) (Siegel2.uniformHeightOrSubspace.nested_power_bound K _ c₀))
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  intro l hl hN φ
  by_cases hF : ∀ γ, {j | φ (y (γ * w j)) = 0}.ncard ≤ Fintype.card p
  · exact Or.inr ⟨w, fun γ => (hF γ).trans (Nat.le_add_left _ _)⟩
  left
  obtain ⟨γ, hγ⟩ := not_forall.1 hF
  rw [Set.ncard_eq_toFinset_card'] at hγ
  obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq (not_le.1 hγ).le
  obtain ⟨M, hM⟩ := hy γ
  intro δ
  haveI := Fact.mk hl
  let ψ : (p → ℤ) →+ SquareMatrix n (ZMod l) := φ.comp ((AddMonoidHom.id _ + 4 • M).comp u')
  have hψ : ∀ ε, ψ (u (y ε)) = φ (y (γ * ε)) := fun ε => by
    rw [hM]
    rfl
  have h4 : ψ _ = 0 := (Submodule.span_le (p := LinearMap.ker ψ.toIntLinearMap)).2 (by
    rintro _ ⟨j, hj, rfl⟩
    exact (hψ _).trans (Set.mem_toFinset.1 (hsub hj) :)) (hΔ s (u (y (γ⁻¹ * δ))) (by rw [Set.image_image]; exact hs s hcard.ge _))
  rw [map_zsmul, hψ, mul_inv_cancel_left, natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod l)] at h4
  exact (smul_eq_zero.1 h4).resolve_left fun h => hN (((ZMod.natCast_eq_zero_iff _ _).1 h).trans
    (Finset.dvd_prod_of_mem _ (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩)))
theorem stabilizer_reduction (D : Datum2) : chartConst2 D (Module.finrank ℝ (SquareMatrix D.n ℝ) + 2 * (Fintype.card (Fin D.n) + 2)) := by
  have hmul : ∀ γ δ : D.level2 3, (γ * δ).1.1 = γ.1.1 * δ.1.1 := fun _ _ => rfl
  set N := Fintype.card (Fin D.n) with hN
  refine fun G _ σ σ' A y B hB hy hA hA' => ⟨?_, ?_⟩
  · have hB1 : 1 ≤ B := by linarith
    have hNB : (N : ℝ) ≤ B ^ N :=
      (by exact_mod_cast Nat.lt_two_pow_self.le : (N : ℝ) ≤ 2 ^ N).trans (pow_le_pow_left₀ zero_le_two hB N)
    have h1 : Control 1 (1 : SquareMatrix D.n ℤ) := fun i j => by
      rw [one_apply]
      split_ifs <;> simp
    have word : ∀ τ : G →* D.level2 3, TaggedSlotIndex τ A B → ∀ k γ, IsShortProduct A k γ →
        Control (B ^ ((N + 2) * k)) ((τ γ).1.1) ∧ Control (B ^ ((N + 2) * k)) ((τ γ)⁻¹.1.1) := by
      rintro τ hτ k _ ⟨L, hL, hListLength, rfl⟩
      suffices h : Control (B ^ ((N + 2) * L.length)) ((τ L.prod).1.1) ∧ Control (B ^ ((N + 2) * L.length)) ((τ L.prod)⁻¹.1.1) by
        have := pow_le_pow_right₀ hB1 (Nat.mul_le_mul_left (N + 2) hL)
        exact ⟨bound_mono7 h.1 this, bound_mono7 h.2 this⟩
      clear hL
      induction L with
      | nil =>
        rw [List.prod_nil, map_one, _root_.inv_one, List.length_nil, mul_zero, pow_zero]
        exact ⟨h1, h1⟩
      | cons δ L ih =>
        obtain ⟨h2, h3⟩ := ih fun x hx => hListLength x (List.mem_cons_of_mem _ hx)
        obtain ⟨h4, h5⟩ := hτ δ (hListLength δ List.mem_cons_self)
        have hProductStepBound : N * (B ^ 2 * B ^ ((N + 2) * L.length)) ≤ B ^ ((N + 2) * (L.length + 1)) :=
          (mul_le_mul_of_nonneg_right hNB (by positivity)).trans_eq (by ring)
        rw [List.prod_cons, map_mul, _root_.mul_inv_rev, hmul, hmul, List.length_cons]
        exact ⟨bound_mono7 (entry_bound_mul (bound_mono7 h4 (le_self_pow₀ hB1 two_ne_zero)) h2) hProductStepBound,
          bound_mono7 (entry_bound_mul h3 (bound_mono7 h5 (le_self_pow₀ hB1 two_ne_zero))) (by rwa [mul_comm _ (B ^ 2)])⟩
    intro k γ hγ
    obtain ⟨h2, h3⟩ := word σ hA k γ hγ
    obtain ⟨-, h4⟩ := word σ' hA' k γ hγ
    rw [← pow_mul]
    have h5 : B ^ ((N + 2) * k) ≤ B ^ ((Module.finrank ℝ (SquareMatrix D.n ℝ) + 2 * (N + 2)) * (k + 1)) :=
      pow_le_pow_right₀ hB1 (Nat.mul_le_mul (by omega) (by omega))
    refine ⟨bound_mono7 (entry_bound_mul (entry_bound_mul h2 hy) h4) ?_, fun _ e => Set.eq_of_mem_singleton e ▸ ⟨bound_mono7 h2 h5, bound_mono7 h3 h5⟩⟩
    calc (N : ℝ) * (N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k))
        ≤ B ^ N * (B ^ N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k)) := by gcongr
      _ = B ^ (2 * (N + 2) * k + 2 * N + 1) := by ring
      _ ≤ _ := pow_le_pow_right₀ hB1 (by nlinarith [Nat.zero_le (Module.finrank ℝ (SquareMatrix D.n ℝ) * (k + 1))])
  set o : G → SquareMatrix D.n ℤ := fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1 with ho
  have tmul : ∀ a b : SquareMatrix D.n ℤ, toReal2 (a * b) = toReal2 a * toReal2 b := fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  let U : ℕ → Submodule ℝ (SquareMatrix D.n ℝ) := fun k => Submodule.span ℝ (Set.range fun γ : {γ // IsShortProduct A k γ} => toReal2 (o γ))
  have hGeneratedMono : ∀ k m γ, k ≤ m → IsShortProduct A k γ → IsShortProduct A m γ := fun k m γ h ⟨L, h1, h2⟩ => ⟨L, h1.trans h, h2⟩
  obtain ⟨k, hk, hU⟩ := exists_stable_of_increasing_chain U fun k => Submodule.span_mono (by
    rintro _ ⟨γ, rfl⟩
    exact ⟨⟨γ.1, hGeneratedMono _ _ _ (Nat.le_succ k) γ.2⟩, rfl⟩)
  have hOrbitMul : ∀ a γ, toReal2 (o (a * γ)) = toReal2 ((σ a).1.1) * toReal2 (o γ) * toReal2 ((σ' a)⁻¹.1.1) := fun a γ => by
    simp only [ho, map_mul, _root_.mul_inv_rev, hmul, tmul, Matrix.mul_assoc]
  have hClosureImageMem : ∀ γ ∈ Submonoid.closure A, toReal2 (o γ) ∈ U k := fun γ hγ => by
    induction hγ using Submonoid.closure_induction_left with
    | one => exact Submodule.subset_span ⟨⟨1, [], Nat.zero_le _, by simp, rfl⟩, rfl⟩
    | mul_left a ha γ _ ih =>
      rw [hOrbitMul]
      refine Submodule.span_le (p := (U k).comap ((LinearMap.mulRight ℝ (toReal2 ((σ' a)⁻¹.1.1))).comp
        (LinearMap.mulLeft ℝ (toReal2 ((σ a).1.1))))) |>.2 ?_ ih
      rintro _ ⟨⟨_, L, h1, h2, rfl⟩, rfl⟩
      refine hU (Submodule.subset_span ⟨⟨a * L.prod, a :: L, by simpa using h1, ?_, List.prod_cons⟩, hOrbitMul _ _⟩)
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [ha, h2 x hx]
  obtain ⟨κ, a, -, hSpanEq, hli⟩ := exists_linearIndependent' ℝ fun γ : {γ // IsShortProduct A k γ} => toReal2 (o γ)
  have : Finite κ := hli.finite
  have : Fintype κ := Fintype.ofFinite κ
  have hc := hli.fintype_card_le_finrank
  let e := (Fintype.equivFin κ).symm
  refine ⟨_, fun i => (a (e i)).1, by omega, fun i => hGeneratedMono _ _ _ (by omega) (a (e i)).2, hli.comp e e.injective,
    fun γ hγ => ?_⟩
  refine Submodule.span_mono ?_ (hSpanEq.symm.le (hClosureImageMem γ hγ))
  rintro _ ⟨i, rfl⟩
  obtain ⟨i, rfl⟩ := e.surjective i
  exact ⟨_, ⟨i, rfl⟩, rfl⟩
end PureShimura2.FinitenessEstimates.encodedChartWitness
