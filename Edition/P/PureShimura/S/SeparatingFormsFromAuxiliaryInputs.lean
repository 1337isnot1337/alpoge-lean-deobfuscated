/- Reading edition
Combines domain automorphism properties, polynomial bases, projection bounds, height
bounds, grid nonvanishing and point stabilizer bounds to produce separating forms for a
given scheme.
-/

import P.PureShimura.L.LiouvilleAndDepthLowerBounds
import P.PureShimura.O.OrbitValueIndexSelection
import P.PureShimura.Z.ZeroEstimateDataAssembly
import P.PureShimura.L.LatticeActionImages

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.bigN
open Matrix Filter PureShimura2.L PureShimura2.H
open Module (finrank)

open Polynomial in
theorem combinedTensor (idealUnit : Siegel2.F.domainAutomorphismProperties) (red : AdaptedPolynomialBasis) (uniform_genus_bound_of_auxiliaries : UniformGenusBound) (smul_of_isIntegral : QuadraticProjectionBound) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (lo : Z.DuplicationModelHeightLowerBound) (hLocal41 : ThetaRatioExponentialBounds)
    (inducedMap : PerturbedGridNonvanishing) (uniform_point_stabilizer_bound : uniformPointStabilizerBound) (S : Scheme2) : SeparatingFormsExist2 S := fun D => by
  generalize S.C D = M
  obtain ⟨c, -⟩ := height_bound_of_offdiag D
  have b := (M.base 3 three_pos dvd_rfl).1
  obtain ⟨k, hk⟩ := eventually_exists_zero_estimate_data uniform_genus_bound_of_auxiliaries smul_of_isIntegral hFinMod cn lo hLocal41 uniform_point_stabilizer_bound c b
  obtain ⟨c₀, PP, c0, hReduce⟩ := red D
  obtain ⟨k₁, hk1Ge, h1⟩ := ((eventually_ge_atTop 1).and ((eventually_all_finset PP).2 fun P _ => hk P c₀ c0)).exists
  obtain ⟨c₁, h2⟩ := exists_indices_of_orbit_vanishing (D := D) inducedMap ((killingMatrix2 D.L ℤ).det.natAbs ^ 2)
  obtain ⟨e, he⟩ := exists_pow_bound_polynomial (((C (k : ℝ) + 1) * (C (M.r 3 : ℝ) * (X * X) + X) ^ k₁ + X) ^ c₁)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one] at he
  refine ⟨e, fun y F η V B hi ho o d => ?_⟩
  obtain ⟨γ, hγ, P, hP, r⟩ := hReduce y hi.1
  have g := FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence hγ
  obtain ⟨o', ws', md'⟩ := PrimeFiltrationFamily.translateWitt canonical_heights_holds3 lie_domain_transport_by_isomorphism2 g o
  have hOrder := ho.1
  have d0 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hBNonneg : (0 : ℝ) ≤ B := B.cast_nonneg
  obtain ⟨X₀, hX⟩ : ∃ X₀ : ℝ, X₀ = finrank ℚ F + η + B + 2 := ⟨_, rfl⟩
  have hX0GeTwo : 2 ≤ X₀ := by linarith
  have hMrNonneg : 0 ≤ (M.r 3 : ℝ) * (X₀ * X₀) := by positivity
  have r1 : (M.r 3 : ℝ) * (finrank ℚ F * η) ≤ M.r 3 * (X₀ * X₀) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) hOrder (by linarith)) (Nat.cast_nonneg _)
  obtain ⟨Y, hYSpec, hYBound⟩ := h1 P hP _ _ B (M.r 3 * (X₀ * X₀) + X₀) r o' (PrimeFiltrationFamily.projection_level_map_aut g d) (by linarith) (by linarith) (by
    rw [Z.Lattice5.ratioSum_congruence_invariant b hi.1 hγ]
    exact (Real.exp_le_exp.2 (by linarith)).trans (depth idealUnit hi ho))
  rw [md'] at hYBound
  have hPowGeTwo : 2 ≤ (M.r 3 * (X₀ * X₀) + X₀) ^ k₁ := le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
  have mono : ∀ j : ℕ, ((k + 1) * (M.r 3 * (X₀ * X₀) + X₀) ^ k₁ + j) ^ c₁ ≤ (finrank ℚ F + η + B + j + 2) ^ e := fun j => by
    have hjNonneg : (0 : ℝ) ≤ j := j.cast_nonneg
    refine le_trans ?_ (he _ (by linarith))
    have a1 : X₀ ≤ finrank ℚ F + η + B + j + 2 := by linarith
    have a2 : (j : ℝ) ≤ finrank ℚ F + η + B + j + 2 := by linarith
    generalize (finrank ℚ F + η + B + j + 2 : ℝ) = X₁ at a1 a2
    have a3 : 0 ≤ X₁ := by linarith
    gcongr
  generalize (M.r 3 * (X₀ * X₀) + X₀) ^ k₁ = Z at hYSpec hYBound hPowGeTwo mono
  have hKZNonneg : 0 ≤ k * Z := by positivity
  obtain ⟨I, hI⟩ := h2 _ _ _ _ _ ((k + 1) * Z) _ Y (by linarith) (by linarith) (one_le_pow₀ (Real.one_le_exp (by linarith)))
    ((Real.exp_nat_mul Z k).symm.trans_le (Real.exp_le_exp.2 (by linarith))) hYBound
  refine ⟨I, fun j Φ hΦ z => hI j Φ hΦ fun α N hInput n m => ?_⟩
  obtain ⟨x, x1, hxEq⟩ := ws'.ge ⟨hInput.hom.2 _ o'.1, m⟩
  replace hxEq : act2 γ x = realMatrix α *ᵥ act2 γ y := hxEq
  have hConjMem := (IsIntegralHom2.castMap2 (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence (inv_mem hγ))).mul (hInput.mul (IsIntegralHom2.castMap2 g))
  rw [one_mul, mul_one] at hConjMem
  have ex : W.reindexRat (castMap2 γ⁻¹ * (α * castMap2 γ)) y = x := by
    show realMatrix (castMap2 γ⁻¹ * (α * castMap2 γ)) *ᵥ y = x
    rw [ratMatrixToReal_mul, ratMatrixToReal_mul, ← mulVec_mulVec, ← mulVec_mulVec, PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast, PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast, ← hxEq, ← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel, PrimeFiltrationFamily.arithmeticAction_one_apply]
  have hZApplied := z _ _ hConjMem.hom hConjMem.down2 (((Real.log_le_iff_le_exp (Nat.cast_pos.2 hConjMem.down2.1)).2 n).trans (mono j)) (by rwa [ex])
  obtain ⟨s, -, hSepEq⟩ := (b.sep x x1.1 _ (PrimeFiltrationFamily.arithmetic_action_mem_domain g x1.1)).2 ⟨γ, hγ, rfl⟩
  rw [ex] at hZApplied
  rw [← hxEq, hSepEq]
  exact (eval_smul_homogeneous7 hΦ s (M.θ 3 x ∘ I)).trans (by rw [hZApplied, mul_zero])

end PureShimura2.GeometricPointStabilizers.bigN
