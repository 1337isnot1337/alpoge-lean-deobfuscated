/- Reading edition
Develops real and complexified automorphisms of a symmetric domain, including
transitivity, conjugation of exponentials, integer automorphisms giving real ones, and
invariance of a normalized coordinate sum under congruence subgroups.
-/

import P.PureShimura.T.ThetaHeightBoundStatementInterfaces
import P.PureShimura.C.CuspShiftMovedPoints
import P.PureShimura.G.GramFactorContinuityAndBounds
import P.PureShimura.B.BoundedDomainChartGrowth
import P.PureShimura.H.HolomorphicSliceMapNearIdentity
import P.PureShimura.C.ComplexStructureProjectors
import P.PureShimura.D.DomainCayleySurjectivity
import P.PureShimura.C.CayleyParametrizationOfDomain
import P.PureShimura.R.RationalSubspaceRealSpans

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Z.Lattice5
open Matrix Complex Filter Topology Metric PureShimura2.L
open PureShimura2.N (isAutomorphismMatrix movesTo)
open PureShimura2.EntrywiseAnalyticAt (hasFamilySizeWithAdvice blockMinGram)
open NormedSpace (exp)
variable {D : Datum2} {g g' : SquareMatrix D.n ℝ} {y : Vec2 D.n ℝ}

theorem hbMem : N.AdaptedValuationEstimates := N.HolomorphicSliceChart.relfinrank_bounds_of_orbit_card bounded_frobenius_prime_holds domain_automorphism_properties3
theorem map_ofReal_mul8 (g g' : SquareMatrix D.n ℝ) : (g * g').map ofReal = g.map ofReal * g'.map ofReal := Matrix.map_mul (f := ofRealHom)
theorem map_ofReal_mul_eq_one2 (e : g * g' = 1) : g.map ofReal * g'.map ofReal = 1 := by
  rw [← map_ofReal_mul8, e]; exact Matrix.map_one _ ofReal_zero ofReal_one
theorem map_ofReal (a : isAutomorphismMatrix D g) : isAutomorphismMatrix D (g.map ofReal) := by
  refine ⟨isUnit_det_of_right_inverse (map_ofReal_mul_eq_one2 (mul_nonsing_inv g a.1)), fun x => ?_⟩
  have h1 : ∀ v, g.map ofReal * ad D.L ℂ (permutationTags v) = ad D.L ℂ (g.map ofReal *ᵥ permutationTags v) * g.map ofReal := fun v => by
    rw [← complexify_mulVec2, ad_complexify, ad_complexify, ← map_ofReal_mul8, ← map_ofReal_mul8, a.2]
  rw [show x = permutationTags (fun i => (x i).re) + I • permutationTags fun i => (x i).im from funext fun i => by simp [permutationTags, mul_comm I]]
  simp only [mulVec_add, mulVec_smul, ad_add, ad_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1]
theorem movesTo_map_ofReal (a : hasFamilySizeWithAdvice D g) (hy : y ∈ D.X) : movesTo D (g.map ofReal) y (g *ᵥ y) :=
  ⟨a.2 y hy, by rw [complexify_mulVec2, sub_self, mulVec_zero]⟩
theorem familySize_mul (h : hasFamilySizeWithAdvice D g) (h' : hasFamilySizeWithAdvice D g') : hasFamilySizeWithAdvice D (g * g') :=
  ⟨N.ComplexStructureProjections.mul_mem12 h.1 h'.1, fun y hy => mulVec_mulVec y g g' ▸ h.2 _ (h'.2 y hy)⟩
theorem exists_inverse_pair_moving_base (hy : y ∈ D.X) : ∃ g g', hasFamilySizeWithAdvice D g ∧ hasFamilySizeWithAdvice D g' ∧ g * g' = 1 ∧ g *ᵥ D.y₀ = y := by
  obtain ⟨Y, -, -, e⟩ := (cayley_param_bijection _ D.L _ D.mem).2.2.2.2.2.1 y hy
  exact ⟨_, _, exp_ad_preserves_domain D Y, exp_ad_preserves_domain D (-Y), by rw [ad_neg]; exact exp_mul_exp_neg _, e.symm⟩
theorem realAut_of_intAut {γ : IntGL D.n} (h : IsAut2 D.L D.y₀ γ) : hasFamilySizeWithAdvice D (hgZero2 ℝ γ) :=
  ⟨⟨isUnit_det_of_right_inverse (cast_integral_matrix_inv_products γ).1, cast_matrix_intertwines_ad h⟩, fun y hy => h.2.subset ⟨y, hy, rfl⟩⟩
theorem realAut_inv_of_intAut {γ : IntGL D.n} (h : IsAut2 D.L D.y₀ γ) : hasFamilySizeWithAdvice D (hgZero2 ℝ γ⁻¹) :=
  inv_eq_right_inv (cast_integral_matrix_inv_products (R := ℝ) γ).1 ▸ EntrywiseAnalyticAt.P.inv_of_admissible (realAut_of_intAut h)
theorem exp_conj_eq {G G' : SquareMatrix D.n ℂ} (a : isAutomorphismMatrix D G) (e : G * G' = 1) (Z : Vec2 D.n ℂ) : D.e2 (G *ᵥ Z) = G * (D.e2 Z * G') := by
  have e' := mul_eq_one_comm.1 e
  rw [Datum2.e2, Datum2.e2, harm.ad_mulVec_eq_conj a.2 e]
  simp only [sq, mul_add, add_mul, one_mul, e, mul_smul_comm, smul_mul_assoc, mul_assoc]
  rw [← mul_assoc G' G, e', one_mul]
theorem abs_mulVec_le {n : ℕ} {M : SquareMatrix n ℝ} {K : ℝ} (h : ∀ i j, |M i j| ≤ K) (v : Vec2 n ℝ) (i : Fin n) : |(M *ᵥ v) i| ≤ n * (K * ‖v‖) := by
  have := Finset.sum_le_card_nsmul Finset.univ (fun k => |M i k * v k|) (K * ‖v‖) fun k _ => by
    rw [abs_mul]
    exact mul_le_mul (h i k) (norm_le_pi_norm v k) (abs_nonneg _) ((abs_nonneg _).trans (h i k))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  exact (Finset.abs_sum_le_sum_abs (fun k => M i k * v k) Finset.univ).trans this
theorem ratioSum_congruence_invariant {κ : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {M : ℕ} (hb : D.Base M θ 𝒯) (hy : y ∈ D.X)
    {γ : IntGL D.n} (h : γ ∈ D.level2 M) : H.thetaMonomialSum D θ 𝒯 (act2 γ y) = H.thetaMonomialSum D θ 𝒯 y := by
  obtain ⟨s, s0, e⟩ := (hb.sep y hy _ (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.arithmeticAction_mem_of_terms (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence h) hy)).2 ⟨γ, h, rfl⟩
  simp only [H.thetaMonomialSum, e, Pi.smul_apply, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.2 s0)]

end PureShimura2.Z.Lattice5
