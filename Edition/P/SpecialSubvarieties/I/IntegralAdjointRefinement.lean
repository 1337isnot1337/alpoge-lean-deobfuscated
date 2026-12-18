/- Reading edition
Proves a vector annihilated by adjoint kernel conditions vanishes, and that integral
adjoint data admit a bounded replacement intertwining the adjoint actions of the two Lie
algebras.
-/

import P.SpecialSubvarieties.S.SymplecticGrowthComponentBounds
import P.SpecialSubvarieties.E.EmbeddingSizeMonotonicity
import P.Shimura.E.EquivarianceOfProjectiveEmbeddings

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace ShimuraComponentBounds.E
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3 PureShimuraBounds2.K PureShimuraBounds2.AlgebraicHeight MixedShimura3.ProjectiveVarieties2
open MixedShimura3.S hiding exists_symplectic_basis_of_nondegenerate2 ArithmeticCompatibleForms slotDegree_projZero
open PureShimuraBounds2 (A flagWeightsSatisfy MonotoneWithAckermannLowerBound hxPolar)
variable {s : Sc} {n m : ℕ} {D : ActionCompatibilityData n} {L' : LieLattice2 m} {α : Matrix (Fin m) (Fin n) ℚ} {β : Matrix (Fin n) (Fin m) ℚ} {y : Vec2 n ℝ}

theorem eq_zero_of_kernel_conditions (a : IntegralAdjoints D L' α β) (h : IsHodgeGenerator D y) {d : Vec2 n ℚ} (d0 : d ∈ G D ℚ 0) (q : α *ᵥ d = 0)
    (k : (jNumeratorPoly2 D ℚ - β * α)ᵀ *ᵥ killingMatrix2 D.L ℚ *ᵥ d = 0) : d = 0 := by
  have c : ∀ z ∈ G D ℚ 0, α *ᵥ z = 0 → splitting_map ℝ z ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ splitting_map ℝ d = 0 := fun z p q => by
    have := congrArg (dotProduct z) k
    rw [dotProduct_mulVec, vecMul_transpose, sub_mulVec, ← mulVec_mulVec, q, (proj_of_mem_grade_zero p).1, mulVec_zero, sub_zero] at this
    rw [← ratCastMatrix_killing, ratCastMatrix_mulVec_ratCastVec]
    simpa [dotProduct, MixedShimura3.splitting_map] using congrArg (Rat.cast : ℚ → ℝ) this
  exact funext fun i => Rat.cast_eq_zero.1 (congrFun (a.matrixCentralizer (d := splitting_map ℝ d) h (map_mem_grade (Rat.castHom ℝ) d0)
    ((ratCastMatrix_mulVec_ratCastVec α d).trans (funext fun i => by simp [q])) (c D.w (w0 (R := ℚ)) (a.annihilates_weight_vector (R := ℚ))) (c d d0 q)) i)
theorem exists_bounded_adjoint_compatible [u : BoxRow s D.L 0] [smallCols ℚ s D.w 0] [levelPowerOperator s m 0] [smallCols ℚ s α 0] [smallCols ℚ s β 20] (a : IntegralAdjoints D L' α β) (h : IsHodgeGenerator D y) :
    ∃ β', smallCols ℚ s β' 50 ∧ IntegralAdjoints D L' α β' ∧ ∀ x z, ad D.L ℚ (β' *ᵥ x) *ᵥ β' *ᵥ z = β' *ᵥ ad L' ℚ x *ᵥ z := by
  have := u.dim
  have matrixCentralizer := @eq_zero_of_kernel_conditions _ _ _ _ _ _ _ a h
  have hAlphaMulDiffZero : α * (jNumeratorPoly2 D ℚ - β * α) = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, a.inv, Matrix.one_mul]; exact sub_eq_zero.2 (a.alpha_mul_projZero (R := ℚ))
  have hLeftMulDiffEq : jNumeratorPoly2 D ℚ * (jNumeratorPoly2 D ℚ - β * α) = jNumeratorPoly2 D ℚ - β * α := by rw [mul_sub, ← Matrix.mul_assoc, a.exists_injective_family_of_distinct_fibers, projZero_idempotent]
  have hTransposeDiffIdempotent : (jNumeratorPoly2 D ℚ - β * α)ᵀ * (jNumeratorPoly2 D ℚ - β * α)ᵀ = (jNumeratorPoly2 D ℚ - β * α)ᵀ := by
    rw [← transpose_mul, sub_mul, hLeftMulDiffEq, Matrix.mul_assoc, hAlphaMulDiffZero, Matrix.mul_zero, sub_zero]
  have : smallCols ℚ s (jNumeratorPoly2 D ℚ - β * α) 24 := ⟨degreeBlock s _⟩
  generalize jNumeratorPoly2 D ℚ - β * α = Q at *
  have q0 : ∀ v, Q *ᵥ v ∈ G D ℚ 0 ∧ α *ᵥ Q *ᵥ v = 0 := fun v =>
    ⟨by rw [← hLeftMulDiffEq, ← mulVec_mulVec]; exact proj_zero_mul_vec_mem_grade_zero _, by rw [mulVec_mulVec, hAlphaMulDiffZero, zero_mulVec]⟩
  obtain ⟨N, _, hKillingMulEq, d⟩ : ∃ N, smallCols ℚ s N 30 ∧ Qᵀ * killingMatrix2 D.L ℚ * Q = Qᵀ * N ∧ ∀ v, Q *ᵥ v = 0 → v ⬝ᵥ N *ᵥ v = v ⬝ᵥ v :=
    ⟨Qᵀ * killingMatrix2 D.L ℚ * Q + (1 - Qᵀ), ⟨degreeBlock s _⟩, by linear_combination (norm := noncomm_ring) hTransposeDiffIdempotent * (1 - killingMatrix2 D.L ℚ * Q), fun v e => by
      simp [add_mulVec, sub_mulVec, ← mulVec_mulVec, e, dotProduct_mulVec v Qᵀ, vecMul_transpose]⟩
  replace d : N * N⁻¹ = 1 := mul_nonsing_inv _ (Ne.isUnit fun e => by
    obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 e
    refine v0 (dotProduct_self_eq_zero.1 ((d v (matrixCentralizer (q0 v).1 (q0 v).2 ?_)).symm.trans (by rw [e, dotProduct_zero])))
    rw [mulVec_mulVec, mulVec_mulVec, hKillingMulEq, ← mulVec_mulVec, e, mulVec_zero])
  have a' : IntegralAdjoints D L' α ((1 - Q * N⁻¹ * Qᵀ * killingMatrix2 D.L ℚ) * β) := ⟨by simp [← Matrix.mul_assoc, Matrix.mul_sub, hAlphaMulDiffZero, a.inv],
    by simp [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, hLeftMulDiffEq, a.exists_injective_family_of_distinct_fibers], a.ker, a.hom⟩
  refine ⟨_, ⟨degreeBlock s _⟩, a', fun x z => sub_eq_zero.1 (matrixCentralizer (sub_mem (ad_mem_grade_add (j := 0) (k := 0) (a'.beta_mulVec_mem_grade_zero x) (a'.beta_mulVec_mem_grade_zero z)) (a'.beta_mulVec_mem_grade_zero _)) ?_ ?_)⟩
  · rw [← ratCastMatrix_rat α, ← ratCastMatrix_rat (_ * β), mulVec_sub, a'.alpha_ad_mulVec2, a'.alpha_beta_mulVec, a'.alpha_beta_mulVec, a'.alpha_beta_mulVec, sub_self]
  rw [mulVec_sub, mulVec_sub, sub_eq_zero]
  refine .trans (dotProduct_eq _ 0 fun v => ?_) ?_
  · rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, ← neg_inj, ← killing_ad_mulVec_left, ad_mul_vec_antisymm, ← ratCastMatrix_rat (_ * β),
      (a.mul_vec_eq_zero_iff_central_grade_zero (q0 v).1).1 (q0 v).2 _ (a'.beta_mulVec_mem_grade_zero x)]
    simp
  · rw [← mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, show Qᵀ * killingMatrix2 D.L ℚ * (1 - Q * N⁻¹ * Qᵀ * killingMatrix2 D.L ℚ) = 0 by
      linear_combination (norm := noncomm_ring) -(hKillingMulEq * N⁻¹ + Qᵀ * d) * Qᵀ * killingMatrix2 D.L ℚ - hTransposeDiffIdempotent * killingMatrix2 D.L ℚ, zero_mulVec]

theorem cast_val_of_dvd (x : OptimalSubvarietyInputs) {F : ℕ → ℕ} (γ : MonotoneWithAckermannLowerBound F) : PeriodRepresentationOfChartBounds (hxPolar F) := by
  intro n D μ₀ h₀ g r B 𝔲 e f R ⟨scaleChain, hDataCondition, ⟨sd, _⟩, c1, c2, _⟩
  obtain ⟨y₀, v, t, h, hVectorSpec, ht, rfl⟩ := id h₀
  obtain ⟨s, b, l⟩ : ∃ s : Sc, s.R = R ∧ s.affineLineGrading 60 ≤ hxPolar F R := ⟨hcLe3 sd.1, rfl, aLeM γ (by omega) R⟩
  subst b
  obtain ⟨u, _⟩ := certificateBoxes (s := s) scaleChain le_rfl
  have := u.dim
  have : levelPowerOperator s B.D.n 0 := ⟨sd.2.1.1⟩
  have : smallCols ℚ s e.α 0 := partitionEntropy c1
  have : ∀ i, smallCols ℚ s (symplecticBlock e (Pi.single i 1)) 0 := fun i => partitionEntropy fun _ _ => c2 i _ _
  have hEntryBound : ∀ z, smallCols ℚ s z 56 → ∀ i j, PureShimuraBounds2.HeightAtMost2 (hxPolar F s.R) (symplecticBlock e z i j) := fun z _ i j => by
    have := den_num_le_of_flagWeights everyAtom.algebraic_height_properties (alg_bound_mono (flagWeightsSatisfy_of_poly s 60 (q := (∑ k, z k • symplecticBlock e (Pi.single k 1)) i j)) l)
    simp only [← map_smul, ← map_sum, ← pi_eq_sum_univ'] at this
    exact ⟨Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le this.2), this.1⟩
  have : smallCols ℚ s (e.α * e.αᵀ) 2 := ⟨degreeBlock s _⟩
  have : smallCols ℚ s (jNumeratorPoly2 D ℚ * (e.αᵀ * (e.α * e.αᵀ)⁻¹)) 20 := ⟨degreeBlock s _⟩
  obtain ⟨β, _, a, hm⟩ := exists_bounded_adjoint_compatible (s := s) (L' := B.D.L) (α := e.α) (β := jNumeratorPoly2 D ℚ * (e.αᵀ * (e.α * e.αᵀ)⁻¹)) ⟨by
    obtain ⟨c, hc⟩ := filteredWindow e
    rw [← Matrix.mul_assoc, invariant_under_grade_zero_projection fun _ => (alpha_eq_zero_iff_projected_ad_zero e).2, ← Matrix.mul_assoc]
    exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (PosDef.mul_conjTranspose_self _ fun p q o => by
      simpa [hc] using congrArg (· ᵥ* c) o).isUnit), by rw [← Matrix.mul_assoc, projZero_idempotent], fun _ => alpha_eq_zero_iff_projected_ad_zero e, fun z => (e.monoElt z).2.1⟩ h
  have k : ∀ y ∈ tailComplementSum D y₀, periodPoint D y v t ∈ hermitianDomain2 D (periodPoint D y₀ v t) ∧ (e.σ (periodPoint D y v t)).2 = hqMem3 ℝ e.α *ᵥ y := fun y q => by
    have m := (mem_hermitian_domain_iff_exists_period h hVectorSpec ht).2 ⟨y, q, v, hVectorSpec, t, ht, rfl⟩
    refine ⟨m, funext fun i => ofReal_injective (congrFun ((sigma_coordinates e m).2.1.trans (?_ : _ = permutationTags _)) i)⟩
    rw [mulVec_smul, ← a.alpha_mul_projZero (R := ℂ), ← mulVec_mulVec, (liftPair_coordinate_components (tailComplementSum.is_integral_saturated q) hVectorSpec ht).1, mulVec_sub, mulVec_smul, mulVec_smul, a.annihilates_weight_vector, complexify_mulVec2,
      ← map_rat_matrix ofRealHom]
    rw [smul_zero, sub_zero, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]; rfl
  obtain ⟨m, o'⟩ := k y₀ (mem_connectedComponentIn h)
  obtain ⟨y, q, o, -⟩ := a.jet_block_map_eq_top h ((connectedComponentIn_eq (o' ▸ (sigma_coordinates e m).1.2)).le (mem_connectedComponentIn B.D.mem))
  obtain ⟨μ, m, o⟩ : ∃ μ ∈ hermitianDomain2 D (periodPoint D y₀ v t), (e.σ μ).2 = B.D.y₀ := ⟨_, (k y q).1, (k y q).2.trans o⟩
  have monoElt := fun p q => (bracket_block_components e x h₀ p q).1.symm
  have scaleChain : ∀ {k} (M : Matrix (Fin n) (Fin k) ℚ) (c : Vec2 k ℚ), ∑ i, c i • symplecticBlock e (M *ᵥ Pi.single i 1) = symplecticBlock e (M *ᵥ c) := fun M c => by
    simp only [← map_smul, ← map_sum, ← mulVec_smul, ← mulVec_sum, ← pi_eq_sum_univ']
  have z0 : ∀ p, (jNumeratorPoly2 D ℚ - β * e.α) *ᵥ p ∈ G D ℚ 0 := fun p => by
    rw [sub_mulVec, ← mulVec_mulVec]; exact sub_mem (proj_zero_mul_vec_mem_grade_zero p) (a.beta_mulVec_mem_grade_zero _)
  have hProjectedCommute : ∀ p, ∀ q ∈ G D ℚ 0, symplecticBlock e ((jNumeratorPoly2 D ℚ - β * e.α) *ᵥ p) * symplecticBlock e q = symplecticBlock e q * symplecticBlock e ((jNumeratorPoly2 D ℚ - β * e.α) *ᵥ p) := fun p q o => by
    rw [← sub_eq_zero, monoElt, e.inj.2.2.2 _ (z0 p) (by
      rw [sub_mulVec, mulVec_sub, alpha_grade_zero_projection, mulVec_mulVec, ← Matrix.mul_assoc, a.inv, Matrix.one_mul, sub_self]) q o, map_zero]
  refine ⟨n, ⟨fun i => symplecticBlock e (β *ᵥ Pi.single i 1), fun i => symplecticBlock e ((jNumeratorPoly2 D ℚ - β * e.α) *ᵥ Pi.single i 1), realScaledPeriod μ, MixedShimura2.tau2 (e.σ μ).1,
    Fintype.linearIndependent_iff.2 fun c o => congrFun (?_ : c = 0), fun i j => ?_, fun _ => (rho_block_decomposition e x _).2.1, fun _ => (rho_block_decomposition e x _).2.1,
    fun _ => ⟨fun _ => hProjectedCommute _ _ (a.beta_mulVec_mem_grade_zero _), fun _ => hProjectedCommute _ _ (z0 _)⟩, (sigma_coordinates e m).1.1.2, (((x.G.f.hCoefficientNorm g).1 _ (sigma_coordinates e m).1.1.2).2.2.2.2 _).2 (matrix_ext_of_map_dual_eq fun φ => ?_)⟩,
    (le_of_add_le_left hDataCondition).trans ((s.up (i := 0)).trans l), (le_affineLineGrading_of_le s _ _).trans l, fun i => hEntryBound _ ⟨degreeBlock s _⟩, fun i => hEntryBound _ ⟨degreeBlock s _⟩⟩
  · rw [scaleChain] at o
    have := congrArg (e.α *ᵥ ·) (f (β *ᵥ c - slotDegree D ℚ (β *ᵥ c) • D.w) (sub_mem (S := Submodule ℚ _) (a.beta_mulVec_mem_grade_zero c) ((G D ℚ 0).smul_mem _ w0)) ?_)
    · simpa [mulVec_sub, mulVec_smul, annihilates_weight_vector e, a.inv] using this
    rintro p (q | q) <;> rw [ad_sub, ad_smul, sub_mulVec, smul_mulVec, show ad D.L ℚ D.w *ᵥ p = _ from q]
    · have i : _ ∈ G D ℚ 1 := sub_mem (ad_mem_grade_add (j := 0) (k := 1) (a.beta_mulVec_mem_grade_zero c) q) ((G D ℚ 1).smul_mem (slotDegree D ℚ (β *ᵥ c)) q)
      rw [Nat.cast_one, one_smul]
      refine e.inj.2.1 _ ((complex_rho_grade_one_blocks e x i).trans ?_) (alpha_eq_zero_of_positive_grade e i)
      rw [ratCastMatrix_rat, ← transformedAction e x h₀ _ (projections_of_mem_grade_one q).1, o]
      simpa using (smul_lie_block x 0 0 0 0 0).symm
    · rw [ad_mulVec_of_grade_two (normalizedDeviationSum h) _ q, smul_smul, mul_comm, Nat.cast_ofNat, sub_self]
  · rw [monoElt, hm, ← scaleChain]
    simp [ad, Pi.single_apply]
  · have p : ∀ {k} (c : Vec2 k ℝ) (M : Fin k → Siegel2.MatrixFamily g ℚ), (∑ i, c i • hqMem3 ℝ (M i)).map φ = ∑ i, (φ ∘ c) i • M i := fun c M =>
      (map_sum φ.mapMatrix _ _).trans (Finset.sum_congr rfl fun i _ => map_dual_smul_ratCast φ _ _)
    refine .trans ?_ (period_probe_eq_leading_block (e := e) x m φ).symm
    rw [Matrix.map_add _ φ.map_add, Finset.smul_sum]
    simp only [smul_smul]
    refine (congrArg₂ _ (p ((2 : ℝ) • B.D.y₀) _) (p _ _)).trans ?_
    rw [scaleChain, scaleChain, ← o, ← alpha_real_scaled_period e m, dual_comp_ratCast_mulVec, ← map_add, sub_mulVec, mulVec_mulVec, add_sub_cancel, (blocks_of_graded_projections e x _).1]
end ShimuraComponentBounds.E
