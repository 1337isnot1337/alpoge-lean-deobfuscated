/- Reading edition
Studies complete families of orthogonal projectors indexed by integers that respect a Lie
grading, proving idempotence, extensionality, invertible scaling operators and a
filtration criterion, and assembles derived bound statements.
-/

import P.PureShimura.P.PadicLevelBoundsAndTaggedLimits

set_option autoImplicit false
noncomputable section
namespace PureShimura2.baseMultiplicity
open Matrix Filter Topology PureShimura2.L PureShimura2.LinearGroup
variable {n m : ℕ} {L : LieLattice2 n}

section
variable {K : Type} [Field K] {T : Finset ℤ} {P : ℤ → SquareMatrix n K} (h : respectsWeights L T P)
include h
theorem respectsWeights.gradedProjector (k : ℤ) : P k * P k = P k := by
  by_cases u : k ∈ T
  · conv_rhs => rw [← mul_one (P k), ← h.sum, Finset.mul_sum, Finset.sum_eq_single_of_mem k u fun l _ o => h.kernel_iff_of_simple_factors k l o.symm]
  · rw [h.off k u, mul_zero]
theorem respectsWeights.left (c : ℤ → K) (k : ℤ) : P k * ∑ l ∈ T, c l • P l = c k • P k ∧ (∑ l ∈ T, c l • P l) * P k = c k • P k := by
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single k (fun l _ o => by rw [mul_smul_comm, h.kernel_iff_of_simple_factors k l o.symm, smul_zero])
    fun u => by rw [h.off k u, zero_mul], Finset.sum_eq_single k (fun l _ o => by rw [smul_mul_assoc, h.kernel_iff_of_simple_factors l k o, smul_zero])
    fun u => by rw [h.off k u, mul_zero], mul_smul_comm, smul_mul_assoc, h.gradedProjector]
  exact ⟨rfl, rfl⟩
theorem respectsWeights.ext {A B : SquareMatrix n K} (e : ∀ k l, P k * A * P l = P k * B * P l) : A = B := by
  rw [← mul_one A, ← one_mul A, ← mul_one B, ← one_mul B, ← h.sum]
  simp only [Finset.mul_sum, Finset.sum_mul, e]
theorem respectsWeights.idealUnit {t : K} (t0 : t ≠ 0) : (∑ l ∈ T, t ^ l • P l) * ∑ l ∈ T, t ^ (-l) • P l = 1 ∧ harm L (∑ l ∈ T, t ^ l • P l) := by
  refine ⟨?_, fun x => h.ext fun k l => ?_⟩
  · rw [Finset.sum_mul, ← h.sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [smul_mul_assoc, (h.left _ k).1, smul_smul, ← zpow_add₀ t0, add_neg_cancel, zpow_zero, one_smul]
  · rw [← mul_assoc, (h.left _ k).1, mul_assoc (P k), mul_assoc (ad L K _), (h.left _ l).2]
    conv_lhs => rw [← one_mulVec x, ← h.sum]
    simp only [sum_mulVec, smul_mulVec, ad_eq_ad_linear, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, smul_mul_assoc, mul_smul_comm,
      Finset.smul_sum, smul_smul, ← mul_assoc]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases o : k = j + l
    · rw [o, zpow_add₀ t0, mul_comm (t ^ j)]
    · rw [← ad_eq_ad_linear, h.monoElt j l k x o, smul_zero, smul_zero]
theorem respectsWeights.forall_filtration_iff_kernels {H : Set (SquareMatrix n K)} : (∀ g ∈ H, Filtration2 P g) ↔ ∀ k, PreservesSubmodule H (⨅ l < k, LinearMap.ker (P l).mulVecLin) := by
  simp only [PreservesSubmodule, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply]
  refine ⟨fun f k g u w a l b => ?_, fun f g u k l b => ext_iff_mulVec.2 fun x => ?_⟩
  · rw [← one_mulVec w, ← h.sum, sum_mulVec, mulVec_sum, mulVec_sum]
    refine Finset.sum_eq_zero fun j _ => (lt_or_ge j k).elim (fun o => by rw [a j o, mulVec_zero, mulVec_zero]) fun o => ?_
    rw [mulVec_mulVec, mulVec_mulVec, f g u j l (b.trans_le o), zero_mulVec]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact f k g u _ (fun j o => by rw [mulVec_mulVec, h.kernel_iff_of_simple_factors j k o.ne, zero_mulVec]) l b
end

theorem congruenceStatement_holds : boundedImpliesNonnegWeights := fun S rowSchedule D ℓ p y m s T P h f x w k hk => by
  obtain ⟨c, hc⟩ := ((eventually_all_finset (insert k T)).2 fun l _ => exists_eq_one_add (P l)).exists
  obtain ⟨B, b⟩ := rowSchedule D ℓ y m s (c + c)
  obtain ⟨r, A, -, hjSpec, j, -⟩ := exists_common_denominator_vec x x
  have hEllNeZero : (ℓ : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 p.out.ne_zero
  have z : (r : ℚ_[ℓ]) • (fun i => (x i : ℚ_[ℓ])) = fun i => (A i : ℚ_[ℓ]) := funext fun k => by
    simpa [matrixCentralizer] using congrArg (Rat.cast : ℚ → ℚ_[ℓ]) (congrFun j k).symm
  refine (smul_eq_zero.1 ((mulVec_smul _ _ _).symm.trans ?_)).resolve_left (Nat.cast_ne_zero.2 hjSpec.ne' : (r : ℚ_[ℓ]) ≠ 0)
  rw [z]
  refine norm_le_zero_iff.1 (ge_of_tendsto' (by simpa using (tendsto_prime_zpow_neg_atTop (ℓ := ℓ)).mul_const ((ℓ : ℝ) ^ (c : ℤ) * B)) fun t : ℕ => ?_)
  obtain ⟨a1, a2⟩ := h.idealUnit (zpow_ne_zero (t : ℤ) hEllNeZero)
  have := ((hc k (Finset.mem_insert_self _ _)).mul_vec_eq_of_cm_fixed_torsion _).trans (mul_le_mul_of_nonneg_left (b _ ⟨IsUnit.of_mul_eq_one _ a1, a2⟩ (fun g u d => by
    rw [inv_eq_right_inv a1, ← add_sub_cancel 1 g, mul_add, add_mul, mul_one, a1, Finset.mul_sum, Finset.sum_mul]
    refine EntrywiseNormBound2.add (padicCast_one (ℓ := ℓ) ▸ intMatrix_level_zero 1) (EntrywiseNormBound2.finset_sum20 fun i hiMem => ?_)
    rw [Finset.sum_mul]
    refine EntrywiseNormBound2.finset_sum20 fun l l1 => ?_
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, ← _root_.zpow_mul, ← _root_.zpow_mul, ← zpow_add₀ hEllNeZero]
    rcases lt_or_ge l i with o | o
    · rw [mul_sub, sub_mul, f g u i l o, mul_one, h.kernel_iff_of_simple_factors l i o.ne, sub_zero, smul_zero]
      exact fun _ _ => norm_zero.trans_le (by positivity)
    · refine ((((hc l (Finset.mem_insert_of_mem l1)).mul d).mul (hc i (Finset.mem_insert_of_mem hiMem))).smul _).mono ?_
      have := mul_nonneg (Int.natCast_nonneg t) (sub_nonneg.2 o)
      push_cast
      linarith) A (j ▸ Submodule.smul_mem _ _ w)) (by positivity))
  rw [mulVec_mulVec, (h.left _ k).1, smul_mulVec, norm_smul, ← _root_.zpow_mul, Padic.norm_p_zpow, neg_neg] at this
  rw [le_inv_mul_iff₀ (pow_pos (one_pos.trans one_lt_prime_cast3) t), ← zpow_natCast, ← zpow_natCast]
  exact (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_lt_prime_cast3.le (by nlinarith [Int.natCast_nonneg t])) (norm_nonneg _)).trans this
theorem mainReduction_holds2 : congruenceWeightsFromInputs := fun memRootsMap bpLemma reduceInteger auxLemma S graphSubgroup p0 D ℓ _ y m j e s T P h f => by
  classical
  obtain ⟨F, θ, f1, f2, hScaleLe, hF2, hF3⟩ := memRootsMap ℓ j e (insert 0 ((T ×ˢ Finset.univ).image fun q : _ × _ × _ => P q.1 q.2.1 q.2.2))
  obtain ⟨D₁, ι, Ω, b⟩ := bpLemma D F f1 (hF2.natDegree_pos.trans_le Polynomial.natDegree_map_le) f2
  obtain ⟨P₁, h1, h2, h3⟩ := reduceInteger ℓ j D D₁ F ι Ω θ T P b hScaleLe hF2 h fun k x z => hF3 _ (by
    by_cases u : k ∈ T
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mk_mem_product u (Finset.mem_univ (x, z))))
    · rw [h.off k u]; exact Finset.mem_insert_self _ _)
  obtain ⟨g1, g2, -⟩ := graphSubgroup D ℓ y m
  obtain ⟨s', d⟩ := g2 _ (integerLogHeight (ℓ := ℓ) 2)
  have m' := admissible_minimal_subspace (b.hom.2 y m)
  have k : D.partner y ≤ (D₁.partner (realMatrix (queryKey ι) *ᵥ y)).comap (queryKey ι).mulVecLin := FiniteCoords.partner_le_of_admissible ⟨m, fun x u z w => Submodule.mem_comap.2
    ((congrArg (· ∈ D₁.partner _) ((mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ z) (b.hom.1 x)).trans (mulVec_mulVec _ _ _).symm))).mpr
      (m'.2.1 _ u _ w)), mem_real_span_iff_rho_add_central.2 fun φ => Submodule.mem_comap.2 ((congrArg (· ∈ D₁.partner _) (functional_comp_realMatrix_mulVec φ _ y)).mp (mem_real_span_iff_rho_add_central.1 m'.2.2 φ))⟩
  refine h2 _ fun x w => p0 D₁ ℓ _ m'.1 (s ∪ s') T P₁ h1 (fun g₁ ⟨σ, v, a, v1, v2⟩ => ?_) x (Submodule.map_le_iff_le_comap.2 k w)
  · obtain ⟨u, u1, hUSpec⟩ := d σ fun z w => a z (Finset.mem_union_right _ w)
    obtain ⟨g, l, -⟩ := (g1 σ u u1).1
    have c := auxLemma D D₁ _ _ F ι Ω σ y u v b u1 v1
    exact h3 g g₁ (limit_mul_eq_of_congr l v2 fun N q => (c N q).1) (limit_mul_eq_of_congr v2 v2 fun N q => (c N q).2)
      (f g ⟨σ, u, fun z w => a z (Finset.mem_union_left _ w), u1, l⟩ (taggedLimit_sub_one_bound l hUSpec))

end PureShimura2.baseMultiplicity
