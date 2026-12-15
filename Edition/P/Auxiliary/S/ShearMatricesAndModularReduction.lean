/- Reading edition
Proves a CAT(0) scaling inequality for pairings and distances, computes ratios for
unipotent shear matrices, injectivity of residue points, and identifies generic fibres
modulo p with interpolated residue points.
-/

module

public import P.Auxiliary.G.GluedFiberChartPropertiesPart2
public import P.Analytic.N.NineModuleAggregateImport

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.ClassWordReduction

theorem gram_and_dist_of_near_multiple {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {h u z : X} {k : ℕ} (hk : 0 < k) {r e δ : ℝ}
    (hh : MetricCone.norm2 h ≤ k * r) (hz : MetricCone.norm2 z = r) (pairing2 : k * r ^ 2 - e ≤ MetricCone.pairing2 h z) (controlled_approx_of_same_point : dist u h ≤ δ) :
    k * r ^ 2 - e - δ * r ≤ MetricCone.pairing2 u z ∧ dist ((k : ℝ≥0)⁻¹ • u) z ≤ δ / k + √(2 * e / k) := by
  have hr : 0 ≤ r := hz ▸ MetricCone.normOf_nonneg z
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have cc : (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = 1 / k := by simp
  have hInnerSubLe := MetricCone.abs_inner_sub_le_norm_mul_dist z h u
  rw [hz, MetricCone.inner_comm z h, MetricCone.inner_comm z u] at hInnerSubLe
  have hd : dist h u ≤ δ := by rwa [dist_comm]
  refine ⟨by nlinarith [(abs_le.1 hInnerSubLe).2, mul_le_mul_of_nonneg_left hd hr], ?_⟩
  have d1 : dist ((k : ℝ≥0)⁻¹ • u) ((k : ℝ≥0)⁻¹ • h) ≤ δ / k := by
    rw [MetricCone.dist_smul_smul, cc]
    calc 1 / (k : ℝ) * dist u h = dist u h / k := by ring
      _ ≤ δ / k := by gcongr
  have d2 : dist ((k : ℝ≥0)⁻¹ • h) z ^ 2 ≤ 2 * e / k := by
    have abs_pairing_le_one_of_orthogonal := MetricCone.inner_smul_smul (k : ℝ≥0)⁻¹ 1 h z
    rw [one_smul, NNReal.coe_one, mul_one] at abs_pairing_le_one_of_orthogonal
    rw [MetricCone.dist_sq_eq_norm_sq_sub_inner, MetricCone.normOf_smul, abs_pairing_le_one_of_orthogonal, hz, cc]
    have a0 : 0 ≤ 1 / (k : ℝ) * MetricCone.norm2 h := mul_nonneg (by positivity) (MetricCone.normOf_nonneg h)
    have a1 : 1 / (k : ℝ) * MetricCone.norm2 h ≤ r := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hk']
      linarith [mul_comm (k : ℝ) r]
    have a2 := pow_le_pow_left₀ a0 a1 2
    have a3 := mul_le_mul_of_nonneg_left pairing2 (show (0 : ℝ) ≤ 1 / k by positivity)
    have hDivExpand : 1 / (k : ℝ) * (k * r ^ 2 - e) = r ^ 2 - e / k := by field_simp
    linarith [show 2 * e / k = 2 * (e / k) by ring]
  have d3 : dist ((k : ℝ≥0)⁻¹ • h) z ≤ √(2 * e / k) :=
    (le_abs_self _).trans (Real.abs_le_sqrt d2)
  exact (dist_triangle _ ((k : ℝ≥0)⁻¹ • h) _).trans (add_le_add d1 d3)

abbrev branchSpace (N : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -N; 0, 1]

theorem node_linear_form_eq_sub_mul {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ} (D : LocalModels.Data2 M k) {v : Fin k} {N : ℤ}
    (hg : D.g v = intMatrixCast K (branchSpace N)) (s₁ s₂ : ℤ) : D.ratio_scalar_descends v (s₁, s₂) = (s₁ - N * s₂ : ℤ) := by
  rw [LocalModels.Data2.ratio_scalar_descends, hg]
  simp [intMatrixCast, branchSpace]
  ring

section Field
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n k : ℕ}

theorem reduce_prime_pow_int_cast (hn : 0 < n) (x : ℤ) : reduceModPrime (x : ZMod (p ^ n)) = (x : ZMod p) := by
  rw [reduceModPrime, ← ZMod.cast_eq_val, ZMod.cast_intCast (dvd_pow_self p hn.ne')]

omit [NeZero p] in
theorem residue_point_injective : Function.Injective (residueProjectivePoint (p := p)) := by
  intro a b h
  exact (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h)

theorem frame_norm_eq_of_nondegenerate {ζ : PrimePowerCombination W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : PrimePowerCombinationLaws ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    {E E' : σ → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω) (hRenamed : Uniform2 fun ω α => E' α ω) (a) :
    MetricCone.norm2 (ζ E a) = MetricCone.norm2 (ζ E' a) := by
  have h1 := h.gram E a a hE
  have h2 := h.gram E' a a hRenamed
  rw [← h2] at h1
  simp only [MetricCone.pairing2, dist_self] at h1
  have n1 : 0 ≤ MetricCone.norm2 (ζ E a) := dist_nonneg
  have hNormNonneg : 0 ≤ MetricCone.norm2 (ζ E' a) := dist_nonneg
  nlinarith [sq_nonneg (MetricCone.norm2 (ζ E a) - MetricCone.norm2 (ζ E' a)),
    sq_nonneg (MetricCone.norm2 (ζ E a) + MetricCone.norm2 (ζ E' a))]

omit [NeZero p] in
theorem generic_fiber_eq_eval_ratio (D : LocalModels.Data2 W.M k) {N : Fin k → ℤ} (hg : ∀ v, D.g v = intMatrixCast _ (branchSpace (N v)))
    (hN : Function.Injective fun v => (N v : ZMod p)) {s₁ s₂ : ℤ} (h₂ : (s₂ : ZMod p) ≠ 0) (off : D.IsAdapted (s₁, s₂)) :
    D.eval2 (s₁, s₂) = perfectFieldFiltration p (fun v => residueProjectivePoint (N v : ZMod p)) D.z (residueProjectivePoint ((s₁ : ZMod p) / s₂)) := by
  have hnd : Function.Injective fun v => residueProjectivePoint (p := p) (N v : ZMod p) := residue_point_injective.comp hN
  rw [← LocalModels.Data2.supportFiltration_eval_of_adapted D off, perfectFieldFiltration, PrimeCoordinates.supportFiberLimit_eq_filtration p _ _ _ D (fun v => residueProjectivePoint (N v : ZMod p))
    (fun w => by simp) (fun v => ?lin) (fun v => (hnd.extend_apply _ _ v).symm)]
  case lin =>
    rw [LocalModels.Data2.ratio_scalar_descends, hg]
    simp [intMatrixCast, branchSpace, residueProjectivePoint, LocalModels.point2]
  have hc : (s₂ : AlgebraicClosure (ZMod p)) ≠ 0 := by
    rw [← map_intCast (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))]
    exact (map_ne_zero _).2 h₂
  have key := LocalModels.support_genericFiber_reindex_translate D D (Function.Embedding.refl _) 0 (fun v => ⟨1, by simp⟩)
    (fun v => by simp [Filtration2.translate_zero]) (by simp) (LocalModels.point2 (residueProjectivePoint ((s₁ : ZMod p) / s₂))) _ hc
  simp only [Pi.zero_apply, Int.cast_zero, Finset.sum_const_zero, Filtration2.translate_zero] at key
  rw [← key]
  congr 1
  simp only [residueProjectivePoint, map_div₀, map_intCast]
  simp [LocalModels.point2, Prod.smul_mk, mul_div_cancel₀ _ hc]

end Field

theorem dist_reduced_fiber_eval_sq_le {A : ArithmeticModel} {k : ℕ} (E : ArithmeticModel.IntegralSupportData A k) {N : Fin k → ℤ} (hg : ∀ v, E.mappedLift v = branchSpace (N v))
    (P : Nat.Primes) {s₁ s₂ : ℤ} {b : ℝ}
    (hDistSq5 : ∀ E', E.IsReduction P E' → E'.IsAdapted (s₁, s₂) → dist (A.restrictValue P (E.eval2 (intPairToRat (s₁, s₂)))) (E'.eval2 (s₁, s₂)) ^ 2 ≤ b)
    (hN : Function.Injective fun v => (N v : ZMod P)) (h₂ : (s₂ : ZMod P) ≠ 0)
    (h₁ : ∀ v, ((s₁ - N v * s₂ : ℤ) : ZMod P) ≠ 0) :
    dist (A.restrictValue P (E.eval2 (intPairToRat (s₁, s₂)))) (perfectFieldFiltration (K := AlgebraicClosure (ZMod P)) P (fun v => residueProjectivePoint (N v : ZMod P))
      (fun v => A.restrictValue P (E.z v)) (residueProjectivePoint ((s₁ : ZMod P) / s₂))) ^ 2 ≤ b := by
  have hPairwiseNotDvd : Pairwise fun v w =>
      ¬((P : ℕ) : ℤ) ∣ E.mappedLift v 0 0 * E.mappedLift w 0 1 - E.mappedLift v 0 1 * E.mappedLift w 0 0 := by
    intro v w hvw hd
    apply hvw (hN _)
    rw [hg, hg] at hd
    simp [branchSpace] at hd
    show ((N v : ℤ) : ZMod P) = N w
    refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ?_
    rw [show N w - N v = -(-N w + N v) by ring]
    exact dvd_neg.2 hd
  obtain ⟨E', hRenamed⟩ := E.exists_reduction_of_distinct_rows_mod P hPairwiseNotDvd
  have hGEq9 : ∀ v, E'.g v = intMatrixCast _ (branchSpace (N v)) := fun v => by rw [hRenamed.1 v, hg]
  have off : E'.IsAdapted ((s₁ : algClosureZMod P), (s₂ : algClosureZMod P)) := by
    refine ⟨fun h0 => h₂ ?_, fun v => ?_⟩
    · have h' : algebraMap (ZMod P) (algClosureZMod P) (s₂ : ZMod P) = 0 := by
        rw [map_intCast]
        simpa using congrArg Prod.snd h0
      exact (map_eq_zero _).1 h'
    · rw [node_linear_form_eq_sub_mul E' (hGEq9 v)]
      rw [← map_intCast (algebraMap (ZMod P) (algClosureZMod P))]
      exact (map_ne_zero _).2 (h₁ v)
  have key := hDistSq5 E' hRenamed off
  rwa [generic_fiber_eq_eval_ratio (W := A.res P) E' hGEq9 hN h₂ off, show E'.z = _ from funext hRenamed.2.1] at key

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.ClassWordReduction
