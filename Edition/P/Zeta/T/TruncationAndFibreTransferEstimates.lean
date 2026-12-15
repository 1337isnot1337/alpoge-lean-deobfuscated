/- Reading edition
Combines truncation bounds, generic fibre comparisons, and independence estimates to
control approximation errors and Gram pairings for sums of stabilizer invariant
filtrations.
-/

module

public import P.Zeta.O.OppositeCellStability
public import P.Zeta.R.ReweightedShearedBoxFamily
public import P.Zeta.E.EndomorphismOrderSumBounds
public import P.Zeta.C.ChartFiberAverageEstimates
public import P.PrimeCoordinates.T.TowerInterpolationAndScaleEstimates
import P.ZeroEstimates.L.LinearFormJetHeightBounds
import P.ZeroEstimates.P.PathApproximationBoxSumsAndReductions
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.Auxiliary.B.BoxSumAndMonotoneReparametrization
import P.Auxiliary.F.FiltrationConstructionsAndMaps

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.NormEstimates

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ]

theorem truncate_eq_self_of_bounded {u : w.A.M.F} {R : ℕ} (hu : IsBoundedBy u (R : ℝ)) :
    u.truncate2 (R : ℝ≥0) = u := by
  obtain ⟨h1, h2⟩ := hu
  apply Filtration2.ext
  funext a
  rw [Filtration2.step_truncate]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    exact c1
  · rfl
  · symm
    apply h2
    push_cast at c2
    linarith

theorem isBoundedBy_smul_of_ne_zero {u : w.A.M.F} {R : ℝ} (hu : IsBoundedBy u R) {t : ℝ≥0} (ht : t ≠ 0) :
    IsBoundedBy (t • u) (t * R) := by
  have hScalarCondition : (0 : ℝ) < t := lt_of_le_of_ne t.2 (by exact_mod_cast ht.symm)
  obtain ⟨h1, h2⟩ := hu
  refine ⟨?_, fun a ha => ?_⟩
  · rw [Filtration2.smul_step_of_ne_zero ht, neg_div, mul_div_cancel_left₀ _ hScalarCondition.ne']
    exact h1
  · rw [Filtration2.smul_step_of_ne_zero ht]
    apply h2
    rw [gt_iff_lt, lt_div_iff₀ hScalarCondition, mul_comm]
    exact ha

theorem dist_truncate_le_twice_dist {u x : w.A.M.F} {R : ℕ} (hu : IsBoundedBy u (R : ℝ)) :
    dist x (x.truncate2 (R : ℝ≥0)) ≤ 2 * dist x u := by
  have h := (Filtration2.lipschitz_truncate (R : ℝ≥0)).dist_le_mul u x
  rw [truncate_eq_self_of_bounded hu] at h
  simp only [NNReal.coe_one, one_mul] at h
  linarith [dist_triangle x u (x.truncate2 (R : ℝ≥0)), dist_comm x u]

theorem dist_normalizeTrunc_le_dist_add_one (R : ℕ) (x : w.A.M.F) :
    dist x (LocalModels.normalizeTrunc R x) ≤ dist x (x.truncate2 (R : ℝ≥0)) + 1 := by
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  have hDistLeOne : dist (x.truncate2 (R : ℝ≥0)) (LocalModels.normalizeTrunc R x) ≤ 1 := by
    have h1 := Filtration2.dist_discretize_le (δ := 1) (θ := 0) one_pos (x.truncate2 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  linarith [dist_triangle x (x.truncate2 (R : ℝ≥0)) (LocalModels.normalizeTrunc R x)]

theorem dist_normalizeTrunc_le_one (y : StructuralData w Γ) {t : ℝ≥0} (ht : 1 ≤ t) {R : ℕ}
    (hy : HasUniformBoundedApproximation y ((R : ℝ) / t) (t : ℝ)⁻¹) (X : SampleDomain → Γ) (hX : Uniform2 X) :
    dist (t • y.Y X) (LocalModels.normalizeTrunc R (t • y.Y X)) ≤ 3 := by
  obtain ⟨u, hu, hd⟩ := hy X hX
  have hScalarCondition : t ≠ 0 := (lt_of_lt_of_le one_pos ht).ne'
  have hTCastPos : (0 : ℝ) < t := lt_of_lt_of_le one_pos (by exact_mod_cast ht)
  have hu' : IsBoundedBy (t • u) (R : ℝ) := by
    have := isBoundedBy_smul_of_ne_zero hu hScalarCondition
    rwa [mul_div_cancel₀ _ hTCastPos.ne'] at this
  have hd' : dist (t • y.Y X) (t • u) ≤ 1 := by
    rw [MetricCone.dist_smul_smul, dist_comm]
    calc (t : ℝ) * dist u (y.Y X) ≤ t * (t : ℝ)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hTCastPos.ne'
  have h1 := dist_truncate_le_twice_dist (x := t • y.Y X) hu'
  have h2 := dist_normalizeTrunc_le_dist_add_one R (t • y.Y X)
  linarith


open ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

theorem chartData_g_eq_of_shift_coordinates {w : ZeroEstimates.Setup2} {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (y : Fin k → w.A.M.F)
    (R : ℕ) (hy : ∀ v, LocalModels.IsIntegerStep (y v) R) (D : LocalModels.Data2 w.A.M k) (hD : ∀ u, D.g u = shear6 (ν u)) :
    (TransferCertificate.chartData hν y R hy).g = D.g := by
  funext u
  rw [hD u]
  simp only [TransferCertificate.chartData]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [TransferCertificate.chartMatrix, shear6, gradedDataOfIntegralMatrices]

theorem admissiblePoint_of_avoids_nodes {k : ℕ} {ν : Fin k → ℤ} {s : ℤ} (hs : ∀ u, s ≠ ν u) : TransferCertificate.admissiblePoint ν (s, 1) := by
  refine ⟨by simp, fun v => ?_⟩
  simpa [sub_eq_zero] using hs v

theorem dist_genericFiber_box_charts_le {w : ZeroEstimates.Setup2} {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {s : ℤ}
    (hs : ∀ u, s ≠ ν u) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {A : SampleDomain → Γ} {X : SampleDomain → Δ} (hAIdentity : Uniform2 (pair2 A X))
    (D₁ : LocalModels.Data2 w.A.M k) (hg : ∀ u, D₁.g u = shear6 (ν u)) {y y' : Fin k → w.A.M.F} {R R' : ℕ}
    (hy : ∀ v, LocalModels.IsIntegerStep (y v) R) (hy' : ∀ v, LocalModels.IsIntegerStep (y' v) R') (hA : ∀ v, Invariant2 A (y v))
    (hX : ∀ v, Invariant2 X (y' v)) :
    dist (D₁.supportFiltration.eval2 ((s : ℚ), 1)) ((TransferCertificate.chartData hν y R hy).supportFiltration.eval2 ((s : ℚ), 1) ⊞₂
        (TransferCertificate.chartData hν y' R' hy').supportFiltration.eval2 ((s : ℚ), 1)) ≤ 10 * k + ∑ u, dist (D₁.z u) (y u ⊞₂ y' u) := by
  have hs' : ∀ v, LocalModels.IsIntegerStep (y v ⊞₂ y' v) (R + R') := fun v => (hy v).box (hy' v)
  have h1 := TransferCertificate.dist_fiber_add_le hν (admissiblePoint_of_avoids_nodes hs) hAIdentity hy hy' hs' hA hX
  have h2 := LocalModels.dist_supportFiltration_eval_le D₁ (TransferCertificate.chartData hν (fun v => y v ⊞₂ y' v) (R + R') hs')
    (chartData_g_eq_of_shift_coordinates hν _ _ hs' D₁ hg).symm ((s : ℚ), 1) (by simp)
  have h3 : ∑ v, dist (D₁.z v) ((TransferCertificate.chartData hν (fun v => y v ⊞₂ y' v) (R + R') hs').z v) =
      ∑ u, dist (D₁.z u) (y u ⊞₂ y' u) := rfl
  push_cast at h1
  linarith [dist_triangle (D₁.supportFiltration.eval2 ((s : ℚ), 1))
    ((TransferCertificate.chartData hν (fun v => y v ⊞₂ y' v) (R + R') hs').supportFiltration.eval2 ((s : ℚ), 1))
    ((TransferCertificate.chartData hν y R hy).supportFiltration.eval2 ((s : ℚ), 1) ⊞₂ (TransferCertificate.chartData hν y' R' hy').supportFiltration.eval2 ((s : ℚ), 1))]

theorem dist_genericFiber_chart_le {w : ZeroEstimates.Setup2} {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (s : ℤ)
    (D : LocalModels.Data2 w.A.M k) (hg : ∀ u, D.g u = shear6 (ν u)) {y : Fin k → w.A.M.F} {R : ℕ}
    (hy : ∀ v, LocalModels.IsIntegerStep (y v) R) :
    dist (D.supportFiltration.eval2 ((s : ℚ), 1)) ((TransferCertificate.chartData hν y R hy).supportFiltration.eval2 ((s : ℚ), 1)) ≤ ∑ u, dist (D.z u) (y u) :=
  LocalModels.dist_supportFiltration_eval_le D (TransferCertificate.chartData hν y R hy) (chartData_g_eq_of_shift_coordinates hν _ _ hy D hg).symm ((s : ℚ), 1) (by simp)

theorem paired_family_eq_shift_add_partition {w : ZeroEstimates.Setup2} {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ]
    (e : PairDecomposition Pl Rest σ) {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] (J : ∀ α, StructuralData w (ZMod (Q α)))
    (u : ℤ) (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N) :
    (GradedFamilies2.reweightedShearedFamily e J u N).Y (pair2 B' Z) =
      (shearedFamily e J u).Y (fun o => liftAdd (B' o) (Z o)) ⊞₂ partitionValue w.A.toEquivariantModel B' := by
  simp [GradedFamilies2.reweightedShearedFamily, TransferCertificate.reweight, TransferCertificate.comap2]
  rfl


theorem dist_normalized_paired_family_le {w : ZeroEstimates.Setup2} {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ]
    (e : PairDecomposition Pl Rest σ) {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] (J : ∀ α, StructuralData w (ZMod (Q α)))
    (u : ℤ) {t : ℝ≥0} (ht : 1 ≤ t) {R : ℕ}
    (hR : TransferCertificate.HasUniformBoundedApproximation (GradedFamilies2.reweightedShearedFamily e J u N) ((R : ℝ) / t) (t : ℝ)⁻¹)
    (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N) (hNondegPair11 : Uniform2 (pair2 B' Z)) (c y y' : w.A.M.F) {ε δ δ' : ℝ}
    (hε : dist ((shearedFamily e J u).Y (fun o => liftAdd (B' o) (Z o)) ⊞₂ partitionValue w.A.toEquivariantModel B')
      (c ⊞₂ partitionValue w.A.toEquivariantModel B') ≤ ε) (hy : dist (t • c) y ≤ δ)
    (hy' : dist (t • partitionValue w.A.toEquivariantModel B') y' ≤ δ') :
    dist (LocalModels.normalizeTrunc R (t • (GradedFamilies2.reweightedShearedFamily e J u N).Y (pair2 B' Z))) (y ⊞₂ y') ≤ 3 + t * ε + δ + δ' := by
  have h1 := dist_normalizeTrunc_le_one (GradedFamilies2.reweightedShearedFamily e J u N) ht hR (pair2 B' Z) hNondegPair11
  rw [dist_comm] at h1
  have h2 : dist (t • (GradedFamilies2.reweightedShearedFamily e J u N).Y (pair2 B' Z)) (t • (c ⊞₂ partitionValue w.A.toEquivariantModel B')) ≤ t * ε := by
    rw [paired_family_eq_shift_add_partition, MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left hε (by positivity)
  have h3 : dist (t • (c ⊞₂ partitionValue w.A.toEquivariantModel B')) (y ⊞₂ y') ≤ δ + δ' := by
    rw [smul_box]
    exact (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add hy hy')
  linarith [dist_triangle (LocalModels.normalizeTrunc R (t • (GradedFamilies2.reweightedShearedFamily e J u N).Y (pair2 B' Z)))
    (t • (GradedFamilies2.reweightedShearedFamily e J u N).Y (pair2 B' Z)) (t • (c ⊞₂ partitionValue w.A.toEquivariantModel B')),
    dist_triangle (LocalModels.normalizeTrunc R (t • (GradedFamilies2.reweightedShearedFamily e J u N).Y (pair2 B' Z)))
    (t • (c ⊞₂ partitionValue w.A.toEquivariantModel B')) (y ⊞₂ y')]

section Approximation16


open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone


theorem gram_box_le_of_centered_indep {Γ Δ : Type} {Z : SampleDomain → Γ} {B : SampleDomain → Δ} (hI : Indep Z B) {a b c h F : w.A.M.F}
    (ha0 : a.mean2 = 0) (hc0 : c.mean2 = 0) (ha : Invariant2 Z a) (hc : Invariant2 Z c) (hb : Invariant2 B b) (hF : Invariant2 B F) {ε : ℝ}
    (hε : dist (h ⊞₂ F) (c ⊞₂ F) ≤ ε) : pairing2 (a ⊞₂ b) h ≤ pairing2 a c + norm2 (a ⊞₂ b) * ε := by
  have hN : InFixedPolar a := polar_of_mean_zero_of_dimensionProduct w.A.prod ha0
  have hcInFixedPolar : InFixedPolar c := polar_of_mean_zero_of_dimensionProduct w.A.prod hc0
  have hAddInFixedPolar : InFixedPolar (a ⊞₂ c) := polar_of_mean_zero_of_dimensionProduct w.A.prod (by rw [Filtration2.degree_box, ha0, hc0, add_zero])
  have h1 := inner_box_left_of_compatible (a ⊞₂ b) h F
  have h2 := abs_inner_sub_le_norm_mul_dist (a ⊞₂ b) (h ⊞₂ F) (c ⊞₂ F)
  have h3 := (indep_product_formulas (W := w.A.toEquivariantModel) hI hN hcInFixedPolar hAddInFixedPolar ha hc hb hF).2.1
  have h4 := inner_box_left_of_compatible F a b
  have h7 := gram_eq_zero_of_indep (W := w.A.toEquivariantModel) hI hN ha hF
  rw [inner_comm F a, inner_comm F b, inner_comm F (a ⊞₂ b), h7] at h4
  have h5 := mul_le_mul_of_nonneg_left hε (normOf_nonneg (a ⊞₂ b))
  have hAbsUpper := (abs_le.mp h2).2
  linarith

theorem gram_box_le_with_first_moment {Γ Δ : Type} {Z : SampleDomain → Γ} {B : SampleDomain → Δ} (hI : Indep Z B) {a b c h F : w.A.M.F}
    (hc0 : c.mean2 = 0) (ha : Invariant2 Z a.center2) (hc : Invariant2 Z c) (hb : Invariant2 B b) (hF : Invariant2 B F) {ε : ℝ}
    (hε : dist (h ⊞₂ F) (c ⊞₂ F) ≤ ε) :
    pairing2 (a ⊞₂ b) h ≤ pairing2 a c + norm2 (a.center2 ⊞₂ b) * ε + (norm2 h + norm2 c) * |a.mean2| := by
  have h0 := gram_box_le_of_centered_indep hI (Filtration2.degree_truncation (mass_sub_eq_one w.A) a) hc0 ha hc hb hF hε
  have hd : dist a.center2 a = |a.mean2| := PrimeCoordinates.LevelStepLifting.dist_centered_eq_abs_first_moment (mass_sub_eq_one w.A) a
  have hDistLeAbsMoment : dist (a ⊞₂ b) (a.center2 ⊞₂ b) ≤ |a.mean2| := by
    have := dist_box_eq_of_compatible a b a.center2 b
    rw [dist_self, add_zero, dist_comm a a.center2, hd] at this
    exact this
  have h1 := abs_inner_sub_le_norm_mul_dist h (a ⊞₂ b) (a.center2 ⊞₂ b)
  have h2 := abs_inner_sub_le_norm_mul_dist c a.center2 a
  rw [inner_comm h (a ⊞₂ b), inner_comm h (a.center2 ⊞₂ b)] at h1
  rw [inner_comm c a.center2, inner_comm c a, hd] at h2
  have h3 := mul_le_mul_of_nonneg_left hDistLeAbsMoment (normOf_nonneg h)
  have h4 := (abs_le.mp h1).2
  have h5 := (abs_le.mp h2).2
  linarith

theorem indep_swap_of_nondegenerate_pair {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {B : SampleDomain → Γ} {Z : SampleDomain → Δ} (h : Uniform2 (pair2 B Z)) :
    Indep Z B :=
  (Uniform2.linear_independent_of_cover h).symm


end Approximation16

end ZetaTheory.NormEstimates
