/- Reading edition
Defines sharp displacement witnesses for families over finitely many projective points and
derives inner product bounds from local pairing slopes, norms and distances, with separate
cases for scaling factors above and below one.
-/

module

public import P.PrimeCoordinates.E.EqualNormOppositeFamilies

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectivePoints
open MetricCone CompleteCATZeroSpace LocalModels
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
variable {N : Finset (OnePoint K)} {x y z₀ : OnePoint K → TriBits M} {d m : ℝ} {φ w η : FrobeniusProjectiveFiltration p M}

theorem gram_le_localPairing_sub {s : OnePoint K} {z z' : TriBits M} {ξ : FrobeniusProjectiveFiltration p M}
    (h : dist z z' ^ 2 + norm2 ξ ^ 2 ≤ 2 * (ProjectiveFiltration.localPairing s z' ξ - ProjectiveFiltration.localPairing s z ξ)) (η : FrobeniusProjectiveFiltration p M) :
    pairing2 ξ η ≤ ProjectiveFiltration.localPairing s z' η - ProjectiveFiltration.localPairing s z η := by
  have e : √(dist z z' ^ 2 + norm2 ξ ^ 2 - 2 * (ProjectiveFiltration.localPairing s z' ξ - ProjectiveFiltration.localPairing s z ξ)) = 0 :=
    Real.sqrt_eq_zero'.2 (by linarith)
  simpa [e] using ProjectiveFiltration.local_pairing_diff_lower_bound2 ξ η s z z'

theorem score_nonpos_of_limit_norm_zero (h₀ : norm2 (projectiveLimit p N z₀) = 0) (hη : η.HasFiniteDegree2) : ProjectiveFiltration.filtrationScore N z₀ η ≤ 0 := by
  have := MetricCone.abs_inner_le_norm_mul_norm η (projectiveLimit p N z₀)
  rw [h₀, mul_zero] at this
  linarith [(projective_limit_condition p N z₀).le η hη, le_abs_self (pairing2 η (projectiveLimit p N z₀))]

theorem score_sub_eq_sum_localPairing_sub (N : Finset (OnePoint K)) (x y : OnePoint K → TriBits M) (η : FrobeniusProjectiveFiltration p M) :
    ProjectiveFiltration.filtrationScore N x η - ProjectiveFiltration.filtrationScore N y η = ∑ v ∈ N, (ProjectiveFiltration.localPairing v (x v) η - ProjectiveFiltration.localPairing v (y v) η) := by
  rw [ProjectiveFiltration.filtrationScore, ProjectiveFiltration.filtrationScore, Finset.sum_sub_distrib]
  ring

theorem sharp_localPairing_lower_bound (hw : SharpDegreeWitness N y m w) {v} (hWitness : v ∈ N) (z : TriBits M) :
    m ^ 2 - dist (y v) z * m ≤ ProjectiveFiltration.localPairing v z w := by
  have := ProjectiveFiltration.local_pairing_sub_le_dist_mul_norm w v (y v) z
  rw [hw.con v hWitness, hw.norm] at this
  linarith

theorem smul_gram_le_localPairing (hw : SharpDegreeWitness N y m w) {v} (hWitness : v ∈ N) (hn : norm2 (y v) = m) {θ : ℝ≥0}
    (hθ : θ ≤ 1) (η : FrobeniusProjectiveFiltration p M) : θ * pairing2 w η ≤ ProjectiveFiltration.localPairing v (θ • y v) η := by
  have hc := ProjectiveFiltration.local_pairing_concave w v 0 (y v) θ ⟨θ.coe_nonneg, hθ⟩
  simp only [MetricCone.geodesic_eq_smul_box _ _ ⟨θ.coe_nonneg, hθ⟩, MetricCone.smul_zero2, MetricCone.zero_box,
    Real.toNNReal_coe, ProjectiveFiltration.local_pairing_zero_left, hw.con v hWitness, mul_zero, zero_add] at hc
  have := gram_le_localPairing_sub (s := v) (z := 0) (z' := θ • y v) (ξ := θ • w) (by
    rw [dist_comm, show dist (θ • y v) 0 = θ * m from (MetricCone.normOf_smul θ (y v)).trans (by rw [hn]),
      MetricCone.normOf_smul, hw.norm,
      ProjectiveFiltration.local_pairing_smul_right, ProjectiveFiltration.local_pairing_smul_right, ProjectiveFiltration.local_pairing_zero_left]
    nlinarith [mul_le_mul_of_nonneg_left hc θ.2]) η
  rwa [MetricCone.inner_smul_left2, ProjectiveFiltration.local_pairing_zero_left, sub_zero] at this

structure SharpDisplacementWitness (N : Finset (OnePoint K)) (z₀ x : OnePoint K → TriBits M) (d : ℝ) (φ : FrobeniusProjectiveFiltration p M) :
    Prop where
  hNormZero : norm2 (projectiveLimit p N z₀) = 0
  eventually_low_gap_top : ∀ v ∈ N, dist (z₀ v) (x v) = d
  fin : φ.HasFiniteDegree2
  norm : norm2 φ = d
  deg : ProjectiveFiltration.filtrationScore N z₀ φ = 0
  slope : ∀ v ∈ N, ProjectiveFiltration.localPairing v (x v) φ - ProjectiveFiltration.localPairing v (z₀ v) φ = d ^ 2

theorem exists_sharpDisplacementWitness (hN : 0 < N.card) (h₀ : norm2 (projectiveLimit p N z₀) = 0)
    (hd : ∀ v ∈ N, dist (z₀ v) (x v) = d) (hS : norm2 (projectiveLimit p N x) = N.card * d) :
    ∃ φ : FrobeniusProjectiveFiltration p M, SharpDisplacementWitness N z₀ x d φ := by
  have hk : (0 : ℝ) < N.card := by exact_mod_cast hN
  have H := projective_limit_condition p N x
  set φ := ((N.card : ℝ≥0)⁻¹) • projectiveLimit p N x with hφ
  have hn : norm2 φ = d := by rw [hφ, MetricCone.normOf_smul, hS]; push_cast; field_simp
  have hx : ProjectiveFiltration.filtrationScore N x φ = N.card * d ^ 2 := by
    rw [hφ, ProjectiveFiltration.filtrationScore_smul, H.eq, hS]; push_cast; field_simp
  have hle : ∀ v ∈ N, ProjectiveFiltration.localPairing v (x v) φ - ProjectiveFiltration.localPairing v (z₀ v) φ ≤ d ^ 2 := fun v hWitness => by
    have := ProjectiveFiltration.local_pairing_sub_le_dist_mul_norm φ v (x v) (z₀ v)
    rwa [dist_comm, hd v hWitness, hn, ← sq] at this
  have e := score_sub_eq_sum_localPairing_sub N x z₀ φ
  have h0 := score_nonpos_of_limit_norm_zero h₀ (H.fin.smul ((N.card : ℝ≥0)⁻¹))
  have hs := Finset.sum_le_sum hle
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  refine ⟨φ, h₀, hd, H.fin.smul _, hn, by linarith, (Finset.sum_eq_sum_iff_of_le hle).1 ?_⟩
  rw [Finset.sum_const, nsmul_eq_mul]
  linarith

namespace SharpDisplacementWitness
variable (h : SharpDisplacementWitness N z₀ x d φ)
include h

theorem upperRay {v} (hWitness : v ∈ N) (η : FrobeniusProjectiveFiltration p M) :
    pairing2 φ η ≤ ProjectiveFiltration.localPairing v (x v) η - ProjectiveFiltration.localPairing v (z₀ v) η :=
  gram_le_localPairing_sub (by rw [h.eventually_low_gap_top v hWitness, h.norm, h.slope v hWitness]; linarith) η

private theorem displacement_eq_smul {z : OnePoint K → TriBits M} {θ : ℝ≥0} (hz : ∀ v ∈ N, dist (z v) (z₀ v) ≤ θ * d ∧
    θ * d ^ 2 ≤ ProjectiveFiltration.localPairing v (z v) φ - ProjectiveFiltration.localPairing v (z₀ v) φ) : projectiveLimit p N z = (N.card * θ) • φ := by
  have H := projective_limit_condition p N z
  have hn := MetricCone.normOf_nonneg (projectiveLimit p N z)
  have hk : (0 : ℝ) ≤ N.card * θ := by positivity
  have s1 := Finset.sum_le_sum fun v hWitness => (ProjectiveFiltration.local_pairing_sub_le_dist_mul_norm (projectiveLimit p N z) v (z v) (z₀ v)).trans
    (mul_le_mul_of_nonneg_right (hz v hWitness).1 hn)
  have s2 := Finset.sum_le_sum fun v hWitness => (hz v hWitness).2
  rw [Finset.sum_const, nsmul_eq_mul] at s1 s2
  have ha : norm2 (projectiveLimit p N z) ≤ N.card * θ * d := by
    nlinarith [H.eq, mul_nonneg hk (h.norm ▸ MetricCone.normOf_nonneg φ), score_sub_eq_sum_localPairing_sub N z z₀ (projectiveLimit p N z),
      score_nonpos_of_limit_norm_zero h.hNormZero H.fin]
  refine (H.eq_of_bound (h.fin.smul _) ?_).symm
  rw [ProjectiveFiltration.filtrationScore_smul, MetricCone.normOf_smul, h.norm]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left (show N.card * (θ * d ^ 2) ≤ ProjectiveFiltration.filtrationScore N z φ by
    linarith [h.deg, score_sub_eq_sum_localPairing_sub N z z₀ φ]) hk, pow_le_pow_left₀ hn ha 2]

theorem projectiveLimit_interpolate {θ : ℝ≥0} (hθ : θ ≤ 1) :
    projectiveLimit p N (fun v => interp (z₀ v) (x v) θ) = (N.card * θ) • φ := by
  refine h.displacement_eq_smul fun v hWitness => ⟨?_, ?_⟩
  · have := dist_sq_interp_le (z₀ v) (x v) (z₀ v) ⟨θ.coe_nonneg, hθ⟩
    rw [dist_self, h.eventually_low_gap_top v hWitness] at this
    rw [dist_comm]
    exact (pow_le_pow_iff_left₀ dist_nonneg
      (mul_nonneg θ.coe_nonneg (h.norm ▸ MetricCone.normOf_nonneg φ)) two_ne_zero).1 (by linarith)
  · have := ProjectiveFiltration.local_pairing_concave φ v (z₀ v) (x v) θ ⟨θ.coe_nonneg, hθ⟩
    have e : (θ : ℝ) * (ProjectiveFiltration.localPairing v (x v) φ - ProjectiveFiltration.localPairing v (z₀ v) φ) = θ * d ^ 2 := by
      rw [h.slope v hWitness]
    simp only at this
    linarith

theorem gram_lower_bound_with_error (hN : 0 < N.card) (hw : SharpDegreeWitness N y m w) {α r : ℝ} (hα : 0 < α)
    (hk : N.card * α = N.card - 2) (hy : ∀ v ∈ N, dist (y v) (z₀ v) = α * m)
    (hr : ∀ v ∈ N, dist (y v) (x v) ^ 2 = r) {θ : ℝ≥0} (h0 : 0 < θ) (hθ : θ ≤ 1) :
    α ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * α * pairing2 w φ + θ * d ^ 2 := by
  have H := (projective_limit_condition p N fun v => interp (z₀ v) (x v) θ).le w hw.fin
  rw [h.projectiveLimit_interpolate hθ, MetricCone.inner_smul_right2, ProjectiveFiltration.filtrationScore, hw.dg] at H
  push_cast at H
  have s : ∀ v ∈ N, θ * (α ^ 2 * m ^ 2 - r + (1 - θ) * d ^ 2) / 2 + α * m ^ 2 - α ^ 2 * m ^ 2
      ≤ α * ProjectiveFiltration.localPairing v (interp (z₀ v) (x v) θ) w := fun v hWitness => by
    have h1 := dist_sq_interp_le (z₀ v) (x v) (y v) ⟨θ.coe_nonneg, hθ⟩
    rw [hy v hWitness, hr v hWitness, h.eventually_low_gap_top v hWitness] at h1
    nlinarith [sharp_localPairing_lower_bound hw hWitness (interp (z₀ v) (x v) θ),
      sq_nonneg (α * m - dist (y v) (interp (z₀ v) (x v) θ))]
  have := Finset.sum_le_sum s
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at this
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < N.card * θ)
  linarith [mul_le_mul_of_nonneg_left H hα.le, congrArg (· * (α * m ^ 2)) hk]

theorem sq_add_sq_sub_le_two_mul_gram (hN : 0 < N.card) (hw : SharpDegreeWitness N y m w) {α r : ℝ} (hα : 0 < α)
    (hk : N.card * α = N.card - 2) (hy : ∀ v ∈ N, dist (y v) (z₀ v) = α * m)
    (hr : ∀ v ∈ N, dist (y v) (x v) ^ 2 = r) : α ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * α * pairing2 w φ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have e : ((ε / (ε + d ^ 2)).toNNReal : ℝ) = ε / (ε + d ^ 2) :=
    Real.coe_toNNReal _ (by positivity)
  have := h.gram_lower_bound_with_error hN hw hα hk hy hr (θ := (ε / (ε + d ^ 2)).toNNReal)
    (Real.toNNReal_pos.2 (by positivity))
    (by rw [← NNReal.coe_le_coe, e, NNReal.coe_one, div_le_one (by positivity)]; nlinarith)
  rw [e, div_mul_eq_mul_div] at this
  linarith [(div_le_iff₀ (by positivity)).2 (by nlinarith : ε * d ^ 2 ≤ ε * (ε + d ^ 2))]

end SharpDisplacementWitness

theorem localPairings_sub_degree_le_gram {a b : OnePoint K} (hab : a ≠ b) (u u' : TriBits M) (hη : η.HasFiniteDegree2)
    (c : OnePoint K) : ProjectiveFiltration.localPairing a u η + ProjectiveFiltration.localPairing b u' η - η.degree4 ≤ pairing2 (η.eval2 c) (u ⊞₂ u') := by
  have := ProjectiveFiltration.gram_le_gram_genericFiber η (ProjectiveFiltration.constantLift _ (u ⊞₂ u')) c
  rw [ProjectiveFiltration.genericFiber_constantLift] at this
  linarith [local_pairing_pair_sub_degree_le_gram p hab u u' hη]

section Order
variable {f t : ℝ} {β : ℝ≥0} (h : SharpDisplacementWitness N (fun v => β • y v) x d φ) (hw : SharpDegreeWitness N y m w)
  (hy : ∀ v ∈ N, norm2 (y v) = m) (hx : ∀ v ∈ N, norm2 (x v) ^ 2 = f)
  (ht : ∀ v ∈ N, pairing2 (y v) (x v) = t)
include hy in
omit [Infinite K] in
private theorem dist_self_smul_eq {v} (hWitness : v ∈ N) : dist (y v) (β • y v) = |1 - (β : ℝ)| * m := by
  have := MetricCone.dist_scale 1 β (y v)
  rw [one_smul, NNReal.coe_one] at this
  rw [this]
  exact congrArg (|1 - (β : ℝ)| * ·) (hy v hWitness)

include h hy hx ht
private theorem SharpDisplacementWitness.displacement_sq_eq {v} (hWitness : v ∈ N) : d ^ 2 = β ^ 2 * m ^ 2 + f - 2 * β * t := by
  have := MetricCone.dist_sq_eq_norm_sq_sub_inner (β • y v) (x v)
  rw [show dist (β • y v) (x v) = d from h.eventually_low_gap_top v hWitness, MetricCone.normOf_smul, MetricCone.inner_smul_left2, hy v hWitness,
    hx v hWitness, ht v hWitness] at this
  linarith

include hw
private theorem SharpDisplacementWitness.mul_sub_le_gram {v} (hWitness : v ∈ N) {s : ℝ} (hs : 0 < s) (hk : N.card * s = N.card - 2)
    (he : |1 - (β : ℝ)| = s) : (1 - β) * (t - β * m ^ 2) ≤ s * pairing2 w φ := by
  have := h.sq_add_sq_sub_le_two_mul_gram (Finset.card_pos.2 ⟨v, hWitness⟩) hw hs hk (fun _ => he ▸ dist_self_smul_eq hy)
    fun u hu => by rw [MetricCone.dist_sq_eq_norm_sq_sub_inner, hy u hu, hx u hu, ht u hu]
  subst he
  rw [sq_abs] at this
  linarith [h.displacement_sq_eq hy hx ht hWitness]

theorem SharpDisplacementWitness.model_integral_pos (hk : N.card * (β : ℝ) = 2 * N.card - 2) (hβ : 1 < β) {a b c} (ha : a ∈ N)
    (hb : b ∈ N) (hc : c ∈ N) (hab : a ≠ b) : m ^ 2 - t ≤ pairing2 (y c) (x a ⊞₂ y b) := by
  have hβ' : (1 : ℝ) < β := by exact_mod_cast hβ
  have e : |1 - (β : ℝ)| = β - 1 := by rw [abs_sub_comm]; exact abs_of_pos (by linarith)
  have hip := h.mul_sub_le_gram hw hy hx ht ha (by linarith) (by linarith) e
  have hca := sharp_localPairing_lower_bound hw ha (β • y a)
  rw [dist_self_smul_eq hy ha, e] at hca
  have h3 := localPairings_sub_degree_le_gram hab (x a) (y b) hw.fin c
  rw [hw.eval2 hc (hy c hc), hw.con b hb, hw.dg] at h3
  linarith [h.upperRay ha w, MetricCone.inner_comm φ w,
    le_of_mul_le_mul_left (by linarith : (β - 1) * (β * m ^ 2 - t) ≤ (β - 1) * pairing2 w φ)
      (sub_pos.2 hβ')]

theorem SharpDisplacementWitness.model_integral_le_pow (hk : N.card * (β : ℝ) = 2) (hβ : β < 1) {a b c} (ha : a ∈ N) (hb : b ∈ N)
    (hc : c ∈ N) (hab : a ≠ b) : f - t ≤ pairing2 (x c) (y a ⊞₂ x b) := by
  have hβ' : (β : ℝ) < 1 := by exact_mod_cast hβ
  have hip := h.mul_sub_le_gram hw hy hx ht ha (by linarith) (by linarith) (abs_of_pos (by linarith))
  have hww : pairing2 w w = m ^ 2 := by rw [MetricCone.inner_self, hw.norm]
  have hs := smul_gram_le_localPairing hw ha (hy a ha) hβ.le w
  have hf := ProjectiveFiltration.local_pairing_le_fiber_gram w a (x a)
  rw [hww] at hs
  rw [hw.eval2 ha (hy a ha), MetricCone.inner_comm, ht a ha] at hf
  have hφw : pairing2 φ w = t - β * m ^ 2 := le_antisymm (by linarith [h.upperRay ha w])
    (by rw [MetricCone.inner_comm]; exact le_of_mul_le_mul_left hip (sub_pos.2 hβ'))
  have hΦ : norm2 (φ ⊞₂ β • w) ^ 2 = f := by
    rw [MetricCone.normOf_box_sq, MetricCone.normOf_smul, h.norm, hw.norm, MetricCone.inner_smul_right2, hφw,
      h.displacement_sq_eq hy hx ht ha]
    ring
  have hInnerBoxW := MetricCone.inner_box_left_of_compatible w φ (β • w)
  have hInnerBox3 := MetricCone.inner_box_left_of_compatible φ φ (β • w)
  rw [MetricCone.inner_smul_right2, hww] at hInnerBoxW
  rw [MetricCone.inner_smul_right2, MetricCone.inner_self, h.norm, hφw, h.displacement_sq_eq hy hx ht ha] at hInnerBox3
  have hTLeInner : t ≤ pairing2 w (φ ⊞₂ β • w) := by linarith [MetricCone.inner_comm φ w]
  have hcon : ∀ v ∈ N, f ≤ ProjectiveFiltration.localPairing v (x v) (φ ⊞₂ β • w) := fun v hWitness => by
    linarith [h.upperRay hWitness (φ ⊞₂ β • w), smul_gram_le_localPairing hw hWitness (hy v hWitness) hβ.le (φ ⊞₂ β • w),
      mul_le_mul_of_nonneg_left hTLeInner β.coe_nonneg]
  have hBoxCoordsEq : ∀ v ∈ N, (φ ⊞₂ β • w).eval2 v = x v := fun v hWitness => by
    have h1 := ProjectiveFiltration.local_pairing_le_fiber_gram (φ ⊞₂ β • w) v (x v)
    have h2 := MetricCone.dist_sq_eq_norm_sq_sub_inner ((φ ⊞₂ β • w).eval2 v) (x v)
    rw [ProjectiveFiltration.normFromZero_genericFiber, hx v hWitness, hΦ, MetricCone.inner_comm] at h2
    exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1
      (le_antisymm (by linarith [hcon v hWitness]) (sq_nonneg _)))
  have s1 : ∑ v ∈ N, (β : ℝ) * m ^ 2 ≤ ∑ v ∈ N, ProjectiveFiltration.localPairing v (β • y v) w :=
    Finset.sum_le_sum fun v hWitness => hww ▸ smul_gram_le_localPairing hw hWitness (hy v hWitness) hβ.le w
  have s2 : ∑ v ∈ N, ProjectiveFiltration.localPairing v (β • y v) (φ ⊞₂ β • w) ≤ ∑ v ∈ N, (β : ℝ) * t :=
    Finset.sum_le_sum fun v hWitness => by
      have := ProjectiveFiltration.local_pairing_le_fiber_gram (φ ⊞₂ β • w) v (x v)
      rw [hBoxCoordsEq v hWitness, MetricCone.inner_self, hx v hWitness] at this
      linarith [h.upperRay hWitness (φ ⊞₂ β • w)]
  rw [Finset.sum_const, nsmul_eq_mul] at s1 s2
  have hD := ProjectiveFiltration.finiteDegree_box_and_score_le N (fun v => β • y v) h.fin (hw.fin.smul β)
  rw [ProjectiveFiltration.filtrationScore_smul, h.deg] at hD
  simp only [ProjectiveFiltration.filtrationScore, hw.dg] at hD
  have h3 := localPairings_sub_degree_le_gram hab (y a) (x b) (h.fin.box (hw.fin.smul β)) c
  have h4 := smul_gram_le_localPairing hw ha (hy a ha) le_rfl (φ ⊞₂ β • w)
  rw [hBoxCoordsEq c hc] at h3
  rw [one_smul, NNReal.coe_one, one_mul] at h4
  have hSumSubTwoSqNonneg : 0 ≤ ∑ v ∈ N, ProjectiveFiltration.localPairing v (β • y v) w - 2 * m ^ 2 := by
    linarith [congrArg (· * m ^ 2) hk]
  linarith [hcon b hb, mul_nonneg β.coe_nonneg hSumSubTwoSqNonneg, congrArg (· * t) hk]

end Order

end AuxiliaryTheory.PrimeCoordinates.ProjectivePoints
