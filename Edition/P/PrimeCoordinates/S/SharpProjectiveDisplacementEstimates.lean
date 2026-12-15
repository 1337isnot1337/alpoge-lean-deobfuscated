/- Reading edition
Constructs a finite-degree witness when the projective limit norm attains the total
displacement bound and derives local pairing and Gram inequalities along interpolations.
-/

module

public import P.PrimeCoordinates.S.SharpProjectiveFiltrationNormBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectiveComparison
open MetricCone CompleteCATZeroSpace LocalModels
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {N : Finset (OnePoint K)} {x y z₀ : OnePoint K → TriBits M} {d m : ℝ} {φ w η : FrobeniusProjectiveFiltration p M}

theorem gram_le_localPairing_sub {s : OnePoint K} {z z' : TriBits M} {ξ : FrobeniusProjectiveFiltration p M}
    (h : dist z z' ^ 2 + norm2 ξ ^ 2 ≤ 2 * (ProjectiveFiltration.localPairing s z' ξ - ProjectiveFiltration.localPairing s z ξ)) (η : FrobeniusProjectiveFiltration p M) :
    pairing2 ξ η ≤ ProjectiveFiltration.localPairing s z' η - ProjectiveFiltration.localPairing s z η := by
  simpa [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 h)] using ProjectiveFiltration.local_pairing_diff_lower_bound2 ξ η s z z'

theorem score_nonpos_of_limit_norm_zero (h₀ : norm2 (projectiveLimit p N z₀) = 0) (hη : η.HasFiniteDegree2) : ProjectiveFiltration.filtrationScore N z₀ η ≤ 0 := by
  simpa [normOf_eq_zero.1 h₀] using (projective_limit_condition p N z₀).le η hη

theorem score_sub_eq_sum_localPairing_sub (N : Finset (OnePoint K)) (x y : OnePoint K → TriBits M) (η : FrobeniusProjectiveFiltration p M) :
    ProjectiveFiltration.filtrationScore N x η - ProjectiveFiltration.filtrationScore N y η = ∑ v ∈ N, (ProjectiveFiltration.localPairing v (x v) η - ProjectiveFiltration.localPairing v (y v) η) := by
  rw [Finset.sum_sub_distrib, ProjectiveFiltration.filtrationScore, ProjectiveFiltration.filtrationScore]
  ring

theorem sharp_localPairing_lower_bound (hw : SharpDegreeWitness N y m w) {v} (hWitness : v ∈ N) (z : TriBits M) :
    m ^ 2 - dist (y v) z * m ≤ ProjectiveFiltration.localPairing v z w := by
  have := ProjectiveFiltration.local_pairing_sub_le_dist_mul_norm w v (y v) z
  rw [hw.con v hWitness, hw.norm] at this
  linarith
theorem smul_gram_le_localPairing (hw : SharpDegreeWitness N y m w) {v} (hWitness : v ∈ N) (hn : norm2 (y v) = m) {θ : ℝ≥0} (hθ : θ ≤ 1)
    (η : FrobeniusProjectiveFiltration p M) : θ * pairing2 w η ≤ ProjectiveFiltration.localPairing v (θ • y v) η := by
  have hThetaLeOne : (θ : ℝ) ≤ 1 := hθ
  have hd : dist (y v) (θ • y v) = (1 - θ) * m := by
    have := dist_scale 1 θ (y v)
    rwa [one_smul, NNReal.coe_one, abs_of_nonneg (by linarith), ← norm2, hn] at this
  have h₁ := mul_le_mul_of_nonneg_left (hd ▸ sharp_localPairing_lower_bound hw hWitness (θ • y v)) θ.coe_nonneg
  have h₂ := gram_le_localPairing_sub (s := v) (z := 0) (z' := θ • y v) (ξ := θ • w) (by
    rw [dist_comm, ← norm2, normOf_smul, normOf_smul, hn, hw.norm, ProjectiveFiltration.local_pairing_zero_left, ProjectiveFiltration.local_pairing_smul_right]
    nlinarith) η
  rwa [inner_smul_left2, ProjectiveFiltration.local_pairing_zero_left, sub_zero] at h₂

structure SharpDisplacementWitness (N : Finset (OnePoint K)) (z₀ x : OnePoint K → TriBits M) (d : ℝ) (φ : FrobeniusProjectiveFiltration p M) : Prop where
  map_aeval_of_commutes2 : norm2 (projectiveLimit p N z₀) = 0
  eventually_low_gap_top : ∀ v ∈ N, dist (z₀ v) (x v) = d
  fin : φ.HasFiniteDegree2
  norm : norm2 φ = d
  deg : ProjectiveFiltration.filtrationScore N z₀ φ = 0
  slope : ∀ v ∈ N, ProjectiveFiltration.localPairing v (x v) φ - ProjectiveFiltration.localPairing v (z₀ v) φ = d ^ 2

theorem exists_sharpDisplacementWitness (hN : 0 < N.card) (h₀ : norm2 (projectiveLimit p N z₀) = 0) (hd : ∀ v ∈ N, dist (z₀ v) (x v) = d)
    (hS : norm2 (projectiveLimit p N x) = N.card * d) : ∃ φ : FrobeniusProjectiveFiltration p M, SharpDisplacementWitness N z₀ x d φ := by
  have hk : (N.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have H := projective_limit_condition p N x
  set φ := (N.card : ℝ≥0)⁻¹ • projectiveLimit p N x with hφ
  have fin : φ.HasFiniteDegree2 := H.fin.smul _
  have norm : norm2 φ = d := by
    rw [hφ, normOf_smul, hS]
    push_cast
    field_simp
  have top : ProjectiveFiltration.filtrationScore N x φ = N.card * d ^ 2 := by
    rw [hφ, ProjectiveFiltration.filtrationScore_smul, H.eq, hS]
    push_cast
    field_simp
  have le : ∀ v ∈ N, ProjectiveFiltration.localPairing v (x v) φ - ProjectiveFiltration.localPairing v (z₀ v) φ ≤ d ^ 2 := fun v hWitness => by
    simpa only [dist_comm (x v), hd v hWitness, norm, ← pow_two] using ProjectiveFiltration.local_pairing_sub_le_dist_mul_norm φ v (x v) (z₀ v)
  have sum := Finset.sum_le_sum le
  have low := score_nonpos_of_limit_norm_zero h₀ fin
  have diff := score_sub_eq_sum_localPairing_sub N x z₀ φ
  have const : ∑ _v ∈ N, d ^ 2 = N.card * d ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  exact ⟨φ, h₀, hd, fin, norm, by linarith, (Finset.sum_eq_sum_iff_of_le le).1 (by linarith)⟩

namespace SharpDisplacementWitness
variable (h : SharpDisplacementWitness N z₀ x d φ)
include h

theorem upperRay {v} (hWitness : v ∈ N) (η : FrobeniusProjectiveFiltration p M) : pairing2 φ η ≤ ProjectiveFiltration.localPairing v (x v) η - ProjectiveFiltration.localPairing v (z₀ v) η :=
  gram_le_localPairing_sub (by rw [h.eventually_low_gap_top v hWitness, h.norm, h.slope v hWitness, two_mul]) η

theorem projectiveLimit_interpolate {θ : ℝ≥0} (hθ : θ ≤ 1) : projectiveLimit p N (fun v => interp (z₀ v) (x v) θ) = (N.card * θ) • φ := by
  have mem : (θ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨θ.2, hθ⟩
  have H := projective_limit_condition p N fun v => interp (z₀ v) (x v) θ
  have norm := H.dist_le2 (projective_limit_condition p N z₀)
  rw [normOf_eq_zero.1 h.map_aeval_of_commutes2, ← norm2, Finset.sum_congr rfl (g := fun _ => θ * d) fun v hWitness => by
    rw [dist_comm, dist_left_geodesic _ _ mem, h.eventually_low_gap_top v hWitness], Finset.sum_const, nsmul_eq_mul] at norm
  have deg := score_sub_eq_sum_localPairing_sub N (fun v => interp (z₀ v) (x v) θ) z₀ φ
  have hSumLe := Finset.sum_le_sum (s := N) (f := fun _ => θ * d ^ 2)
    (g := fun v => ProjectiveFiltration.localPairing v (interp (z₀ v) (x v) θ) φ - ProjectiveFiltration.localPairing v (z₀ v) φ) fun v hWitness => by
      have := ProjectiveFiltration.local_pairing_concave φ v (z₀ v) (x v) θ mem
      rw [← h.slope v hWitness]
      linarith
  rw [← deg, h.deg, sub_zero, Finset.sum_const, nsmul_eq_mul] at hSumLe
  refine (H.eq_of_norm_sq_le (h.fin.smul _) ?_).symm
  rw [ProjectiveFiltration.filtrationScore_smul, normOf_smul, h.norm]
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left hSumLe (show 0 ≤ (N.card : ℝ) * θ by positivity)
  have h₂ := pow_le_pow_left₀ (normOf_nonneg _) norm 2
  nlinarith

theorem gram_lower_bound_with_error (hN : 0 < N.card) (hw : SharpDegreeWitness N y m w) {α r : ℝ} (hα : 0 < α) (hk : N.card * α = N.card - 2)
    (hy : ∀ v ∈ N, dist (y v) (z₀ v) = α * m) (hr : ∀ v ∈ N, dist (y v) (x v) ^ 2 = r) {θ : ℝ≥0}
    (h0 : 0 < θ) (hθ : θ ≤ 1) : α ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * α * pairing2 w φ + θ * d ^ 2 := by
  have mem : (θ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨θ.2, hθ⟩
  have up := (projective_limit_condition p N fun v => interp (z₀ v) (x v) θ).le w hw.fin
  rw [h.projectiveLimit_interpolate hθ, inner_smul_right2, ProjectiveFiltration.filtrationScore, hw.dg] at up
  have low := Finset.sum_le_sum (s := N)
    (f := fun _ => 2 * α * m ^ 2 - 2 * α ^ 2 * m ^ 2 + θ * (α ^ 2 * m ^ 2 + d ^ 2 - r - θ * d ^ 2))
    (g := fun v => 2 * α * ProjectiveFiltration.localPairing v (interp (z₀ v) (x v) θ) w) fun v hWitness => by
      have h₁ := mul_le_mul_of_nonneg_left (sharp_localPairing_lower_bound hw hWitness (interp (z₀ v) (x v) θ)) hα.le
      have h₂ := dist_sq_interp_le (z₀ v) (x v) (y v) mem
      rw [hy v hWitness, hr v hWitness, h.eventually_low_gap_top v hWitness] at h₂
      nlinarith [sq_nonneg (dist (y v) (interp (z₀ v) (x v) θ) - α * m)]
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at low
  have pos : (0 : ℝ) < N.card * θ := by positivity
  refine le_of_mul_le_mul_left ?_ pos
  push_cast at up
  have up' := mul_le_mul_of_nonneg_left up (show 0 ≤ 2 * α by positivity)
  have e : N.card * (2 * α * m ^ 2 - 2 * α ^ 2 * m ^ 2) = 2 * α * (2 * m ^ 2) := by
    linear_combination (-2 * α * m ^ 2) * hk
  nlinarith

theorem sq_add_sq_sub_le_two_mul_gram (hN : 0 < N.card) (hw : SharpDegreeWitness N y m w) {α r : ℝ} (hα : 0 < α) (hk : N.card * α = N.card - 2)
    (hy : ∀ v ∈ N, dist (y v) (z₀ v) = α * m) (hr : ∀ v ∈ N, dist (y v) (x v) ^ 2 = r) :
    α ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * α * pairing2 w φ := by
  have lim : Tendsto (fun θ : ℝ≥0 => 2 * α * pairing2 w φ + θ * d ^ 2) (𝓝[>] 0) (𝓝 (2 * α * pairing2 w φ)) := by
    refine Tendsto.mono_left (Continuous.tendsto' (by fun_prop) _ _ (by simp)) nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ≥0))] with θ hθ
  exact h.gram_lower_bound_with_error hN hw hα hk hy hr hθ.1 hθ.2
end SharpDisplacementWitness

theorem localPairings_sub_degree_le_gram {a b : OnePoint K} (hab : a ≠ b) (u u' : TriBits M) (hη : η.HasFiniteDegree2) (c : OnePoint K) :
    ProjectiveFiltration.localPairing a u η + ProjectiveFiltration.localPairing b u' η - η.degree4 ≤ pairing2 (η.eval2 c) (u ⊞₂ u') := by
  simpa only [ProjectiveFiltration.genericFiber_constantLift] using (local_pairing_pair_sub_degree_le_gram p hab u u' hη).trans (ProjectiveFiltration.gram_le_gram_genericFiber η _ c)

section Order
variable {f t : ℝ} {β : ℝ≥0} (h : SharpDisplacementWitness N (fun v => β • y v) x d φ) (hw : SharpDegreeWitness N y m w)
  (hy : ∀ v ∈ N, norm2 (y v) = m) (hx : ∀ v ∈ N, norm2 (x v) ^ 2 = f) (ht : ∀ v ∈ N, pairing2 (y v) (x v) = t)
include hy in
omit [Infinite K] in
private theorem dist_self_smul_eq {v} (hWitness : v ∈ N) : dist (y v) (β • y v) = |1 - (β : ℝ)| * m := by
  have := dist_scale 1 β (y v)
  rwa [one_smul, NNReal.coe_one, ← norm2, hy v hWitness] at this
include h hy hx ht
private theorem SharpDisplacementWitness.displacement_sq_eq {v} (hWitness : v ∈ N) : d ^ 2 = β ^ 2 * m ^ 2 + f - 2 * β * t := by
  rw [← h.eventually_low_gap_top v hWitness, dist_sq_eq_norm_sq_sub_inner, normOf_smul, inner_smul_left2, hy v hWitness, hx v hWitness, ht v hWitness]
  ring
include hw
private theorem SharpDisplacementWitness.scaled_pairing_le_gram {v} (hWitness : v ∈ N) (hα : 0 < |1 - (β : ℝ)|) (hk : N.card * |1 - (β : ℝ)| = N.card - 2) :
    (1 - β) * (t - β * m ^ 2) ≤ |1 - (β : ℝ)| * pairing2 w φ := by
  have h₁ := h.sq_add_sq_sub_le_two_mul_gram (Finset.card_pos.2 ⟨v, hWitness⟩) hw hα hk (fun v hWitness => dist_self_smul_eq hy hWitness) (r := m ^ 2 + f - 2 * t)
    fun v hWitness => by rw [dist_sq_eq_norm_sq_sub_inner, hy v hWitness, hx v hWitness, ht v hWitness]
  rw [sq_abs, h.displacement_sq_eq hy hx ht hWitness] at h₁
  linarith

theorem SharpDisplacementWitness.model_integral_pos (hk : N.card * (β : ℝ) = 2 * N.card - 2) (hβ : 1 < β) {a b c} (ha : a ∈ N) (hb : b ∈ N)
    (hc : c ∈ N) (hab : a ≠ b) : m ^ 2 - t ≤ pairing2 (y c) (x a ⊞₂ y b) := by
  have pos : 0 < (β : ℝ) - 1 := sub_pos.2 hβ
  have abs : |1 - (β : ℝ)| = β - 1 := by rw [abs_sub_comm, abs_of_pos pos]
  have prod := h.scaled_pairing_le_gram hw hy hx ht ha (pos.trans_eq abs.symm) (by rw [abs]; linarith)
  rw [abs] at prod
  have prod_sum_size : β * m ^ 2 - t ≤ pairing2 w φ := le_of_mul_le_mul_left (by linarith) pos
  have hLowerBound7 := sharp_localPairing_lower_bound hw ha (β • y a)
  rw [dist_self_smul_eq hy ha, abs] at hLowerBound7
  have upperRay := h.upperRay ha w
  have two := localPairings_sub_degree_le_gram hab (x a) (y b) hw.fin c
  rw [hw.con b hb, hw.dg, hw.eval2 hc (hy c hc)] at two
  rw [inner_comm] at upperRay
  linarith

theorem SharpDisplacementWitness.model_integral_le_pow (hk : N.card * (β : ℝ) = 2) (hβ : β < 1) {a b c} (ha : a ∈ N) (hb : b ∈ N)
    (hc : c ∈ N) (hab : a ≠ b) : f - t ≤ pairing2 (x c) (y a ⊞₂ x b) := by
  have pos : 0 < 1 - (β : ℝ) := sub_pos.2 hβ
  have abs : |1 - (β : ℝ)| = 1 - β := abs_of_pos pos
  have hLowerBound7 : ∀ v ∈ N, β * m ^ 2 ≤ ProjectiveFiltration.localPairing v (β • y v) w := fun v hWitness => by
    simpa only [inner_self, hw.norm] using smul_gram_le_localPairing hw hWitness (hy v hWitness) hβ.le w
  have prod : pairing2 w φ = t - β * m ^ 2 := by
    have low := h.scaled_pairing_le_gram hw hy hx ht ha (pos.trans_eq abs.symm) (by rw [abs]; linarith)
    rw [abs] at low
    have up := h.upperRay ha w
    have fib := ProjectiveFiltration.local_pairing_le_fiber_gram w a (x a)
    rw [hw.eval2 ha (hy a ha), inner_comm, ht a ha] at fib
    rw [inner_comm] at up
    exact le_antisymm (by linarith [hLowerBound7 a ha]) (le_of_mul_le_mul_left low pos)
  have sq := h.displacement_sq_eq hy hx ht ha
  set Φ := φ ⊞₂ β • w
  have fin : Φ.HasFiniteDegree2 := h.fin.box (hw.fin.smul β)
  have norm : norm2 Φ ^ 2 = f := by
    rw [normOf_box_sq, normOf_smul, inner_smul_right2, inner_comm, prod, h.norm, hw.norm, sq]
    ring
  have hTLeGram : t ≤ pairing2 w Φ := by
    have := inner_box_left_of_compatible w φ (β • w)
    rw [inner_smul_right2, inner_self, hw.norm] at this
    linarith
  have hInnerSelf : f - β * t ≤ pairing2 φ Φ := by
    have := inner_box_left_of_compatible φ φ (β • w)
    rw [inner_smul_right2, inner_self, h.norm, inner_comm φ w, prod, sq] at this
    linarith
  have le : ∀ v ∈ N, 2 * pairing2 (x v) (Φ.eval2 v) = 2 * f - dist (x v) (Φ.eval2 v) ^ 2 := fun v hWitness => by
    rw [dist_sq_eq_norm_sq_sub_inner, ProjectiveFiltration.normFromZero_genericFiber, norm, hx v hWitness]
    ring
  have low : ∀ v ∈ N, f ≤ ProjectiveFiltration.localPairing v (x v) Φ := fun v hWitness => by
    linarith [h.upperRay hWitness Φ, smul_gram_le_localPairing hw hWitness (hy v hWitness) hβ.le Φ, mul_le_mul_of_nonneg_left hTLeGram β.coe_nonneg]
  have fib : Φ.eval2 c = x c := by
    refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
    linarith [le c hc, low c hc, ProjectiveFiltration.local_pairing_le_fiber_gram Φ c (x c)]
  have dg : Φ.degree4 ≤ 2 * t := by
    have h₁ := ProjectiveFiltration.finiteDegree_box_and_score_le N (fun v => β • y v) h.fin (hw.fin.smul β)
    have h₂ := Finset.sum_le_sum hLowerBound7
    have h₃ := Finset.sum_le_sum (s := N) (f := fun v => ProjectiveFiltration.localPairing v (β • y v) Φ) (g := fun _ => β * t) fun v hWitness => by
      linarith [h.upperRay hWitness Φ, le v hWitness, ProjectiveFiltration.local_pairing_le_fiber_gram Φ v (x v), sq_nonneg (dist (x v) (Φ.eval2 v))]
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hk] at h₂ h₃
    rw [h.deg, ProjectiveFiltration.filtrationScore_smul, ProjectiveFiltration.filtrationScore, ProjectiveFiltration.filtrationScore, hw.dg] at h₁
    linarith [mul_nonneg β.coe_nonneg (sub_nonneg.2 h₂)]
  have top := smul_gram_le_localPairing hw ha (hy a ha) le_rfl Φ
  have two := localPairings_sub_degree_le_gram hab (y a) (x b) fin c
  rw [one_smul, NNReal.coe_one, one_mul] at top
  rw [fib] at two
  linarith [low b hb]
end Order

end AuxiliaryTheory.PrimeCoordinates.ProjectiveComparison
