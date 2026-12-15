/- Reading edition
Combines squared distance estimates for scaled copy sums with midpoint convexity and
isometry hypotheses to prove Busemann-type functions add over orthogonal splittings and
the section mass defect vanishes.
-/

module

public import P.AuxiliaryBounds.S.SectionMassDefectPairingBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone CompleteCATZeroSpace

variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏)

theorem dist_smul_copySum_left_sq_le (y u : Filtration2 𝔏) (t : ℝ≥0) :
    dist (t • (y ⊞₂ u)) ((2 * t) • y) ^ 2 ≤ (t : ℝ) ^ 2 * dist y u ^ 2 := by
  have h1 := MetricCone.dist_sq_eq_norm_sq_sub_inner (t • (y ⊞₂ u)) ((2 * t) • y)
  rw [MetricCone.normOf_smul, MetricCone.normOf_smul, MetricCone.inner_smul_smul, mul_pow, mul_pow, MetricCone.normOf_box_sq] at h1
  have h2 := MetricCone.inner_box_left_of_compatible y y u
  rw [MetricCone.inner_self] at h2
  have h3 : pairing2 (y ⊞₂ u) y = pairing2 y (y ⊞₂ u) := MetricCone.inner_comm _ _
  have h4 := MetricCone.dist_sq_eq_norm_sq_sub_inner y u
  have ht : (0 : ℝ) ≤ t := t.2
  push_cast at h1
  rw [h1, h4, h3]
  nlinarith [mul_nonneg (mul_nonneg ht ht) (sub_nonneg.mpr h2)]

theorem dist_smul_copySum_right_sq_le (y u : Filtration2 𝔏) (t : ℝ≥0) :
    dist (t • (y ⊞₂ u)) ((2 * t) • u) ^ 2 ≤ (t : ℝ) ^ 2 * dist y u ^ 2 := by
  have h := dist_smul_copySum_left_sq_le u y t
  rwa [MetricCone.box_comm u y, dist_comm u y] at h

theorem nonpos_of_midpoint_bound {X P Q T D : ℝ} (h : X ≤ (1 - 1 / 2) * P + 1 / 2 * Q - 1 / 2 * (1 - 1 / 2) * (2 * T * D) ^ 2)
    (hP : P ≤ T ^ 2 * D ^ 2) (hQ : Q ≤ T ^ 2 * D ^ 2) : X ≤ 0 := by
  nlinarith

theorem combine_midpoint_estimates {M A₁ A₂ N T a b c D w b₁ b₂ : ℝ}
    (hnp : M ≤ (1 - 1 / 2) * A₁ + 1 / 2 * A₂ - 1 / 2 * (1 - 1 / 2) * (2 * T * D) ^ 2)
    (h₁ : A₁ ≤ N + (2 * T * a) ^ 2 - 2 * (2 * T * b₁)) (h₂ : A₂ ≤ N + (2 * T * b) ^ 2 - 2 * (2 * T * b₂))
    (hD : D ^ 2 = a ^ 2 + b ^ 2 - 2 * c) (hW : w ^ 2 = a ^ 2 + b ^ 2 + 2 * c) :
    M ≤ N + T ^ 2 * w ^ 2 - 2 * T * (b₁ + b₂) := by
  nlinarith

theorem two_mul_sub_le_of_sq_le {r d N t B S : ℝ} (hr : 0 < r) (h1 : (t * r ^ 2 - B) ^ 2 ≤ (r * d) ^ 2)
    (hDistSq4 : d ^ 2 ≤ N ^ 2 + t ^ 2 * r ^ 2 - 2 * t * S) : 2 * t * (S - B) ≤ N ^ 2 := by
  have hRSqMulLe := mul_le_mul_of_nonneg_left hDistSq4 (sq_nonneg r)
  have h2 : r ^ 2 * (2 * t * (S - B)) ≤ r ^ 2 * N ^ 2 := by nlinarith [sq_nonneg B]
  exact le_of_mul_le_mul_left h2 (by positivity)

theorem two_mul_busemann_defect_le {y u : Filtration2 𝔏} (hy : y.mean2 = 0) (hu : u.mean2 = 0)
    (hiso : ∀ t : ℝ≥0, dist (v.nu2 (t • y)) (v.nu2 (t • u)) = t * dist y u) {n : v.T.toMeasuredLattice.X}
    (hn : v.volume3 n = 0) (t : ℝ≥0) (ht : 0 < t)
    (hA : norm2 (y ⊞₂ u) * dist n ImportedChain.o ≤ t * norm2 (y ⊞₂ u) ^ 2) :
    2 * t * (v.b y n + v.b u n - v.b (y ⊞₂ u) n) ≤ dist n ImportedChain.o ^ 2 := by
  set w := y ⊞₂ u with hwDef
  have hw : w.mean2 = 0 := by rw [hwDef, Filtration2.degree_box, hy, hu, add_zero]
  have hm : (t • w).mean2 = 0 := by rw [Filtration2.degree_smul, hw, mul_zero]
  have ha : ((2 * t) • y).mean2 = 0 := by rw [Filtration2.degree_smul, hy, mul_zero]
  have ha' : ((2 * t) • u).mean2 = 0 := by rw [Filtration2.degree_smul, hu, mul_zero]
  have hTPos : (0 : ℝ) < t := ht
  set distYU := dist y u
  set a := v.nu2 ((2 * t) • y)
  set a' := v.nu2 ((2 * t) • u)
  set m := v.nu2 (t • w)
  have hDistMASqLe : dist m a ^ 2 ≤ (t : ℝ) ^ 2 * distYU ^ 2 := by
    have h := (v.center_properties (t • w) ((2 * t) • y)).1
    rw [centered_of_first_moment_zero hm, centered_of_first_moment_zero ha] at h
    exact (pow_le_pow_left₀ dist_nonneg h 2).trans (dist_smul_copySum_left_sq_le y u t)
  have hDistMAPrimeSqLe : dist m a' ^ 2 ≤ (t : ℝ) ^ 2 * distYU ^ 2 := by
    have h := (v.center_properties (t • w) ((2 * t) • u)).1
    rw [centered_of_first_moment_zero hm, centered_of_first_moment_zero ha'] at h
    exact (pow_le_pow_left₀ dist_nonneg h 2).trans (dist_smul_copySum_right_sq_le y u t)
  have hDistAAPrimeEq : dist a a' = 2 * t * distYU := by
    have h := hiso (2 * t)
    push_cast at h
    exact h
  have hHalfMem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  set p := interp a a' (1 / 2)
  have hmp : dist m p = 0 := by
    have h := dist_sq_interp_le a a' m hHalfMem
    rw [hDistAAPrimeEq] at h
    have h0 : dist m p ^ 2 ≤ 0 := nonpos_of_midpoint_bound h hDistMASqLe hDistMAPrimeSqLe
    have hsq : dist m p ^ 2 = 0 := le_antisymm h0 (sq_nonneg _)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
  have hMEqP : m = p := dist_eq_zero.mp hmp
  have hnp := dist_sq_interp_le a a' n hHalfMem
  rw [show interp a a' (1 / 2) = m from hMEqP.symm, hDistAAPrimeEq] at hnp
  have hba := (v.inner_le_busemann ((2 * t) • y) ((2 * t) • y)).2 n hn
  have hBusemannAtN := (v.inner_le_busemann ((2 * t) • u) ((2 * t) • u)).2 n hn
  have hby : v.b ((2 * t) • y) n = (2 * t : ℝ≥0) * v.b y n := by
    have := v.busemann_smul_shift (2 * t) 0 y n
    rwa [Filtration2.translate_zero] at this
  have hbu : v.b ((2 * t) • u) n = (2 * t : ℝ≥0) * v.b u n := by
    have := v.busemann_smul_shift (2 * t) 0 u n
    rwa [Filtration2.translate_zero] at this
  rw [centered_of_first_moment_zero ha, MetricCone.normOf_smul, hby] at hba
  rw [centered_of_first_moment_zero ha', MetricCone.normOf_smul, hbu] at hBusemannAtN
  push_cast at hba hBusemannAtN
  have hD0 := MetricCone.dist_sq_eq_norm_sq_sub_inner y u
  have hW := MetricCone.normOf_box_sq y u
  rw [← hwDef] at hW
  have hDistSq4 : dist n m ^ 2 ≤ dist n ImportedChain.o ^ 2 + (t : ℝ) ^ 2 * norm2 w ^ 2 -
      2 * t * (v.b y n + v.b u n) := combine_midpoint_estimates hnp hba hBusemannAtN hD0 hW
  have hvm : v.volume3 m = 0 := (v.center_properties (t • w) (t • w)).2.1
  have hBusemannComparison := abs_pairing_sub_le_dist_right v hw hn hvm
  have hInnerLeBusemann := (v.inner_le_busemann w (t • w)).1
  rw [centered_of_first_moment_zero hw, centered_of_first_moment_zero hm, MetricCone.inner_smul_right2, MetricCone.inner_self] at hInnerLeBusemann
  have hBusemannDiffLe : (t : ℝ) * norm2 w ^ 2 - v.b w n ≤ norm2 w * dist n m := by
    have := (abs_le.mp hBusemannComparison).1
    linarith
  have hBusemannBound := v.abs_busemann_le w n
  rw [centered_of_first_moment_zero hw] at hBusemannBound
  have hr0 := MetricCone.normOf_nonneg w
  have hDistNMNonneg : 0 ≤ dist n m := dist_nonneg
  rcases hr0.lt_or_eq with hr | hr
  · have hBusemannDiffNonneg : 0 ≤ (t : ℝ) * norm2 w ^ 2 - v.b w n := by
      have := (abs_le.mp hBusemannBound).2
      linarith
    have h1 : ((t : ℝ) * norm2 w ^ 2 - v.b w n) ^ 2 ≤ (norm2 w * dist n m) ^ 2 := pow_le_pow_left₀ hBusemannDiffNonneg hBusemannDiffLe 2
    exact two_mul_sub_le_of_sq_le hr h1 hDistSq4
  · have hB : v.b w n = 0 := by
      rw [← hr, zero_mul] at hBusemannBound
      exact abs_nonpos_iff.mp hBusemannBound
    rw [← hr] at hDistSq4
    rw [hB]
    nlinarith [sq_nonneg (dist n m)]

theorem busemann_add_le_copySum {y u : Filtration2 𝔏} (hy : y.mean2 = 0) (hu : u.mean2 = 0)
    (hiso : ∀ t : ℝ≥0, dist (v.nu2 (t • y)) (v.nu2 (t • u)) = t * dist y u) {n : v.T.toMeasuredLattice.X}
    (hn : v.volume3 n = 0) : v.b y n + v.b u n ≤ v.b (y ⊞₂ u) n := by
  by_contra hlt
  push_neg at hlt
  set δ := v.b y n + v.b u n - v.b (y ⊞₂ u) n with hδ
  have hDeltaPos : 0 < δ := by rw [hδ]; linarith
  set N := dist n ImportedChain.o
  set r := norm2 (y ⊞₂ u)
  have hNNonneg : 0 ≤ N := dist_nonneg
  have hr0 : 0 ≤ r := MetricCone.normOf_nonneg _
  set T : ℝ := N / r + N ^ 2 / δ + 1
  have hOneLeT : 1 ≤ T := by
    have : 0 ≤ N / r := div_nonneg hNNonneg hr0
    have : 0 ≤ N ^ 2 / δ := div_nonneg (sq_nonneg N) hDeltaPos.le
    linarith
  have hTNonneg : (0 : ℝ) ≤ T := by linarith
  have hA : r * N ≤ T * r ^ 2 := by
    rcases hr0.lt_or_eq with hr | hr
    · have h1 : N / r * r ^ 2 = r * N := by field_simp
      have h2 : 0 ≤ (N ^ 2 / δ + 1) * r ^ 2 := by
        have : 0 ≤ N ^ 2 / δ := div_nonneg (sq_nonneg N) hDeltaPos.le
        positivity
      nlinarith
    · rw [← hr]; simp
  have hComparisonAtT := two_mul_busemann_defect_le v hy hu hiso hn ⟨T, hTNonneg⟩ (by show (0 : ℝ) < T; linarith) hA
  change 2 * T * δ ≤ N ^ 2 at hComparisonAtT
  have hDivDeltaCancel : N ^ 2 / δ * δ = N ^ 2 := by field_simp
  have : 2 * T * δ ≥ 2 * (N ^ 2 / δ + 1) * δ := by
    have : N / r * δ ≥ 0 := mul_nonneg (div_nonneg hNNonneg hr0) hDeltaPos.le
    nlinarith
  nlinarith [sq_nonneg N]

theorem defect_zero_and_dist_eq {x u u' : Filtration2 𝔏} (hx : x.mean2 = 0) (hu : u.mean2 = 0) (hu' : u'.mean2 = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : dist (v.nu2 u) (v.nu2 u') = dist u u') (hip : pairing2 x u + pairing2 x u' = 0) :
    sectionMassDefect v u x = 0 ∧ dist (v.nu2 x) (v.nu2 u) = dist x u := by
  have e1 := MetricCone.inner_box_left_of_compatible u u u'
  have e2 := MetricCone.inner_box_left_of_compatible u' u u'
  have hConePairIdentity := MetricCone.normOf_box_sq u u'
  rw [hsum, MetricCone.inner_zero_right2] at e1 e2
  rw [hsum, MetricCone.normOf_zero] at hConePairIdentity
  rw [MetricCone.inner_self] at e1
  rw [MetricCone.inner_self, MetricCone.inner_comm u' u] at e2
  have r1 : norm2 u ^ 2 = - pairing2 u u' := by nlinarith
  have r2 : norm2 u' ^ 2 = - pairing2 u u' := by nlinarith
  have hD := MetricCone.dist_sq_eq_norm_sq_sub_inner u u'
  have hHalfMem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  set p := interp (v.nu2 u) (v.nu2 u') (1 / 2)
  have hDistOriginPZero : dist ImportedChain.o p = 0 := by
    have h := dist_sq_interp_le (v.nu2 u) (v.nu2 u') ImportedChain.o hHalfMem
    rw [dist_comm ImportedChain.o (v.nu2 u), dist_comm ImportedChain.o (v.nu2 u'), v.dist_center_origin, v.dist_center_origin,
      centered_of_first_moment_zero hu, centered_of_first_moment_zero hu', hiso] at h
    have h0 : dist ImportedChain.o p ^ 2 ≤ 0 := by nlinarith
    have hsq : dist ImportedChain.o p ^ 2 = 0 := le_antisymm h0 (sq_nonneg _)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
  have hpo : p = ImportedChain.o := (dist_eq_zero.mp hDistOriginPZero).symm
  have hMidpointDistAtNuX := dist_sq_interp_le (v.nu2 u) (v.nu2 u') (v.nu2 x) hHalfMem
  rw [show interp (v.nu2 u) (v.nu2 u') (1 / 2) = ImportedChain.o from hpo, v.dist_center_origin, centered_of_first_moment_zero hx, hiso] at hMidpointDistAtNuX
  have hs' : dist (v.nu2 x) (v.nu2 u') ^ 2 ≤ dist x u' ^ 2 := by
    have h := (v.center_properties x u').1
    rw [centered_of_first_moment_zero hx, centered_of_first_moment_zero hu'] at h
    exact pow_le_pow_left₀ dist_nonneg h 2
  have hs : dist (v.nu2 x) (v.nu2 u) ≤ dist x u := by
    have h := (v.center_properties x u).1
    rwa [centered_of_first_moment_zero hx, centered_of_first_moment_zero hu] at h
  have hxu := MetricCone.dist_sq_eq_norm_sq_sub_inner x u
  have hConeXUPrime := MetricCone.dist_sq_eq_norm_sq_sub_inner x u'
  have hDistSqLeImageDistSq : dist x u ^ 2 ≤ dist (v.nu2 x) (v.nu2 u) ^ 2 := by nlinarith
  have heq : dist (v.nu2 x) (v.nu2 u) = dist x u := by
    have h0 : 0 ≤ dist (v.nu2 x) (v.nu2 u) := dist_nonneg
    have h1 : 0 ≤ dist x u := dist_nonneg
    nlinarith [sq_nonneg (dist (v.nu2 x) (v.nu2 u) - dist x u)]
  refine ⟨?_, heq⟩
  have hb := (v.inner_le_busemann u u).2 (v.nu2 x) (v.center_properties x x).2.1
  rw [v.dist_center_origin, centered_of_first_moment_zero hx, centered_of_first_moment_zero hu, heq] at hb
  have hnn := section_mass_defect_nonneg v hu hx
  have hc := MetricCone.inner_comm x u
  unfold sectionMassDefect at hnn ⊢
  apply le_antisymm _ hnn
  nlinarith

theorem defect_zero_of_scaled_isometry {x u u' : Filtration2 𝔏} (hx : x.mean2 = 0) (hu : u.mean2 = 0) (hu' : u'.mean2 = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : ∀ t : ℝ≥0, dist (v.nu2 (t • u)) (v.nu2 (t • u')) = t * dist u u')
    (hip : pairing2 x u + pairing2 x u' = 0) :
    sectionMassDefect v u x = 0 ∧ dist (v.nu2 x) (v.nu2 u) = dist x u := by
  have h1 := hiso 1
  simp only [one_smul, NNReal.coe_one, one_mul] at h1
  exact defect_zero_and_dist_eq v hx hu hu' hsum h1 hip

theorem busemann_add_le_of_split {x u u' : Filtration2 𝔏} (hx : x.mean2 = 0) (hu : u.mean2 = 0) (hu' : u'.mean2 = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : ∀ t : ℝ≥0, dist (v.nu2 (t • u)) (v.nu2 (t • u')) = t * dist u u')
    (hip : pairing2 x u + pairing2 x u' = 0) {n : v.T.toMeasuredLattice.X} (hn : v.volume3 n = 0) :
    v.b x n + v.b u n ≤ v.b (x ⊞₂ u) n := by
  refine busemann_add_le_copySum v hx hu (fun t => ?_) hn
  have htx : (t • x).mean2 = 0 := by rw [Filtration2.degree_smul, hx, mul_zero]
  have htu : (t • u).mean2 = 0 := by rw [Filtration2.degree_smul, hu, mul_zero]
  have hSmulUPrimeZero : (t • u').mean2 = 0 := by rw [Filtration2.degree_smul, hu', mul_zero]
  have hs : t • u ⊞₂ t • u' = 0 := by rw [← MetricCone.smul_box, hsum, MetricCone.smul_zero2]
  have hi : dist (v.nu2 (t • u)) (v.nu2 (t • u')) = dist (t • u) (t • u') := by
    rw [hiso t, MetricCone.dist_smul_smul]
  have hp : pairing2 (t • x) (t • u) + pairing2 (t • x) (t • u') = 0 := by
    rw [MetricCone.inner_smul_smul, MetricCone.inner_smul_smul, ← mul_add, hip, mul_zero]
  rw [(defect_zero_and_dist_eq v htx htu hSmulUPrimeZero hs hi hp).2, MetricCone.dist_smul_smul]

theorem busemann_add_gram_le {x u u' y : Filtration2 𝔏} (hx : x.mean2 = 0) (hu : u.mean2 = 0) (hu' : u'.mean2 = 0) (hy : y.mean2 = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : ∀ t : ℝ≥0, dist (v.nu2 (t • u)) (v.nu2 (t • u')) = t * dist u u')
    (hip : pairing2 x u + pairing2 x u' = 0) :
    v.b y (v.nu2 x) + pairing2 y u ≤ v.b y (v.nu2 (x ⊞₂ u)) := by
  have h0 := (defect_zero_of_scaled_isometry v hx hu hu' hsum hiso hip).1
  have h := pairing_box_lower_bound_of_defect v hy hx hu
  rw [h0, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at h
  exact h

end ZeroEstimates
