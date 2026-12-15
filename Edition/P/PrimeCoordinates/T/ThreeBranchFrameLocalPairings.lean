/- Reading edition
Proves rigidity and inequality facts for cone metrics, uniqueness of supporting
filtrations and three-point projective limits. It defines frames and computes their
pairings with constant lifts and their local pairings.
-/

module

public import P.PrimeCoordinates.F.FrobeniusProjectiveFiltrationLimitPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.AbcCriteria
open MetricCone CompleteCATZeroSpace LocalModels
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
variable {M : FiniteRankModel.{0} K}

theorem eq_of_norm_le_and_sq_le_gram {X : Type*} [MetricSpace X] [MetricCone X] {x y : X}
    (h : norm2 x ^ 2 + norm2 y ^ 2 ≤ 2 * pairing2 x y) : x = y :=
  dist_le_zero.1 (by nlinarith [dist_sq_eq_norm_sq_sub_inner x y])

theorem two_mul_gram_le_norm_sq_add {X : Type*} [MetricSpace X] [MetricCone X] (x y : X) :
    2 * pairing2 x y ≤ norm2 x ^ 2 + norm2 y ^ 2 := by
  nlinarith [dist_sq_eq_norm_sq_sub_inner x y]

theorem constant_lift_has_finite_degree (u : TriBits M) : (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 K p) u).HasFiniteDegree2 := by
  simp [ProjectiveFiltration.HasFiniteDegree2, ProjectiveFiltration.extendedDegree_constantLift]

private theorem supporting_filtration_unique {N : Finset (OnePoint K)} {y y' : OnePoint K → TriBits M} {h h' : FrobeniusProjectiveFiltration p M}
    (H : ProjectiveFiltration.IsSupportingFiltration N y h) (H' : ProjectiveFiltration.IsSupportingFiltration N y' h') (e : ∀ v ∈ N, y v = y' v) : h = h' :=
  dist_le_zero.1 ((H.dist_le2 H').trans (Finset.sum_nonpos fun v hWitness => by rw [e v hWitness, dist_self]))

private theorem projective_limit_three_eq_constant_lift [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) {n n' z : TriBits M} (hn : Filtration2.IsOpposite n n') (hz : Orthogonal2 n n' z)
    {y : OnePoint K → TriBits M} (ha : y a = n) (hb : y b = n') (hc : y c = z) :
    projectiveLimit p {a, b, c} y = ProjectiveFiltration.constantLift _ z := by
  let w₀ : OnePoint K → TriBits M := fun v => if v = c then z else 0
  let α : OnePoint K → ℝ≥0 := fun v => if v = a then 1 else 0
  let β : OnePoint K → ℝ≥0 := fun v => if v = b then 1 else 0
  let w₁ : OnePoint K → TriBits M := fun v => w₀ v ⊞₂ α v • n
  let w₂ : OnePoint K → TriBits M := fun v => w₁ v ⊞₂ β v • n'
  have p₀ : ∀ v, Orthogonal2 n n' (w₀ v) := fun v => by
    by_cases h : v = c <;> simp [w₀, h, hz, compatible_zero]
  have p₁ : ∀ v, Orthogonal2 n n' (w₁ v) := fun v => (p₀ v).box hn ((compatible_self_of_box_eq_zero hn).smul _)
  have H₀ : ProjectiveFiltration.IsSupportingFiltration {a, b, c} w₀ (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 K p) z) := by
    refine ⟨constant_lift_has_finite_degree z, fun ξ hξ => ?_, ?_⟩
    · simpa [ProjectiveFiltration.filtrationScore, hab, hac, hbc, w₀, ProjectiveFiltration.local_pairing_zero_left] using local_pairing_pair_sub_degree_le_gram p hbc 0 z hξ
    · rw [ProjectiveFiltration.filtrationScore_constantLift, ← inner_self, ProjectiveFiltration.gram_constantLift]
      simp [w₀, hab, hac, hbc, inner_self]
  have e₀ := supporting_filtration_unique (projective_limit_condition p _ w₀) H₀ fun _ _ => rfl
  refine (supporting_filtration_unique (projective_limit_condition p _ y) (projective_limit_condition p _ w₂) fun v hWitness => ?_).trans
    (ProjectiveFiltration.ext_genericFiber _ _ fun s => ?_)
  · simp at hWitness
    rcases hWitness with rfl | rfl | rfl <;>
      simp [w₂, w₁, w₀, α, β, ha, hb, hc, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
  · rw [generic_fiber_projective_limit, ProjectiveFiltration.genericFiber_constantLift, support_fiber_add_smul p _ w₁ s hn.symm
      (fun v _ => (hn.symm.compatible_iff_inner_add_eq_zero _).mpr (p₁ v).symm) β,
      support_fiber_add_smul p _ w₀ s hn (fun v _ => (hn.compatible_iff_inner_add_eq_zero _).mpr (p₀ v)) α,
      ← generic_fiber_projective_limit, e₀, ProjectiveFiltration.genericFiber_constantLift]
    simpa [α, β, hab, hac, hbc] using hz.field_point_ext_of_base_change hn

theorem support_fiber_limit_of_cancellation [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {y : OnePoint K → TriBits M} (hn : Filtration2.IsOpposite (y a) (y b))
    (hz : Filtration2.CancelsOnSteps (y a) (y b) (y c)) (s : OnePoint K) :
    supportFiberLimit p {a, b, c} y s = y c := by
  rw [← generic_fiber_projective_limit, projective_limit_three_eq_constant_lift (p := p) hab hac hbc hn ((hn.compatible_iff_inner_add_eq_zero _).mp hz) rfl rfl rfl, ProjectiveFiltration.genericFiber_constantLift]

theorem exists_log_nat_between [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (x y z : TriBits M) : ∃ l : OnePoint K → TriBits M, l a = x ∧ l b = y ∧ l c = z ∧
      ∀ ξ : FrobeniusProjectiveFiltration p M,
        ProjectiveFiltration.filtrationScore {a, b, c} l ξ = ProjectiveFiltration.localPairing a x ξ + ProjectiveFiltration.localPairing b y ξ + ProjectiveFiltration.localPairing c z ξ - ξ.degree4 := by
  refine ⟨fun v => if v = a then x else if v = b then y else z, by simp, by simp [hab.symm],
    by simp [hac.symm, hbc.symm], fun ξ => ?_⟩
  simp [ProjectiveFiltration.filtrationScore, hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc]

theorem three_point_norm_sq_le_gram_sum {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {n n' z : TriBits M}
    (hn : Filtration2.IsOpposite n n') (hz : Orthogonal2 n n' z) {ξ : FrobeniusProjectiveFiltration p M} (hξ : ξ.HasFiniteDegree2) :
    ProjectiveFiltration.localPairing a n ξ + ProjectiveFiltration.localPairing b n' ξ + ProjectiveFiltration.localPairing c z ξ - ξ.degree4 ≤ pairing2 ξ (ProjectiveFiltration.constantLift _ z) := by
  classical
  obtain ⟨l, ha, hb, hc, hl⟩ := exists_log_nat_between (p := p) hab hac hbc n n' z
  have h := (projective_limit_condition p {a, b, c} l).le ξ hξ
  rwa [hl, projective_limit_three_eq_constant_lift hab hac hbc hn hz ha hb hc] at h

theorem three_point_score_add_gram_le {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x y z u : TriBits M)
    {ξ : FrobeniusProjectiveFiltration p M} (hξ : ξ.HasFiniteDegree2) :
    ProjectiveFiltration.localPairing a x ξ + ProjectiveFiltration.localPairing b y ξ + ProjectiveFiltration.localPairing c z ξ - ξ.degree4 + (pairing2 x u + pairing2 y u + pairing2 z u) ≤
      ProjectiveFiltration.localPairing a x (ξ ⊞₂ ProjectiveFiltration.constantLift _ u) + ProjectiveFiltration.localPairing b y (ξ ⊞₂ ProjectiveFiltration.constantLift _ u) +
        ProjectiveFiltration.localPairing c z (ξ ⊞₂ ProjectiveFiltration.constantLift _ u) - ProjectiveFiltration.degree4 (ξ ⊞₂ ProjectiveFiltration.constantLift _ u) := by
  classical
  obtain ⟨l, -, -, -, hl⟩ := exists_log_nat_between (p := p) hab hac hbc x y z
  have h := ProjectiveFiltration.finiteDegree_box_and_score_le {a, b, c} l hξ (constant_lift_has_finite_degree (p := p) u)
  simp only [hl, ProjectiveFiltration.extension_basic] at h
  linarith [show (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 K p) u).degree4 = 0 by simp [ProjectiveFiltration.degree4, ProjectiveFiltration.extendedDegree_constantLift]]

theorem opposite_local_pairings_le_degree {a b : OnePoint K} (hab : a ≠ b) {n n' : TriBits M} (hn : Filtration2.IsOpposite n n')
    {ξ : FrobeniusProjectiveFiltration p M} (hξ : ξ.HasFiniteDegree2) : ProjectiveFiltration.localPairing a n ξ + ProjectiveFiltration.localPairing b n' ξ ≤ ξ.degree4 := by
  have h := (local_pairing_pair_sub_degree_le_gram p hab n n' hξ).trans (ProjectiveFiltration.gram_le_gram_genericFiber _ _ a)
  rw [ProjectiveFiltration.genericFiber_constantLift, show n ⊞₂ n' = 0 from hn, inner_zero_right2] at h
  linarith

theorem two_mul_local_pairing_le_norm_sq_add (s : OnePoint K) (z : TriBits M) (ξ : FrobeniusProjectiveFiltration p M) :
    2 * ProjectiveFiltration.localPairing s z ξ ≤ norm2 z ^ 2 + norm2 ξ ^ 2 := by
  have h := two_mul_gram_le_norm_sq_add z (ξ.eval2 s)
  rw [ProjectiveFiltration.normFromZero_genericFiber] at h
  linarith [ProjectiveFiltration.local_pairing_le_fiber_gram (ξ := ξ) (s := s) (z := z)]

theorem generic_fiber_eq_of_local_pairing_ge {s : OnePoint K} {z : TriBits M} {ξ : FrobeniusProjectiveFiltration p M}
    (h : norm2 z ^ 2 + norm2 ξ ^ 2 ≤ 2 * ProjectiveFiltration.localPairing s z ξ) : ξ.eval2 s = z :=
  (eq_of_norm_le_and_sq_le_gram (by rw [ProjectiveFiltration.normFromZero_genericFiber]; linarith [ProjectiveFiltration.local_pairing_le_fiber_gram (ξ := ξ) (s := s) (z := z)])).symm

structure Frame (η : FrobeniusProjectiveFiltration p M) (a b c : OnePoint K) (n n' y : TriBits M) : Prop where
  selectedCoordinates : a ≠ b
  ac : a ≠ c
  quarterMin : b ≠ c
  of_equiv2 : Filtration2.IsOpposite n n'
  fin : η.HasFiniteDegree2
  dg : η.degree4 ≤ ProjectiveFiltration.localPairing a n η + ProjectiveFiltration.localPairing b n' η
  full : norm2 y ^ 2 + norm2 η ^ 2 ≤ 2 * ProjectiveFiltration.localPairing c y η

namespace Frame
variable {η : FrobeniusProjectiveFiltration p M} {a b c : OnePoint K} {n n' y z : TriBits M}

theorem gram_le_constant_lift_with_error (h : Frame η a b c n n' y) (hz : Orthogonal2 n n' z) {ε : ℝ≥0} (hε : 0 < ε) :
    pairing2 y z ≤ pairing2 η (ProjectiveFiltration.constantLift _ z) + ε * norm2 z ^ 2 / 2 := by
  have hy : norm2 η = norm2 y := by rw [← ProjectiveFiltration.normFromZero_genericFiber (s := c), generic_fiber_eq_of_local_pairing_ge h.full]
  have h₁ := three_point_norm_sq_le_gram_sum h.selectedCoordinates h.ac h.quarterMin h.of_equiv2 (hz.smul ε) h.fin
  have h₂ := ProjectiveFiltration.local_pairing_sub_le_dist_mul_norm (ξ := η) (s := c) (z := y) (z' := ε • z)
  have h₃ := dist_sq_eq_norm_sq_sub_inner y (ε • z)
  have hf := h.full
  rw [ProjectiveFiltration.constantLift_smul, ← one_smul ℝ≥0 η, inner_smul_smul, one_smul] at h₁
  rw [← one_smul ℝ≥0 y, inner_smul_smul, one_smul, normOf_smul] at h₃
  rw [hy] at h₂ hf
  simp only [NNReal.coe_one, one_mul] at h₁ h₃
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < ε from hε)
  nlinarith [sq_nonneg (norm2 y - dist y (ε • z)), h.dg]

theorem gram_constantLift (h : Frame η a b c n n' y) (hz : Orthogonal2 n n' z) : pairing2 η (ProjectiveFiltration.constantLift _ z) = pairing2 y z := by
  refine le_antisymm ?_ (le_of_forall_pos_le_add fun e he => ?_)
  · simpa [ProjectiveFiltration.genericFiber_constantLift, generic_fiber_eq_of_local_pairing_ge h.full] using
      ProjectiveFiltration.gram_le_gram_genericFiber (ξ := η) (η := ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 K p) z) (s := c)
  · have hq : 0 < norm2 z ^ 2 + 1 := by positivity
    have h₁ : pairing2 y z ≤ pairing2 η (ProjectiveFiltration.constantLift _ z) + e / (norm2 z ^ 2 + 1) * norm2 z ^ 2 / 2 :=
      h.gram_le_constant_lift_with_error hz (ε := ⟨_, (div_pos      he hq).le⟩) (NNReal.coe_pos.1 (div_pos he hq))
    have h₂ : e / (norm2 z ^ 2 + 1) * norm2 z ^ 2 ≤ e := by
      rw [div_mul_eq_mul_div, div_le_iff₀  hq]
      nlinarith
    linarith

theorem local_pairing_eq2 (h : Frame η a b c n n' y) (hz : Orthogonal2 n n' z) :
    ProjectiveFiltration.localPairing a z η = ProjectiveFiltration.localPairing a n η + pairing2 y (z ⊞₂ n') := by
  have hip := h.gram_constantLift (hz.box h.of_equiv2 (compatible_self_of_box_eq_zero h.of_equiv2.symm).symm)
  refine le_antisymm ?_ ?_
  · linarith [hip ▸ local_pairing_pair_sub_degree_le_gram p h.selectedCoordinates z n' h.fin, h.dg]
  · have h₁ := ProjectiveFiltration.local_pairing_add_limit_le (ξ := η) (s := a) (z := n) (z' := z ⊞₂ n')
    rw [box_comm n, hz.symm.field_point_ext_of_base_change h.of_equiv2.symm, inner_comm, hip] at h₁
    linarith

end Frame

end AuxiliaryTheory.PrimeCoordinates.AbcCriteria
