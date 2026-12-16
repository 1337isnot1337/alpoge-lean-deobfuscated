/- Reading edition
Defines Frame η with opposite n, n', using cancellation limits to evaluate pairing2
η (constantLift z) = pairing2 y z and localPairing a z η for PairingSumZero n n' z.
-/

module

public import P.PrimeCoordinates.F.FrobeniusProjectiveFiltrationLimit

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.AbcCriteria
open MetricCone CompleteCATZeroSpace LocalModels
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
variable {M : FiniteRankModel.{0} K}

theorem eq_of_norm_sq_add_le_two_mul_gram {X : Type*} [MetricSpace X] [MetricCone X] {x y : X} (h : norm2 x ^ 2 + norm2 y ^ 2 ≤ 2 * pairing2 x y) :
    x = y := by
  have h₁ := dist_sq_eq_norm_sq_sub_inner x y
  have h₂ : dist x y ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₂)

theorem two_mul_gram_le_norm_sq_add {X : Type*} [MetricSpace X] [MetricCone X] (x y : X) : 2 * pairing2 x y ≤ norm2 x ^ 2 + norm2 y ^ 2 := by
  have h₁ := dist_sq_eq_norm_sq_sub_inner x y
  nlinarith [sq_nonneg (dist x y)]

theorem support_fiber_limit_of_cancellation [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {y : OnePoint K → UnitFiltration M} (hn : Filtration2.IsOpposite (y a) (y b)) (hz : Filtration2.CancelsOnSteps (y a) (y b) (y c)) (s : OnePoint K) :
    supportFiberLimit p {a, b, c} y s = y c := by
  have hTripleY : PairingSumZero (y a) (y b) (y c) := (hn.compatible_iff_inner_add_eq_zero _).1 hz
  have hn' : y b ⊞₂ y a = 0 := by rw [box_comm]; exact hn
  let y₀ : OnePoint K → UnitFiltration M := fun v => if v = a then 0 else y v
  let α : OnePoint K → ℝ≥0 := fun v => if v = a then 1 else 0
  have hy : ∀ v, y v = y₀ v ⊞₂ α v • y a := fun v => by
    by_cases hWitness : v = a <;> simp [y₀, α, hWitness]
  have hk : ∀ v ∈ ({a, b, c} : Finset (OnePoint K)), Filtration2.CancelsOnSteps (y a) (y b) (y₀ v) := fun v hWitness => by
    rw [hn.compatible_iff_inner_add_eq_zero]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hWitness
    rcases hWitness with rfl | rfl | rfl
    · simp [y₀]
    · simpa [y₀, hab.symm, PairingSumZero] using (compatible_self_of_box_eq_zero hn').symm
    · simpa [y₀, hac.symm, PairingSumZero] using hTripleY
  have hsum : ∑ v ∈ ({a, b, c} : Finset (OnePoint K)), α v = 1 := by simp [α]
  have hsub : supportFiberLimit p {a, b, c} y₀ s = supportFiberLimit p {b, c} y₀ s :=
    supportFiberLimit_subset_zero p y₀ s (Finset.subset_insert _ _) fun v hWitness hv' => by
      rcases Finset.mem_insert.1 hWitness with rfl | hWitness
      · simp [y₀]
      · exact absurd hWitness hv'
  rw [supportFiberLimit_congr p _ y _ s fun v _ => hy v, support_fiber_add_smul p _ y₀ s hn hk α, hsum, one_smul, hsub,
    supportFiberLimit_pair p y₀ s hbc]
  simp only [y₀, hab.symm, hac.symm, ite_false]
  rw [box_comm (y b)]
  exact PairingSumZero.box_add_cancel_of_orthogonal hn' hTripleY.symm

theorem exists_three_point_label [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x y z : UnitFiltration M) : ∃ l : OnePoint K → UnitFiltration M, l a = x ∧ l b = y ∧ l c = z ∧ ∀ ξ : FrobeniusProjectiveFiltration p M,
      ProjectiveFiltration.filtrationScore {a, b, c} l ξ = ProjectiveFiltration.localPairing a x ξ + ProjectiveFiltration.localPairing b y ξ + ProjectiveFiltration.localPairing c z ξ - ξ.degree4 := by
  let l : OnePoint K → UnitFiltration M := fun v => if v = a then x else if v = b then y else z
  have la : l a = x := by simp [l]
  have lb : l b = y := by simp [l, hab.symm]
  have lc : l c = z := by simp [l, hac.symm, hbc.symm]
  refine ⟨l, la, lb, lc, fun ξ => ?_⟩
  rw [ProjectiveFiltration.filtrationScore, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, la, lb, lc, add_assoc]

theorem three_point_score_le_gram_constantLift {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {n n' z : UnitFiltration M}
    (hn : Filtration2.IsOpposite n n') (hz : PairingSumZero n n' z) {ξ : FrobeniusProjectiveFiltration p M} (hξ : ξ.HasFiniteDegree2) :
    ProjectiveFiltration.localPairing a n ξ + ProjectiveFiltration.localPairing b n' ξ + ProjectiveFiltration.localPairing c z ξ - ξ.degree4 ≤ pairing2 ξ (ProjectiveFiltration.constantLift _ z) := by
  classical
  obtain ⟨l, la, lb, lc, hl⟩ := exists_three_point_label (p := p) hab hac hbc n n' z
  have hh : projectiveLimit p {a, b, c} l = ProjectiveFiltration.constantLift _ z := ProjectiveFiltration.ext_eval _ _ fun s => by
    rw [generic_fiber_projective_limit, ProjectiveFiltration.eval_constantLift, support_fiber_limit_of_cancellation hab hac hbc (by rwa [la, lb]) (by rwa [la, lb, lc, hn.compatible_iff_inner_add_eq_zero]), lc]
  have h := (projective_limit_condition p {a, b, c} l).le ξ hξ
  rwa [hh, hl] at h

theorem constant_lift_has_finite_degree (u : UnitFiltration M) : (ProjectiveFiltration.constantLift (FrobeniusData.ofCharP K p) u).HasFiniteDegree2 := by simp [ProjectiveFiltration.HasFiniteDegree2, ProjectiveFiltration.extendedDegree_constantLift]

theorem three_point_score_add_gram_le {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x y z u : UnitFiltration M) {ξ : FrobeniusProjectiveFiltration p M}
    (hξ : ξ.HasFiniteDegree2) : ProjectiveFiltration.localPairing a x ξ + ProjectiveFiltration.localPairing b y ξ + ProjectiveFiltration.localPairing c z ξ - ξ.degree4 + (pairing2 x u + pairing2 y u + pairing2 z u) ≤
      ProjectiveFiltration.localPairing a x (ξ ⊞₂ ProjectiveFiltration.constantLift _ u) + ProjectiveFiltration.localPairing b y (ξ ⊞₂ ProjectiveFiltration.constantLift _ u) + ProjectiveFiltration.localPairing c z (ξ ⊞₂ ProjectiveFiltration.constantLift _ u) -
        ProjectiveFiltration.degree4 (ξ ⊞₂ ProjectiveFiltration.constantLift _ u) := by
  classical
  obtain ⟨l, -, -, -, hl⟩ := exists_three_point_label (p := p) hab hac hbc x y z
  have h := ProjectiveFiltration.filtrationScore_add_le_box {a, b, c} l hξ (constant_lift_has_finite_degree u)
  simpa only [hl, ProjectiveFiltration.extension_basic, ProjectiveFiltration.degree4, ProjectiveFiltration.extendedDegree_constantLift, ENNReal.toReal_zero, sub_zero] using h

theorem opposite_local_pairings_le_degree {a b : OnePoint K} (hab : a ≠ b) {n n' : UnitFiltration M} (hn : Filtration2.IsOpposite n n') {ξ : FrobeniusProjectiveFiltration p M}
    (hξ : ξ.HasFiniteDegree2) : ProjectiveFiltration.localPairing a n ξ + ProjectiveFiltration.localPairing b n' ξ ≤ ξ.degree4 := by
  have h := local_pairing_pair_sub_degree_le_gram p hab n n' hξ
  rw [show n ⊞₂ n' = 0 from hn, ← MetricCone.zero_smul2 (0 : UnitFiltration M), ProjectiveFiltration.constantLift_smul, MetricCone.zero_smul2, inner_zero_right2] at h
  linarith

theorem two_mul_local_pairing_le_norm_sq_add (s : OnePoint K) (z : UnitFiltration M) (ξ : FrobeniusProjectiveFiltration p M) : 2 * ProjectiveFiltration.localPairing s z ξ ≤ norm2 z ^ 2 + norm2 ξ ^ 2 := by
  have h₁ := ProjectiveFiltration.local_pairing_le_fiber_gram ξ s z
  have h₂ := two_mul_gram_le_norm_sq_add z (ξ.eval2 s)
  rw [ProjectiveFiltration.norm_eval] at h₂
  linarith

theorem generic_fiber_eq_of_full_pairing {s : OnePoint K} {z : UnitFiltration M} {ξ : FrobeniusProjectiveFiltration p M} (h : norm2 z ^ 2 + norm2 ξ ^ 2 ≤ 2 * ProjectiveFiltration.localPairing s z ξ) :
    ξ.eval2 s = z := by
  have h₁ := ProjectiveFiltration.local_pairing_le_fiber_gram ξ s z
  exact (eq_of_norm_sq_add_le_two_mul_gram (by rw [ProjectiveFiltration.norm_eval]; linarith)).symm

structure Frame (η : FrobeniusProjectiveFiltration p M) (a b c : OnePoint K) (n n' y : UnitFiltration M) : Prop where
  a_ne_b : a ≠ b
  ac : a ≠ c
  b_ne_c : b ≠ c
  opposite_ab : Filtration2.IsOpposite n n'
  fin : η.HasFiniteDegree2
  dg : η.degree4 ≤ ProjectiveFiltration.localPairing a n η + ProjectiveFiltration.localPairing b n' η
  full : norm2 y ^ 2 + norm2 η ^ 2 ≤ 2 * ProjectiveFiltration.localPairing c y η

namespace Frame
variable {η : FrobeniusProjectiveFiltration p M} {a b c : OnePoint K} {n n' y z : UnitFiltration M}

theorem gram_le_constant_lift_with_error (h : Frame η a b c n n' y) (hz : PairingSumZero n n' z) {ε : ℝ≥0} (hε : 0 < ε) :
    pairing2 y z ≤ pairing2 η (ProjectiveFiltration.constantLift _ z) + ε * norm2 z ^ 2 / 2 := by
  have h₁ := three_point_score_le_gram_constantLift h.a_ne_b h.ac h.b_ne_c h.opposite_ab (hz.smul ε) h.fin
  rw [ProjectiveFiltration.constantLift_smul, inner_smul_right2] at h₁
  have h₂ := ProjectiveFiltration.local_pairing_sub_le_dist_mul_norm η c y (ε • z)
  have h₃ := dist_sq_eq_norm_sq_sub_inner y (ε • z)
  rw [inner_smul_right2, normOf_smul] at h₃
  have h₄ : norm2 y = norm2 η := by rw [← generic_fiber_eq_of_full_pairing h.full, ProjectiveFiltration.norm_eval]
  have h₅ := sq_nonneg (dist y (ε • z) - norm2 η)
  have hε' : (0 : ℝ) < ε := hε
  have h₆ : ε * pairing2 y z ≤ ε * (pairing2 η (ProjectiveFiltration.constantLift _ z) + ε * norm2 z ^ 2 / 2) := by
    have h₇ := h.full
    rw [h₄] at h₃ h₇
    nlinarith [h.dg]
  exact le_of_mul_le_mul_left h₆ hε'

theorem gram_constantLift (h : Frame η a b c n n' y) (hz : PairingSumZero n n' z) : pairing2 η (ProjectiveFiltration.constantLift _ z) = pairing2 y z := by
  refine le_antisymm ?_ (le_of_forall_pos_le_add fun δ hδ => ?_)
  · simpa only [ProjectiveFiltration.eval_constantLift, generic_fiber_eq_of_full_pairing h.full] using ProjectiveFiltration.gram_le_gram_eval η (ProjectiveFiltration.constantLift _ z) c
  · have hpos : 0 < δ / (norm2 z ^ 2 + 1) := by positivity
    have h₁ : pairing2 y z ≤ pairing2 η (ProjectiveFiltration.constantLift _ z) + δ / (norm2 z ^ 2 + 1) * norm2 z ^ 2 / 2 :=
      h.gram_le_constant_lift_with_error hz (ε := ⟨_, hpos.le⟩) hpos
    have h₂ : δ / (norm2 z ^ 2 + 1) * norm2 z ^ 2 ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith

theorem local_pairing_eq (h : Frame η a b c n n' y) (hz : PairingSumZero n n' z) :
    ProjectiveFiltration.localPairing a z η = ProjectiveFiltration.localPairing a n η + pairing2 y (z ⊞₂ n') := by
  have hn' : n' ⊞₂ n = 0 := by rw [box_comm]; exact h.opposite_ab
  have hk : PairingSumZero n n' (z ⊞₂ n') := hz.box h.opposite_ab (compatible_self_of_box_eq_zero hn').symm
  have h₁ := ProjectiveFiltration.local_pairing_add_limit_le η a n (z ⊞₂ n')
  rw [box_comm n, PairingSumZero.box_add_cancel_of_orthogonal hn' hz.symm, inner_comm, h.gram_constantLift hk] at h₁
  have h₂ := local_pairing_pair_sub_degree_le_gram p h.a_ne_b z n' h.fin
  rw [h.gram_constantLift hk] at h₂
  linarith [h.dg]
end Frame

end AuxiliaryTheory.PrimeCoordinates.AbcCriteria
