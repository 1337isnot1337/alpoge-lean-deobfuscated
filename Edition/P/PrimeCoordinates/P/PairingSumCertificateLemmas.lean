/- Reading edition
Collects basic facts about the pairing on profiles, including symmetry, nonnegativity,
equivalence invariance, uniqueness and cancellation of sum certificates, distance
identities, and passage of sums and order to limits.
-/

module

public import P.PrimeCoordinates.T.ThreePointCrossPairing

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiltrationIntegration
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}
variable {A B C W X Y Z : EquivariantFiltrationPair a}

theorem pairing_comm2 (A B : EquivariantFiltrationPair a) : pairing4 A B = pairing4 B A := inner_comm _ _
theorem pairing_self (A : EquivariantFiltrationPair a) : pairing4 A A = norm2 (A.f 0) ^ 2 := inner_self _
theorem pairing_self_nonneg (A : EquivariantFiltrationPair a) : 0 ≤ pairing4 A A := by rw [pairing_self]; positivity
theorem pairing_smul_left (c : ℝ≥0) (A B : EquivariantFiltrationPair a) : pairing4 (c • A) B = c * pairing4 A B := inner_smul_left2 c _ _
theorem pairing_smul_right (c : ℝ≥0) (A B : EquivariantFiltrationPair a) : pairing4 A (c • B) = c * pairing4 A B := inner_smul_right2 c _ _
theorem pairing_congr_eqv {A' B' : EquivariantFiltrationPair a} (h : Eqv A A') (h' : Eqv B B') : pairing4 A B = pairing4 A' B' := by
  rw [pairing4, h.1, h'.1]
theorem eqv_refl (A : EquivariantFiltrationPair a) : Eqv A A := ⟨rfl, rfl⟩
theorem eqv_symm (h : Eqv A B) : Eqv B A := ⟨h.1.symm, h.2.symm⟩
theorem eqv_trans (h : Eqv A B) (h' : Eqv B C) : Eqv A C := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
theorem eqv_smul (h : Eqv A B) (c : ℝ≥0) : Eqv (c • A) (c • B) := ⟨congrArg (c • ·) h.1, congrArg (c • ·) h.2⟩
theorem sum_certificate_unique {Z' : EquivariantFiltrationPair a} (h : IsCompatibleDecomposition X Y Z) (h' : IsCompatibleDecomposition X Y Z') : Eqv Z Z' :=
  ⟨h.2.1.trans h'.2.1.symm, h.2.2.trans h'.2.2.symm⟩
theorem compatible_smul_left (h : Compatible3 A B) (c : ℝ≥0) : Compatible3 (c • A) B := by
  simpa only [EquivariantFiltrationPair.one_smul3] using h.smul c 1
theorem compatible_smul_right (h : Compatible3 A B) (c : ℝ≥0) : Compatible3 A (c • B) := (compatible_smul_left h.symm c).symm
theorem pairing_sum_eq_add (h : IsCompatibleDecomposition X Y Z) (hX : Compatible3 X W) (hY : Compatible3 Y W) : pairing4 W Z = pairing4 W X + pairing4 W Y := by
  rw [pairing_comm2 W, pairing_comm2 W, pairing_comm2 W, h.pairing4 hX hY]
theorem sum_certificate_compatible_left (h : IsCompatibleDecomposition X Y Z) : Compatible3 Z X := h.realizations_compatible (compatible_refl X) h.1.symm
theorem sum_certificate_compatible_right (h : IsCompatibleDecomposition X Y Z) : Compatible3 Z Y := h.realizations_compatible h.1 (compatible_refl Y)

theorem dist_sq_eq_pairing_expansion (A B : EquivariantFiltrationPair a) : dist (A.f 0) (B.f 0) ^ 2 = pairing4 A A + pairing4 B B - 2 * pairing4 A B := by
  rw [dist_sq_eq_norm_sq_sub_inner, pairing_self, pairing_self]
theorem dist_h_eq_dist_f_of_compatible (h : Compatible3 A B) : dist (A.h 0) (B.h 0) = dist (A.f 0) (B.f 0) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner, A.norm_H_eq (admissible_coordForm 0),
    B.norm_H_eq (admissible_coordForm 0), h.gram_H_H_same (admissible_coordForm 0)]
theorem eqv_of_pairing_expansion_nonpos (h : Compatible3 A B) (h0 : pairing4 A A + pairing4 B B - 2 * pairing4 A B ≤ 0) : Eqv A B := by
  have hf : dist (A.f 0) (B.f 0) = 0 := by
    rw [← dist_sq_eq_pairing_expansion] at h0
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h0 (sq_nonneg _))
  exact ⟨dist_eq_zero.1 hf, dist_eq_zero.1 ((dist_h_eq_dist_f_of_compatible h).trans hf)⟩
theorem sum_certificate_congr_eqv {X' Y' Z' : EquivariantFiltrationPair a} (h : IsCompatibleDecomposition X Y Z) (hX : Eqv X X') (hY : Eqv Y Y') (hDataZ : Eqv Z Z') :
    IsCompatibleDecomposition X' Y' Z' :=
  ⟨h.1.congr hX hY, by rw [← hX.1, ← hY.1, ← hDataZ.1, h.2.1], by rw [← hX.2, ← hY.2, ← hDataZ.2, h.2.2]⟩
theorem sum_certificate_of_pairings (hAB : Compatible3 A B) (hAC : Compatible3 A C) (hBC : Compatible3 B C) (h₁ : pairing4 C A = pairing4 A A + pairing4 B A)
    (h₂ : pairing4 C B = pairing4 A B + pairing4 B B) (h₃ : pairing4 C C = pairing4 A C + pairing4 B C) : IsCompatibleDecomposition A B C := by
  have hs := is_sum_box hAB
  refine sum_certificate_congr_eqv hs (eqv_refl _) (eqv_refl _) (eqv_of_pairing_expansion_nonpos (hs.realizations_compatible hAC hBC) ?_)
  rw [hs.pairing4 hAC hBC, hs.pairing4 (sum_certificate_compatible_left hs).symm (sum_certificate_compatible_right hs).symm,
    pairing_sum_eq_add hs (compatible_refl A) hAB.symm, pairing_sum_eq_add hs hAB (compatible_refl B)]
  linarith [pairing_comm2 A C, pairing_comm2 B C]
theorem sum_certificate_zero_smul_right (h : Compatible3 A B) : IsCompatibleDecomposition A ((0 : ℝ≥0) • B) A :=
  ⟨compatible_smul_right h 0, by simp, by simp⟩
theorem eqv_zero_of_pairing_self_nonpos (h : Compatible3 A B) (h0 : pairing4 A A ≤ 0) : Eqv A ((0 : ℝ≥0) • B) :=
  eqv_of_pairing_expansion_nonpos (compatible_smul_right h 0) (by simpa [pairing_smul_left, pairing_smul_right] using h0)
theorem sum_certificate_difference {P D D' V R R' : EquivariantFiltrationPair a} (h : IsCompatibleDecomposition P D R) (h' : IsCompatibleDecomposition P D' R') (hV : IsCompatibleDecomposition R V R') :
    IsCompatibleDecomposition D V D' := by
  have hVEqSymm := (sum_certificate_compatible_left hV).symm
  have hP : ∀ {W}, Compatible3 P W → Compatible3 R W → Compatible3 R' W → Compatible3 D W ∧ Compatible3 V W ∧ Compatible3 D' W ∧
      pairing4 D' W = pairing4 D W + pairing4 V W := fun {W} h₁ h₂ h₃ => by
    have hD := h.compatible_right_of_sum h₁ h₂
    have hV' := hV.compatible_right_of_sum h₂ h₃
    have hD' := h'.compatible_right_of_sum h₁ h₃
    refine ⟨hD, hV', hD', ?_⟩
    linarith [h.pairing4 h₁ hD, hV.pairing4 h₂ hV', h'.pairing4 h₁ hD']
  have a₁ := hP (compatible_refl P) (sum_certificate_compatible_left h) (sum_certificate_compatible_left h')
  have a₂ := hP (sum_certificate_compatible_left h).symm (compatible_refl R) hVEqSymm.symm
  have a₃ := hP (sum_certificate_compatible_left h').symm hVEqSymm (compatible_refl R')
  have b₁ := hP a₁.1.symm a₂.1.symm a₃.1.symm
  have b₂ := hP a₁.2.1.symm a₂.2.1.symm a₃.2.1.symm
  have b₃ := hP a₁.2.2.1.symm a₂.2.2.1.symm a₃.2.2.1.symm
  exact sum_certificate_of_pairings b₂.1 b₃.1 b₃.2.1 b₁.2.2.2 b₂.2.2.2 b₃.2.2.2

private theorem tendsto_gram2 {E : Type*} [MetricSpace E] [MetricCone E] {x y : ℕ → E} {x' y' : E}
    (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => pairing2 (x n) (y n)) atTop (𝓝 (pairing2 x' y')) := by
  simpa only [Function.comp_def] using (continuous_inner2.tendsto (x', y')).comp (hx.prodMk_nhds hy)
private theorem tendsto_box_add {E : Type*} [MetricSpace E] [MetricCone E] [CompleteCATZeroSpace E] {x y : ℕ → E} {x' y' : E}
    (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (x' ⊞₂ y')) := by
  simpa only [Function.comp_def] using (continuous_box.tendsto (x', y')).comp (hx.prodMk_nhds hy)
def HasTaggedMatrixLimit (A : ℕ → EquivariantFiltrationPair a) (B : EquivariantFiltrationPair a) : Prop :=
  Tendsto (fun n => (A n).f 0) atTop (𝓝 (B.f 0)) ∧ Tendsto (fun n => (A n).h 0) atTop (𝓝 (B.h 0))
theorem ultraproduct_const (B : EquivariantFiltrationPair a) : HasTaggedMatrixLimit (fun _ => B) B := ⟨tendsto_const_nhds, tendsto_const_nhds⟩
theorem HasTaggedMatrixLimit.pairing4 {A : ℕ → EquivariantFiltrationPair a} (h : HasTaggedMatrixLimit A B) (W : EquivariantFiltrationPair a) :
    Tendsto (fun n => pairing4 (A n) W) atTop (𝓝 (pairing4 B W)) :=
  tendsto_gram2 h.1 tendsto_const_nhds
theorem HasTaggedMatrixLimit.pairing_self {A : ℕ → EquivariantFiltrationPair a} (h : HasTaggedMatrixLimit A B) :
    Tendsto (fun n => EquivariantFiltrationPair.pairing4 (A n) (A n)) atTop (𝓝 (EquivariantFiltrationPair.pairing4 B B)) :=
  tendsto_gram2 h.1 h.1
theorem HasTaggedMatrixLimit.shift {A : ℕ → EquivariantFiltrationPair a} (h : HasTaggedMatrixLimit A B) (k : ℕ) : HasTaggedMatrixLimit (fun n => A (n + k)) B :=
  ⟨h.1.comp (tendsto_add_atTop_nat k), h.2.comp (tendsto_add_atTop_nat k)⟩
theorem ultraproduct_smul {c : ℕ → ℝ≥0} {c' : ℝ≥0} {A : ℕ → EquivariantFiltrationPair a} (hc : Tendsto c atTop (𝓝 c')) (h : HasTaggedMatrixLimit A B) :
    HasTaggedMatrixLimit (fun n => c n • A n) (c' • B) :=
  ⟨(MetricCone.continuous_smul2.tendsto (c', B.f 0)).comp (hc.prodMk_nhds h.1),
    (MetricCone.continuous_smul2.tendsto (c', B.h 0)).comp (hc.prodMk_nhds h.2)⟩
theorem limit_of_sum_certificates {X Y Z : ℕ → EquivariantFiltrationPair a} {X' Y' Z' : EquivariantFiltrationPair a} (h : ∀ n, IsCompatibleDecomposition (X n) (Y n) (Z n))
    (h' : IsCompatibleDecomposition X' Y' Z') (hX : HasTaggedMatrixLimit X X') (hY : HasTaggedMatrixLimit Y Y') : HasTaggedMatrixLimit Z Z' := by
  constructor
  · simp only [(h _).2.1, h'.2.1]
    exact tendsto_box_add hX.1 hY.1
  · simp only [(h _).2.2, h'.2.2]
    exact tendsto_box_add hX.2 hY.2
theorem le_of_limits {X Y : ℕ → EquivariantFiltrationPair a} {X' Y' : EquivariantFiltrationPair a} (h : ∀ᶠ n in atTop, Le (X n) (Y n))
    (hXBound9 : ∀ m n, Compatible3 (X m) (X n)) (hXY : ∀ m n, Compatible3 (X m) (Y n)) (hYLe3 : ∀ m n, Compatible3 (Y m) (Y n))
    (hX : HasTaggedMatrixLimit X X') (hY : HasTaggedMatrixLimit Y Y') : Le X' Y' := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 h
  exact Le.of_tendsto (fun n => hk (n + k) (Nat.le_add_left k n)) (fun _ _ => hXBound9 _ _) (fun _ _ => hXY _ _)
    (fun _ _ => hYLe3 _ _) (hX.shift k) (hY.shift k)

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem crossPairing_le_half_diff_add {R D π : EquivariantFiltrationPair a} (hX : IsCompatibleDecomposition R D X) (hA : IsCompatibleDecomposition R C A) (hCompatXA : Compatible3 X A) (hR : Compatible3 R π)
    (hCompatXPi : Compatible3 X π) (hCompatAPi : Compatible3 A π) : crossPairing X A π ≤ (pairing4 X π - pairing4 A π) / 2 + pairing4 C π := by
  have hD := hX.compatible_right_of_sum hR hCompatXPi
  have hC := hA.compatible_right_of_sum hR hCompatAPi
  have hXR := sum_certificate_compatible_left hX
  have hXC := (hA.compatible_right_of_sum hXR.symm hCompatXA.symm).symm
  have h := crossPairing_subadd_left (sum_certificate_zero_smul_right (compatible_refl X)) hA hXR hXC (compatible_smul_left hXR 0) (compatible_smul_left hXC 0) π
  rw [crossPairing_of_sum hX hD, crossPairing_comm _ C, crossPairing_of_sum (sum_certificate_zero_smul_right hXC.symm).symm hC] at h
  linarith [hX.pairing4 hR hD, hA.pairing4 hR hC]
theorem extremal_S_sq_eq (h : A.IsExtremal) : A.S ^ 2 = (p - 1) ^ 2 * pairing4 A A / 2 := by
  classical
  have h₁ := (compatible_refl A).gram_projective_midpoints OnePoint.infty OnePoint.infty
  rw [ite_eq_left rfl, inner_self] at h₁
  rw [S, h, mul_pow, h₁]
  ring
theorem extremal_pairing_bound [IsAlgClosed K] (hM : M.mass2 = 1) {P R : EquivariantFiltrationPair a} (hP : P.IsExtremal) (hR : R.IsExtremal)
    (h : Compatible3 P R) : (p + 1) * pairing4 P R ≤ p * pairing4 P P + pairing4 R R := by
  have h₁ := S_le_scaled_coordinate_dist hM P hR
  have h₂ : P.S ^ 2 ≤ importedHeightGapProof P R ^ 2 := pow_le_pow_left₀ (normOf_nonneg _) h₁ 2
  rw [extremal_S_sq_eq hP, scaled_coordinate_dist_sq h, ← pairing_self, ← pairing_self] at h₂
  linarith

end AuxiliaryTheory.PrimeCoordinates.FiltrationIntegration
