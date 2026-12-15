/- Reading edition
Uses scaled pairing inequalities, saturation and passage to limits to deduce P ≤ R from θP
≤ R when both pairs are compatible extremals and pθ > 1.
-/

module

public import P.PrimeCoordinates.S.SharpDegreeWitnessesAndStarSums

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal NNRat BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.AbcCriteria
open MetricCone CompleteCATZeroSpace LocalModels EquivariantFiltrationPair
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {G P Q R Y : EquivariantFiltrationPair a}

theorem exists_nnrat_between {x y : ℝ≥0} (h : x < y) : ∃ r : ℚ≥0, x < r ∧ (r : ℝ≥0) < y := by
  obtain ⟨r, h₁, h₂⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  have h₀ : 0 ≤ r := by exact_mod_cast x.2.trans h₁.le
  lift r to ℚ≥0 using h₀
  exact ⟨r, by exact_mod_cast h₁, by exact_mod_cast h₂⟩

def ScaledPairingBound (P R : EquivariantFiltrationPair a) (θ σ : ℝ≥0) : Prop :=
  ∀ (G : EquivariantFiltrationPair a) (c : ℝ≥0), Le G (c • R) → Compatible3 P G → θ * pairing4 P G ≤ σ * pairing4 R G

theorem ScaledPairingBound.mono {θ σ θ' σ' : ℝ≥0} (h : ScaledPairingBound P R θ σ) (hθ : θ' ≤ θ) (hσ : σ ≤ σ') : ScaledPairingBound P R θ' σ' :=
  fun G c hG hP => calc
    (θ' : ℝ) * pairing4 P G ≤ θ * pairing4 P G := mul_le_mul_of_nonneg_right hθ hP.compat_pairing_nonneg
    _ ≤ σ * pairing4 R G := h G c hG hP
    _ ≤ σ' * pairing4 R G := mul_le_mul_of_nonneg_right hσ (compatible_of_le_smul hG).symm.compat_pairing_nonneg

def IsSaturated2 (P R : EquivariantFiltrationPair a) : Prop :=
  ∀ s t : ℚ≥0, ∃ Y Q : EquivariantFiltrationPair a, IsCompatibleDecomposition ((s : ℝ≥0) • P) ((t : ℝ≥0) • R) Y ∧ IsExtremalWitness Y Q ∧ Compatible3 P Q ∧ Compatible3 R Q

variable [IsAlgClosed K] (hM : M.mass2 = 1)
include hM

theorem scaled_pairing_bound_of_extremals (hR : R.IsExtremal) (hP : P.IsExtremal) (h : Compatible3 P R) {θ σ : ℝ≥0}
    (hle : Le (θ • P) R) (h₁ : θ ≤ σ) (h₂ : 2 ≤ σ + p * θ) : ScaledPairingBound P R θ σ := fun G c hG hPG => by
  have hCompatSymm := (compatible_of_le_smul hG).symm
  have hr := hCompatSymm.compat_pairing_nonneg
  have hPairingEstimate := pairing_le_scaled_cross_pairing hM hR hP h hG
  have hCrossPairingTriangle := cross_pairing_triangle (h.smul (θ * 2) 2) (R.compatible_refl.smul 2 (θ * ((p : ℝ≥0) + 1)))
    (h.smul (θ * 2) (θ * ((p : ℝ≥0) + 1))) G
  rw [cross_pairing_same_ray hCompatSymm, ← EquivariantFiltrationPair.smul_smul2, ← EquivariantFiltrationPair.smul_smul2, cross_pairing_smul_both, EquivariantFiltrationPair.smul_smul2, mul_comm θ 2,
    ← EquivariantFiltrationPair.smul_smul2, cross_pairing_smul_both, crossPairing_comm (θ • P), cross_pairing_eq_of_le hle (compatible_smul_left hPG _) hCompatSymm,
    pairing_smul_left] at hCrossPairingTriangle
  push_cast at hCrossPairingTriangle
  have habs : |(2 : ℝ) - θ * (p + 1)| ≤ 2 * σ - 2 + θ * (p - 1) := by
    have h₁' : (θ : ℝ) ≤ σ := h₁
    have h₂' : (2 : ℝ) ≤ σ + p * θ := by exact_mod_cast h₂
    rw [abs_le]
    constructor <;> linarith
  have h₃ := mul_le_mul_of_nonneg_right habs hr
  have h₄ := mul_le_mul_of_nonneg_left hPairingEstimate θ.2
  change (θ : ℝ) * _ ≤ (θ : ℝ) * _ at h₄
  linarith

theorem witness_pairing_difference_le {ε θ σ t : ℝ≥0} (h : Compatible3 P R) (hle : Le (θ • P) R) (hd : ScaledPairingBound P R θ σ)
    (hY : IsCompatibleDecomposition ((ε * θ) • P) (t • R) Y) (hQ : IsExtremalWitness Y Q) (hPQ : Compatible3 P Q) (hCompatibleRQ : Compatible3 R Q) :
    θ * (pairing4 Q P - pairing4 Y P) ≤ σ * (pairing4 Q R - pairing4 Y R) := by
  have hCompatibleYP : Compatible3 Y P := hY.realizations_compatible (compatible_smul_left P.compatible_refl _) (compatible_smul_left h.symm _)
  have hCompatibleYR : Compatible3 Y R := hY.realizations_compatible (compatible_smul_left h _) (compatible_smul_left R.compatible_refl _)
  obtain ⟨⟨G, hG⟩, hGComparison⟩ := hQ.le hM
  have hGPCompatible : Compatible3 G P := hG.compatible_right_of_sum hCompatibleYP hPQ.symm
  have hGRCompatible : Compatible3 G R := hG.compatible_right_of_sum hCompatibleYR hCompatibleRQ.symm
  have h₁ : Le Y ((ε + t) • R) := le_of_sum_certificate hY (is_sum_smul_add R ε t) (by simpa only [EquivariantFiltrationPair.smul_smul2] using hle.smul ε)
  have h₂ : Le G ((p : ℝ≥0) • Y) := (left_le_sum hG.symm).trans hGComparison (compatible_smul_right hG.1.symm _)
  have h₃ : Le G (((p : ℝ≥0) * (ε + t)) • R) :=
    h₂.trans (by simpa only [EquivariantFiltrationPair.smul_smul2] using h₁.smul p) (compatible_smul_right hGRCompatible _)
  have h₄ := hd G _ h₃ hGPCompatible.symm
  rw [hG.pairing4 hCompatibleYP hGPCompatible, hG.pairing4 hCompatibleYR hGRCompatible, pairing_comm2 G, pairing_comm2 G]
  simpa only [add_sub_cancel_left] using h₄

theorem cross_pairing_le_with_error {ε θ σ t : ℝ≥0} (hR : R.IsExtremal) (h : Compatible3 P R) (hle : Le (θ • P) R) (hd : ScaledPairingBound P R θ σ)
    (hε : 0 < ε) (ht : ε * σ + t = 1) (hY : IsCompatibleDecomposition ((ε * θ) • P) (t • R) Y) (hQ : IsExtremalWitness Y Q) (hPQ : Compatible3 P Q)
    (hCompatibleRQ : Compatible3 R Q) : 2 * (p - 1) * crossPairing (θ • P) (σ • R) R ≤ (p - 1) * (σ * pairing4 R R - θ * pairing4 P R) +
      ε * ((2 + (p + 1) / 2) * (σ ^ 2 * pairing4 R R - 2 * σ * θ * pairing4 P R + θ ^ 2 * pairing4 P P)) := by
  have hCompatibleYP : Compatible3 Y P := hY.realizations_compatible (compatible_smul_left P.compatible_refl _) (compatible_smul_left h.symm _)
  have hCompatibleYR : Compatible3 Y R := hY.realizations_compatible (compatible_smul_left h _) (compatible_smul_left R.compatible_refl _)
  have ht' : (t : ℝ) = 1 - ε * σ := by
    have : (ε : ℝ) * σ + t = 1 := by exact_mod_cast ht
    linarith
  have e : ∀ Z, Compatible3 P Z → Compatible3 R Z → pairing4 Y Z = ε * θ * pairing4 P Z + (1 - ε * σ) * pairing4 R Z := fun Z hP hR => by
    rw [hY.pairing4 (compatible_smul_left hP _) (compatible_smul_left hR _), pairing_smul_left, pairing_smul_left, ht', NNReal.coe_mul]
  have hN : crossPairing Y R R = ε * crossPairing (θ • P) (σ • R) R := by
    have hsum := is_sum_smul_add R (ε * σ) t
    rw [ht, EquivariantFiltrationPair.one_smul3] at hsum
    rw [crossPairing_sumCertificate hY hsum (h.smul _ _), ← EquivariantFiltrationPair.smul_smul2, ← EquivariantFiltrationPair.smul_smul2, cross_pairing_smul_both]
  have h₁ := witness_pairing_difference_le hM h hle hd hY hQ hPQ hCompatibleRQ
  have h₂ := norm_sq_le_of_extremal hR hCompatibleYR
  have h₃ : R.S ^ 2 ≤ importedHeightGapProof R Q ^ 2 := pow_le_pow_left₀ (normOf_nonneg _) (S_le_scaled_coordinate_dist hM R hQ.hPreservesExtremal) 2
  rw [hQ.eq, scaled_coordinate_dist_sq hQ.compat, mul_pow, dist_coordinate_sq_eq_pairing hCompatibleYR, hN, ← pairing_self] at h₂
  rw [scaled_coordinate_dist_sq hCompatibleRQ, ← pairing_self] at h₃
  rw [e Y hCompatibleYP.symm hCompatibleYR.symm, pairing_comm2 P Y, pairing_comm2 R Y, e Q hPQ hCompatibleRQ] at h₂
  rw [pairing_comm2 Q, pairing_comm2 Q] at h₁
  rw [e P P.compatible_refl h.symm, e R h R.compatible_refl, pairing_comm2 R P] at h₁ h₂
  have hk : (0 : ℝ) < (p + 1) * ε := by positivity
  refine le_of_mul_le_mul_left ?_ hk
  have h₄ := mul_le_mul_of_nonneg_left h₁ hk.le
  linarith

theorem smul_le_smul_of_rational_bound {θ σ : ℚ≥0} (hR : R.IsExtremal) (h : Compatible3 P R) (sat : IsSaturated2 P R) (hle : Le ((θ : ℝ≥0) • P) R)
    (hd : ScaledPairingBound P R θ σ) : Le ((θ : ℝ≥0) • P) ((σ : ℝ≥0) • R) := by
  refine le_of_cross_pairing_bound_at_upper hle (h.smul _ _) (compatible_smul_left R.compatible_refl _) ?_
  have hp : (0 : ℝ) < p - 1 := by linarith [two_le_prime_real (p := p)]
  rw [crossPairing_comm, pairing_smul_left, pairing_smul_left, le_div_iff₀ two_pos]
  refine le_of_mul_le_mul_left ?_ hp
  set D : ℝ := (2 + (p + 1) / 2) * (((σ : ℝ≥0) : ℝ) ^ 2 * pairing4 R R - 2 * (σ : ℝ≥0) * (θ : ℝ≥0) * pairing4 P R +
    ((θ : ℝ≥0) : ℝ) ^ 2 * pairing4 P P) with hD
  have hlim : Tendsto (fun n : ℕ => (p - 1) * ((σ : ℝ≥0) * pairing4 R R - (θ : ℝ≥0) * pairing4 P R) + 1 / ((n : ℝ) + 1) * D)
      atTop (𝓝 ((p - 1) * ((σ : ℝ≥0) * pairing4 R R - (θ : ℝ≥0) * pairing4 P R))) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const D).const_add _
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop ⌈σ⌉₊] with n hn
  have hε : 1 / ((n : ℚ≥0) + 1) * σ ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one]
    exact (Nat.ceil_le.1 hn).trans le_self_add
  obtain ⟨Y, Q, hY, hQ, hPQ, hCompatibleRQ⟩ := sat (1 / ((n : ℚ≥0) + 1) * θ) (1 - 1 / ((n : ℚ≥0) + 1) * σ)
  rw [NNRat.cast_mul] at hY
  have h₁ := cross_pairing_le_with_error hM hR h hle hd (by positivity) (by exact_mod_cast add_tsub_cancel_of_le hε) hY hQ hPQ hCompatibleRQ
  rw [← hD] at h₁
  have h₂ : (((1 / ((n : ℚ≥0) + 1) : ℚ≥0) : ℝ≥0) : ℝ) = 1 / ((n : ℝ) + 1) := by simp
  rw [h₂] at h₁
  linarith

theorem exists_larger_admissible_scale (hR : R.IsExtremal) (hP : P.IsExtremal) (h : Compatible3 P R) (sat : IsSaturated2 P R) {θ : ℝ≥0}
    (hθ : 1 < p * θ) (hThetaCondition : θ < 1) (hle : Le (θ • P) R) : ∃ θ' > θ, Le (θ' • P) R := by
  have h0 : θ ≠ 0 := by rintro rfl; simp at hθ
  have h2 : 2 - p * θ < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_sub_def, max_lt_iff]
    have : (1 : ℝ) < p * θ := by exact_mod_cast hθ
    exact ⟨by push_cast; linarith, by simp⟩
  obtain ⟨σ, hσ, hσ'⟩ := exists_nnrat_between (max_lt hThetaCondition h2)
  rw [max_lt_iff] at hσ
  have hSigmaNeZero : (σ : ℝ≥0) ≠ 0 := (pos_of_gt hσ.1).ne'
  obtain ⟨τ, hτ, hτ'⟩ := exists_nnrat_between (mul_lt_of_lt_one_left (pos_iff_ne_zero.2 h0) hσ')
  have hd : ScaledPairingBound P R τ σ :=
    (scaled_pairing_bound_of_extremals hM hR hP h hle hσ.1.le (tsub_le_iff_right.1 hσ.2.le)).mono hτ'.le le_rfl
  have h₁ := (smul_le_smul_of_rational_bound hM hR h sat ((smul_le_smul_of_le P hτ'.le).trans hle (compatible_smul_left h _)) hd).smul (σ : ℝ≥0)⁻¹
  rw [inv_smul_smul2 hSigmaNeZero, EquivariantFiltrationPair.smul_smul2] at h₁
  exact ⟨_, (lt_inv_mul_iff₀ (pos_iff_ne_zero.2 hSigmaNeZero)).2 hτ, h₁⟩

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] hM in
theorem smul_le_of_tendsto (h : Compatible3 P R) {u : ℕ → ℝ≥0} {θ : ℝ≥0} (hu : Tendsto u atTop (𝓝 θ))
    (hle : ∀ n, Le (u n • P) R) : Le (θ • P) R := by
  have hc : ∀ z : M.F, Tendsto (fun n => u n • z) atTop (𝓝 (θ • z)) := fun z =>
    (MetricCone.continuous_smul2.tendsto (θ, z)).comp (hu.prodMk_nhds tendsto_const_nhds)
  exact Le.of_tendsto (Y := fun _ => R) hle (fun _ _ => P.compatible_refl.smul _ _) (fun _ _ => compatible_smul_left h _)
    (fun _ _ => R.compatible_refl) ⟨hc _, hc _⟩ ⟨tendsto_const_nhds, tendsto_const_nhds⟩

theorem le_of_smul_le_of_saturated_extremals (hR : R.IsExtremal) (hP : P.IsExtremal) (h : Compatible3 P R) (sat : IsSaturated2 P R) {θ : ℝ≥0}
    (hθ : 1 < p * θ) (hle : Le (θ • P) R) : Le P R := by
  have down : ∀ {s t : ℝ≥0}, s ≤ t → Le (t • P) R → Le (s • P) R := fun hst ht =>
    (smul_le_smul_of_le P hst).trans ht (compatible_smul_left h _)
  set A : Set ℝ≥0 := {t | t ≤ 1 ∧ Le (t • P) R}
  have hABddAbove : BddAbove A := ⟨1, fun t ht => ht.1⟩
  have hmem : ∀ {t : ℝ≥0}, Le (t • P) R → min t 1 ∈ A := fun ht => ⟨min_le_right _ _, down (min_le_left _ _) ht⟩
  obtain ⟨u, -, hu, hUTendstoSup⟩ := exists_seq_tendsto_sSup ⟨_, hmem hle⟩ hABddAbove
  have hsup : Le (sSup A • P) R := smul_le_of_tendsto h hu fun n => (hUTendstoSup n).2
  by_cases h1 : 1 ≤ sSup A
  · simpa only [EquivariantFiltrationPair.one_smul3] using down h1 hsup
  rw [not_le] at h1
  have hThetaLeSup : θ ≤ sSup A := (min_le_iff.1 (le_csSup hABddAbove (hmem hle))).resolve_right h1.not_ge
  obtain ⟨θ', hThetaCondition, hle'⟩ := exists_larger_admissible_scale hM hR hP h sat (hθ.trans_le (by gcongr)) h1 hsup
  exact absurd (le_csSup hABddAbove (hmem hle')) (lt_min hThetaCondition h1).not_ge

end AuxiliaryTheory.PrimeCoordinates.AbcCriteria
