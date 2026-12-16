/- Reading edition
Defines oppositePairs B canceling against V, bounds projectiveStarNorm z ^ 2 for
AdmissibleFamily via extremal profiles under M.mass2 = 1 and IsAlgClosed K, and proves
scaling and Lipschitz estimates for defect2 with additive and distance stability.
-/

module

public import P.PrimeCoordinates.D.DimensionMapsProjectiveTransport
public import P.PrimeCoordinates.R.RoundedProfilesAndExtremalWitnesses

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ExtremalProfileBounds
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {X : EquivariantFiltrationPair a} (B : ProfileRealization X)

def oppositePairs : Set (M.F × M.F) :=
  {g | ∃ δ : BoundedProfile (p := p), (∃ s t, s ≠ t ∧ g = ((B.realize δ).projectiveHalfBoxSum s, (B.realize δ).projectiveHalfBoxSum t)) ∨
    (∃ s, g = ((B.realize δ).F (paddingVector s), (B.realize δ).H (projectiveForm2 s))) ∨
        g = ((B.realize δ).V, (B.realize δ).V')}
theorem coordinatePair_mem (δ) {s t} (h : s ≠ t) : ((B.realize δ).projectiveHalfBoxSum s,
    (B.realize δ).projectiveHalfBoxSum t) ∈ oppositePairs B := ⟨δ, .inl ⟨s, t, h, rfl⟩⟩
theorem paddingPair_mem (δ s) : ((B.realize δ).F (paddingVector s), (B.realize δ).H (projectiveForm2 s)) ∈ oppositePairs B :=
  ⟨δ, .inr (.inl ⟨s, rfl⟩)⟩
theorem vPair_mem (δ) : ((B.realize δ).V, (B.realize δ).V') ∈ oppositePairs B := ⟨δ, .inr (.inr rfl)⟩
theorem oppositePairs_opposite : ∀ g ∈ oppositePairs B, Filtration2.IsOpposite g.1 g.2 := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  exacts [opposite_projective_midpoints _ h, isOpposite_F_H _ (admissible_projectiveForm s)
      (projectiveForm_padding_ne_zero s), opposite_V _]
theorem cancelsOnSteps_padding (δ ψ s) :
    Filtration2.CancelsOnSteps ((B.realize δ).F (paddingVector s)) ((B.realize δ).H (projectiveForm2 s))
        ((B.realize ψ).F (projectiveVector s)) :=
  (B.realizations_compatible ψ δ).cancelsOnSteps_F (admissible_projectiveForm s) (projectiveForm_padding_ne_zero s)
      (projectiveVector_ne_zero s) (.inl (projectiveForm_vector_eq_zero s))
theorem cancelsOnSteps_V (ψ) : ∀ g ∈ oppositePairs B, Filtration2.CancelsOnSteps g.1 g.2 (B.realize ψ).V := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  · exact (cancelsOnSteps_swap_opposite_pairs (opposite_projective_midpoints _ h) (opposite_V _)
      ((B.realizations_compatible δ ψ).cancels_plane_projective_values s).1 ((B.realizations_compatible δ
      ψ).cancels_plane_projective_values t).1).1
  · rw [V_eq_box_line _ s]
    exact compatible_box (isOpposite_F_H _ (admissible_projectiveForm s) (projectiveForm_padding_ne_zero s))
        (cancelsOnSteps_padding B δ ψ s)
      ((B.realizations_compatible ψ δ).cancelsOnSteps_F (admissible_projectiveForm s) (projectiveForm_padding_ne_zero s)
          (padding_ne_zero s) (.inr ⟨1, by simp⟩))
  · have h₀ := ((B.realizations_compatible ψ δ).cancels_plane_projective_values ((0 : ZMod p) : OnePoint (ZMod p))).2.1
    rw [standard_line_zero] at h₀
    exact compatible_box (opposite_V _) h₀ ((B.realizations_compatible ψ δ).cancels_plane_projective_values OnePoint.infty).2.1

def AdmissibleFamily (z : OnePoint (ZMod p) → M.F) : Prop :=
  ∀ δ s, pairing2 (z s) ((B.realize δ).F (paddingVector s)) = 0 ∧ pairing2 (z s) ((B.realize δ).H (projectiveForm2 s)) = 0
variable {B} {z : OnePoint (ZMod p) → M.F}
theorem AdmissibleFamily.eval_pairing_cancels (hz : AdmissibleFamily B z) (δ s) :
    Filtration2.CancelsOnSteps ((B.realize δ).F (paddingVector s)) ((B.realize δ).H (projectiveForm2 s)) (z s) :=
  ((oppositePairs_opposite B _ (paddingPair_mem B δ s)).compatible_iff_inner_add_eq_zero _).2 (by rw [(hz δ s).1, (hz δ s).2, add_zero])
theorem AdmissibleFamily.gram_V_eq_gram_projectiveVector (hz : AdmissibleFamily B z) (σ : SumProductState (oppositePairs B)) (ψ s) :
    pairing2 (σ.d.toFiltration3 (z s)) (σ.d.toFiltration3 (B.realize ψ).V) = pairing2 (σ.d.toFiltration3 (z s))
        (σ.d.toFiltration3 ((B.realize ψ).F (projectiveVector s))) := by
  have of_equiv2 := σ.preserves_opposite _ (paddingPair_mem B ψ s)
  have h₁ := map_cancellation_and_gram σ.d of_equiv2 (hz.eval_pairing_cancels ψ s)
  have h₂ := map_cancellation_and_gram σ.d of_equiv2 (cancelsOnSteps_padding B ψ ψ s)
  rw [V_eq_box_line _ s, (σ.transfer_add_of_inner_eq (paddingPair_mem B ψ s) (cancelsOnSteps_padding B ψ ψ s)).1,
    PairingSumZero.inner_box_right_of_pairingSumZero of_equiv2 ((of_equiv2.compatible_iff_inner_add_eq_zero _).1 h₂.1)
        ((of_equiv2.compatible_iff_inner_add_eq_zero _).1 h₁.1), h₁.2.1, (hz ψ s).1, add_zero]
theorem AdmissibleFamily.half_gram_V_le_coordinate (hz : AdmissibleFamily B z) (σ : SumProductState (oppositePairs B)) (ψ s) :
    pairing2 (σ.d.toFiltration3 (z s)) (σ.d.toFiltration3 (B.realize ψ).V) / 2 ≤ pairing2 (σ.d.toFiltration3 (z s))
        (σ.d.toFiltration3 ((B.realize ψ).projectiveHalfBoxSum s)) := by
  have h₁ := inner_add_le_inner_box (σ.d.toFiltration3 (z s)) (σ.d.toFiltration3 ((B.realize ψ).F
      (projectiveVector s))) (σ.d.toFiltration3 ((B.realize ψ).H (projectiveForm2 s)))
  have h₂ := gram_le_gram_toFiltration σ.d (z s) ((B.realize ψ).H (projectiveForm2 s))
  rw [hz.gram_V_eq_gram_projectiveVector, projectiveHalfBoxSum, toFiltration_smul, (σ.transfer_add_of_inner_eq
      (paddingPair_mem B ψ s) (cancelsOnSteps_padding B ψ ψ s)).2, inner_smul_right2]
  rw [(hz ψ s).2] at h₂
  push_cast
  linarith

def totalVGram (z : OnePoint (ZMod p) → M.F) (σ : SumProductState (oppositePairs B)) (ψ : BoundedProfile (p := p)) : ℝ :=
  ∑ s, pairing2 (σ.d.toFiltration3 (z s)) (σ.d.toFiltration3 (B.realize ψ).V)
theorem card_prime_projective_line : (Fintype.card (OnePoint (ZMod p)) : ℝ) = p + 1 := by
  have h : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
  rw [h, Fintype.card_option, ZMod.card, Nat.cast_succ]

theorem starNorm_extremal_scaled_eq_zero [IsAlgClosed K] (hM : M.mass2 = 1) (σ : SumProductState (oppositePairs B))
    {u} (hu : (B.realize u).IsExtremal) :
    projectiveStarNorm (fun s => (2 / ((p : ℝ≥0) + 1)) • σ.d.toFiltration3 ((B.realize u).projectiveHalfBoxSum s)) = 0 := by
  have hn : ∀ s, norm2 ((B.realize u).projectiveHalfBoxSum s) = norm2 ((B.realize u).projectiveHalfBoxSum OnePoint.infty) := fun s => by
    rw [← sq_eq_sq₀ (normOf_nonneg _) (normOf_nonneg _), norm_coordinate_sq_eq_half, norm_coordinate_sq_eq_half]
  have h₁ : (p - 1) * norm2 ((B.realize u).projectiveHalfBoxSum OnePoint.infty) = projectiveStarNorm (B.realize u).projectiveHalfBoxSum := by
    rw [← show norm2 _ = _ from hu, EquivariantFiltrationPair.star, projectiveStarNorm]
    simp only [_root_.one_smul]
  exact projectiveStarNorm_rescaled_eq_zero ((mass_eq_of_dimensionMap σ.d).trans hM) (fun s =>
      σ.d.toFiltration3 ((B.realize u).projectiveHalfBoxSum s))
    (fun s t h => σ.preserves_opposite ((B.realize u).projectiveHalfBoxSum s, (B.realize u).projectiveHalfBoxSum t) (coordinatePair_mem B u h))
    (fun s => (norm_toFiltration σ.d _).trans (hn s)) (h₁.trans_le (projectiveStarNorm_le_map hM σ.d (B.realize u).projectiveHalfBoxSum))

theorem AdmissibleFamily.starNorm_sq_le [IsAlgClosed K] (hM : M.mass2 = 1) (hz : AdmissibleFamily B z) (σ :
    SumProductState (oppositePairs B)) {u}
    (hu : (B.realize u).IsExtremal) :
    projectiveStarNorm z ^ 2 ≤ (p + 1) * ∑ s, norm2 (z s) ^ 2 - 2 * totalVGram z σ u + 2 * norm2 ((B.realize u).f 0) ^ 2 := by
  have hk : (0 : ℝ) < p + 1 := by positivity
  set L : OnePoint (ZMod p) → σ.N.F := fun s => (2 / ((p : ℝ≥0) + 1)) • σ.d.toFiltration3 ((B.realize u).projectiveHalfBoxSum s) with hL
  have h₁ : projectiveStarNorm z ≤ ∑ s, dist (σ.d.toFiltration3 (z s)) (L s) := by
    have h := projectiveStarNorm_le_add_sum_dist ((mass_eq_of_dimensionMap σ.d).trans hM) (fun s => σ.d.toFiltration3 (z s)) L
    rw [hL, starNorm_extremal_scaled_eq_zero hM σ hu, zero_add] at h
    exact (projectiveStarNorm_le_map hM σ.d z).trans h
  have h₂ : ∀ s, (p + 1) * dist (σ.d.toFiltration3 (z s)) (L s) ^ 2 ≤ (p + 1) * norm2 (z s) ^ 2 -
      2 * pairing2 (σ.d.toFiltration3 (z s)) (σ.d.toFiltration3 (B.realize u).V) + 2 * norm2 ((B.realize u).f 0) ^ 2 /
          (p + 1) := fun s => by
    have h := hz.half_gram_V_le_coordinate σ u s
    rw [dist_sq_eq_norm_sq_sub_inner, hL, normOf_smul, inner_smul_right2, norm_toFiltration, norm_toFiltration,
        mul_pow, norm_coordinate_sq_eq_half]
    push_cast
    have e : ∀ n f i : ℝ, (p + 1 : ℝ) * (n + (2 / (p + 1)) ^ 2 * (f / 2) - 2 * (2 / (p + 1) * i)) =
        (p + 1) * n - 4 * i + 2 * f / (p + 1) := fun n f i => by field_simp; ring
    rw [e]
    linarith
  have h₃ := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun s => dist (σ.d.toFiltration3 (z s)) (L s))
  rw [Finset.card_univ, card_prime_projective_line, Finset.mul_sum] at h₃
  have h₄ := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h₂ s
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum _ _ (2 : ℝ), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_prime_projective_line, mul_div_cancel₀ _ hk.ne', ← Finset.mul_sum _ (fun s => norm2 (z s) ^ 2)] at h₄
  exact ((pow_le_pow_left₀ (normOf_nonneg _) h₁ 2).trans h₃).trans h₄

def defect2 (z : OnePoint (ZMod p) → M.F) (c : BoundedProfile (p := p)) (σ : SumProductState (oppositePairs B))
    (ψ : BoundedProfile (p := p)) : ℝ :=
  totalVGram z σ ψ - (p + 1) * pairing4 (B.realize ψ) (B.realize c)
variable {c : BoundedProfile (p := p)}
theorem defect_smul (σ : SumProductState (oppositePairs B)) (t : ℝ≥0) (ψ) : defect2 z c σ (ψ.smul t) = t * defect2 z c σ ψ := by
  have h := B.smul t ψ (ψ.smul t) fun _ => rfl
  simp only [defect2, totalVGram, pairing4, V_congr_eqv h, V_smul, toFiltration_smul, inner_smul_right2, h.1]
  rw [← Finset.mul_sum, f, smul_F, inner_smul_left2]
  ring
def defectLipschitzConst (B : ProfileRealization X) (z : OnePoint (ZMod p) → M.F) (c : BoundedProfile (p := p)) : ℝ :=
  2 * ∑ s, norm2 (z s) + (p + 1) * norm2 ((B.realize c).f 0)
theorem lipschitzConst_nonneg : 0 ≤ defectLipschitzConst B z c :=
  add_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => normOf_nonneg _))
    (mul_nonneg (by positivity) (normOf_nonneg _))
theorem defect_lipschitz (σ : SumProductState (oppositePairs B)) (ψ ψ') :
    defect2 z c σ ψ ≤ defect2 z c σ ψ' + defectLipschitzConst B z c * dist ((B.realize ψ).f 0) ((B.realize ψ').f 0) := by
  set ρ := dist ((B.realize ψ).f 0) ((B.realize ψ').f 0) with hρ
  have h₁ : ∀ s, pairing2 (σ.d.toFiltration3 (z s)) (σ.d.toFiltration3 (B.realize ψ).V) ≤
      pairing2 (σ.d.toFiltration3 (z s)) (σ.d.toFiltration3 (B.realize ψ').V) + norm2 (z s) * (2 * ρ) := fun s => by
    have h := inner_sub_le_norm_mul_dist (σ.d.toFiltration3 (z s)) (σ.d.toFiltration3 (B.realize ψ).V)
        (σ.d.toFiltration3 (B.realize ψ').V)
    have h' := (lipschitz_toFiltration σ.d).dist_le_mul (B.realize ψ).V (B.realize ψ').V
    rw [NNReal.coe_one, one_mul] at h'
    rw [norm_toFiltration] at h
    linarith [mul_le_mul_of_nonneg_left (h'.trans (dist_V_le (B.realizations_compatible ψ ψ'))) (normOf_nonneg (z s))]
  have h₂ := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h₁ s
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h₂
  have h₃ := inner_sub_le_norm_mul_dist ((B.realize c).f 0) ((B.realize ψ').f 0) ((B.realize ψ).f 0)
  rw [dist_comm, ← hρ, inner_comm, inner_comm ((B.realize c).f 0)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show (0 : ℝ) ≤ p + 1 by positivity)
  simp only [defect2, totalVGram, defectLipschitzConst, pairing4]
  linarith

def UniformDefectBound (B : ProfileRealization X) (z : OnePoint (ZMod p) → M.F) (c ψ : BoundedProfile (p := p)) (C : ℝ) : Prop :=
  ∀ σ : SumProductState (oppositePairs B), defect2 z c σ ψ ≤ C
theorem UniformDefectBound.le_of_sum_certificate {otherProfile ψ₁ ψ C} (h :
    UniformDefectBound B z c otherProfile C) (hs : IsCompatibleDecomposition (B.realize otherProfile)
    (B.realize ψ₁) (B.realize ψ))
    (σ : SumProductState (oppositePairs B)) : defect2 z c σ ψ ≤ C + defect2 z c σ ψ₁ := by
  obtain ⟨τ, hle, heq, hTauSpec⟩ := σ.exists_refinement (cancelsOnSteps_V B ψ₁)
  have h₁ : totalVGram z σ ψ ≤ totalVGram z τ ψ := Finset.sum_le_sum fun s _ => hle (z s) (B.realize ψ).V
  have h₂ : totalVGram z τ ψ₁ = totalVGram z σ ψ₁ := Finset.sum_congr rfl fun s _ => heq (z s)
  have h₃ : totalVGram z τ ψ = totalVGram z τ otherProfile + totalVGram z τ ψ₁ := by
    have hk := cancelsOnSteps_V B otherProfile _ (vPair_mem B ψ₁)
    dsimp only at hk
    rw [totalVGram, totalVGram, totalVGram, ← Finset.sum_add_distrib, V_sum hs, (τ.transfer_add_of_inner_eq (vPair_mem B ψ₁) hk).1]
    exact Finset.sum_congr rfl fun s _ => hTauSpec (z s) (B.realize otherProfile).V
  have h₄ := h τ
  rw [defect2] at h₄
  rw [defect2, defect2, hs.pairing4 (B.realizations_compatible otherProfile c) (B.realizations_compatible ψ₁ c)]
  linarith
theorem UniformDefectBound.add {otherProfile ψ₁ ψ C₀ C₁} (h₀ : UniformDefectBound B z c otherProfile C₀)
    (h₁ : UniformDefectBound B z c ψ₁ C₁)
    (hs : IsCompatibleDecomposition (B.realize otherProfile) (B.realize ψ₁) (B.realize ψ)) : UniformDefectBound B z c ψ (C₀ + C₁) :=
  fun σ => (h₀.le_of_sum_certificate hs σ).trans (by linarith [h₁ σ])
theorem UniformDefectBound.of_dist_le3 {ψ ψ' C ρ} (h : UniformDefectBound B z c ψ' C) (hρ :
    dist ((B.realize ψ).f 0) ((B.realize ψ').f 0) ≤ ρ) :
    UniformDefectBound B z c ψ (C + defectLipschitzConst B z c * ρ) :=
  fun σ => (defect_lipschitz σ ψ ψ').trans (add_le_add (h σ) (mul_le_mul_of_nonneg_left hρ lipschitzConst_nonneg))

end AuxiliaryTheory.PrimeCoordinates.ExtremalProfileBounds
