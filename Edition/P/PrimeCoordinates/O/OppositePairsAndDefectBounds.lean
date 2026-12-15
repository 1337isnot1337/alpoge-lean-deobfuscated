/- Reading edition
Collects opposite pairs from realized profiles, proves their cancellation properties,
defines a defect with Lipschitz-type control, and introduces uniform coordinate bounds
that add and remain stable under small perturbations.
-/

module

public import P.PrimeCoordinates.D.DimensionMapsAndProjectiveTransport
public import P.PrimeCoordinates.R.RoundedProfileExtremalityAndError

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.PrimeWeights
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {X : EquivariantFiltrationPair a} (B : ProfileRealization X)
def oppositePairs : Set (M.F × M.F) :=
  {g | ∃ δ : GaloisWeightFamily (p := p), (∃ s t, s ≠ t ∧ g = ((B.weight3 δ).coordinateSetoid s, (B.weight3 δ).coordinateSetoid t)) ∨
    (∃ s, g = ((B.weight3 δ).F (exists_rel_prime_companion s), (B.weight3 δ).H (projectiveForm2 s))) ∨
      g = ((B.weight3 δ).V, (B.weight3 δ).V')}
theorem coordinatePair_mem (δ) {s t} (h : s ≠ t) : ((B.weight3 δ).coordinateSetoid s, (B.weight3 δ).coordinateSetoid t) ∈ oppositePairs B :=
  ⟨δ, .inl ⟨s, t, h, rfl⟩⟩
theorem paddingPair_mem (δ s) : ((B.weight3 δ).F (exists_rel_prime_companion s), (B.weight3 δ).H (projectiveForm2 s)) ∈ oppositePairs B :=
  ⟨δ, .inr (.inl ⟨s, rfl⟩)⟩
theorem vPair_mem (δ) : ((B.weight3 δ).V, (B.weight3 δ).V') ∈ oppositePairs B := ⟨δ, .inr (.inr rfl)⟩
theorem oppositePairs_opposite : ∀ g ∈ oppositePairs B, Filtration2.IsOpposite g.1 g.2 := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  · exact (B.weight3 δ).opposite_projective_midpoints h
  · exact (B.weight3 δ).filtration_compatible (admissible_projectiveForm s) (projectiveForm_padding_ne_zero s)
  · exact (B.weight3 δ).opposite_V
theorem cancelsOnSteps_padding (δ ψ s) :
    Filtration2.CancelsOnSteps ((B.weight3 δ).F (exists_rel_prime_companion s)) ((B.weight3 δ).H (projectiveForm2 s)) ((B.weight3 ψ).F (projectiveVector s)) :=
  (B.realizations_compatible ψ δ).cancelsOnSteps_F (admissible_projectiveForm s) (projectiveForm_padding_ne_zero s) (projective_vector_ne_zero s)
    (.inl (projectiveForm_vector_eq_zero s))
theorem cancelsOnSteps_V (ψ) : ∀ g ∈ oppositePairs B, Filtration2.CancelsOnSteps g.1 g.2 (B.weight3 ψ).V := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  · have k := (B.realizations_compatible δ ψ).cancels_plane_projective_values
    have o : Filtration2.IsOpposite ((B.weight3 δ).coordinateSetoid s) ((B.weight3 δ).coordinateSetoid t) := (B.weight3 δ).opposite_projective_midpoints h
    refine (o.compatible_iff_inner_add_eq_zero _).2 (le_antisymm (o.inner_add_inner_nonpos _) ?_)
    linarith [o.inner_add_inner_nonpos (B.weight3 ψ).V', ((B.weight3 ψ).opposite_V.compatible_iff_inner_add_eq_zero _).1 (k s).1,
      ((B.weight3 ψ).opposite_V.compatible_iff_inner_add_eq_zero _).1 (k t).1, inner_comm ((B.weight3 δ).coordinateSetoid s) (B.weight3 ψ).V,
      inner_comm ((B.weight3 δ).coordinateSetoid s) (B.weight3 ψ).V', inner_comm ((B.weight3 δ).coordinateSetoid t) (B.weight3 ψ).V,
      inner_comm ((B.weight3 δ).coordinateSetoid t) (B.weight3 ψ).V']
  · rw [PrimeWeights.V_eq_box_line _ s]
    exact ((B.weight3 δ).filtration_compatible (admissible_projectiveForm s) (projectiveForm_padding_ne_zero s)).compatible_box
      (cancelsOnSteps_padding B δ ψ s)
      ((B.realizations_compatible ψ δ).cancelsOnSteps_F (admissible_projectiveForm s) (projectiveForm_padding_ne_zero s) (padding_ne_zero s)
        (.inr ⟨1, (one_smul _ _).symm⟩))
  · have k := (B.realizations_compatible ψ δ).cancels_plane_projective_values
    exact (B.weight3 δ).opposite_V.compatible_box (by simpa only [standard_line_zero] using (k (0 : ZMod p)).2.1)
      (k OnePoint.infty).2.1
def AdmissibleFamily (z : OnePoint (ZMod p) → M.F) : Prop :=
  ∀ δ s, pairing2 (z s) ((B.weight3 δ).F (exists_rel_prime_companion s)) = 0 ∧ pairing2 (z s) ((B.weight3 δ).H (projectiveForm2 s)) = 0
variable {B} {z : OnePoint (ZMod p) → M.F}
theorem AdmissibleFamily.eval_pairing_cancels (hz : AdmissibleFamily B z) (δ s) :
    Filtration2.CancelsOnSteps ((B.weight3 δ).F (exists_rel_prime_companion s)) ((B.weight3 δ).H (projectiveForm2 s)) (z s) :=
  (((B.weight3 δ).filtration_compatible (admissible_projectiveForm s) (projectiveForm_padding_ne_zero s)).compatible_iff_inner_add_eq_zero _).2
    (by rw [(hz δ s).1, (hz δ s).2, add_zero])
private theorem AdmissibleFamily.transported_gram_eq_zero (hz : AdmissibleFamily B z) (σ : SumProductState (oppositePairs B)) (δ s) :
    pairing2 (σ.d.toFiltration3 (z s)) (σ.d.toFiltration3 ((B.weight3 δ).F (exists_rel_prime_companion s))) = 0 ∧
      pairing2 (σ.d.toFiltration3 (z s)) (σ.d.toFiltration3 ((B.weight3 δ).H (projectiveForm2 s))) = 0 := by
  obtain ⟨-, h₁, h₂⟩ := map_cancellation_and_gram σ.d (σ.of_equiv2 (_, _) (paddingPair_mem B δ s)) (hz.eval_pairing_cancels δ s)
  exact ⟨h₁.trans (hz δ s).1, h₂.trans (hz δ s).2⟩
theorem AdmissibleFamily.vectorJet_gram_V_and_orthogonal (hz : AdmissibleFamily B z) (σ : SumProductState (oppositePairs B)) (ψ s) :
    pairing2 (σ.d.toFiltration3 (z s)) (σ.d.toFiltration3 (B.weight3 ψ).V) =
      pairing2 (σ.d.toFiltration3 (z s)) (σ.d.toFiltration3 ((B.weight3 ψ).F (projectiveVector s))) := by
  have hg := paddingPair_mem B ψ s
  have o : Filtration2.IsOpposite (σ.d.toFiltration3 ((B.weight3 ψ).F (exists_rel_prime_companion s))) (σ.d.toFiltration3 ((B.weight3 ψ).H (projectiveForm2 s))) :=
    σ.of_equiv2 (_, _) hg
  rw [PrimeWeights.V_eq_box_line _ s, (σ.transfer_add_of_inner_eq hg (cancelsOnSteps_padding B ψ ψ s)).1,
    Orthogonal2.inner_box_left_of_compatible o ((o.compatible_iff_inner_add_eq_zero _).1 (map_cancellation_and_gram σ.d o (cancelsOnSteps_padding B ψ ψ s)).1)
      ((o.compatible_iff_inner_add_eq_zero _).1 (map_cancellation_and_gram σ.d o (hz.eval_pairing_cancels ψ s)).1), (hz.transported_gram_eq_zero σ ψ s).1, add_zero]
theorem AdmissibleFamily.half_gram_V_le_coordinate (hz : AdmissibleFamily B z) (σ : SumProductState (oppositePairs B)) (ψ s) :
    pairing2 (σ.d.toFiltration3 (z s)) (σ.d.toFiltration3 (B.weight3 ψ).V) / 2 ≤
      pairing2 (σ.d.toFiltration3 (z s)) (σ.d.toFiltration3 ((B.weight3 ψ).coordinateSetoid s)) := by
  have hg := paddingPair_mem B ψ s
  have o : Filtration2.IsOpposite (σ.d.toFiltration3 ((B.weight3 ψ).F (exists_rel_prime_companion s))) (σ.d.toFiltration3 ((B.weight3 ψ).H (projectiveForm2 s))) :=
    σ.of_equiv2 (_, _) hg
  have hInnerAddZero := (o.compatible_iff_inner_add_eq_zero _).1 (map_cancellation_and_gram σ.d o (cancelsOnSteps_padding B ψ ψ s)).1
  have hInnerAddZero2 := (o.compatible_iff_inner_add_eq_zero _).1 (map_cancellation_and_gram σ.d o (hz.eval_pairing_cancels ψ s)).1
  have e := Orthogonal2.inner_box_left_of_compatible (x := σ.d.toFiltration3 ((B.weight3 ψ).F (projectiveVector s))) (z := σ.d.toFiltration3 (z s)) o.symm
    (by unfold Orthogonal2; linarith) (by unfold Orthogonal2; linarith)
  rw [hz.vectorJet_gram_V_and_orthogonal σ ψ s, EquivariantFiltrationPair.coordinateSetoid, toFiltration_smul, inner_smul_right2,
    (σ.transfer_add_of_inner_eq hg (cancelsOnSteps_padding B ψ ψ s)).2, e, (hz.transported_gram_eq_zero σ ψ s).2]
  push_cast; linarith
def totalVGram (z : OnePoint (ZMod p) → M.F) (σ : SumProductState (oppositePairs B)) (ψ : GaloisWeightFamily (p := p)) : ℝ :=
  ∑ s, pairing2 (σ.d.toFiltration3 (z s)) (σ.d.toFiltration3 (B.weight3 ψ).V)
theorem card_prime_projective_line : (Fintype.card (OnePoint (ZMod p)) : ℝ) = p + 1 := by
  exact_mod_cast Fintype.card_option.trans (congrArg (· + 1) (ZMod.card p))
theorem starNorm_extremal_scaled_eq_zero [IsAlgClosed K] (hM : M.mass2 = 1) (σ : SumProductState (oppositePairs B)) {u}
    (hu : (B.weight3 u).IsExtremal) :
    projectiveStarNorm (fun s => (2 / ((p : ℝ≥0) + 1)) • σ.d.toFiltration3 ((B.weight3 u).coordinateSetoid s)) = 0 := by
  refine projectiveStarNorm_rescaled_eq_zero ((mass_eq_of_dimensionMap σ.d).trans hM) (fun s => σ.d.toFiltration3 ((B.weight3 u).coordinateSetoid s))
    (fun s t h => σ.of_equiv2 (_, _) (coordinatePair_mem B u h)) (n := norm2 ((B.weight3 u).coordinateSetoid OnePoint.infty))
    (fun s => by
      rw [norm_toFiltration, ← sq_eq_sq₀ (normOf_nonneg _) (normOf_nonneg _), norm_coordinate_sq_eq_half, norm_coordinate_sq_eq_half]) ?_
  have hS : (B.weight3 u).S = (p - 1) * norm2 ((B.weight3 u).coordinateSetoid OnePoint.infty) := hu
  rw [← hS, S_eq_projectiveStarNorm]
  exact projectiveStarNorm_le_map hM σ.d _
theorem AdmissibleFamily.starNorm_sq_le [IsAlgClosed K] (hM : M.mass2 = 1) (hz : AdmissibleFamily B z) (σ : SumProductState (oppositePairs B))
    {u} (hu : (B.weight3 u).IsExtremal) :
    projectiveStarNorm z ^ 2 ≤ (p + 1) * ∑ s, norm2 (z s) ^ 2 - 2 * totalVGram z σ u + 2 * norm2 ((B.weight3 u).f 0) ^ 2 := by
  have h₂ := projectiveStarNorm_le_add_sum_dist ((mass_eq_of_dimensionMap σ.d).trans hM) (fun s => σ.d.toFiltration3 (z s))
    (fun s => (2 / ((p : ℝ≥0) + 1)) • σ.d.toFiltration3 ((B.weight3 u).coordinateSetoid s))
  rw [starNorm_extremal_scaled_eq_zero hM σ hu, zero_add] at h₂
  set c : ℝ≥0 := 2 / ((p : ℝ≥0) + 1) with hc
  have hk : ((p : ℝ) + 1) * c = 2 := by rw [hc]; push_cast; field_simp
  have hd (s) : dist (σ.d.toFiltration3 (z s)) (c • σ.d.toFiltration3 ((B.weight3 u).coordinateSetoid s)) ^ 2 ≤ norm2 (z s) ^ 2 +
      c ^ 2 * (norm2 ((B.weight3 u).f 0) ^ 2 / 2) - c * pairing2 (σ.d.toFiltration3 (z s)) (σ.d.toFiltration3 (B.weight3 u).V) := by
    rw [dist_sq_eq_norm_sq_sub_inner, normOf_smul, norm_toFiltration, norm_toFiltration, inner_smul_right2, mul_pow, norm_coordinate_sq_eq_half]
    linarith [mul_le_mul_of_nonneg_left (hz.half_gram_V_le_coordinate σ u s) c.coe_nonneg]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun s => dist (σ.d.toFiltration3 (z s)) (c • σ.d.toFiltration3 ((B.weight3 u).coordinateSetoid s)))
  rw [Finset.card_univ, card_prime_projective_line] at hcs
  calc projectiveStarNorm z ^ 2 ≤ (∑ s, dist (σ.d.toFiltration3 (z s)) (c • σ.d.toFiltration3 ((B.weight3 u).coordinateSetoid s))) ^ 2 :=
        pow_le_pow_left₀ (normOf_nonneg _) ((projectiveStarNorm_le_map hM σ.d z).trans h₂) 2
    _ ≤ (p + 1) * ∑ s, (norm2 (z s) ^ 2 + c ^ 2 * (norm2 ((B.weight3 u).f 0) ^ 2 / 2) -
        c * pairing2 (σ.d.toFiltration3 (z s)) (σ.d.toFiltration3 (B.weight3 u).V)) :=
      hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hd s) (by positivity))
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, card_prime_projective_line, ← Finset.mul_sum, totalVGram]
      linear_combination (norm2 ((B.weight3 u).f 0) ^ 2 / 2 * ((p + 1) * c + 2) -
        ∑ s, pairing2 (σ.d.toFiltration3 (z s)) (σ.d.toFiltration3 (B.weight3 u).V)) * hk
def defect2 (z : OnePoint (ZMod p) → M.F) (c : GaloisWeightFamily (p := p)) (σ : SumProductState (oppositePairs B))
    (ψ : GaloisWeightFamily (p := p)) : ℝ :=
  totalVGram z σ ψ - (p + 1) * pairing4 (B.weight3 ψ) (B.weight3 c)
variable {c : GaloisWeightFamily (p := p)}
theorem defect_smul (σ : SumProductState (oppositePairs B)) (t : ℝ≥0) (ψ) : defect2 z c σ (ψ.smul t) = t * defect2 z c σ ψ := by
  have h := B.smul t ψ (ψ.smul t) fun _ => rfl
  have hV : (B.weight3 (ψ.smul t)).V = t • (B.weight3 ψ).V := (V_congr_eqv h).trans (V_smul t _)
  have hf : (B.weight3 (ψ.smul t)).f 0 = t • (B.weight3 ψ).f 0 := h.1
  simp only [defect2, totalVGram, EquivariantFiltrationPair.pairing4, hV, hf, toFiltration_smul, inner_smul_right2, inner_smul_left2, ← Finset.mul_sum]
  ring
def distBound2 (B : ProfileRealization X) (z : OnePoint (ZMod p) → M.F) (c : GaloisWeightFamily (p := p)) : ℝ :=
  2 * ∑ s, norm2 (z s) + (p + 1) * norm2 ((B.weight3 c).f 0)
theorem lipschitzConst_nonneg : 0 ≤ distBound2 B z c :=
  add_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun s _ => normOf_nonneg _))
    (mul_nonneg (by positivity) (normOf_nonneg _))
theorem defect_lipschitz (σ : SumProductState (oppositePairs B)) (ψ ψ') :
    defect2 z c σ ψ ≤ defect2 z c σ ψ' + distBound2 B z c * dist ((B.weight3 ψ).f 0) ((B.weight3 ψ').f 0) := by
  have hV := dist_V_le (B.realizations_compatible ψ ψ')
  have hs : totalVGram z σ ψ ≤
      totalVGram z σ ψ' + 2 * (∑ s, norm2 (z s)) * dist ((B.weight3 ψ).f 0) ((B.weight3 ψ').f 0) := by
    rw [Finset.mul_sum, Finset.sum_mul, totalVGram, totalVGram, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    have h₁ := abs_inner_sub_le_norm_mul_dist (σ.d.toFiltration3 (z s)) (σ.d.toFiltration3 (B.weight3 ψ).V) (σ.d.toFiltration3 (B.weight3 ψ').V)
    have h₂ : dist (σ.d.toFiltration3 (B.weight3 ψ).V) (σ.d.toFiltration3 (B.weight3 ψ').V) ≤
        dist (B.weight3 ψ).V (B.weight3 ψ').V := by
      simpa using (lipschitz_toFiltration σ.d).dist_le_mul (B.weight3 ψ).V (B.weight3 ψ').V
    rw [norm_toFiltration] at h₁
    linarith [(abs_le.1 h₁).2, mul_le_mul_of_nonneg_left (h₂.trans hV) (normOf_nonneg (z s))]
  have hc := abs_inner_sub_le_norm_mul_dist ((B.weight3 c).f 0) ((B.weight3 ψ).f 0) ((B.weight3 ψ').f 0)
  simp only [defect2, distBound2, EquivariantFiltrationPair.pairing4]
  rw [inner_comm ((B.weight3 ψ).f 0), inner_comm ((B.weight3 ψ').f 0)]
  linarith [mul_le_mul_of_nonneg_left (abs_le.1 hc).1 (by positivity : (0 : ℝ) ≤ p + 1)]
def UniformCoordinateBounds (B : ProfileRealization X) (z : OnePoint (ZMod p) → M.F) (c ψ : GaloisWeightFamily (p := p)) (C : ℝ) : Prop :=
  ∀ σ : SumProductState (oppositePairs B), defect2 z c σ ψ ≤ C
theorem UniformCoordinateBounds.add_le_two_pow {otherProfile ψ₁ ψ C} (h : UniformCoordinateBounds B z c otherProfile C)
    (hs : IsCompatibleSum (B.weight3 otherProfile) (B.weight3 ψ₁) (B.weight3 ψ)) (σ : SumProductState (oppositePairs B)) :
    defect2 z c σ ψ ≤ C + defect2 z c σ ψ₁ := by
  obtain ⟨τ, hle, hV, hsplit⟩ := σ.exists_refinement (cancelsOnSteps_V B ψ₁)
  have hg := vPair_mem B ψ₁
  have hTauLeft := (τ.transfer_add_of_inner_eq hg (cancelsOnSteps_V B otherProfile (_, _) hg)).1
  have hN : totalVGram z σ ψ ≤ totalVGram z τ otherProfile + totalVGram z σ ψ₁ := by
    rw [totalVGram, totalVGram, totalVGram, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← hV (z s), ← hsplit (z s) (B.weight3 otherProfile).V, ← hTauLeft, ← PrimeWeights.V_sum hs]
    exact hle _ _
  have h₀ := h τ
  simp only [defect2, hs.pairing4 (B.realizations_compatible otherProfile c) (B.realizations_compatible ψ₁ c)] at h₀ ⊢
  linarith
theorem UniformCoordinateBounds.add {otherProfile ψ₁ ψ C₀ C₁} (h₀ : UniformCoordinateBounds B z c otherProfile C₀) (h₁ : UniformCoordinateBounds B z c ψ₁ C₁)
    (hs : IsCompatibleSum (B.weight3 otherProfile) (B.weight3 ψ₁) (B.weight3 ψ)) : UniformCoordinateBounds B z c ψ (C₀ + C₁) := fun σ =>
  (h₀.add_le_two_pow hs σ).trans (by linarith [h₁ σ])
theorem UniformCoordinateBounds.of_dist_le3 {ψ ψ' C ρ} (h : UniformCoordinateBounds B z c ψ' C)
    (hρ : dist ((B.weight3 ψ).f 0) ((B.weight3 ψ').f 0) ≤ ρ) :
    UniformCoordinateBounds B z c ψ (C + distBound2 B z c * ρ) := fun σ =>
  (defect_lipschitz σ ψ ψ').trans (add_le_add (h σ) (mul_le_mul_of_nonneg_left hρ lipschitzConst_nonneg))

end AuxiliaryTheory.PrimeCoordinates.PrimeWeights
