/- Reading edition
Defines inversion about a point in ℂ, computes its real and imaginary parts and distance
distortion, and shows that a set mapped into a line is collinear or cospherical, giving a
point-count step.
-/

module
public import P.Consequences.R.RationalDistanceLineOrCircleReduction

@[expose] public section

noncomputable section

namespace ArithmeticResults.HyperellipticHeights

open ComplexConjugate

private lemma inv_coords_of_circle_eq {a b g₁ g₂ : ℝ} (hn : a * a + b * b ≠ 0)
    (hg : g₁ * g₁ + g₂ * g₂ ≠ 0) (h : a * a + b * b = 2 * (a * g₁ + b * g₂)) :
    a / (a * a + b * b) = (g₁ * b - g₂ * a) / ((a * a + b * b) * (g₁ * g₁ + g₂ * g₂)) * -g₂ +
        g₁ / (2 * (g₁ * g₁ + g₂ * g₂)) ∧
      b / (a * a + b * b) = (g₁ * b - g₂ * a) / ((a * a + b * b) * (g₁ * g₁ + g₂ * g₂)) * g₁ +
        g₂ / (2 * (g₁ * g₁ + g₂ * g₂)) := by
  have hs : a * g₁ + b * g₂ ≠ 0 := fun h₀ => hn (by rw [h, h₀, mul_zero])
  have hg' : g₁ ^ 2 + g₂ ^ 2 ≠ 0 := by rwa [sq, sq]
  rw [h]
  constructor <;> field_simp <;> ring

private lemma cross_product_scaled_eq {a b n v₁ v₂ r p₁ p₂ o₁ o₂ : ℝ} (hn : n ≠ 0)
    (h₁ : o₁ + a / n = r * v₁ + p₁) (h₂ : o₂ + b / n = r * v₂ + p₂) :
    a * v₂ - b * v₁ = ((p₁ - o₁) * v₂ - (p₂ - o₂) * v₁) * n := by
  have e₁ : p₁ - o₁ = a / n - r * v₁ := by linarith
  have e₂ : p₂ - o₂ = b / n - r * v₂ := by linarith
  rw [e₁, e₂]
  field_simp
  ring

private lemma proportional_of_cross_eq_zero {a b v₁ v₂ : ℝ} (hWitness : v₁ * v₁ + v₂ * v₂ ≠ 0)
    (h : a * v₂ - b * v₁ = 0) :
    a = (a * v₁ + b * v₂) / (v₁ * v₁ + v₂ * v₂) * v₁ ∧
      b = (a * v₁ + b * v₂) / (v₁ * v₁ + v₂ * v₂) * v₂ := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hWitness, eq_div_iff hWitness]
  exact ⟨by linear_combination v₂ * h, by linear_combination -v₁ * h⟩

private lemma circle_eq_of_cross_eq_scaled_norm {a b v₁ v₂ k : ℝ} (hk : k ≠ 0)
    (h : a * v₂ - b * v₁ = k * (a * a + b * b)) :
    (a - v₂ / (2 * k)) * (a - v₂ / (2 * k)) + (b - -v₁ / (2 * k)) * (b - -v₁ / (2 * k)) =
      v₂ / (2 * k) * (v₂ / (2 * k)) + -v₁ / (2 * k) * (-v₁ / (2 * k)) := by
  have e : (a - v₂ / (2 * k)) * (a - v₂ / (2 * k)) + (b - -v₁ / (2 * k)) * (b - -v₁ / (2 * k)) -
      (v₂ / (2 * k) * (v₂ / (2 * k)) + -v₁ / (2 * k) * (-v₁ / (2 * k))) =
      (a * a + b * b) - (a * v₂ - b * v₁) / k := by ring
  rw [h, mul_div_cancel_left₀ _ hk, sub_self] at e
  exact sub_eq_zero.mp e

private def circleInversion (O z : ℂ) : ℂ := O + (conj (z - O))⁻¹

private lemma circle_inversion_apply_twice (O z : ℂ) : circleInversion O (circleInversion O z) = z := by
  simp [circleInversion]

private lemma circle_inversion_injective (O : ℂ) : Function.Injective (circleInversion O) :=
  Function.LeftInverse.injective (circle_inversion_apply_twice O)

private lemma circle_inversion_re (O z : ℂ) :
    (circleInversion O z).re = O.re + (z.re - O.re) /
      ((z.re - O.re) * (z.re - O.re) + (z.im - O.im) * (z.im - O.im)) := by
  rw [circleInversion, Complex.add_re, Complex.inv_re, Complex.normSq_conj, Complex.conj_re,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im]

private lemma circle_inversion_im (O z : ℂ) :
    (circleInversion O z).im = O.im + (z.im - O.im) /
      ((z.re - O.re) * (z.re - O.re) + (z.im - O.im) * (z.im - O.im)) := by
  rw [circleInversion, Complex.add_im, Complex.inv_im, Complex.normSq_conj, Complex.conj_im, neg_neg,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im]

private lemma norm_sq_sub_ne_zero {O z : ℂ} (hz : z ≠ O) :
    (z.re - O.re) * (z.re - O.re) + (z.im - O.im) * (z.im - O.im) ≠ 0 := by
  have h := Complex.normSq_eq_zero.not.mpr (sub_ne_zero.mpr hz)
  rwa [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h

private lemma norm_circle_inversion_sub {O z w : ℂ} (hz : z ≠ O) (hw : w ≠ O) :
    ‖circleInversion O z - circleInversion O w‖ = ‖z - w‖ / (‖z - O‖ * ‖w - O‖) := by
  have hz' : conj (z - O) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr hz)
  have hw' : conj (w - O) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr hw)
  rw [circleInversion, circleInversion, add_sub_add_left_eq_sub, inv_sub_inv hz' hw', ← map_sub, ← map_mul,
    norm_div, Complex.norm_conj, Complex.norm_conj, norm_mul, sub_sub_sub_cancel_right,
    norm_sub_rev w z]

private lemma circle_inversion_mem_line_of_on_circle {O c z : ℂ} (hz : z ≠ O) (hc : ‖z - c‖ = ‖O - c‖) :
    ∃ r : ℝ, circleInversion O z =
      r * (Complex.I * (c - O)) + (O + (c - O) / ((2 * Complex.normSq (c - O) : ℝ) : ℂ)) := by
  have hn := norm_sq_sub_ne_zero hz
  have hBoundary3 : (z.re - O.re) * (z.re - O.re) + (z.im - O.im) * (z.im - O.im) =
      2 * ((z.re - O.re) * (c.re - O.re) + (z.im - O.im) * (c.im - O.im)) := by
    have h := congrArg (· ^ 2) hc
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h
    linear_combination h
  have hg : (c.re - O.re) * (c.re - O.re) + (c.im - O.im) * (c.im - O.im) ≠ 0 := by
    intro h
    have h₁ : c.re - O.re = 0 := by
      nlinarith [mul_self_nonneg (c.re - O.re), mul_self_nonneg (c.im - O.im)]
    have h₂ : c.im - O.im = 0 := by
      nlinarith [mul_self_nonneg (c.re - O.re), mul_self_nonneg (c.im - O.im)]
    apply hn
    rw [hBoundary3, h₁, h₂]
    ring
  obtain ⟨h₁, h₂⟩ := inv_coords_of_circle_eq hn hg hBoundary3
  refine ⟨((c.re - O.re) * (z.im - O.im) - (c.im - O.im) * (z.re - O.re)) /
    (((z.re - O.re) * (z.re - O.re) + (z.im - O.im) * (z.im - O.im)) *
      ((c.re - O.re) * (c.re - O.re) + (c.im - O.im) * (c.im - O.im))), ?_⟩
  apply Complex.ext
  · simp only [circle_inversion_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.div_ofReal_re, Complex.sub_re,
      Complex.sub_im, Complex.normSq_apply]
    linear_combination h₁
  · simp only [circle_inversion_im, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.div_ofReal_im, Complex.sub_re,
      Complex.sub_im, Complex.normSq_apply]
    linear_combination h₂

private lemma collinear_or_cospherical_of_inversion {O : ℂ} {U A : Set ℂ}
    (hA : Collinear ℝ A) (hU : ∀ z ∈ U, z ≠ O → circleInversion O z ∈ A) :
    Collinear ℝ U ∨ EuclideanGeometry.Cospherical U := by
  obtain ⟨p, v, hp⟩ := (collinear_iff_exists_forall_eq_smul_vadd A).1 hA
  have hU' : ∀ z ∈ U, z ≠ O → ∃ r : ℝ, circleInversion O z = r * v + p := fun z hz hEvalMem3 => by
    obtain ⟨r, hr⟩ := hp _ (hU z hz hEvalMem3)
    exact ⟨r, by rw [hr, vadd_eq_add, Complex.real_smul]⟩
  rcases eq_or_ne v 0 with rfl | hWitness
  · refine Or.inl ((collinear_pair ℝ O (circleInversion O p)).subset fun z hz => ?_)
    by_cases hEvalMem3 : z = O
    · exact Or.inl hEvalMem3
    obtain ⟨r, hr⟩ := hU' z hz hEvalMem3
    rw [mul_zero, zero_add] at hr
    refine Or.inr ?_
    rw [← hr, circle_inversion_apply_twice]
    exact Set.mem_singleton z
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (p.re - O.re) * v.im - (p.im - O.im) * v.re := ⟨_, rfl⟩
  have hIdem : ∀ z ∈ U, (z.re - O.re) * v.im - (z.im - O.im) * v.re =
      k * ((z.re - O.re) * (z.re - O.re) + (z.im - O.im) * (z.im - O.im)) := fun z hz => by
    by_cases hEvalMem3 : z = O
    · simp [hEvalMem3]
    obtain ⟨r, hr⟩ := hU' z hz hEvalMem3
    have h₁ := congrArg Complex.re hr
    have h₂ := congrArg Complex.im hr
    simp only [circle_inversion_re, circle_inversion_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at h₁ h₂
    rw [hk]
    linear_combination cross_product_scaled_eq (norm_sq_sub_ne_zero hEvalMem3) h₁ h₂
  have hvSpec : v.re * v.re + v.im * v.im ≠ 0 := by
    have h := Complex.normSq_eq_zero.not.mpr hWitness
    rwa [Complex.normSq_apply] at h
  rcases eq_or_ne k 0 with hk₀ | hk₀
  · refine Or.inl ((collinear_iff_exists_forall_eq_smul_vadd U).2 ⟨O, v, fun z hz => ?_⟩)
    have h := hIdem z hz
    rw [hk₀, zero_mul] at h
    obtain ⟨h₁, h₂⟩ := proportional_of_cross_eq_zero hvSpec h
    refine ⟨((z.re - O.re) * v.re + (z.im - O.im) * v.im) / (v.re * v.re + v.im * v.im), ?_⟩
    rw [vadd_eq_add, Complex.real_smul]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      linear_combination h₁
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      linear_combination h₂
  · refine Or.inr ⟨O + ⟨v.im / (2 * k), -v.re / (2 * k)⟩,
      ‖(⟨v.im / (2 * k), -v.re / (2 * k)⟩ : ℂ)‖, fun z hz => ?_⟩
    have h := circle_eq_of_cross_eq_scaled_norm hk₀ (hIdem z hz)
    rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm,
      Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
    linear_combination h

theorem inversion_collinear_bound_succ : LineOrCircleFromCollinear := by
  intro B hL S T hS hTS hB hT
  have hB' : (B : ℕ∞) < T.encard := lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_succ B)) hB
  rcases hT with hT | ⟨c, ρ, hc⟩
  · obtain ⟨T', hTPrimeSubset, hcard, hT'⟩ := hL S T hS hTS hB' hT
    exact ⟨T', hTPrimeSubset, hcard, Or.inl hT'⟩
  obtain ⟨O, hTerm⟩ := Set.nonempty_of_encard_ne_zero (pos_of_gt hB').ne'
  have hValuationAux9 := hTS hTerm
  have hwAux7 : HasRationalComplexDistances (circleInversion O '' (S \ {O})) := by
    rintro _ ⟨z, ⟨hzLeS, hEvalMem3⟩, rfl⟩ _ ⟨w, ⟨hwAux4, hWMem3⟩, rfl⟩
    obtain ⟨q, hq⟩ := hS z hzLeS w hwAux4
    obtain ⟨q₁, hq₁⟩ := hS z hzLeS O hValuationAux9
    obtain ⟨q₂, hq₂⟩ := hS w hwAux4 O hValuationAux9
    refine ⟨q / (q₁ * q₂), ?_⟩
    rw [norm_circle_inversion_sub hEvalMem3 hWMem3, hq, hq₁, hq₂]
    push_cast
    rfl
  have hSAux : Collinear ℝ (circleInversion O '' (T \ {O})) := by
    refine (collinear_iff_exists_forall_eq_smul_vadd _).2
      ⟨O + (c - O) / ((2 * Complex.normSq (c - O) : ℝ) : ℂ), Complex.I * (c - O), ?_⟩
    rintro _ ⟨z, ⟨hzBound3, hEvalMem3⟩, rfl⟩
    have hInput5 : ‖z - c‖ = ‖O - c‖ := by
      rw [← Complex.dist_eq, ← Complex.dist_eq, hc z hzBound3, hc O hTerm]
    obtain ⟨r, hr⟩ := circle_inversion_mem_line_of_on_circle hEvalMem3 hInput5
    exact ⟨r, by rw [hr, vadd_eq_add, Complex.real_smul]⟩
  have hcard : (B : ℕ∞) < (circleInversion O '' (T \ {O})).encard := by
    rw [(circle_inversion_injective O).encard_image]
    refine lt_of_not_ge fun h => hB.not_ge ?_
    rw [← Set.encard_sdiff_singleton_add_one hTerm]
    push_cast
    gcongr
  obtain ⟨T'', hTDoublePrimeSubset, hTDoublePrimeCard, hT''⟩ :=
    hL _ _ hwAux7 (Set.image_mono fun z hz => ⟨hTS hz.1, hz.2⟩) hcard hSAux
  refine ⟨{z ∈ S | z = O ∨ circleInversion O z ∈ T''}, fun z hz => hz.1, ?_,
    collinear_or_cospherical_of_inversion hT'' fun z hz hEvalMem3 => hz.2.resolve_left hEvalMem3⟩
  calc (S \ {z ∈ S | z = O ∨ circleInversion O z ∈ T''}).encard
      = (circleInversion O '' (S \ {z ∈ S | z = O ∨ circleInversion O z ∈ T''})).encard :=
        ((circle_inversion_injective O).encard_image _).symm
    _ ≤ (circleInversion O '' (S \ {O}) \ T'').encard := by
      refine Set.encard_le_encard ?_
      rintro _ ⟨z, ⟨hzLeS, hz⟩, rfl⟩
      obtain ⟨hEvalMem3, hzBound3⟩ := not_or.mp fun h => hz ⟨hzLeS, h⟩
      exact ⟨⟨z, ⟨hzLeS, hEvalMem3⟩, rfl⟩, hzBound3⟩
    _ ≤ 4 := hTDoublePrimeCard

end ArithmeticResults.HyperellipticHeights
