/- Reading edition
Normalizes any lattice homothetically to one spanned by 1 and τ0, and shows a non-integer
multiplier yields an integer matrix with nonsquare determinant fixing τ0 projectively.
-/

module
public import P.Consequences.L.LatticeMultipliersAndTorsionCoordinatesPart3
public import P.Consequences.F.FrickeFunctionStatementsDuplicatePart2

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane

private lemma span_iff_mem_normalized_lattice {a b : ℂ} (τ : ℍ) (ha : a ≠ 0) (hτ : (τ : ℂ) = b / a)
    (z : ℂ) : (∃ m n : ℤ, (m : ℂ) * a + n * b = z) ↔ a⁻¹ * z ∈ (periodPairOf τ).lattice := by
  rw [PeriodPair.mem_lattice]
  change _ ↔ ∃ m n : ℤ, (m : ℂ) * 1 + n * (τ : ℂ) = a⁻¹ * z
  rw [hτ]
  refine exists_congr fun m => exists_congr fun n => ?_
  constructor
  · rintro rfl
    field_simp
  · intro h
    calc (m : ℂ) * a + n * b = a * ((m : ℂ) * 1 + n * (b / a)) := by field_simp
      _ = z := by rw [h, mul_inv_cancel_left₀ ha]

private lemma exists_homothety_to_tau_lattice (L : PeriodPair) : ∃ (τ₀ : ℍ) (c : ℂ), c ≠ 0 ∧
    ∀ z, z ∈ L.lattice ↔ c * z ∈ (periodPairOf τ₀).lattice := by
  have hind := LinearIndependent.pair_iff.1 L.indep
  have h₁ : L.ω₁ ≠ 0 := fun h => by simpa using hind 1 0 (by simp [h])
  have h₂ : L.ω₂ ≠ 0 := fun h => by simpa using hind 0 1 (by simp [h])
  have hr : (L.ω₂ / L.ω₁).im ≠ 0 := by
    intro hMapAux4
    have hTailBound : ((L.ω₂ / L.ω₁).re : ℂ) = L.ω₂ / L.ω₁ := Complex.ext (by simp) (by simp [hMapAux4])
    have := hind (L.ω₂ / L.ω₁).re (-1) (by
      rw [Complex.real_smul, hTailBound]
      field_simp
      simp)
    norm_num at this
  rcases hr.lt_or_gt with hneg | hpos
  · have hMapAux4 : 0 < (L.ω₁ / L.ω₂).im := by
      rw [← inv_div, Complex.inv_im]
      exact div_pos (neg_pos.2 hneg) (Complex.normSq_pos.2 (div_ne_zero h₂ h₁))
    refine ⟨UpperHalfPlane.mk _ hMapAux4, L.ω₂⁻¹, inv_ne_zero h₂, fun z => ?_⟩
    rw [← span_iff_mem_normalized_lattice _ h₂ (coe_mk _ _), PeriodPair.mem_lattice]
    exact ⟨fun ⟨m, n, h⟩ => ⟨n, m, by rw [← h]; ring⟩,
      fun ⟨m, n, h⟩ => ⟨n, m, by rw [← h]; ring⟩⟩
  · refine ⟨UpperHalfPlane.mk _ hpos, L.ω₁⁻¹, inv_ne_zero h₁, fun z => ?_⟩
    rw [← span_iff_mem_normalized_lattice _ h₁ (coe_mk _ _), PeriodPair.mem_lattice]

private lemma sq_ne_sq_add_of_lt {s D K : ℤ} (hD : 0 < D) (hs : D < s) : K ^ 2 ≠ s ^ 2 + D := by
  intro h
  have hK : K ^ 2 = |K| ^ 2 := (sq_abs K).symm
  rcases le_or_gt |K| s with hle | hlt
  · nlinarith [abs_nonneg K]
  · nlinarith [abs_nonneg K]

theorem exists_nonsquare_det_matrix_of_mult {L : PeriodPair} {γ : ℂ} (hγ : γ ∈ multiplierSubgroup L L)
    (hGammaBound12 : ∀ m : ℤ, γ ≠ m) :
    ∃ (τ₀ : ℍ) (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℤ), c ≠ 0 ∧
      (∀ z, z ∈ L.lattice ↔ c * z ∈ (periodPairOf τ₀).lattice) ∧ ¬ IsSquare A.det ∧
      (A 0 0 * τ₀ + A 0 1 : ℂ) = τ₀ * (A 1 0 * τ₀ + A 1 1) := by
  obtain ⟨τ₀, c, hc, hL⟩ := exists_homothety_to_tau_lattice L
  have hmul : ∀ w ∈ (periodPairOf τ₀).lattice, γ * w ∈ (periodPairOf τ₀).lattice := by
    intro w hw
    have hw' : c⁻¹ * w ∈ L.lattice := (hL _).2 (by rwa [mul_inv_cancel_left₀ hc])
    have := (hL _).1 (hγ _ hw')
    rwa [mul_left_comm c γ, mul_inv_cancel_left₀ hc] at this
  obtain ⟨p, q, hp⟩ := PeriodPair.mem_lattice.1
    (by simpa using hmul 1 (periodPairOf τ₀).ω₁_mem_lattice)
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.1 (hmul _ (periodPairOf τ₀).ω₂_mem_lattice)
  change (p : ℂ) * 1 + q * τ₀ = γ at hp
  change (a : ℂ) * 1 + b * τ₀ = γ * τ₀ at hab
  have hq : q ≠ 0 := by
    rintro rfl
    exact hGammaBound12 p (by rw [← hp]; simp)
  have hD : 0 < -(b - p) ^ 2 - 4 * a * q := by
    have hComposite : (a : ℂ) + b * τ₀ = τ₀ * (p + q * τ₀) := by
      rw [← mul_one (a : ℂ), hab, ← hp]; ring
    have hTailBound := congrArg Complex.re hComposite
    have hMapAux4 := congrArg Complex.im hComposite
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, coe_re, coe_im, zero_mul, sub_zero, add_zero, zero_add] at hTailBound hMapAux4
    have hy := τ₀.im_pos
    have hx : (b - p : ℝ) = 2 * q * τ₀.re := by
      have : ((b - p : ℝ) - 2 * q * τ₀.re) * τ₀.im = 0 := by linear_combination hMapAux4
      linarith [(mul_eq_zero.1 this).resolve_right hy.ne']
    have key : (-(b - p) ^ 2 - 4 * a * q : ℝ) = 4 * q ^ 2 * τ₀.im ^ 2 := by
      linear_combination (-4 * q) * hTailBound - ((b - p : ℝ) - 2 * q * τ₀.re) * hx
    have hq' : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
    have : (0 : ℝ) < -(b - p) ^ 2 - 4 * a * q := by rw [key]; positivity
    exact_mod_cast this
  set D := -(b - p) ^ 2 - 4 * a * q with hDDef
  set m := D + |b + p| with hm
  refine ⟨τ₀, c, !![b + m, a; q, p + m], hc, hL, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    rw [Matrix.det_fin_two_of] at hk
    refine sq_ne_sq_add_of_lt (s := 2 * m + (b + p)) (K := 2 * k) hD ?_ ?_
    · rw [hm]
      linarith [abs_nonneg (b + p), neg_abs_le (b + p)]
    · rw [hDDef]
      linear_combination (-4) * hk
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Int.cast_add]
    linear_combination hab - (τ₀ : ℂ) * hp

end ArithmeticResults
