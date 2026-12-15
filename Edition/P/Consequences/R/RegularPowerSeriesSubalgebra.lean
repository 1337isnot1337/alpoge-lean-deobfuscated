/- Reading edition
Shows that regular power series form a subalgebra and that inversion preserves regularity
when the constant coefficient is nonzero and the coordinate series specialize correctly.
-/

module
public import P.Consequences.F.FormalCotangentMinorsAndRatios

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open MvPolynomial

variable {ι T F : Type} [Field F] {x : ι → F} {w : ι → MvPowerSeries T F}

theorem regular_fraction_algebra_map (c : F) :
    IsRegularFraction x w (algebraMap F (MvPowerSeries T F) c) :=
  ⟨C c, 1, by simp, by simp⟩

theorem isRegularAt_coordinate (i : ι) : IsRegularFraction x w (w i) :=
  ⟨X i, 1, by simp, by simp⟩

theorem IsRegularFraction.add {f f' : MvPowerSeries T F} (hf : IsRegularFraction x w f)
    (hf' : IsRegularFraction x w f') : IsRegularFraction x w (f + f') := by
  obtain ⟨G, H, hH, h⟩ := hf
  obtain ⟨G', H', hOneLeH3, h'⟩ := hf'
  refine ⟨G * H' + G' * H, H * H', by simp [hH, hOneLeH3], ?_⟩
  simp only [map_add, map_mul, ← h, ← h']
  ring

theorem IsRegularFraction.mul {f f' : MvPowerSeries T F} (hf : IsRegularFraction x w f)
    (hf' : IsRegularFraction x w f') : IsRegularFraction x w (f * f') := by
  obtain ⟨G, H, hH, h⟩ := hf
  obtain ⟨G', H', hOneLeH3, h'⟩ := hf'
  refine ⟨G * G', H * H', by simp [hH, hOneLeH3], ?_⟩
  simp only [map_mul, ← h, ← h']
  ring

theorem IsRegularFraction.neg2 {f : MvPowerSeries T F} (hf : IsRegularFraction x w f) :
    IsRegularFraction x w (-f) := by
  obtain ⟨G, H, hH, h⟩ := hf
  exact ⟨-G, H, hH, by rw [map_neg, ← h, neg_mul]⟩

private theorem constant_coeff_aeval_eq_eval (hw : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (P : MvPolynomial ι F) : MvPowerSeries.constantCoeff (aeval w P) = eval x P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, hw]

theorem constant_coeff_mul_eval_eq (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    {f : MvPowerSeries T F} {G H : MvPolynomial ι F} (h : f * aeval w H = aeval w G) :
    MvPowerSeries.constantCoeff f * eval x H = eval x G := by
  have := congrArg MvPowerSeries.constantCoeff h
  rwa [map_mul, constant_coeff_aeval_eq_eval hw0, constant_coeff_aeval_eq_eval hw0] at this

theorem IsRegularFraction.inv2 (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    {f : MvPowerSeries T F} (hf : IsRegularFraction x w f) (h : MvPowerSeries.constantCoeff f ≠ 0) :
    IsRegularFraction x w f⁻¹ := by
  obtain ⟨G, H, hH, hGH⟩ := hf
  refine ⟨H, G, ?_, ?_⟩
  · rw [← constant_coeff_mul_eval_eq hw0 hGH]
    exact mul_ne_zero h hH
  · rw [← hGH, ← mul_assoc, MvPowerSeries.inv_mul_cancel f h, one_mul]

variable (x w) in
def regularSubalgebra : Subalgebra F (MvPowerSeries T F) where
  carrier := {f | IsRegularFraction x w f}
  mul_mem' := fun hf hf' => IsRegularFraction.mul hf hf'
  add_mem' := fun hf hf' => IsRegularFraction.add hf hf'
  algebraMap_mem' := regular_fraction_algebra_map

theorem mem_regular_subalgebra_iff {f : MvPowerSeries T F} :
    f ∈ regularSubalgebra x w ↔ IsRegularFraction x w f :=
  Iff.rfl

end ArithmeticResults.GeneratedCotangent2
