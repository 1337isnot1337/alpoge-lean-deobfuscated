/- Reading edition
Parametrizes points of the projective line over ℤ/p, studies the induced matrix action,
and attaches rescaled discriminant functions to each line, proving invariance,
nonvanishing, cyclotomic q-expansions and an exponential product identity.
-/

module
public import P.AdditionalResults.L.LargeGaloisImageFramework
import all P.Consequences.C.CorrectedSingleLogTailProduct
import all P.Consequences.M.MatrixFourierCoefficientEvennessPart2
import all P.Consequences.M.ModularRatioHolomorphyAndExtensionPart2
import P.Consequences.D.DiscriminantRatioModularInvariancePart2
import P.Consequences.C.CyclotomicEulerProductsAndTwistedDiscriminantsPart2

@[expose] public section

open ArithmeticResults UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

namespace LargeGaloisImages.E

abbrev ProjectiveLine3 (p : ℕ) := Option (ZMod p)

variable {p : ℕ} [Fact p.Prime]

def lineRep : ProjectiveLine3 p → Fin 2 → ZMod p
  | none => ![1, 0]
  | some κ => ![-κ, 1]

def projectivePoint (v : Fin 2 → ZMod p) : ProjectiveLine3 p := if v 1 = 0 then none else some (-v 0 / v 1)

def actOnLine (G : ModMatrix p) (l : ProjectiveLine3 p) : ProjectiveLine3 p := projectivePoint (G *ᵥ lineRep l)

noncomputable def discriminantAtLine : ProjectiveLine3 p → ℍ → ℂ
  | none, τ => ModularForm.discriminant (ofComplex ((p : ℂ) * τ))
  | some κ, τ => ModularForm.discriminant (ofComplex (((τ : ℂ) + (κ.val : ℂ)) / p))

def lineLevel (l : ProjectiveLine3 p) : ℕ := if l = none then p ^ 2 else 1

noncomputable def discriminantRatio (l : ProjectiveLine3 p) (τ : ℍ) : ℂ :=
  (p : ℂ) ^ (if l = none then 12 else 0) * discriminantAtLine l τ / ModularForm.discriminant τ

def lineMatrix : ProjectiveLine3 p → ModMatrix p
  | none => !![1, 0; 0, 1]
  | some κ => !![-κ, -1; 1, 0]

theorem lineRep_ne_zero (l : ProjectiveLine3 p) : lineRep l ≠ 0 := by
  cases l with
  | none => exact fun h => by simpa [lineRep] using congrFun h 0
  | some κ => exact fun h => by simpa [lineRep] using congrFun h 1

@[simp] theorem lineOfVec_lineRep (l : ProjectiveLine3 p) : projectivePoint (lineRep l) = l := by
  cases l <;> simp [projectivePoint, lineRep]

theorem lineOfVec_smul {k : ZMod p} (hk : k ≠ 0) (v : Fin 2 → ZMod p) : projectivePoint (k • v) = projectivePoint v := by
  simp only [projectivePoint, Pi.smul_apply, smul_eq_mul, mul_eq_zero, hk, false_or]
  split_ifs with h
  · rfl
  · congr 1
    field_simp

theorem exists_smul_lineRep {v : Fin 2 → ZMod p} (hWitness : v ≠ 0) : ∃ k : ZMod p, k ≠ 0 ∧ v = k • lineRep (projectivePoint v) := by
  unfold projectivePoint
  split_ifs with h
  · refine ⟨v 0, fun h0 => hWitness ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [lineRep, *]
  · refine ⟨v 1, h, ?_⟩
    ext i
    fin_cases i
    · simp [lineRep]
      field_simp
    · simp [lineRep]

theorem mulVec_lineRep_eq_smul {G : ModMatrix p} (hG : G.det ≠ 0) (l : ProjectiveLine3 p) :
    ∃ k : ZMod p, k ≠ 0 ∧ G *ᵥ lineRep l = k • lineRep (actOnLine G l) :=
  exists_smul_lineRep fun h => lineRep_ne_zero l (Matrix.eq_zero_of_mulVec_eq_zero hG h)

theorem actOnLine_mul (G : ModMatrix p) {G' : ModMatrix p} (hG : G'.det ≠ 0) (l : ProjectiveLine3 p) :
    actOnLine (G * G') l = actOnLine G (actOnLine G' l) := by
  obtain ⟨k, hk, e⟩ := mulVec_lineRep_eq_smul hG l
  rw [actOnLine, ← mulVec_mulVec, e, mulVec_smul, lineOfVec_smul hk]
  rfl

@[simp] theorem actOnLine_one (l : ProjectiveLine3 p) : actOnLine 1 l = l := by simp [actOnLine]

theorem actOnLine_bijective {G : ModMatrix p} (hG : G.det ≠ 0) : Function.Bijective (actOnLine G) := by
  refine Finite.injective_iff_bijective.1 (Function.LeftInverse.injective (g := actOnLine G⁻¹) fun l => ?_)
  rw [← actOnLine_mul _ hG, nonsing_inv_mul _ hG.isUnit, actOnLine_one]

theorem actOnLine_diag {s : ZMod p} (hs : s ≠ 0) (l : ProjectiveLine3 p) : actOnLine !![1, 0; 0, s⁻¹] l = l.map (s * ·) := by
  cases l <;> simp [actOnLine, projectivePoint, lineRep, hs, mul_comm]

theorem lineMatrix_det (l : ProjectiveLine3 p) : (lineMatrix l).det = 1 := by cases l <;> simp [lineMatrix, det_fin_two]

theorem lineMatrix_col_zero (l : ProjectiveLine3 p) : (fun i => lineMatrix l i 0) = lineRep l := by
  cases l <;> ext i <;> fin_cases i <;> simp [lineMatrix, lineRep]

theorem lineOfVec_eq_none_iff (v : Fin 2 → ZMod p) : projectivePoint v = none ↔ v 1 = 0 := by simp [projectivePoint]

theorem discriminantTwist_one_eq (ψ : ModMatrix p) : discriminantTwist 1 ψ = discriminantAtLine (projectivePoint fun i => ψ i 0) := by
  funext τ
  unfold discriminantTwist projectivePoint
  split_ifs <;> first | rfl | contradiction

theorem levelFactor_eq_lineLevel (ψ : ModMatrix p) : levelFactor ψ = lineLevel (projectivePoint fun i => ψ i 0) := by
  simp only [levelFactor, lineLevel, lineOfVec_eq_none_iff]

theorem discriminantAtLine_eq_twist (l : ProjectiveLine3 p) : discriminantAtLine l = discriminantTwist 1 (lineMatrix l) := by
  rw [discriminantTwist_one_eq, lineMatrix_col_zero, lineOfVec_lineRep]

theorem discriminantRatio_SL2_invariant (g : SL(2, ℤ)) (l : ProjectiveLine3 p) (τ : ℍ) : discriminantRatio (actOnLine (reduceMod p g.1) l) (g • τ) = discriminantRatio l τ := by
  have h := coordinateRatio_SL2_invariant (ψ := lineMatrix l) (by rw [lineMatrix_det]; exact one_ne_zero) g τ
  have e : (fun i => (reduceMod p g.1 * lineMatrix l) i 0) = reduceMod p g.1 *ᵥ lineRep l := by
    rw [← lineMatrix_col_zero]; rfl
  have e1 : (reduceMod p g.1 * lineMatrix l) 1 0 = 0 ↔ actOnLine (reduceMod p g.1) l = none := by
    rw [actOnLine, lineOfVec_eq_none_iff, ← e]
  have e2 : lineMatrix l 1 0 = 0 ↔ l = none := by cases l <;> simp [lineMatrix]
  rw [discriminantTwist_one_eq, discriminantTwist_one_eq, e, lineMatrix_col_zero, lineOfVec_lineRep] at h
  simp only [e1, e2] at h
  exact h

omit [Fact p.Prime] in
theorem discriminantAtLine_ne_zero (l : ProjectiveLine3 p) (τ : ℍ) : discriminantAtLine l τ ≠ 0 := by
  cases l <;> exact ModularForm.discriminant_ne_zero _

theorem discriminantRatio_ne_zero (l : ProjectiveLine3 p) (τ : ℍ) : discriminantRatio l τ ≠ 0 :=
  div_ne_zero (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) (discriminantAtLine_ne_zero l τ))
    (ModularForm.discriminant_ne_zero τ)

theorem mdiff_discriminantAtLine (l : ProjectiveLine3 p) : MDiff (discriminantAtLine l) := discriminantAtLine_eq_twist l ▸ mdiff_discriminantTwist2 1 _

theorem exists_unit_qExpansion_galois :
    ∃ V : ProjectiveLine3 p → PowerSeries (cyclotomicIntegers p),
      (∀ l, IsUnit (PowerSeries.constantCoeff (V l)) ∧ ∀ τ : ℍ,
        HasSum (fun n => ((PowerSeries.coeff n (V l) : cyclotomicIntegers p) : ℂ) * qParam p τ ^ n)
          (qParam p τ ^ ((p : ℤ) - lineLevel l) * discriminantAtLine l τ / ModularForm.discriminant τ)) ∧
      ∀ (σ : cyclotomicIntegers p ≃+* cyclotomicIntegers p) (s : ZMod p), s ≠ 0 →
        σ (zetaP p) = zetaP p ^ s.val → ∀ l, PowerSeries.map σ.toRingHom (V l) = V (l.map (s * ·)) := by
  obtain ⟨V, h1, h2⟩ := exists_equivariant_twist_ratio_series (p := p)
  have d : ∀ l : ProjectiveLine3 p, (lineMatrix l).det ≠ 0 := fun l => by rw [lineMatrix_det]; exact one_ne_zero
  have k : ∀ l (τ : ℍ), HasSum (fun n => ((PowerSeries.coeff n (V (lineMatrix l) 1) : cyclotomicIntegers p) : ℂ) * qParam p τ ^ n)
      (qParam p τ ^ ((p : ℤ) - lineLevel l) * discriminantAtLine l τ / ModularForm.discriminant τ) := fun l τ => by
    have := (h1 _ (d l) 1).2 τ
    rwa [discriminantTwist_one_eq, levelFactor_eq_lineLevel, lineMatrix_col_zero, lineOfVec_lineRep] at this
  refine ⟨fun l => V (lineMatrix l) 1, fun l => ⟨(h1 _ (d l) 1).1, k l⟩, fun σ s hs hσ l => ?_⟩
  rw [h2 σ s hs hσ _ (d l)]
  have e : (projectivePoint fun i => (!![1, 0; 0, s⁻¹] * lineMatrix l * !![1, 0; 0, s] : ModMatrix p) i 0) = l.map (s * ·) := by
    cases l <;> simp [projectivePoint, lineMatrix, hs, mul_comm]
  have d' : (!![1, 0; 0, s⁻¹] * lineMatrix l * !![1, 0; 0, s] : ModMatrix p).det ≠ 0 := by
    rw [det_mul, det_mul, lineMatrix_det]
    simp [det_fin_two_of, hs]
  ext n
  refine sub_eq_zero.1 (coeff_eq_zero_of_q_series_zero (h := p) (Nat.cast_pos.2 (Fact.out : p.Prime).pos)
    (d := fun n => ((PowerSeries.coeff n (V (!![1, 0; 0, s⁻¹] * lineMatrix l * !![1, 0; 0, s]) 1) : cyclotomicIntegers p) : ℂ) -
      ((PowerSeries.coeff n (V (lineMatrix (l.map (s * ·))) 1) : cyclotomicIntegers p) : ℂ)) (fun τ => ?_) n)
  have := ((h1 _ d' 1).2 τ).sub (k (l.map (s * ·)) τ)
  rw [discriminantTwist_one_eq, levelFactor_eq_lineLevel, e, sub_self] at this
  simpa only [sub_mul] using this

theorem exp_log_product_eq (e : ℕ × ZMod p → ℤ) (w : ProjectiveLine3 p → ℤ) (c₀ : ℤ) (hw : ∀ l, (p : ℤ) ∣ w l)
    (he : ∀ x, e x = if (x.1 : ZMod p) + 1 = 0 ∧ x.2 = 0 then c₀ else w (projectivePoint ![x.2, -((x.1 : ZMod p) + 1)])) (τ : ℍ) :
    Complex.exp (24 * ∑' x : ℕ × ZMod p, (e x : ℂ) * Complex.log (1 - ZMod.stdAddChar x.2 * qParam p τ ^ (x.1 + 1))) =
      (∏ l, (discriminantAtLine l τ / qParam p τ ^ lineLevel l) ^ w l) *
        (ModularForm.discriminant τ / qParam p τ ^ p) ^ (c₀ - ∑ l, w l) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hT : ‖qParam p (τ : ℂ)‖ < 1 := norm_qParam_lt_one hp0 τ.2
  have hT0 : qParam p (τ : ℂ) ≠ 0 := qParam_ne_zero _
  have hΔ : ModularForm.discriminant τ = qParam p (τ : ℂ) ^ p *
      (∏' n : ℕ, (1 - (qParam p (τ : ℂ) ^ p) ^ (n + 1))) ^ 24 := by
    rw [discriminant_eq_q_euler_product, q_param_one_eq_pow (p := p)]
  have hMapAux4 : 0 < ((p : ℂ) * τ).im := by simpa using mul_pos hp0 τ.im_pos
  have hImAux : ∀ κ : ZMod p, 0 < (((τ : ℂ) + (κ.val : ℂ)) / p).im := fun κ => by
    rw [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero]
    exact div_pos τ.2 hp0
  rw [(div_eq_iff (pow_ne_zero p hT0)).2 (hΔ.trans (mul_comm _ _)), Fintype.prod_option, Fintype.sum_option]
  simp only [discriminantAtLine, lineLevel, ↓reduceIte, reduceCtorEq, discriminant_ofComplex_eq_q_product hMapAux4, discriminant_ofComplex_eq_q_product (hImAux _),
    qParam_one_mul_eq_pow_sq, qParam_shift_div_eq_char_mul, pow_one]
  generalize qParam p (τ : ℂ) = T at hT hT0
  have hw1 : ∀ κ : ZMod p, ‖ZMod.stdAddChar κ * T‖ < 1 := fun κ => by
    rw [norm_mul, ZMod.stdAddChar_apply]
    simpa using hT
  have hw' : ‖T ^ p‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hT (Fact.out : p.Prime).ne_zero
  obtain ⟨S, hS, hSSpec8⟩ := exists_log_sum_prime_square_product (p := p) hT
  have hs : HasSum (fun x : ℕ × ZMod p => (e x : ℂ) * Complex.log (1 - ZMod.stdAddChar x.2 * T ^ (x.1 + 1)))
      (w none * S + ∑ κ : ZMod p, w (some κ) * ∑' n : ℕ, Complex.log (1 - (ZMod.stdAddChar κ * T) ^ (n + 1)) +
        (c₀ - (w none + ∑ κ, w (some κ)) : ℤ) * ∑' n : ℕ, Complex.log (1 - (T ^ p) ^ (n + 1))) := by
    convert ((hS.mul_left (w none : ℂ)).add (hasSum_sum (s := Finset.univ) fun κ _ =>
      (hasSum_character_twisted_logs hT κ).mul_left (w (some κ) : ℂ))).add
      ((ArithmeticResults.hasSum_prime_multiple_logs (p := p) hT).mul_left ((c₀ - (w none + ∑ κ, w (some κ)) : ℤ) : ℂ)) using 1
    funext x
    simp only [← mul_assoc, ← Finset.sum_mul, ← add_mul]
    congr 1
    rw [he x]
    generalize (x.1 : ZMod p) + 1 = a
    generalize x.2 = b
    by_cases ha : a = 0
    · by_cases hb : b = 0 <;> simp [ha, hb, projectivePoint]
    · have : ∀ κ, b = a * κ ↔ b / a = κ := fun κ => by rw [div_eq_iff ha, mul_comm]
      simp [ha, projectivePoint, this]
  have hz : ∀ κ : ZMod p, (ZMod.stdAddChar κ : ℂ) ^ w (some κ) = 1 := fun κ => by
    obtain ⟨k, hk⟩ := hw (some κ)
    rw [hk, _root_.zpow_mul, zpow_natCast, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self,
      zero_mul, AddChar.map_zero_eq_one, _root_.one_zpow]
  have hTwentyFour : ∀ (k : ℤ) (z : ℂ), Complex.exp (24 * (k * z)) = (Complex.exp z ^ 24) ^ k := fun k z => by
    rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  rw [hs.tsum_eq, mul_add, mul_add, Finset.mul_sum, Complex.exp_add, Complex.exp_add, Complex.exp_sum, hTwentyFour, hTwentyFour, hSSpec8,
    exp_tsum_log_eq_euler_product hw', mul_div_cancel_left₀ _ (pow_ne_zero _ hT0)]
  congr 2
  refine Finset.prod_congr rfl fun κ _ => ?_
  rw [hTwentyFour, exp_tsum_log_eq_euler_product (hw1 κ), mul_right_comm, mul_div_cancel_right₀ _ hT0, mul_zpow, hz, one_mul]

end LargeGaloisImages.E
