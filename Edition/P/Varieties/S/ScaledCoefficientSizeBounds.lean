/- Reading edition
Combines height estimates and good model hypotheses to find a linear change of variables
making all form coefficients integral of controlled size, via row schedule estimates.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.S.SizeBoundsAndIntegralCoefficients

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2.E
open MvPolynomial NumberField Module
open SmoothHypersurfaces2 (IntegralSize Size2)
open SmoothHypersurfaces2.Vojta (rowSchedule HeightScaleEstimates)
open SmoothHypersurfaces2.IntegralCoefficientDescent (valuation_eq_one_of_mul_eq_one)

namespace ScaleReductionBounds
theorem le_two_mul_of_sq_eq {m u Z : ℝ} (u1 : 1 ≤ u) (hZOne2 : 1 ≤ Z) (e : u ^ 2 = m + 1) (l : m ≤ Z * u) : u ≤ (2 : ℕ) * Z := by
  have : u ≤ Z + 1 := le_of_mul_le_mul_left (a := u) (by nlinarith) (by linarith)
  push_cast
  linarith

theorem rowSchedule_mul_le {c r c₀ : ℕ} {X H : ℝ} (l : r ≤ c₀) (hXNonneg26 : 0 ≤ X) (H1 : 1 ≤ H) : rowSchedule c r (X * H) ≤ rowSchedule c r X * H ^ (2 * c₀) ^ c := by
  rw [rowSchedule, rowSchedule, ← mul_assoc, mul_pow (2 * X)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ H1 (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 l) c)) (by positivity)

theorem exists_gl_integral_size_bound_of_scale_reduction (o : DirectionsIncluded) (hSchedule2 : HeightScaleEstimates) {s N n d a b : ℕ} {K : Type} [Field K] [NumberField K] {F : MultiForm s N K} (hF : IsNiceForm n d a b F)
    {r σ q c₁ c₂ cm c₆ M c : ℕ} {degreeFn : ℕ → ℕ} {Δ : ℝ} (r1 : 1 ≤ r) (hFieldAux5 : r ≤ σ) (a2 : 1 ≤ Δ) (hM : 0 < M) (q0 : 0 < q)
    (hG : IsAdapted M fun O => HasGoodModelAt n d a b O F)
    (hq : ∀ F' : MultiForm s N K, IsNiceForm n d a b F' → IsAdapted q fun O => HasGoodModelAt n d a b O F' → GoodReduction3 (N - (n + 1)) d O F')
    (hMBound15 : ∀ F' : MultiForm s N K, IsNiceForm n d a b F' → ∀ H : ℝ, 1 ≤ H → (∀ α, Size2 H (F'.coeff α)) → ∃ t : ℕ, 0 < t ∧ (t : ℝ) ≤ c₆ * H ^ c₆ ∧
      ∀ α, IntegralSize (c₆ * H ^ c₆) ((C ((t : K) ^ ((s + 1) * d)) * F').coeff α))
    (h2 : ∀ F' : MultiForm s N K, IsNiceForm n d a b F' → ∀ (M : ℕ) (H : ℝ), 0 < M → 1 ≤ H → (IsAdapted M fun O => GoodReduction3 (N - (n + 1)) d O F') →
      (∀ α, Size2 H (F'.coeff α)) → ∃ c₀ ≤ c₂, σ ≤ c₀ ∧ ∀ H' : ℝ, 1 ≤ H' → H ≤ H' ^ (2 * (2 * c₀) ^ degreeFn c₀) →
        HasBoundedFieldModel (c₀ * r) (rowSchedule c₂ r (M * Δ) * H') F')
    (h1 : ∀ c₀, σ ≤ c₀ → ∀ H : ℝ, 1 ≤ H → HasBoundedFieldModel (c₀ * r) H F → ∃ (g : GL (Fin N) K) (t : ℕ), 0 < t ∧ (t : ℝ) ≤ rowSchedule c₁ r Δ ∧
      IsIntegralConjugatorAway (M * t) 1 g ∧ ∀ α, Size2 (rowSchedule (degreeFn c₀) r (M * Δ * H)) ((linearSubst4 g.val F).coeff α))
    (hm : ∀ c ≤ c₂, degreeFn c ≤ cm) (hc : 2 * c₆ + 2 * cm + 2 * c₂ + q + c₁ + 11 ≤ c) :
    ∃ g : GL (Fin N) K, ∀ α, IntegralSize (rowSchedule c r (M * Δ)) ((linearSubst4 g.val F).coeff α) := by
  have hOParam := o.linearSubst4
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hX : (1 : ℝ) ≤ M * Δ := one_le_mul_of_one_le_of_one_le a1 a2
  have l1 : ∀ c (H : ℝ), 1 ≤ H → H ≤ rowSchedule c r H := fun c H h => (hSchedule2 c 0 r r 0 H H r1 h).1
  have hkLe : ∀ k : ℕ, (k : ℝ) ≤ rowSchedule k r (M * Δ) := fun k => (hSchedule2 0 0 r r k _ 1 r1 hX).2.1
  have hScheduleMono : ∀ {c c' : ℕ} {H H' : ℝ}, 1 ≤ H → c ≤ c' → H ≤ H' → rowSchedule c r H ≤ rowSchedule c' r H' := fun h l l' => (hSchedule2 _ _ r r 0 _ _ r1 h).2.2.1 l le_rfl l'
  have hOneLe : ∀ c, 1 ≤ rowSchedule c r (M * Δ) := fun c => hX.trans (l1 c _ hX)
  have hMulLe : ∀ {c c' : ℕ} {x y : ℝ}, 0 ≤ y → x ≤ rowSchedule c r (M * Δ) → y ≤ rowSchedule c' r (M * Δ) → x * y ≤ rowSchedule (c + c' + 1) r (M * Δ) := fun hyNonneg h h' =>
    (mul_le_mul h h' hyNonneg (zero_le_one.trans (hOneLe _))).trans (hSchedule2 _ _ r r 0 _ 1 r1 hX).2.2.2.1
  have cp : ∀ {c c' c'' : ℕ} {x : ℝ}, 1 ≤ x → x ≤ rowSchedule c' r (M * Δ) → c ≤ c'' → rowSchedule c r x ≤ rowSchedule (c'' * (1 + 1) + c' + 1) r (M * Δ) := fun x1 h l =>
    (hScheduleMono x1 l h).trans ((hSchedule2 _ _ r r 1 _ 1 r1 hX).2.2.2.2.2.2.1 (one_mul r).ge).1
  have hPowLe : ∀ (c k : ℕ), rowSchedule c r (M * Δ) ^ k ≤ rowSchedule (c + k) r (M * Δ) := fun c k => (hSchedule2 c 0 r r k _ 1 r1 hX).2.2.2.2.1
  obtain ⟨m, ⟨g, t, t0, t1, hgBound, sz⟩, hMin⟩ := WellFounded.has_min wellFounded_lt {m : ℕ | ∃ (g : GL (Fin N) K) (t : ℕ), 0 < t ∧
      (t : ℝ) ≤ rowSchedule c₁ r Δ ∧ IsIntegralConjugatorAway (M * t) 1 g ∧ ∀ α, Size2 (m + 1 : ℕ) ((linearSubst4 g.val F).coeff α)} (by
    obtain ⟨m, h⟩ := Size3.all (linearSubst4 (1 : GL (Fin N) K).val F)
    refine ⟨m, 1, 1, one_pos, Nat.cast_one.trans_le (a2.trans (l1 _ _ a2)), fun O _ i j => ?_, h⟩
    rw [inv_one, and_self, Nat.cast_one, one_mul, Units.val_one, Matrix.one_apply]
    split_ifs
    exacts [O.one_mem, O.zero_mem])
  have hF' : IsNiceForm n d a b (linearSubst4 g.val F) := (((o.combineInputs s N n d a b K F).1 hF).1 g).1
  have m1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast m.succ_pos
  obtain ⟨c₀, hc0Spec, hA0Lt, h2⟩ := h2 _ hF' (q * (M * t)) _ (Nat.mul_pos q0 (Nat.mul_pos hM t0)) m1 (fun O hO => by
    rw [Nat.cast_mul] at hO
    obtain ⟨v1, v2⟩ := valuation_eq_one_of_mul_eq_one O _ _ (natCast_mem O q) (natCast_mem O _) hO
    have i := hgBound O v2
    rw [Nat.cast_mul] at v2
    have f := ((o.pointCriterion s N n d a b K O F hF.isMultihomogeneous_action).2.2 (hG O (valuation_eq_one_of_mul_eq_one O _ _ (natCast_mem O M) (natCast_mem O t) v2).1)).2.1 1 g
      (map_one _) fun k l => by simpa only [Nat.cast_one, one_mul] using i k l
    rw [C_1, one_mul] at f
    exact hq _ hF' O v1 f) sz
  obtain ⟨H, H1, hHPow⟩ : ∃ H : ℝ, 1 ≤ H ∧ H ^ (2 * (2 * c₀) ^ degreeFn c₀) = (m + 1 : ℕ) :=
    ⟨_, Real.one_le_rpow m1 (by positivity), Real.rpow_inv_natCast_pow (by positivity) (mul_ne_zero two_ne_zero (pow_ne_zero _ (by omega)))⟩
  obtain ⟨L, _, _, _, g₁, hL, hS⟩ := h2 H H1 hHPow.ge
  have H0 : 0 ≤ H := zero_le_one.trans H1
  have hScaledLe : ((q * (M * t) : ℕ) : ℝ) * Δ ≤ rowSchedule (q + c₁ + 1 + 0 + 1) r (M * Δ) :=
    (show ((q * (M * t) : ℕ) : ℝ) * Δ = q * t * (M * Δ) by push_cast; ring).trans_le (hMulLe (c := q + c₁ + 1) (c' := 0) (zero_le_one.trans hX)
      (hMulLe t.cast_nonneg (hkLe q) (t1.trans (hScheduleMono a2 le_rfl (le_mul_of_one_le_left (zero_le_one.trans a2) a1)))) (l1 0 _ hX))
  have hOneLeScaled : (1 : ℝ) ≤ ((q * (M * t) : ℕ) : ℝ) * Δ :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.mul_pos q0 (Nat.mul_pos hM t0)) a2
  obtain ⟨e, he, heBound⟩ : ∃ e, e = 2 * c₂ + q + c₁ + 3 ∧ rowSchedule c₂ r (((q * (M * t) : ℕ) : ℝ) * Δ) ≤ rowSchedule e r (M * Δ) :=
    ⟨_, by omega, cp (c'' := c₂) hOneLeScaled hScaledLe le_rfl⟩
  obtain ⟨g', t', u0, u1, hgSpec, sz'⟩ := h1 c₀ hA0Lt (rowSchedule e r (M * Δ) * H) (one_le_mul_of_one_le_of_one_le (hOneLe e) H1)
    ⟨L, inferInstance, inferInstance, inferInstance, Matrix.GeneralLinearGroup.map (algebraMap K L) g * g₁, hL, fun α => by
      have := hS α
      rw [((hOParam s N K F).2.2.2.2.2.1 L _).1, (hOParam s N L _).2.1] at this
      exact Size3.mono this (mul_le_mul_of_nonneg_right heBound H0)⟩
  have hOneLeProd : 1 ≤ M * Δ * rowSchedule e r (M * Δ) := one_le_mul_of_one_le_of_one_le hX (hOneLe e)
  have hOneLeHPow : 1 ≤ H ^ (2 * c₀) ^ degreeFn c₀ := one_le_pow₀ H1
  obtain ⟨z, hz, hzBound⟩ : ∃ z, z = 2 * cm + e + 2 ∧ rowSchedule (degreeFn c₀) r (M * Δ * (rowSchedule e r (M * Δ) * H)) ≤ rowSchedule z r (M * Δ) * H ^ (2 * c₀) ^ degreeFn c₀ := by
    refine ⟨cm * (1 + 1) + (0 + e + 1) + 1, by omega, ?_⟩
    rw [← mul_assoc]
    exact (rowSchedule_mul_le (hFieldAux5.trans hA0Lt) (zero_le_one.trans hOneLeProd) H1).trans (mul_le_mul_of_nonneg_right
      (cp hOneLeProd (hMulLe (zero_le_one.trans (hOneLe e)) (l1 0 _ hX) le_rfl) (hm _ hc0Spec)) (zero_le_one.trans hOneLeHPow))
  rw [mul_comm 2, pow_mul] at hHPow
  generalize H ^ (2 * c₀) ^ degreeFn c₀ = u at hHPow hOneLeHPow hzBound
  have le : (m : ℝ) ≤ rowSchedule z r (M * Δ) * u := (Nat.le_floor_iff (mul_nonneg (zero_le_one.trans (hOneLe z)) (zero_le_one.trans hOneLeHPow))).1 (not_lt.1 (hMin _
    ⟨g', t', u0, u1, hgSpec, fun α => Size3.mono (sz' α) (hzBound.trans (by rw [Nat.cast_succ]; exact (Nat.lt_floor_add_one _).le))⟩))
  have fin : ((m + 1 : ℕ) : ℝ) ≤ rowSchedule (2 + z + 1 + 2) r (M * Δ) := hHPow.ge.trans ((pow_le_pow_left₀ (zero_le_one.trans hOneLeHPow)
    ((le_two_mul_of_sq_eq hOneLeHPow (hOneLe z) (hHPow.trans (Nat.cast_succ m)) le).trans (hMulLe (zero_le_one.trans (hOneLe z)) (hkLe 2) le_rfl)) 2).trans (hPowLe _ 2))
  obtain ⟨w, hwPos, -, hT⟩ := hMBound15 _ hF' _ (hOneLe _) fun α => Size3.mono (sz α) fin
  have hwNeZero : (w : K) ≠ 0 := Nat.cast_ne_zero.2 hwPos.ne'
  rw [← ((hOParam s N K _).2.2.2.1 d hF.isMultihomogeneous_action).2.1] at hT
  exact ⟨⟨(w : K) • g.val, (w : K)⁻¹ • (g⁻¹).val, by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hwNeZero, one_smul, Units.mul_inv], by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hwNeZero, one_smul, Units.inv_mul]⟩, fun α => BoundedIntegral.mono (hT α)
      ((hMulLe (pow_nonneg (zero_le_one.trans (hOneLe _)) _) (hkLe c₆) (hPowLe _ c₆)).trans (hScheduleMono hX (by omega) le_rfl))⟩
end ScaleReductionBounds

theorem scaled_bound_holds : DirectionsIncluded → ArithmeticToolkit → ComputableMonotoneMajorant → GoodModelImpliesReduction → CoefficientSizeTransport → PositiveShiftFieldModel → IntegralReducedFormExists → FormSizeBoundOverBase fun b r σ => 0 < b ∧ r ≤ σ := by
  rintro o e hWeightedMonomial ⟨q, hCountable, hq⟩ ⟨c₆, hPowerLower, hMBound15⟩ ge ⟨c₁, c1, degreeFn, cr, h1⟩
  have ad := fun {f g : ℕ → ℕ} (a : Computable f) (b : Computable g) => ((e.addClosure f g).2 a b).1
  have mu := fun {f g : ℕ → ℕ} (a : Computable f) (b : Computable g) => ((e.addClosure f g).2 a b).2.1
  have two : Computable fun _ : ℕ => 2 := Computable.const 2
  obtain ⟨c₂, c2, h2⟩ := ge (fun c => 2 * (2 * c) ^ degreeFn c) (mu two ((e.addClosure _ degreeFn).2 (mu two Computable.id) cr).2.2.1)
  obtain ⟨g₁, a1, m1, l1⟩ := hWeightedMonomial c₁ c1
  obtain ⟨scaleMatReal, gainRatio, rightMulAction, lR⟩ := hWeightedMonomial degreeFn cr
  refine ⟨fun σ => 2 * c₆ σ + 2 * scaleMatReal (c₂ σ) + 2 * c₂ σ + q σ + g₁ σ + 11,
    ad (ad (ad (ad (ad (mu two hPowerLower) (mu two (gainRatio.comp c2))) (mu two c2)) hCountable) a1) (Computable.const 11), ?_⟩
  rintro σ s N n d a b K _ _ F l ha hF ⟨hb, hFieldAux5⟩ M hM hG
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero K)
    exact_mod_cast this
  have : c₁ N ≤ g₁ σ := (l1 N).trans (m1 (by omega))
  exact ScaleReductionBounds.exists_gl_integral_size_bound_of_scale_reduction (c₁ := c₁ N) (cm := scaleMatReal (c₂ σ)) o e.heightBound19 hF finrank_pos hFieldAux5 a2 hM (hq σ s N n d a b K F l ha hF).1 hG (fun F' h => (hq σ s N n d a b K F' l ha h).2)
    (fun F' h H H1 => (hMBound15 σ s N n d a b K F' l ha h H H1).2) (fun F' h => h2 σ s N n d a b K F' l ha h hb hFieldAux5)
    (fun c₀ l' H H1 => h1 c₀ s N n d a b K F (l.trans l') ha hF hb M H hM H1 hG) (fun c h => (lR c).trans (rightMulAction h))
    (Nat.add_le_add_right (Nat.add_le_add_left this _) 11)

end ProjectiveVarieties2.E
