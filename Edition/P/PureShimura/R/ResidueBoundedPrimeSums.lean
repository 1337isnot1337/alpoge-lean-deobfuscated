/- Reading edition
Bounds the log sum of primes where an element has high valuation by its height divided by
the exponent, and covers primes with prescribed theta and tower valuations by
approximation data.
-/

import P.PureShimura.I.InertPrimeHeightEstimates

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.U
open Matrix Complex Siegel2.FrobeniusProjectiveFiltration Siegel2.uniformHeightOrSubspace.AnalyticRigidity
open MvPolynomial (aeval eval monomial)
open Siegel2.F (embed2)
open Siegel2.uniformHeightOrSubspace (IsValuationCompatible IsInertiaOnAlgebraic bracket2)
open scoped IntermediateField
open NumberField PureShimura2.H.HeightBoundedAlgebraics Classical
variable {D : Datum2} {C : D.ThetaFamilyData} {ζ : ℂ} {m m₀ : ℕ}

theorem sum_log_le2 (hB : Siegel2.uniformHeightOrSubspace.boundedCommonFieldExtension) {k : ComplexSubfield} [NumberField k] {x : k} {A : ℕ} {H : ℝ} (hAPos6 : 0 < A) (h : Height.logHeight₁ x ≤ H)
    (x0 : x ≠ 0) (s : Finset ℕ) (hs : ∀ p ∈ s, IsDeepAtPrime k x A p) : ∑ p ∈ s, Real.log p ≤ H / A :=
  (le_div_iff₀' (Nat.cast_pos.2 hAPos6)).2 ((hB k x A s x0 fun p b => (hs p b).2).trans h)
def IsGoodPrime {K : Type} {r : ℕ} (𝒯 : Finset (Finset (Fin r))) (u : Fin r → ℂ) (M : ℕ) (Ψ : Finset K) (f : K → ℂ) (a : K → ℕ) (p : ℕ) : Prop :=
  p.Prime ∧ ∃ (O : ValuationSubring ℂ) (π : ℂ), O.valuation (p : ℂ) < 1 ∧ O.valuation (M : ℂ) = 1 ∧ O.valuation π < 1 ∧ (∀ c, u c ∈ O) ∧
    (∀ T ∈ 𝒯, O.valuation (∏ c ∈ T, u c) ≤ O.valuation π) ∧ ∀ ψ ∈ Ψ, O.valuation (f ψ) = O.valuation π ^ a ψ
variable (loc : jacobsonEtaleLiftsUnderLocalization) (hB : Siegel2.uniformHeightOrSubspace.boundedCommonFieldExtension) (hH : Siegel2.uniformHeightOrSubspace.boundedFieldExtensionStatement) (z : zFamily C ζ) (isActiveSlot : PowerValuesCommuteWithCells C) (G : ControlAssignment (Option (Fin (C.r 3)))) {Ψ : Finset G.K}
  {N e : ℕ} (hPos13 : 0 < N) (e0 : 0 < e) (hΨ : ∀ ψ ∈ insert 0 Ψ, ψ ∈ integralHull G.x) (hbStep : ∀ o, G.M * G.ξ o ∈ insert 0 Ψ) {c₀ : Fin (C.r 3)} {p₀}
  (x0 : p₀ ∈ D.X) (n₀ : C.θ 3 p₀ c₀ ≠ 0) (hj : ∀ o, G.j (G.ξ o) = o.elim ζ (embed2 (C.θ 3) c₀ p₀))
  (E : RefinementWitness (C.r 3) (↥(insert 0 Ψ) ⊕ Fin G.n) ↪ Fin m)
include loc hB hH z isActiveSlot hPos13 e0 hΨ hbStep x0 n₀ hj E
theorem height_sum_bound (t : Fin G.n → G.K) : ∃ c : ℕ, ∀ a, IsAdaptedTower Ψ N e a t → ∀ y (k : ComplexSubfield) [NumberField k] (η : ℝ) U N₀ v (s : Finset ℕ)
    (pt : integralClosureSubring G.x →+* ℂ) (g d A A' B : ℕ), y ∈ D.X → 0 ≤ η → IsSubalgebraAdmissible D U y → D.IsCellProjection U N₀ v → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (embed2 (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0 ∧ a ψ < A) →
    (∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k ∧ ∀ (k' : ComplexSubfield) [NumberField k'], k ≤ k' → ∀ x : k', x = val pt b →
      Height.logHeight₁ x ≤ Module.finrank ℚ k' * (g * (η + 1))) → Module.finrank ℚ k * A ≤ d → 0 < A' →
    m * ((C.r 3 + 1) * (A + 1) * (d * g)) + d + (C.r 3 + 1) * A + A' + c ≤ B → s.Nonempty →
    (∀ p ∈ s, IsGoodPrime (C.𝒯 3) (embed2 (C.θ 3) c₀ y) G.M Ψ (val pt) a p) → SegmentOutputs (approxClosure C ζ m₀ m c B η y v) 1 ((d * g : ℕ) * (η + 1) / A' + 0) s := by
  by_cases ht : AlgebraicIndependent ℚ t
  swap
  · exact ⟨0, fun a h => absurd h.1 ht⟩
  obtain ⟨c, hL⟩ := loc D C ζ z m₀ G.n N e G.M G.K G.j Ψ t (fun o => G.M * G.ξ o) c₀ p₀ x0 isActiveSlot hPos13 e0 G.pos n₀
    (ht.isTranscendenceBasis_of_trdeg_le_of_finite G.bas.cardinalMk_eq_trdeg.ge) fun o => ⟨hbStep o, by rw [map_mul, map_natCast, hj]⟩
  refine ⟨c, fun a tow y k _ η U N₀ v s pt g d A A' B hy hTowerCondition hParameterCondition hpr n0 hp h0 hb hd hAPos6 hc ⟨p₁, h₁⟩ hQ => ?_⟩
  rw [add_mul _ 1 A, one_mul] at hc
  choose! pp O π vp hPiOne pivotElem mem isGood ord using hQ
  have vb : ∀ o, val pt (G.M * G.ξ o) = G.M * o.elim ζ (embed2 (C.θ 3) c₀ y) := fun o => by
    rw [val_mul52 pt (natCast_mem _ _) (G.mem_adjoin o), val_natCast2, hp]
  obtain ⟨T, hT, hModelSpec⟩ := (C.base 3 three_pos dvd_rfl).1.model.ratIndicator y hy
  replace hModelSpec : ∀ c ∈ T, embed2 (C.θ 3) c₀ y c ≠ 0 := fun c h => div_ne_zero (Finset.prod_ne_zero_iff.1 hModelSpec c h) n0
  have hScaledXiMem : ∀ c ∈ T, G.M * G.ξ (some c) ∈ Ψ := fun c h => (Finset.mem_insert.1 (hbStep _)).resolve_left fun q =>
    mul_ne_zero (Nat.cast_ne_zero.2 G.pos.ne') (hModelSpec c h) ((vb (some c)).symm.trans (by rw [q, val_zero2]))
  obtain ⟨S, S1, ⟨ψ₁, q₁, a₁⟩, hExponentSpec⟩ : ∃ S ≤ C.r 3 * A, (∃ ψ ∈ Ψ, a ψ ≠ 0) ∧
      ∀ p ∈ s, (O p).valuation (∏ c ∈ T, embed2 (C.θ 3) c₀ y c) = (O p).valuation (π p) ^ S := by
    have k : ∀ p ∈ s, (O p).valuation (∏ c ∈ T, embed2 (C.θ 3) c₀ y c) = (O p).valuation (π p) ^ ∑ c ∈ T, a (G.M * G.ξ (some c)) :=
      fun p h => by
      rw [map_prod, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun c b => by rw [← ord p h _ (hScaledXiMem c b), vb, map_mul, hPiOne p h, one_mul]; rfl
    obtain ⟨c, b, q⟩ := Finset.exists_ne_zero_of_sum_ne_zero fun q => ((isGood p₁ h₁ T hT).trans_lt (pivotElem p₁ h₁)).ne
      ((k p₁ h₁).trans ((congrArg _ q).trans (pow_zero _)))
    exact ⟨_, (Finset.sum_le_card_nsmul _ _ _ fun c b => (h0 _ (hScaledXiMem c b)).2.le).trans
      (Nat.mul_le_mul_right _ (T.card_le_univ.trans_eq (Fintype.card_fin _))), ⟨_, hScaledXiMem c b, q⟩, k⟩
  have i₁ := fun {ψ} (h : ψ ∈ Ψ) => Finset.mem_insert_of_mem (b := 0) h
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (val pt ψ₁) (Nat.pos_of_ne_zero a₁)
  obtain ⟨k', _, le, hRootSpec, rk⟩ := exists_field_containing_roots k (Polynomial.monic_X_pow_sub_C (MvPolynomial.X ()) a₁) (u := fun _ => val pt ψ₁)
    (fun _ => (hb _ (.inl (i₁ q₁))).1) (a := fun _ : Unit => w) fun _ => by simp [intPolyEval, hw]
  rw [Polynomial.natDegree_X_pow_sub_C, Fintype.card_unit, pow_one] at rk
  replace rk := (rk.trans (Nat.mul_le_mul_left _ (h0 _ q₁).2.le)).trans hd
  lift w to k' using hRootSpec ()
  have hWNeZero : w ≠ 0 := by rintro rfl; exact (h0 _ q₁).1 (hw.symm.trans (zero_pow a₁))
  have hPiValEqW : ∀ p ∈ s, (O p).valuation (π p) = (O p).valuation w := fun p h =>
    (pow_left_inj₀ zero_le zero_le a₁).1 (by rw [← ord p h _ q₁, ← hw, map_pow])
  obtain ⟨f, hf⟩ : ∃ f : G.K → k', ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → (f b : ℂ) = val pt b :=
    ⟨fun b => if h : _ then ⟨_, le (hb b h).1⟩ else 0, fun b h => by simp only [dif_pos h]⟩
  have hCastFXi : ∀ o, (f (G.ξ o) : ℂ) = o.elim ζ (embed2 (C.θ 3) c₀ y) := fun o => (hf _ (.inr ⟨o, rfl⟩)).trans (hp o)
  have hCastProdFXi : ∀ T : Finset _, ((∏ c ∈ T, f (G.ξ (some c)) : k') : ℂ) = ∏ c ∈ T, embed2 (C.θ 3) c₀ y c := fun T => by simp [hCastFXi]
  obtain ⟨H, hHEq⟩ : ∃ H : ℝ, H = (d * g : ℕ) * (η + 1) := ⟨_, rfl⟩
  have H0 : 0 ≤ H := by rw [hHEq]; positivity
  have hh : ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → Height.logHeight₁ (f b) ≤ H := fun b h =>
    ((hb b h).2 k' le _ (hf b h)).trans (by rw [hHEq, Nat.cast_mul, mul_assoc]; gcongr)
  have hz : Height.logHeight₁ w ≤ H := by
    have := hh _ (.inl (i₁ q₁))
    rw [show f ψ₁ = w ^ a ψ₁ from Subtype.ext ((hf _ (.inl (i₁ q₁))).trans hw.symm), Height.logHeight₁_pow] at this
    exact (le_mul_of_one_le_left (Height.zero_le_logHeight₁ _) (Nat.one_le_cast.2 (Nat.pos_of_ne_zero a₁))).trans this
  have hLogHeightPowLe : ∀ {i j : ℕ}, i ≤ j → Height.logHeight₁ (w ^ i) ≤ j * H := fun h => by
    rw [Height.logHeight₁_pow]; exact mul_le_mul (Nat.cast_le.2 h) hz (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hP := logHeight_prod_le2 (fun c => hh _ (.inr ⟨some c, rfl⟩)) H0
  refine SegmentOutputs.of_split_by_predicate (IsDeepAtPrime k' w A') (by positivity) le_rfl (fun s h => sum_log_le2 hB hAPos6 (hHEq ▸ hz) hWNeZero s fun p b => (h p b).2) fun s' _ h => .one2 ?_
  obtain ⟨y', yz, hYSpec, hYData, hYEq, -, hYLeft, hYRight, hImportedBound⟩ := exists_slot_assignment E c₀ false w (f (G.ξ none)) (fun _ => w ^ S / ∏ c ∈ T, f (G.ξ (some c)))
    (fun _ c => f (G.ξ (some c))) (fun _ => 0) (fun T => if T ∈ C.𝒯 3 then (∏ c ∈ T, f (G.ξ (some c))) / w else 0)
    (Sum.elim (fun ψ => f ψ.1) fun i => f (t i) / w ^ a (t i))
  have hat : FieldInequalityAt (slotIndices E c₀ false) ζ (fun _ => y) fun i => y' i := ⟨by simp only [hYSpec, hCastFXi]; rfl, fun j => ⟨hy, n0, fun c => by
    simp only [hYEq, hCastFXi]; rfl⟩⟩
  obtain ⟨σ, hSigmaEval⟩ : ∃ σ : G.K → Fin m, ∀ ψ ∈ insert 0 Ψ, y' (σ ψ) = f ψ :=
    ⟨fun ψ => if h : _ then E (.inr (.inr (.inr (.inr (.inr (.inl ⟨ψ, h⟩)))))) else E (.inl true), fun ψ h => by simp only [dif_pos h, hYRight]; rfl⟩
  have r1 := mul_nonneg (C.r 3).cast_nonneg H0
  have r2 := mul_nonneg A.cast_nonneg H0
  have hScaledHNonneg := mul_nonneg (C.r 3 * A).cast_nonneg H0
  refine ⟨slotIndices E c₀ false, fun _ => y, k', ‹_›, y', fun p => (O p).comap (algebraMap k' ℂ), rfl, hat, by rwa [yz], by omega,
    (log_height_tuple_le hH (hImportedBound (Height.logHeight₁ · ≤ (C.r 3 * A : ℕ) * H + C.r 3 * H + A * H + H) (by rw [Height.logHeight₁_zero]; linarith)
      (by linarith) (by linarith [hh _ (.inr ⟨none, rfl⟩)]) (fun _ => (logHeight_div_le_add _ _).trans (by linarith [hLogHeightPowLe S1, hP T]))
      (fun _ c => by linarith [hh _ (.inr ⟨some c, rfl⟩)]) (fun _ => by rw [Height.logHeight₁_zero]; linarith) (fun T => by
        split_ifs
        exacts [(logHeight_div_le_add _ _).trans (by linarith [hP T]), by rw [Height.logHeight₁_zero]; linarith]) (Sum.forall.2
      ⟨fun ψ => (hh _ (.inl ψ.2)).trans (by linarith), fun i => (logHeight_div_le_add _ _).trans (by
        linarith [hh _ (.inl (i₁ (tow.2.1 i))), hLogHeightPowLe (h0 _ (tow.2.1 i)).2.le])⟩))).trans ?_, fun P hP2 => ⟨⟨⟨T, hT, S, by omega,
      nofun, fun j => ?_⟩, nofun, fun _ T h => by simp only [hYEq, yz, hYLeft, if_pos h, mul_div_cancel₀ _ hWNeZero]⟩,
    hL a m _ σ (fun i => E (.inr (.inr (.inr (.inr (.inr (.inr i))))))) _ k' y' U N₀ P v s' _ tow rfl nofun hat (by omega) (by rwa [yz])
      hParameterCondition hpr (fun F q => (algebraMap k' ℂ).injective ?_) (fun o => Subtype.ext ?_)
      (fun i => by rw [hSigmaEval _ (i₁ (tow.2.1 i)), yz, hYRight, Sum.elim_inr, mul_div_cancel₀ _ (pow_ne_zero _ hWNeZero)]) fun p b => ?_⟩⟩
  · have : ((m * ((C.r 3 + 1) * (A + 1) * (d * g)) : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right this (by positivity))
    rw [hHEq]; push_cast; ring
  · simp only [hYData, hYEq, yz]
    exact div_mul_cancel₀ _ fun q => Finset.prod_ne_zero_iff.2 hModelSpec ((hCastProdFXi T).symm.trans (congrArg Subtype.val q))
  · have := val_aeval6 pt (fun ψ : ↥(insert 0 Ψ) => rational_hull_of_integral (hΨ _ ψ.2)) F
    rw [q, val_zero2] at this
    rw [map_zero, this]
    exact (MvPolynomial.comp_aeval_apply _ (algebraMap k' ℂ).toIntAlgHom F).trans
      (congrArg (aeval · F) (funext fun ψ => (congrArg Subtype.val (hSigmaEval _ ψ.2)).trans (hf _ (.inl ψ.2))))
  · rw [hSigmaEval _ (hbStep o), hf _ (.inl (hbStep o)), vb]
    cases o <;> simp [hYSpec, hYEq, hCastFXi]
  obtain ⟨b, nb⟩ := h p b
  have wp := (valuation_comap_lt_one_iff (algebraMap k' ℂ) (O p) (p : k')).2 (by simpa using vp p b)
  have hValWLt := (hPiValEqW p b).ge.trans_lt (pivotElem p b)
  have hValFEqPow : ∀ ψ ∈ Ψ, (O p).valuation (f ψ) = (O p).valuation w ^ a ψ := fun ψ q => by rw [hf _ (.inl (i₁ q)), ord p b _ q, hPiValEqW p b]
  obtain ⟨ϖ, -, hMultiplierCondition, hMultiplierLift, hMultiplierBound⟩ := exists_uniformizer8 _ (Nat.cast_ne_zero.2 (pp p b).ne_zero) wp
  obtain ⟨i, hi⟩ := hMultiplierBound w (((O p).valuation_le_one_iff _).1 hValWLt.le) hWNeZero
  refine ⟨pp p b, wp, hImportedBound (fun x => (x : ℂ) ∈ O p) (zero_mem _) (((O p).valuation_le_one_iff _).1 hValWLt.le)
    (hCastFXi none ▸ Siegel2.ValuationGaloisDescent.integers_mem_valuationSubring _ z.1) (fun _ => ?_) (fun _ c => hCastFXi (some c) ▸ mem p b c) (fun _ => zero_mem _) (fun T => ?_)
    (Sum.forall.2 ⟨fun ψ => ?_, fun i => ?_⟩), fun ψ q => ⟨by have := (h0 ψ q).2; omega, by
      rw [hSigmaEval _ (i₁ q), yz, ← map_pow, Siegel2.ValuationGaloisDescent.comap_valuation_eq_iff2, map_pow, map_pow]; exact hValFEqPow ψ q⟩, ϖ, i,
    Nat.pos_of_ne_zero fun q => ((valuation_comap_lt_one_iff _ _ _).2 hValWLt).ne (by rw [hi, q, pow_zero]), not_lt.1 fun q => nb ⟨hWNeZero, pp p b, _, ϖ, wp, hMultiplierCondition,
      hi.trans_le (pow_le_pow_right_of_le_one' hMultiplierCondition.le (by omega))⟩, hMultiplierCondition, hMultiplierLift, by rwa [yz]⟩ <;> rw [← ValuationSubring.valuation_le_one_iff]
  · rw [IntermediateField.coe_div, hCastProdFXi, IntermediateField.coe_pow, map_div₀, map_pow, hExponentSpec p b, hPiValEqW p b]
    exact div_le_one_of_le₀ le_rfl zero_le
  · split_ifs with q
    · rw [IntermediateField.coe_div, hCastProdFXi, map_div₀]
      exact div_le_one_of_le₀ ((isGood p b T q).trans_eq (hPiValEqW p b)) zero_le
    · simp
  · rcases Finset.mem_insert.1 ψ.2 with q | q
    · rw [Sum.elim_inl, hf _ (.inl ψ.2), q, val_zero2, map_zero]; exact zero_le
    · exact (hValFEqPow _ q).trans_le (pow_le_one' hValWLt.le _)
  · rw [Sum.elim_inr, IntermediateField.coe_div, IntermediateField.coe_pow, map_div₀, map_pow, hValFEqPow _ (tow.2.1 i)]
    exact div_le_one_of_le₀ le_rfl zero_le

end PureShimura2.H.U
