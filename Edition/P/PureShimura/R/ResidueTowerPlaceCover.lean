/- Reading edition
Transfers valuation smallness from a number field to complex places, then covers place
sets with prescribed theta and tower valuations by approximation data with polynomially
bounded parameters.
-/

import P.PureShimura.P.PlaceSetHeightBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.U.mappedPoly
open Matrix Complex Siegel2.FrobeniusProjectiveFiltration Siegel2.uniformHeightOrSubspace.AnalyticRigidity
open MvPolynomial (aeval)
open Siegel2.F (embed2)
open Siegel2.uniformHeightOrSubspace (IsInertiaOnAlgebraic)
open MixedShimura2.Special2 (ht LaurentPoly)
open MixedShimura3.R (Place2)
open NumberField PureShimura2.H.HeightBoundedAlgebraics Height Module Classical
variable {D : Datum2} {C : D.ThetaFamilyData} {ζ : ℂ} {m m₀ : ℕ}

theorem mem_of_comap_valuation_le {k : ComplexSubfield} {x π : k} {A : ℕ} {O : ValuationSubring ℂ} (a : (O.comap (algebraMap k ℂ)).valuation π < 1)
    (b : (O.comap (algebraMap k ℂ)).valuation x ≤ (O.comap (algebraMap k ℂ)).valuation π ^ A) : eisensteinAnalyticity k x A O :=
  ⟨π, (valuation_comap_lt_one_iff _ _ _).1 a, by rwa [← map_pow, comap_valuation_le_iff14, map_pow, map_pow] at b⟩
def IsGoodPrime {K : Type} {r : ℕ} (𝒯 : Finset (Finset (Fin r))) (u : Fin r → ℂ) (M : ℕ) (Ψ : Finset K) (f : K → ℂ) (a : K → ℕ) : Place2 := fun O =>
  ∃ π : ℂ, O.valuation (M : ℂ) = 1 ∧ O.valuation π < 1 ∧ (∀ c, u c ∈ O) ∧
    (∀ T ∈ 𝒯, O.valuation (∏ c ∈ T, u c) ≤ O.valuation π) ∧ ∀ ψ ∈ Ψ, O.valuation (f ψ) = O.valuation π ^ a ψ
section
variable (loc : MixedShimura3.R.jacobsonEtaleLiftsUnderLocalization) (wt : MixedShimura2.Special2.WeightedTensor) (z : zFamily C ζ) (G : ControlAssignment (Option (Fin (C.r 3)))) {Ψ : Finset G.K}
  {N e : ℕ} (hPos13 : 0 < N) (e0 : 0 < e) (hΨ : ∀ ψ ∈ insert 0 Ψ, ψ ∈ integralHull G.x) (hbStep : ∀ o, G.M * G.ξ o ∈ insert 0 Ψ) {c₀ : Fin (C.r 3)} {p₀}
  (x0 : p₀ ∈ D.X) (n₀ : C.θ 3 p₀ c₀ ≠ 0) (hj : ∀ o, G.j (G.ξ o) = o.elim ζ (embed2 (C.θ 3) c₀ p₀))
  (E : RefinementWitness (C.r 3) (↥(insert 0 Ψ) ⊕ Fin G.n) ↪ Fin m)
include loc wt z hPos13 e0 hΨ hbStep x0 n₀ hj E
theorem height_sum_bound (t : Fin G.n → G.K) : ∃ c : ℕ, ∀ a, IsAdaptedTower Ψ N e a t → ∀ y (k₀ k : ComplexSubfield) [NumberField k₀] [NumberField k] (η : ℝ) (s : Place2)
    (pt : integralClosureSubring G.x →+* ℂ) (g d A A' B : ℕ), y ∈ D.X → 0 ≤ η → k₀ ≤ k → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (embed2 (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0 ∧ a ψ < A) →
    (∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k ∧ ∀ (k' : ComplexSubfield) [NumberField k'], k ≤ k' → ∀ x : k', x = val pt b →
      logHeight₁ x ≤ finrank ℚ k' * (g * (η + 1))) → finrank ℚ k * A ≤ d * finrank ℚ k₀ → 0 < A' →
    m * ((C.r 3 + 1) * (A + 1) * g) + d + (C.r 3 + 1) * A + A' + c ≤ B → (∃ O, s O) →
    (∀ p, s p → IsGoodPrime (C.𝒯 3) (embed2 (C.θ 3) c₀ y) G.M Ψ (val pt) a p) → SegmentOutputs k₀ (approxClosure C ζ m₀ m c B η k₀ y) 1 (d * (g * (η + 1)) / A' + 0) s := by
  by_cases ht : AlgebraicIndependent ℚ t
  swap
  · exact ⟨0, fun a h => absurd h.1 ht⟩
  obtain ⟨c, hL⟩ := loc D C ζ z m₀ G.n N e G.M G.K G.j Ψ t (fun o => G.M * G.ξ o) c₀ p₀ x0 hPos13 e0 G.pos n₀
    (ht.isTranscendenceBasis_of_trdeg_le_of_finite G.bas.cardinalMk_eq_trdeg.ge) fun o => ⟨hbStep o, by rw [map_mul, map_natCast, hj]⟩
  refine ⟨c, fun a tow y k₀ k _ _ η s pt g d A A' B hy hDecay5 l₀ n0 hp h0 hb hd hAPos6 hc ⟨p₁, h₁⟩ hQ => ?_⟩
  rw [add_mul _ 1 A, one_mul] at hc
  choose! π hPiOne pivotElem mem isGood ord using hQ
  have vb : ∀ o, val pt (G.M * G.ξ o) = G.M * o.elim ζ (embed2 (C.θ 3) c₀ y) := fun o => by
    rw [val_mul52 pt (natCast_mem _ _) (G.mem_adjoin o), val_natCast2, hp]
  obtain ⟨T, hT, hModelSpec⟩ := (C.base 3 three_pos dvd_rfl).1.model.ratIndicator y hy
  replace hModelSpec : ∀ c ∈ T, embed2 (C.θ 3) c₀ y c ≠ 0 := fun c h => div_ne_zero (Finset.prod_ne_zero_iff.1 hModelSpec c h) n0
  have hScaledXiMem : ∀ c ∈ T, G.M * G.ξ (some c) ∈ Ψ := fun c h => (Finset.mem_insert.1 (hbStep _)).resolve_left fun q =>
    mul_ne_zero (Nat.cast_ne_zero.2 G.pos.ne') (hModelSpec c h) ((vb (some c)).symm.trans (by rw [q, val_zero2]))
  obtain ⟨S, S1, ⟨ψ₁, q₁, a₁⟩, hExponentSpec⟩ : ∃ S ≤ C.r 3 * A, (∃ ψ ∈ Ψ, a ψ ≠ 0) ∧
      ∀ p, s p → p.valuation (∏ c ∈ T, embed2 (C.θ 3) c₀ y c) = p.valuation (π p) ^ S := by
    have k : ∀ p, s p → p.valuation (∏ c ∈ T, embed2 (C.θ 3) c₀ y c) = p.valuation (π p) ^ ∑ c ∈ T, a (G.M * G.ξ (some c)) :=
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
  have hValuationEq : ∀ p, s p → p.valuation (π p) = p.valuation w := fun p h =>
    (pow_left_inj₀ zero_le zero_le a₁).1 (by rw [← ord p h _ q₁, ← hw, map_pow])
  obtain ⟨f, hf⟩ : ∃ f : G.K → k', ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → (f b : ℂ) = val pt b :=
    ⟨fun b => if h : _ then ⟨_, le (hb b h).1⟩ else 0, fun b h => by simp only [dif_pos h]⟩
  have hCastFXi : ∀ o, (f (G.ξ o) : ℂ) = o.elim ζ (embed2 (C.θ 3) c₀ y) := fun o => (hf _ (.inr ⟨o, rfl⟩)).trans (hp o)
  have hCastProdFXi : ∀ T : Finset _, ((∏ c ∈ T, f (G.ξ (some c)) : k') : ℂ) = ∏ c ∈ T, embed2 (C.θ 3) c₀ y c := fun T => by simp [hCastFXi]
  obtain ⟨H, hHEq⟩ : ∃ H : ℝ, H = finrank ℚ k' * (g * (η + 1)) := ⟨_, rfl⟩
  have H0 : 0 ≤ H := by rw [hHEq]; positivity
  have hh : ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → logHeight₁ (f b) ≤ H := fun b h =>
    hHEq ▸ (hb b h).2 k' le _ (hf b h)
  have hz : logHeight₁ w ≤ H := by
    have := hh _ (.inl (i₁ q₁))
    rw [show f ψ₁ = w ^ a ψ₁ from Subtype.ext ((hf _ (.inl (i₁ q₁))).trans hw.symm), logHeight₁_pow] at this
    exact (le_mul_of_one_le_left (zero_le_logHeight₁ _) (Nat.one_le_cast.2 (Nat.pos_of_ne_zero a₁))).trans this
  have hLogHeightPowLe : ∀ {i j : ℕ}, i ≤ j → logHeight₁ (w ^ i) ≤ j * H := fun h => by
    rw [logHeight₁_pow]; exact mul_le_mul (Nat.cast_le.2 h) hz (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hP := logHeight_prod_le2 (fun c => hh _ (.inr ⟨some c, rfl⟩)) H0
  refine SegmentOutputs.of_split_by_predicate wt (hundred_le_lam wt (l₀.trans le) rk hAPos6 hWNeZero (hHEq ▸ hz)) (.one2 wt ?_)
  obtain ⟨y', yz, hYSpec2, hYData, hYEq, -, hYLeft, hYRight, hImportedBound⟩ := exists_slot_assignment E c₀ false w (f (G.ξ none)) (fun _ => w ^ S / ∏ c ∈ T, f (G.ξ (some c)))
    (fun _ c => f (G.ξ (some c))) (fun _ => 0) (fun T => if T ∈ C.𝒯 3 then (∏ c ∈ T, f (G.ξ (some c))) / w else 0)
    (Sum.elim (fun ψ => f ψ.1) fun i => f (t i) / w ^ a (t i))
  have hat : FieldInequalityAt (slotIndices E c₀ false) ζ (fun _ => y) fun i => y' i := ⟨by simp only [hYSpec2, hCastFXi]; rfl, fun j => ⟨hy, n0, fun c => by
    simp only [hYEq, hCastFXi]; rfl⟩⟩
  obtain ⟨σ, hSigmaEval⟩ : ∃ σ : G.K → Fin m, ∀ ψ ∈ insert 0 Ψ, y' (σ ψ) = f ψ :=
    ⟨fun ψ => if h : _ then E (.inr (.inr (.inr (.inr (.inr (.inl ⟨ψ, h⟩)))))) else E (.inl true), fun ψ h => by simp only [dif_pos h, hYRight]; rfl⟩
  have r1 := mul_nonneg (C.r 3).cast_nonneg H0
  have r2 := mul_nonneg A.cast_nonneg H0
  have hProductNonneg := mul_nonneg (C.r 3 * A).cast_nonneg H0
  refine ⟨slotIndices E c₀ false, fun _ => y, k', ‹_›, y', l₀.trans le, rfl, hat, by rwa [yz], rk.trans (Nat.mul_le_mul_right _ (by omega)),
    ht_le_of_forall_logHeight_le (hImportedBound (logHeight₁ · ≤ (C.r 3 * A : ℕ) * H + C.r 3 * H + A * H + H) (by rw [logHeight₁_zero]; linarith)
      (by linarith) (by linarith [hh _ (.inr ⟨none, rfl⟩)]) (fun _ => (logHeight_div_le_add _ _).trans (by linarith [hLogHeightPowLe S1, hP T]))
      (fun _ c => by linarith [hh _ (.inr ⟨some c, rfl⟩)]) (fun _ => by rw [logHeight₁_zero]; linarith) (fun T => by
        split_ifs
        exacts [(logHeight_div_le_add _ _).trans (by linarith [hP T]), by rw [logHeight₁_zero]; linarith]) (Sum.forall.2
      ⟨fun ψ => (hh _ (.inl ψ.2)).trans (by linarith), fun i => (logHeight_div_le_add _ _).trans (by
        linarith [hh _ (.inl (i₁ (tow.2.1 i))), hLogHeightPowLe (h0 _ (tow.2.1 i)).2.le])⟩)) ?_, fun P hP3 => ⟨⟨⟨T, hT, S, by omega,
      nofun, fun j => ?_⟩, nofun, fun _ T h => by simp only [hYEq, yz, hYLeft, if_pos h, mul_div_cancel₀ _ hWNeZero]⟩,
    hL a m _ σ (fun i => E (.inr (.inr (.inr (.inr (.inr (.inr i))))))) _ k' y' P _ tow rfl nofun hat (by omega) (by rwa [yz])
      (fun F q => (algebraMap k' ℂ).injective ?_) (fun o => Subtype.ext ?_)
      (fun i => by rw [hSigmaEval _ (i₁ (tow.2.1 i)), yz, hYRight, Sum.elim_inr, mul_div_cancel₀ _ (pow_ne_zero _ hWNeZero)]) fun p ⟨b, nb⟩ => ?_⟩⟩
  · have : ((m * ((C.r 3 + 1) * (A + 1) * g) : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (by positivity)) finrank_pos_real2.le)
    rw [hHEq]; push_cast; ring
  · simp only [hYData, hYEq, yz]
    exact div_mul_cancel₀ _ fun q => Finset.prod_ne_zero_iff.2 hModelSpec ((hCastProdFXi T).symm.trans (congrArg Subtype.val q))
  · have := val_aeval6 pt (fun ψ : ↥(insert 0 Ψ) => rational_hull_of_integral (hΨ _ ψ.2)) F
    rw [q, val_zero2] at this
    rw [map_zero, this]
    exact (MvPolynomial.comp_aeval_apply _ (algebraMap k' ℂ).toIntAlgHom F).trans
      (congrArg (aeval · F) (funext fun ψ => (congrArg Subtype.val (hSigmaEval _ ψ.2)).trans (hf _ (.inl ψ.2))))
  · rw [hSigmaEval _ (hbStep o), hf _ (.inl (hbStep o)), vb]
    cases o <;> simp [hYSpec2, hYEq, hCastFXi]
  have hValuationLt := (hValuationEq p b).ge.trans_lt (pivotElem p b)
  have hValuationFPow : ∀ ψ ∈ Ψ, p.valuation (f ψ) = p.valuation w ^ a ψ := fun ψ q => by rw [hf _ (.inl (i₁ q)), ord p b _ q, hValuationEq p b]
  obtain ⟨ϖ, -, hMultiplierSpec, hMax2, hValPow6⟩ := exists_uniformizer8 _ hWNeZero ((valuation_comap_lt_one_iff (algebraMap k' ℂ) p w).2 hValuationLt)
  obtain ⟨i, hi⟩ := hValPow6 w ((p.valuation_le_one_iff _).1 hValuationLt.le) hWNeZero
  refine ⟨hImportedBound (fun x => (x : ℂ) ∈ p) (zero_mem _) ((p.valuation_le_one_iff _).1 hValuationLt.le)
    (hCastFXi none ▸ Siegel2.ValuationGaloisDescent.integers_mem_valuationSubring _ z.1) (fun _ => ?_) (fun _ c => hCastFXi (some c) ▸ mem p b c) (fun _ => zero_mem _) (fun T => ?_)
    (Sum.forall.2 ⟨fun ψ => ?_, fun i => ?_⟩), fun ψ q => ⟨by have := (h0 ψ q).2; omega, by
      rw [hSigmaEval _ (i₁ q), yz, ← map_pow, Siegel2.ValuationGaloisDescent.comap_valuation_eq_iff2, map_pow, map_pow]; exact hValuationFPow ψ q⟩, ϖ, i,
    Nat.pos_of_ne_zero fun q => ((valuation_comap_lt_one_iff _ _ _).2 hValuationLt).ne (by rw [hi, q, pow_zero]), not_lt.1 fun q => nb (mem_of_comap_valuation_le hMultiplierSpec
      (hi.trans_le (pow_le_pow_right_of_le_one' hMultiplierSpec.le (by omega)))), hMultiplierSpec, hMax2, by rwa [yz]⟩ <;> rw [← ValuationSubring.valuation_le_one_iff]
  · rw [IntermediateField.coe_div, hCastProdFXi, IntermediateField.coe_pow, map_div₀, map_pow, hExponentSpec p b, hValuationEq p b]
    exact div_le_one_of_le₀ le_rfl zero_le
  · split_ifs with q
    · rw [IntermediateField.coe_div, hCastProdFXi, map_div₀]
      exact div_le_one_of_le₀ ((isGood p b T q).trans_eq (hValuationEq p b)) zero_le
    · simp
  · rcases Finset.mem_insert.1 ψ.2 with q | q
    · rw [Sum.elim_inl, hf _ (.inl ψ.2), q, val_zero2, map_zero]; exact zero_le
    · exact (hValuationFPow _ q).trans_le (pow_le_one' hValuationLt.le _)
  · rw [Sum.elim_inr, IntermediateField.coe_div, IntermediateField.coe_pow, map_div₀, map_pow, hValuationFPow _ (tow.2.1 i)]
    exact div_le_one_of_le₀ le_rfl zero_le

theorem main_theorem4 (tow : ∀ a, ∃ t : Fin G.n → G.K, IsAdaptedTower Ψ N e a t) : ∃ c : ℕ, ∀ y (k : ComplexSubfield) [NumberField k] η (P : ℕ) (s : Place2) (pt : integralClosureSubring G.x →+* ℂ),
    C.Support2 k y → 0 ≤ η → (∀ c, HeightBounded η (embed2 (C.θ 3) c₀ y c)) → 2 ≤ P → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (embed2 (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0) →
    (∀ O, s O → (∀ c, embed2 (C.θ 3) c₀ y c ∈ O) ∧
      ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, embed2 (C.θ 3) c₀ y c) < 1) →
    SegmentOutputs k (approxClosure C ζ m₀ m c (P ^ c) η k y) (P ^ c) (η / P + (P ^ c : ℕ)) s := by
  choose cl hClosed4 using height_sum_bound (m₀ := m₀) loc wt z G hPos13 e0 hΨ hbStep x0 n₀ hj E
  obtain ⟨a, a0, ho, -, hZetaSpec⟩ := zeta z.1
  obtain ⟨F, hF⟩ : ∃ F : Finset G.K, ∀ b, b ∈ F ↔ b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ :=
    ⟨insert 0 Ψ ∪ Finset.univ.image G.ξ, fun b => by rw [Finset.mem_union]; simp⟩
  have hXMemXi : ∀ i, G.x i ∈ integralClosureSubring G.ξ := fun i => by
    obtain ⟨f, h⟩ := G.right_base_of_compatible_forms i
    have := mul_mem (rat_mem_rational_hull G.ξ (G.M : ℚ)⁻¹) (h ▸ aeval_mem (integralClosureSubring G.ξ) (var_mem_rational_hull _) f : (G.M : G.K) * G.x i ∈ integralClosureSubring G.ξ)
    rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 G.pos.ne')] at this
  have hFMemBoth : ∀ b : F, b.1 ∈ integralClosureSubring G.x ∧ b.1 ∈ integralClosureSubring G.ξ := fun b => ((hF _).1 b.2).elim (fun h => ⟨rational_hull_of_integral (hΨ _ h), integral_hull_le_of_mem hXMemXi (hΨ _ h)⟩)
    fun ⟨o, h⟩ => h ▸ ⟨G.mem_adjoin o, var_mem_rational_hull _ o⟩
  obtain ⟨M, M0, hM⟩ := exists_common_denominator38 (ι := F) Finset.univ (integralHull G.ξ) fun b => exists_nat_mul_mem_integralHull (hFMemBoth b).2
  obtain ⟨q, Y, hq, hYSpec⟩ := exists_poly_eval_eq_zero fun b : F => hM b (Finset.mem_univ b)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, ∀ t, (∀ i, t i ∈ Ψ) → cl t ≤ c₁ :=
    ⟨(Fintype.piFinset fun _ => Ψ).sup cl, fun t h => Finset.le_sup (Fintype.mem_piFinset.2 h)⟩
  obtain ⟨g₁, hg₁⟩ := hrNeTop hq.1
  obtain ⟨g, hg⟩ : ∃ g, g = g₁ * (a + 1) + M := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = a * Y ^ Fintype.card F := ⟨_, rfl⟩
  have pd := Siegel2.uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness.const d
  have hWitnessCombine : ∀ {n d}, Siegel2.uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness n → Siegel2.uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness d → Siegel2.uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness fun P => hAInvariant (n P) (d P) P := fun n d =>
    (((Siegel2.uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness.const 2).mul .id2).mul (n.mul d)).add (.const 1)
  have hCardDegreeBound := hWitnessCombine (.const Ψ.card) (pd.mul (.const g))
  have pr := Siegel2.uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness.const (C.r 3 + 1)
  obtain ⟨c, hc⟩ := (((((Siegel2.uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness.const m).mul ((pr.mul (hCardDegreeBound.add (.const 1))).mul (.const g))).add (pd.mul hCardDegreeBound)).add
    (pr.mul hCardDegreeBound)).add (hWitnessCombine (hCardDegreeBound.pow Ψ.card) ((pd.mul hCardDegreeBound).mul (.const g)))).add ((hCardDegreeBound.pow Ψ.card).add (.const (c₁ + (M * G.M + 1))))
  refine ⟨c + c₁, fun y k _ η P s pt hBounds2 hDecay5 hs BinaryPolynomial2 n0 hp h0 hQ => ?_⟩
  replace hc := (hc P BinaryPolynomial2).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c c₁))
  beta_reduce at hc
  generalize P ^ (c + c₁) = B at hc ⊢
  have hComplexMNeZero : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  replace hYSpec : ∀ b : F, q.eval₂ (intPolyEval fun o : Option _ => o.elim ζ (embed2 (C.θ 3) c₀ y)) (M * val pt b) = 0 := fun b => by
    have := SpecializationSeparation.val_eval2_eq_zero pt G.mem_adjoin (mul_mem (natCast_mem _ M) (hFMemBoth b).1) (hYSpec b)
    rwa [funext hp, val_mul52 pt (natCast_mem _ M) (hFMemBoth b).1, val_natCast2] at this
  obtain ⟨k₀, _, l₀, hZetaMem, r₀⟩ := hZetaSpec k
  have hValuesMem : ∀ o : Option _, o.elim ζ (embed2 (C.θ 3) c₀ y) ∈ k₀ := Option.forall.2 ⟨hZetaMem, fun c => l₀ (hBounds2.2.2.2 c c₀)⟩
  obtain ⟨k₁, _, l₁, mk, r₁⟩ := exists_field_containing_roots k₀ hq.1 hValuesMem hYSpec
  replace r₁ : finrank ℚ k₁ ≤ d * finrank ℚ k :=
    (r₁.trans (Nat.mul_le_mul r₀ (Nat.pow_le_pow_left hq.2.1 _))).trans_eq (by rw [hd]; ring)
  have hb : ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k₁ ∧ ∀ (k' : ComplexSubfield) [NumberField k'], k₁ ≤ k' → ∀ x : k',
      x = val pt b → logHeight₁ x ≤ finrank ℚ k' * (g * (η + 1)) := fun b h => by
    have i := mul_mem (inv_mem (natCast_mem k₁ M)) (mk ⟨b, (hF b).2 h⟩)
    rw [inv_mul_cancel_left₀ hComplexMNeZero] at i
    have hMIntegralBound : IsBoundedIntegral2 M M := ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := M), fun σ => by
      rw [map_natCast, Complex.norm_natCast]; linarith [Real.add_one_le_exp M]⟩
    refine ⟨i, fun k' _ le x e => ?_⟩
    have d0 := (finrank_pos_real2 (k := k')).le
    have d1 := mul_nonneg d0 hDecay5
    have d2 := mul_nonneg d0 a.cast_nonneg
    have d3 := mul_nonneg d2 hDecay5
    have u1 := hg₁ k' (fun o => ⟨_, le (l₁ (hValuesMem o))⟩) (M * x) (finrank ℚ k' * ((a + 1) * (η + 1))) (by linarith) (Option.forall.2
      ⟨(height_bound4 _ (one_mem _) one_ne_zero (isBoundedIntegral_one.mono a.cast_nonneg) (by rwa [one_mul])).trans (by linarith),
        fun c => (hs c k' _ rfl).trans (by linarith)⟩) ((map_eq_zero _).1 ((eval2_intPolyEval_map (algebraMap k' ℂ)).symm.trans (by
          rw [map_mul, map_natCast, show algebraMap k' ℂ x = val pt b from e]; exact hYSpec ⟨b, (hF b).2 h⟩)))
    have hMCastBound := height_bound4 (M : k') (one_mem _) one_ne_zero (isBoundedIntegral_one.mono M.cast_nonneg) (by simpa using hMIntegralBound)
    have u4 := logHeight_div_le_add (M * x) M
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 M0.ne')] at u4
    rw [hg]; push_cast
    linarith [mul_nonneg d1 M.cast_nonneg]
  obtain ⟨f, hf⟩ : ∃ f : Ψ → k₁, ∀ ψ, (f ψ : ℂ) = val pt ψ := ⟨fun ψ => ⟨_, (hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).1⟩, fun _ => rfl⟩
  have hFNeZero : ∀ ψ, f ψ ≠ 0 := fun ψ e => h0 ψ ψ.2 ((hf ψ).symm.trans (congrArg Subtype.val e))
  have hCardDegreeEstimate := cellsFromWires (n := Ψ.card) (d := d * g) hDecay5 BinaryPolynomial2 (A := hAInvariant _ _ P) rfl
  have hAPos6 : 0 < hAInvariant Ψ.card (d * g) P := Nat.succ_pos _
  generalize hAInvariant Ψ.card (d * g) P = A at hc hCardDegreeEstimate hAPos6
  have hPowDegreeEstimate := cellsFromWires (n := A ^ Ψ.card) (d := d * A * g) hDecay5 BinaryPolynomial2 (A := hAInvariant _ _ P) rfl
  have A1 : 0 < hAInvariant (A ^ Ψ.card) (d * A * g) P := Nat.succ_pos _
  generalize hAInvariant (A ^ Ψ.card) (d * A * g) P = A' at hc hPowDegreeEstimate A1
  let ex : (Ψ → Fin A) → G.K → ℕ := fun a ψ => if h : ψ ∈ Ψ then a ⟨ψ, h⟩ else 0
  refine (SegmentOutputs.of_split_by_predicate wt (bound_of_divides_nat wt (Nat.mul_pos M0 G.pos)) (SegmentOutputs.of_split_by_predicate wt (R := fun O => ∃ ψ, eisensteinAnalyticity k₁ (f ψ) A O) (b := (η / P + 1) / 2)
    (b' := (η / P + 1) / 2) (n := B) (mono_of_imp_of_le2 ((wt k).1 Ψ Finset.univ (fun ψ => eisensteinAnalyticity k₁ (f ψ) A) (fun _ => d * (g * (η + 1)) / A) _
      (fun ψ _ => hundred_le_lam wt (l₀.trans l₁) r₁ hAPos6 (hFNeZero ψ) ((hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).2 k₁ le_rfl _ (hf ψ)))
      fun O _ h => h.imp fun ψ b => ⟨Finset.mem_univ ψ, b⟩) (fun _ => id) (by simpa [mul_assoc] using hCardDegreeEstimate))
    ((SegmentOutputs.of_finite_cover3 wt (ι := Ψ → Fin A) (n := 1) (b := (d * A : ℕ) * (g * (η + 1)) / A' + 0)
      (fun a => IsGoodPrime (C.𝒯 3) (embed2 (C.θ 3) c₀ y) G.M Ψ (val pt) (ex a)) (by positivity) (fun O ⟨p, pp, vp⟩ ⟨⟨b, nd⟩, nb⟩ => ?_)
      fun a ne => ?_).mono (fun _ => id) (by simpa using (by omega : A ^ Ψ.card ≤ B)) (by simpa [mul_assoc] using hPowDegreeEstimate)))).mono
    (fun _ => id) le_rfl ?_
  rotate_right
  · obtain ⟨mem, isGood⟩ := hQ O b
    have wp := (valuation_comap_lt_one_iff (algebraMap k₁ ℂ) O (p : k₁)).2 (by simpa using vp)
    obtain ⟨π, -, pivotElem, hMax2, hValPow6⟩ := exists_uniformizer8 _ (Nat.cast_ne_zero.2 pp.ne_zero) wp
    choose j hj using fun ψ => hValPow6 (f ψ) (by
      have := (O.valuation_le_one_iff _).2 (mem_integral_hull_iff.1 (mem_integral_hull_iff_integral.2 ⟨q, hq.1, hYSpec ⟨ψ, (hF _).2 (.inl (Finset.mem_insert_of_mem ψ.2))⟩⟩) O
        (Option.forall.2 ⟨Siegel2.ValuationGaloisDescent.integers_mem_valuationSubring O z.1, mem⟩))
      rwa [map_mul, SpecializationSeparation.isUnit_of_dvd2 (dvd_mul_right _ _) (scaleParameter nd), one_mul, O.valuation_le_one_iff, ← hf] at this) (hFNeZero ψ)
    refine ⟨fun ψ => ⟨j ψ, not_le.1 fun c => nb ⟨ψ, mem_of_comap_valuation_le pivotElem ((hj ψ).trans_le (pow_le_pow_right_of_le_one' pivotElem.le c))⟩⟩,
      π, SpecializationSeparation.isUnit_of_dvd2 (dvd_mul_left _ _) (scaleParameter nd), (valuation_comap_lt_one_iff _ O π).1 pivotElem, mem, fun T h => (comap_valuation_le_iff14 _ O
        ⟨_, prod_mem fun c _ => l₁ (l₀ (hBounds2.2.2.2 c c₀))⟩ π).1 (hMax2 _ ((valuation_comap_lt_one_iff _ O _).2 (isGood T h))), fun ψ h => ?_⟩
    have := hj ⟨ψ, h⟩
    rw [← map_pow, Siegel2.ValuationGaloisDescent.comap_valuation_eq_iff2, map_pow, map_pow] at this
    simp only [ex, dif_pos h]
    exact (congrArg _ (hf ⟨ψ, h⟩).symm).trans this
  · obtain ⟨t, hTower⟩ := tow (ex a)
    have := hc₁ t hTower.2.1
    exact (hClosed4 t _ hTower y k k₁ η _ pt g _ A A' B hBounds2.1 hDecay5 (l₀.trans l₁) n0 hp (fun ψ h => ⟨h0 ψ h, by simp only [ex, dif_pos h]; exact (a _).2⟩)
      hb ((Nat.mul_le_mul_right A r₁).trans_eq (mul_right_comm _ _ _)) A1 (by omega) ne fun _ => id).mono (fun _ h => h.mono hDecay5 le_rfl (by omega)) le_rfl le_rfl
  · have : ((M * G.M + 1 : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    rw [Nat.cast_succ] at this
    linarith
end

theorem _root_.MixedShimura3.R.other_prime_family (noether_normalization2 : PrimeAvoidanceFiniteness) (eqn : ThetaEquations) (mono : TowerCompletionExists) : MixedShimura3.R.otherPrimeFamilyFromInputs := by
  intro wt hh loc D C ζ z m₀
  choose Ψ N e h hPos13 e0 hΨ hbStep tow h0 nz using exists_tower_data mono (κ := Option (Fin (C.r 3)))
  choose ℒ fin gen cast_val_of_dvd using fun c₀ => finite_generic_specializations noether_normalization2 z.1 none
    {s | ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ s = fun o : Option _ => o.elim ζ (embed2 (C.θ 3) c₀ x)} (by rintro _ ⟨_, _, _, rfl⟩; rfl) h h0
  have off : ∀ c₀, ∀ x ∈ D.X, C.θ 3 x c₀ ≠ 0 → IsAdapted C (embed2 (C.θ 3) c₀ x) := fun c₀ x a b =>
    ((C.base 3 three_pos dvd_rfl).1.model.ratIndicator x a).imp fun T t => ⟨t.1, Finset.prod_ne_zero_iff.2 fun c d =>
      div_ne_zero (Finset.prod_ne_zero_iff.1 t.2 c d) b⟩
  let ι := {i : Fin (C.r 3) × ControlAssignment (Option (Fin (C.r 3))) | i.2 ∈ ℒ i.1 ∧ IsAdapted C fun c => i.2.j (i.2.ξ (some c))}
  have : Finite ι := ((Set.finite_univ.prod (Set.finite_iUnion fin)).subset fun i a => ⟨trivial, Set.mem_iUnion.2 ⟨_, a.1⟩⟩).to_subtype
  choose p₀ x0 n₀ hj using fun i : ι => show ∃ p ∈ D.X, C.θ 3 p i.1.1 ≠ 0 ∧ ∀ o, i.1.2.j (i.1.2.ξ o) = o.elim ζ (embed2 (C.θ 3) i.1.1 p) by
    obtain ⟨⟨c₀, G⟩, a, b⟩ := i
    obtain ⟨𝓔, q⟩ := eqn D C ζ z c₀
    obtain ⟨g1, g2⟩ := gen c₀ G a
    obtain ⟨p, p1, p2, hPointSpec⟩ := (q _ b).1 fun f c => by
      have := congrArg G.j.toIntAlgHom (g2 f (by rintro _ ⟨x, d, d', rfl⟩; exact (q _ (off _ x d d')).2 ⟨x, d, d', rfl⟩ f c))
      rw [map_zero, MvPolynomial.comp_aeval_apply] at this
      rw [← this]
      exact congrArg (aeval · f) (funext fun o => by cases o; exacts [g1.symm, rfl])
    exact ⟨p, p1, p2, Option.forall.2 ⟨g1, fun c => (congrFun hPointSpec c).symm⟩⟩
  obtain ⟨m, hm⟩ := Finite.bddAbove_range fun i : ι => Fintype.card (RefinementWitness (C.r 3) (↥(insert 0 (Ψ i.1.2)) ⊕ Fin i.1.2.n))
  choose cc hcc using fun i : ι => main_theorem4 (m := m) (m₀ := m₀) loc wt z i.1.2 (hPos13 _) (e0 _) (hΨ _) (hbStep _) (x0 i) (n₀ i) (hj i)
    (Function.Embedding.nonempty_of_card_le ((hm ⟨i, rfl⟩).trans_eq (Fintype.card_fin m).symm)).some (tow _)
  obtain ⟨c, hc⟩ := Finite.bddAbove_range cc
  obtain ⟨d, hd⟩ := (Siegel2.uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness.const (C.r 3 + 1)).mul (((Siegel2.uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness.const (C.r 3 + 1)).mul .id2).pow c)
  refine ⟨m, d + c, fun y y' k _ ξ P hP2 _ BinaryPolynomial2 => ?_⟩
  have hBounds2 := hP2.1
  have hs := fun c₀ c => heights_bounded_conj_theta hh hP2 c₀ c (.refl ℂ)
  replace hd := (hd P BinaryPolynomial2).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  beta_reduce at hd
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  have hDecay5 := ht_nonneg13 ξ
  generalize ht ξ = η at hs hDecay5 ⊢
  have PP : P ≤ (C.r 3 + 1) * P := Nat.le_mul_of_pos_left P (Nat.succ_pos _)
  rw [add_mul _ 1 (_ ^ c), one_mul] at hd
  suffices key : SegmentOutputs k (approxClosure C ζ m₀ m (d + c) B η k y) B (η / P + B) (errorSubspace C y) from
    let ⟨F, f1, f2, hCombined3⟩ := key; ⟨F, f1, mono_of_imp_of_le2 f2 (fun O b => ⟨b.1.2 nofun, b.2.2⟩) le_rfl, hCombined3⟩
  refine (SegmentOutputs.of_finite_cover3 wt (W := approxClosure C ζ m₀ m (d + c) B η k y) (n := ((C.r 3 + 1) * P) ^ c)
    (b := η / ((C.r 3 + 1) * P : ℕ) + (((C.r 3 + 1) * P) ^ c : ℕ)) (fun c₀ O => C.θ 3 y c₀ ≠ 0 ∧
      (∀ c, embed2 (C.θ 3) c₀ y c ∈ O) ∧ ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, embed2 (C.θ 3) c₀ y c) < 1)
    (by positivity) (fun O _ ⟨c₀, a1, a2, a3⟩ => ⟨c₀, a2, a1, a3⟩) fun c₀ ⟨_, n0, _⟩ => ?_).mono (fun _ => id)
    (by rw [Fintype.card_fin]; omega) ?_
  · obtain ⟨G, a1, a2, pt, a3⟩ := cast_val_of_dvd c₀ _ ⟨y, hBounds2.1, n0, rfl⟩
    have o : IsAdapted C fun c => G.j (G.ξ (some c)) := (off c₀ y hBounds2.1 n0).imp fun T t => ⟨t.1, Finset.prod_ne_zero_iff.2 fun c d =>
      (map_ne_zero G.j).2 fun q => Finset.prod_ne_zero_iff.1 t.2 c d ((a3 (some c)).symm.trans (by rw [q, val_zero2]))⟩
    have l := hc ⟨⟨(c₀, G), a1, o⟩, rfl⟩
    have l' := Nat.pow_le_pow_right (show 0 < (C.r 3 + 1) * P by omega) l
    exact (hcc ⟨(c₀, G), a1, o⟩ y k η _ _ pt hBounds2 hDecay5 (hs c₀) (BinaryPolynomial2.trans PP) n0 a3
      (nz G pt (by rwa [funext a3])) fun p b => b.2).mono (fun _ h => h.mono hDecay5 (by omega) (by omega)) l'
      (add_le_add le_rfl (Nat.cast_le.2 l'))
  · have a : ((C.r 3 * ((C.r 3 + 1) * P) ^ c : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
    rw [Fintype.card_fin, mul_add, ← Nat.cast_mul]
    refine add_le_add ?_ a
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) P0]
    push_cast
    nlinarith [mul_nonneg hDecay5 P0.le]

end PureShimura2.H.U.mappedPoly
