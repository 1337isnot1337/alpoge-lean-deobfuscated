/- Reading edition
Combines valuation exponent comparisons, divisibility under rescaling and uniqueness of
logarithmic growth coefficients with analytic and integral model results to derive local
model growth.
-/

import P.GeometricBounds.L.LaurentSeriesScalarIdentities
import P.GeometricBounds.L.LocalModelGrowthDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.StepBounds.LocalModelGrowth2

open Genus2.LocalModelGrowth
open Genus2.LocalModelGrowth Set Cone Genus2
open scoped LaurentSeries

open Filter Topology Metric

namespace assemble_local_model_growth

section Maps

variable {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ}

theorem coordinate_map (M : PointedFiltration R g n) (ρ : R →+* R') : (M.map ρ).coordinate9 = ρ ∘ M.coordinate9 := by
  funext p
  cases p <;> rfl

theorem is_form_map_of_standard {S₀ : Finset ℕ} {C : SaturatedFiltration R g} (hC : C.IsForm2 S₀) (ρ : R →+* R')
    (hV : (C.map ρ).IsStandard) : (C.map ρ).IsForm2 S₀ := by
  refine ⟨hV, ?_, ⟨?_, ?_⟩, hC.2.2.2⟩
  · intro j w hw
    show ρ (C.c j w) = 0
    rw [hC.2.1 j w hw, map_zero]
  · ext n
    show ρ ((C.f (2 * g)).coeff n) = _
    rw [hC.2.2.1.1, HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs <;> simp
  · intro h hh hgp
    show ρ ((C.f (C.top + 2 * g - h)).coeff (-(C.top : ℤ))) = 0
    rw [hC.2.2.1.2 h hh hgp, map_zero]

end Maps

theorem small_isUnit_field {K : Type} [Field K] [CharZero K] (g : ℕ) : IsUnit (small g : K) :=
  isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem small_isUnit_rat_algebra {R : Type} [CommRing R] [Algebra ℚ R] (g : ℕ) :
    IsUnit (small g : R) := by
  have h := (small_isUnit_field (K := ℚ) g).map (algebraMap ℚ R)
  rwa [map_natCast] at h

section Values

variable {K : Type} [Field K] (O : ValuationSubring K) (s : Kˣ)

theorem valuation_coe_zpow (n : ℤ) : O.valuation ((s ^ n : Kˣ) : K) = O.valuation (s : K) ^ n := by
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀]

theorem valuation_unit_pos : 0 < O.valuation (s : K) :=
  zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 s.ne_zero)

variable {O s}

theorem valuation_zpow_le_iff (hs : O.valuation (s : K) < 1) (a b : ℤ) :
    O.valuation (s : K) ^ a ≤ O.valuation (s : K) ^ b ↔ b ≤ a :=
  zpow_le_zpow_iff_right_of_lt_one₀ (valuation_unit_pos O s) hs

theorem valuation_zpow_exponent_unique (hs : O.valuation (s : K) < 1) {a b : ℤ}
    (h : O.valuation (s : K) ^ a = O.valuation (s : K) ^ b) : a = b :=
  le_antisymm ((valuation_zpow_le_iff hs b a).1 h.ge) ((valuation_zpow_le_iff hs a b).1 h.le)

theorem exponent_le_of_valuation_domination (hs : O.valuation (s : K) < 1) {ι ι' : Type} {a : ι → K} {b : ι' → K}
    {n n' : ℤ} (ha : AttainsValuationPower O s a n) (hb : AttainsValuationPower O s b n')
    (h : ∀ l, ∃ l', O.valuation (a l) ≤ O.valuation (b l')) : n' ≤ n := by
  obtain ⟨l, hl⟩ := ha.2
  obtain ⟨l', hl'⟩ := h l
  have h1 := (hl.symm.le.trans hl').trans (hb.1 l')
  rw [valuation_coe_zpow, valuation_coe_zpow] at h1
  exact (valuation_zpow_le_iff hs n n').1 h1

theorem encoding_iff (hs : O.valuation (s : K) < 1) {ι₀ ι₁ : Type} {a₀ : ι₀ → K} {a₁ : ι₁ → K}
    {n₀ n₁ : ℤ} (h₀ : AttainsValuationPower O s a₀ n₀) (h₁ : AttainsValuationPower O s a₁ n₁) (j : ℤ) (m : ℕ) :
    (∀ l', ∃ l, O.valuation (((s ^ j : Kˣ) : K) ^ m * a₁ l') ≤ O.valuation (a₀ l)) ↔
      n₀ ≤ j * m + n₁ := by
  have hValPow : ∀ x, O.valuation (((s ^ j : Kˣ) : K) ^ m * x) =
      O.valuation (s : K) ^ (j * m) * O.valuation x := by
    intro x
    rw [map_mul, map_pow, valuation_coe_zpow, ← zpow_natCast, ← zpow_mul]
  rw [← valuation_zpow_le_iff hs (j * m + n₁) n₀, zpow_add₀ (valuation_unit_pos O s).ne']
  constructor
  · intro h
    obtain ⟨l', hl'⟩ := h₁.2
    obtain ⟨l, hl⟩ := h l'
    rw [hValPow, hl', valuation_coe_zpow] at hl
    exact hl.trans ((h₀.1 l).trans_eq (valuation_coe_zpow O s n₀))
  · intro h l'
    obtain ⟨l, hl⟩ := h₀.2
    refine ⟨l, ?_⟩
    rw [hValPow, hl, valuation_coe_zpow]
    refine le_trans ?_ h
    have h2 := h₁.1 l'
    rw [valuation_coe_zpow] at h2
    exact mul_le_mul_right h2 _

theorem dvd_max_exponent_of_valuation_pow (hs : O.valuation (s : K) < 1) {τ : K →+* K} {M : ℕ}
    (hτ : ∀ a, O.valuation (τ a) = O.valuation a ^ M)
    (hd : ∀ a ≠ (0 : K), ∃ n : ℤ, O.valuation a = O.valuation ((s ^ n : Kˣ) : K))
    {ι : Type} {b : ι → K} {n : ℤ} (h : AttainsValuationPower O s (τ ∘ b) n) : (M : ℤ) ∣ n := by
  obtain ⟨l, hl⟩ := h.2
  simp only [Function.comp_apply] at hl
  have hb : b l ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_zero, valuation_coe_zpow] at hl
    exact (zpow_ne_zero n (valuation_unit_pos O s).ne') hl.symm
  obtain ⟨k, hk⟩ := hd (b l) hb
  rw [hτ, hk, valuation_coe_zpow, valuation_coe_zpow, ← zpow_natCast, ← zpow_mul] at hl
  exact ⟨k, by rw [← valuation_zpow_exponent_unique hs hl]; ring⟩

theorem exists_valuation_qth_power {τ : K →+* K} {m q : ℕ} (hτ : ∀ a, O.valuation (τ a) = O.valuation a ^ (m * q))
    (hd : ∀ a ≠ (0 : K), ∃ n : ℤ, O.valuation a = O.valuation ((s ^ n : Kˣ) : K))
    (c : K) (hc : τ c ≠ 0) :
    ∃ n : ℤ, O.valuation (τ c) = O.valuation ((s ^ n : Kˣ) : K) ^ q := by
  have hc' : c ≠ 0 := by
    rintro rfl
    exact hc (map_zero τ)
  obtain ⟨k, hk⟩ := hd c hc'
  refine ⟨k * m, ?_⟩
  rw [hτ, hk, valuation_coe_zpow, valuation_coe_zpow, zpow_mul, zpow_natCast, ← pow_mul]

end Values

section FieldScaling

variable {X : Type} {σ : ℂ → X} {φ φ' : X → ℝ} {a b : ℝ}

theorem log_order_sub (h : HasLogGrowth σ φ a) (h' : HasLogGrowth σ φ' b) :
    HasLogGrowth σ (φ - φ') (a - b) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with s h1 h2
  have e : (φ - φ') (σ s) - (a - b) * Real.log (‖s‖ ^ 2) =
      (φ (σ s) - a * Real.log (‖s‖ ^ 2)) - (φ' (σ s) - b * Real.log (‖s‖ ^ 2)) := by
    simp only [Pi.sub_apply]; ring
  rw [e]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

theorem log_order_smul (k : ℝ) (h : HasLogGrowth σ φ a) : HasLogGrowth σ (k • φ) (k * a) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨|k| * c, ?_⟩
  filter_upwards [hc] with s h1
  have e : (k • φ) (σ s) - k * a * Real.log (‖s‖ ^ 2) =
      k * (φ (σ s) - a * Real.log (‖s‖ ^ 2)) := by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg k)

theorem eventually_log_norm_sq_lt (B : ℝ) : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Real.log (‖s‖ ^ 2) < B := by
  have hr : 0 < min 1 (Real.exp B) := lt_min one_pos (Real.exp_pos B)
  have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ ball (0 : ℂ) (min 1 (Real.exp B)) :=
    nhdsWithin_le_nhds (ball_mem_nhds 0 hr)
  filter_upwards [h1, self_mem_nhdsWithin] with s hs hs0
  rw [mem_ball, dist_zero_right] at hs
  have hpos : 0 < ‖s‖ := norm_pos_iff.2 (by simpa using hs0)
  have hsLtOne : ‖s‖ < 1 := hs.trans_le (min_le_left _ _)
  have hsLtExpB : ‖s‖ < Real.exp B := hs.trans_le (min_le_right _ _)
  rw [Real.log_lt_iff_lt_exp (by positivity)]
  nlinarith

theorem log_order_unique (h : HasLogGrowth σ φ a) (h' : HasLogGrowth σ φ b) : a = b := by
  by_contra hab
  obtain ⟨c, hc⟩ := log_order_sub h h'
  have hd : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  obtain ⟨s, hs1, hsBound⟩ := (hc.and (eventually_log_norm_sq_lt (-((|c| + 1) / |a - b|)))).exists
  simp only [Pi.sub_apply, sub_self, zero_sub, abs_neg, abs_mul] at hs1
  have hq : 0 < (|c| + 1) / |a - b| := div_pos (by positivity) hd
  have hneg : Real.log (‖s‖ ^ 2) < 0 := by linarith
  rw [abs_of_neg hneg] at hs1
  have h3 : (|c| + 1) / |a - b| * |a - b| = |c| + 1 := div_mul_cancel₀ _ hd.ne'
  nlinarith [le_abs_self c]

end FieldScaling

end assemble_local_model_growth

open assemble_local_model_growth

theorem assemble_local_model_growth : LocalModelGrowthAssembly := by
  intro hG hGM hMLe hLAux hLogLeS hLocAux hMAux g n S₀ Q co cell hg hD R _ _ _ M len m k w X _ U ρ hM hm hR
    hU hMemU15 σ hσ
  obtain ⟨G⟩ := hG.nonempty_data
  obtain ⟨hSpec, hs1, hdisc, hHeight, hMeromorphic⟩ := hG.exists_setup G
  obtain ⟨forgetParams, hForget⟩ := hMeromorphic R (ρ ∘ σ) fun a => ((hG.hDiscCompat k X U hU).1 σ hσ).1 _ (hMemU15 a)
  have hMulPos : 0 < m * small g := Nat.mul_pos hm (Nat.pos_of_ne_zero (Nat.factorial_ne_zero _))
  obtain ⟨rateMap, hτ1, hTauSpec⟩ := hHeight (m * small g) hMulPos
  have hMapProp2 : (M.map forgetParams).IsStandard :=
    (hMLe g n R G.K Unit forgetParams M hg (small_isUnit_rat_algebra g) hM.2).1
  obtain ⟨thetaBounds, hNBound, tauMap, r, C', hTauNonneg, hEstimate⟩ := (hG.filtration_spec g hg).2 G (M.map forgetParams).toSaturatedFiltration hMapProp2.1
  have hMapTau : ((M.map forgetParams).map tauMap).IsStandard :=
    (hMLe g n G.K G.K Unit tauMap (M.map forgetParams) hg (small_isUnit_field g) hMapProp2).1
  obtain ⟨p, hp⟩ := hG.hMarked5.1 G.K (Fin r) g n ((M.map forgetParams).map tauMap) C' hg (small_isUnit_field g)
    hMapTau hEstimate
  set ρ' : R →+* G.K := rateMap.comp (tauMap.comp forgetParams) with hRhoBound2
  have hN : 0 < m * small g * thetaBounds := Nat.mul_pos hMulPos hNBound
  have hScaledRel : G.UsesStepsOf (ρ ∘ σ) (m * small g * thetaBounds) ρ' := by
    intro a
    show G.ι (rateMap (tauMap (forgetParams a))) = _
    rw [hτ1 _ _ (hTauNonneg _ _ (hForget a))]
    congr 1
    funext s
    simp only [Function.comp, pow_one, ← pow_mul]
  have hMappedMatrix := hMLe g n G.K G.K (Fin r) rateMap ((M.map forgetParams).map tauMap) hg (small_isUnit_field g) hMapTau
  have hV' : (M.map ρ').IsStandard := hMappedMatrix.1
  have hMapProp : (M.map ρ').IsCompleteSectionFamily fun a => (⟨C' a, p a⟩ : PointedFiltration G.K g n).map rateMap := hMappedMatrix.2.2 _ hp
  have hMapS : (M.map ρ').IsForm2 S₀ := ⟨is_form_map_of_standard hM.1 ρ' hV'.1, hV'⟩
  have hx : (M.map ρ').coordinate9 ∘ co = ρ' ∘ (M.coordinate9 ∘ co) := by
    rw [coordinate_map]; rfl
  obtain ⟨hPIn, hPairing, hRest⟩ := hR G.K ρ'
  have hSpecialization : Q.IsPoint2 ((M.map ρ').coordinate9 ∘ co) := by rw [hx]; exact hPIn
  obtain ⟨hBound, -, -, -⟩ := hLAux g n S₀ Q co cell hg hD G.K r (M.map ρ') _ hMapS hSpecialization hMapProp
  rw [hx] at hBound
  obtain ⟨e, hS, hS1, hS2⟩ := hLogLeS g n S₀ Q co cell hg hD G.K r (M.map ρ') _ hMapS hSpecialization hMapProp
    G.O G.s hs1 fun a q h => by
      simp only [coordinate_map, Function.comp_apply] at h ⊢
      exact exists_valuation_qth_power hTauSpec hdisc _ h
  rw [hx] at hS
  obtain ⟨n0, hL0, hL0Spec⟩ := hG.exists_step G R X ρ σ _ len ρ' (w 0) hN hScaledRel (hPairing 0)
  obtain ⟨n1, hL1, hL1Spec⟩ := hG.exists_step G R X ρ σ _ len ρ' (w 1) hN hScaledRel (hPairing 1)
  obtain ⟨hL2Bound, hL2, hL2Spec⟩ := hG.exists_step G R X ρ σ _ len ρ' (w 2) hN hScaledRel (hPairing 2)
  obtain ⟨hL3, hL3Bound, hL3Spec⟩ := hG.exists_step G R X ρ σ _ len ρ' (w 3) hN hScaledRel (hPairing 3)
  have hDvdOrder : ∀ {k : ℤ} {i : Fin 5}, AttainsValuationPower G.O G.s (ρ' ∘ w i) k → (m : ℤ) ∣ k := by
    intro k i h
    have h' := dvd_max_exponent_of_valuation_pow (b := fun l => tauMap (forgetParams (w i l))) hs1 hTauSpec hdisc h
    exact dvd_trans ⟨(small g : ℤ), by push_cast; ring⟩ h'
  have hValIff := ((hRest G.O).2 hBound).1
  have key : ∀ j : ℤ, -e ≤ j ↔ n0 ≤ j * m + n1 := fun j =>
    (hS j).symm.trans ((hValIff _).trans (encoding_iff hs1 hL0 hL1 j m))
  have hn0Le := (key (-e)).1 le_rfl
  have hNotLe : ¬ n0 ≤ (-e - 1) * m + n1 := fun h => by
    have := (key _).2 h
    omega
  obtain ⟨a0, rfl⟩ := hDvdOrder hL0
  obtain ⟨a1, rfl⟩ := hDvdOrder hL1
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have t1 : a0 - a1 + e ≤ 0 := by
    by_contra hc
    have : (m : ℤ) * 1 ≤ m * (a0 - a1 + e) := mul_le_mul_of_nonneg_left (by omega) hm'.le
    nlinarith
  have t2 : 0 ≤ a0 - a1 + e := by
    by_contra hc
    have : (m : ℤ) * (a0 - a1 + e + 1) ≤ m * 0 := mul_le_mul_of_nonneg_left (by omega) hm'.le
    apply hNotLe
    nlinarith
  have hdiff : (m : ℤ) * a0 - m * a1 = -e * m := by
    have : a0 - a1 = -e := by omega
    linear_combination (m : ℤ) * this
  have hψ : HasLogGrowth σ ((m : ℝ)⁻¹ • (lossWeight ρ (w 0) - lossWeight ρ (w 1)))
      ((m : ℝ)⁻¹ * (((m : ℤ) * a0 : ℤ) / ((m * small g * thetaBounds : ℕ) : ℝ) -
        ((m : ℤ) * a1 : ℤ) / ((m * small g * thetaBounds : ℕ) : ℝ))) :=
    log_order_smul _ (log_order_sub hL0Spec hL1Spec)
  refine ⟨?_, ?_⟩
  · obtain ⟨D, Φ, hDPos17, hDegPos19, hDegBound43, hFrame, hFrameSpec⟩ := hLocAux g n S₀ Q co cell hg hD G.K r (M.map ρ') _
      hMapS hSpecialization hMapProp G.O G.ev (G.s ^ e) hSpec hS1 hS2
    obtain ⟨M', hMod, h0⟩ := hGM G g n _ e R M (ρ ∘ σ) ρ' D Φ hg hN hM.2 hScaledRel hDPos17 hDegPos19 hDegBound43
    refine ⟨_, e, M', hMod, by rw [h0]; exact hFrame, ?_, ?_⟩
    · convert hψ using 1
      have hd' : ((m : ℤ) * a0 : ℝ) - (m : ℤ) * a1 = -e * m := by exact_mod_cast hdiff
      rw [← sub_div]
      push_cast at hd' ⊢
      rw [hd']
      field_simp
    · intro he hValEq51
      subst he
      have hGrowth60 := hFrameSpec (zpow_zero _) (h0 ▸ hValEq51)
      rw [hx] at hGrowth60
      obtain ⟨l', hl'⟩ := ((hRest G.O).2 hBound).2.1 hGrowth60
      have h23 : hL2Bound = hL3 :=
        le_antisymm (exponent_le_of_valuation_domination hs1 hL3Bound hL2 (hRest G.O).1) (exponent_le_of_valuation_domination hs1 hL2 hL3Bound fun l => ⟨l', hl' l⟩)
      have h := log_order_sub hL2Spec hL3Spec
      rw [h23, sub_self] at h
      exact h
  · intro hθ
    have h23 : hL2Bound = hL3 := by
      have h := log_order_unique (log_order_sub hL2Spec hL3Spec) hθ
      rw [← sub_div, div_eq_zero_iff] at h
      rcases h with h | h
      · exact_mod_cast sub_eq_zero.1 h
      · exact absurd h (Nat.cast_ne_zero.2 hN.ne')
    have hGrowth60 : Q.Good ((M.map ρ').coordinate9 ∘ co) G.O := by
      rw [hx]
      apply ((hRest G.O).2 hBound).2.2
      obtain ⟨l', hl'⟩ := hL3Bound.2
      exact ⟨l', fun l => (hL2.1 l).trans (le_of_eq (by rw [h23]; exact hl'.symm))⟩
    obtain ⟨D, Φ, hDPos17, hDegPos19, hDegBound43, hValEq51⟩ := hMAux g n S₀ Q co cell hg hD G.K r (M.map ρ') _
      hMapS hSpecialization hMapProp G.O G.ev hSpec hGrowth60
    have hDPhi : (M.map ρ').EquivariantBasisChanges (D.map G.O.subtype) (G.s ^ (0 : ℤ)) Φ := by
      rw [zpow_zero]; exact hDegBound43
    obtain ⟨M', hMod, h0⟩ := hGM G g n _ 0 R M (ρ ∘ σ) ρ' D Φ hg hN hM.2 hScaledRel hDPos17 hDegPos19 hDPhi
    exact ⟨_, M', hMod, by rw [h0]; exact hValEq51⟩

end ArithmeticCore.MilnorWood2.StepBounds.LocalModelGrowth2
