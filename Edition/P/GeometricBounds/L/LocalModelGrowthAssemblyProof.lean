/- Reading edition
Combines filtration base change, valuation domination and divisibility estimates, and
uniqueness of logarithmic growth exponents to assemble the local model growth theorem from
its component hypotheses.
-/

import P.GeometricBounds.L.LaurentSeriesScalarIdentities
import P.GeometricBounds.L.LocalModelGrowthWiring

noncomputable section

namespace ArithmeticCore.MilnorWood2.Genus2.LocalModelGrowth

open LaurentFiltrations (CellDecomposition)
open RootMonodromy (monicPolynomialRootFacts puiseuxRootParametrization)
open LaurentFiltrations (CellDecomposition)
open RootMonodromy (monicPolynomialRootFacts puiseuxRootParametrization)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace assembly_from_geometric_estimates

section Maps

variable {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ}

theorem map_mul' (ρ : R →+* R') (x y : R⸨X⸩) : (x * y).map ρ = x.map ρ * y.map ρ :=
  HahnSeries.map_mul (ρ : R →ₙ+* R')

theorem map_mem_span_of_mem_span (C : SaturatedFiltration R g) (ρ : R →+* R') {y : R⸨X⸩}
    (hy : y ∈ Submodule.span R (Set.range C.f)) :
    y.map ρ ∈ Submodule.span R' (Set.range (C.map ρ).f) := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact Submodule.subset_span ⟨j, rfl⟩
  | zero =>
    have h : (0 : R⸨X⸩).map ρ = 0 := by ext n; simp
    rw [h]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have h : (x + y).map ρ = x.map ρ + y.map ρ := by ext n; simp
    rw [h]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have h : (a • x).map ρ = ρ a • x.map ρ := by ext n; simp
    rw [h]; exact Submodule.smul_mem _ _ hx

theorem is_standard_map2 {C : SaturatedFiltration R g} (hC : C.IsStandard) (ρ : R →+* R') : (C.map ρ).IsStandard where
  card := hC.card
  range := hC.range
  one := by
    show (C.f 0).map ρ = 1
    rw [hC.one]; ext n
    show ρ ((1 : R⸨X⸩).coeff n) = _
    rw [HahnSeries.coeff_one, HahnSeries.coeff_one]
    split_ifs <;> simp
  zero j hj := by
    show (C.f j).map ρ = 0
    rw [hC.zero j hj]; ext n; simp
  coeffSingle j hj i hi := by
    show ρ ((C.f j).coeff _) = _
    rw [hC.coeffSingle j hj i hi]; split_ifs <;> simp
  mul i j := by
    show (C.f i).map ρ * (C.f j).map ρ ∈ _
    rw [← map_mul']
    exact map_mem_span_of_mem_span C ρ (hC.mul i j)

theorem is_form_map2 {S₀ : Finset ℕ} {C : SaturatedFiltration R g} (hC : C.IsForm2 S₀) (ρ : R →+* R') :
    (C.map ρ).IsForm2 S₀ := by
  refine ⟨is_standard_map2 hC.1 ρ, ?_, ⟨?_, ?_⟩, hC.2.2.2⟩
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

theorem is_unit_small {K : Type} [Field K] [CharZero K] (g : ℕ) : IsUnit (small g : K) :=
  isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

section Values

variable {K : Type} [Field K] (O : ValuationSubring K) (s : Kˣ)

theorem valuation_unit_zpow (n : ℤ) : O.valuation ((s ^ n : Kˣ) : K) = O.valuation (s : K) ^ n := by
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀]

theorem valuation_unit_pos2 : 0 < O.valuation (s : K) :=
  zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 s.ne_zero)

variable {O s}

theorem valuation_zpow_le_iff2 (hs : O.valuation (s : K) < 1) (a b : ℤ) :
    O.valuation (s : K) ^ a ≤ O.valuation (s : K) ^ b ↔ b ≤ a :=
  zpow_le_zpow_iff_right_of_lt_one₀ (valuation_unit_pos2 O s) hs

theorem eq_of_valuation_zpow_eq (hs : O.valuation (s : K) < 1) {a b : ℤ}
    (h : O.valuation (s : K) ^ a = O.valuation (s : K) ^ b) : a = b :=
  le_antisymm ((valuation_zpow_le_iff2 hs b a).1 h.ge) ((valuation_zpow_le_iff2 hs a b).1 h.le)

theorem exponent_le_of_valuation_domination2 (hs : O.valuation (s : K) < 1) {ι ι' : Type} {a : ι → K} {b : ι' → K}
    {n n' : ℤ} (ha : AttainsValuationPower O s a n) (hb : AttainsValuationPower O s b n')
    (h : ∀ l, ∃ l', O.valuation (a l) ≤ O.valuation (b l')) : n' ≤ n := by
  obtain ⟨l, hl⟩ := ha.2
  obtain ⟨l', hl'⟩ := h l
  have h1 := (hl.symm.le.trans hl').trans (hb.1 l')
  rw [valuation_unit_zpow, valuation_unit_zpow] at h1
  exact (valuation_zpow_le_iff2 hs n n').1 h1

theorem scaled_valuation_domination_iff (hs : O.valuation (s : K) < 1) {ι₀ ι₁ : Type} {a₀ : ι₀ → K} {a₁ : ι₁ → K}
    {n₀ n₁ : ℤ} (h₀ : AttainsValuationPower O s a₀ n₀) (h₁ : AttainsValuationPower O s a₁ n₁) (j : ℤ) (m : ℕ) :
    (∀ l', ∃ l, O.valuation (((s ^ j : Kˣ) : K) ^ m * a₁ l') ≤ O.valuation (a₀ l)) ↔
      n₀ ≤ j * m + n₁ := by
  have hValPow : ∀ x, O.valuation (((s ^ j : Kˣ) : K) ^ m * x) =
      O.valuation (s : K) ^ (j * m) * O.valuation x := by
    intro x
    rw [map_mul, map_pow, valuation_unit_zpow, ← zpow_natCast, ← zpow_mul]
  rw [← valuation_zpow_le_iff2 hs (j * m + n₁) n₀, zpow_add₀ (valuation_unit_pos2 O s).ne']
  constructor
  · intro h
    obtain ⟨l', hl'⟩ := h₁.2
    obtain ⟨l, hl⟩ := h l'
    rw [hValPow, hl', valuation_unit_zpow] at hl
    exact hl.trans ((h₀.1 l).trans_eq (valuation_unit_zpow O s n₀))
  · intro h l'
    obtain ⟨l, hl⟩ := h₀.2
    refine ⟨l, ?_⟩
    rw [hValPow, hl, valuation_unit_zpow]
    refine le_trans ?_ h
    have h2 := h₁.1 l'
    rw [valuation_unit_zpow] at h2
    exact mul_le_mul_right h2 _

theorem dvd_exponent_of_comp (hs : O.valuation (s : K) < 1) {τ : K →+* K} {M : ℕ}
    (hτ : ∀ a, O.valuation (τ a) = O.valuation a ^ M)
    (hd : ∀ a ≠ (0 : K), ∃ n : ℤ, O.valuation a = O.valuation ((s ^ n : Kˣ) : K))
    {ι : Type} {b : ι → K} {n : ℤ} (h : AttainsValuationPower O s (τ ∘ b) n) : (M : ℤ) ∣ n := by
  obtain ⟨l, hl⟩ := h.2
  simp only [Function.comp_apply] at hl
  have hb : b l ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_zero, valuation_unit_zpow] at hl
    exact (zpow_ne_zero n (valuation_unit_pos2 O s).ne') hl.symm
  obtain ⟨k, hk⟩ := hd (b l) hb
  rw [hτ, hk, valuation_unit_zpow, valuation_unit_zpow, ← zpow_natCast, ← zpow_mul] at hl
  exact ⟨k, by rw [← eq_of_valuation_zpow_eq hs hl]; ring⟩

theorem exists_valuation_eq_zpow_pow {τ : K →+* K} {m q : ℕ} (hτ : ∀ a, O.valuation (τ a) = O.valuation a ^ (m * q))
    (hd : ∀ a ≠ (0 : K), ∃ n : ℤ, O.valuation a = O.valuation ((s ^ n : Kˣ) : K))
    (c : K) (hc : τ c ≠ 0) :
    ∃ n : ℤ, O.valuation (τ c) = O.valuation ((s ^ n : Kˣ) : K) ^ q := by
  have hc' : c ≠ 0 := by
    rintro rfl
    exact hc (map_zero τ)
  obtain ⟨k, hk⟩ := hd c hc'
  refine ⟨k * m, ?_⟩
  rw [hτ, hk, valuation_unit_zpow, valuation_unit_zpow, zpow_mul, zpow_natCast, ← pow_mul]

end Values

section FieldScaling

variable {X : Type} {σ : ℂ → X} {φ φ' : X → ℝ} {a b : ℝ}

theorem sub6 (h : HasLogGrowth σ φ a) (h' : HasLogGrowth σ φ' b) :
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

theorem smul3 (k : ℝ) (h : HasLogGrowth σ φ a) : HasLogGrowth σ (k • φ) (k * a) := by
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

theorem unique7 (h : HasLogGrowth σ φ a) (h' : HasLogGrowth σ φ b) : a = b := by
  by_contra hab
  obtain ⟨c, hc⟩ := sub6 h h'
  have hd : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  obtain ⟨s, hs1, hsBound⟩ := (hc.and (eventually_log_norm_sq_lt (-((|c| + 1) / |a - b|)))).exists
  simp only [Pi.sub_apply, sub_self, zero_sub, abs_neg, abs_mul] at hs1
  have hq : 0 < (|c| + 1) / |a - b| := div_pos (by positivity) hd
  have hneg : Real.log (‖s‖ ^ 2) < 0 := by linarith
  rw [abs_of_neg hneg] at hs1
  have h3 : (|c| + 1) / |a - b| * |a - b| = |c| + 1 := div_mul_cancel₀ _ hd.ne'
  nlinarith [le_abs_self c]

end FieldScaling

end assembly_from_geometric_estimates

open assembly_from_geometric_estimates

theorem assembly_from_geometric_estimates : AssemblyFromGeometricEstimates := by
  intro hCSpec hGIneq hGE hGEstimate hWIntegral hRealization hSplit hRatCase hSize hIteratedEstimate hGrowth g S₀ Q co cell hg hD R _ _ _
    C len m n w X _ U ρ hC hm hR hU hRange31 σ hσ
  obtain ⟨G⟩ := hGE
  obtain ⟨scale, hs1, hdisc, hHeightPow, hMeromorphic⟩ := hGEstimate G
  obtain ⟨forgetPlace, hForgetSpec⟩ := hMeromorphic R (ρ ∘ σ) fun a => ((hCSpec n X U hU).1 σ hσ).1 _ (hRange31 a)
  have hMulPos : 0 < m * small g := Nat.mul_pos hm (Nat.pos_of_ne_zero (Nat.factorial_ne_zero _))
  obtain ⟨rateMap, hτ1, hTauSpec⟩ := hHeightPow (m * small g) hMulPos
  have hMapGood : (C.map forgetPlace).IsStandard := is_standard_map2 hC.1 forgetPlace
  obtain ⟨thetaScale, hNBound, hTauNeZero, r, C', hTauNonneg, hEstimateAux⟩ := (hSplit g hg).2 G (C.map forgetPlace) hMapGood
  set ρ' : R →+* G.K := rateMap.comp (hTauNeZero.comp forgetPlace) with hRhoBound2
  have hN : 0 < m * small g * thetaScale := Nat.mul_pos hMulPos hNBound
  have hScaledRel : G.UsesStepsOf (ρ ∘ σ) (m * small g * thetaScale) ρ' := by
    intro a
    show G.ι (rateMap (hTauNeZero (forgetPlace a))) = _
    rw [hτ1 _ _ (hTauNonneg _ _ (hForgetSpec a))]
    congr 1
    funext s
    simp only [Function.comp, pow_one, ← pow_mul]
  have hMapRestrict : (C.map ρ').IsForm2 S₀ := is_form_map2 hC ρ'
  obtain ⟨hPAux, hPairingNeZero, hIndepAux⟩ := hR G.K ρ'
  have hSpecialization : Q.IsPoint2 ((C.map ρ').coordValue3 co) := hPAux
  have hSl : (C.map ρ').IsCompleteSectionFamily fun a => (C' a).map rateMap :=
    (hSplit g hg).1 G.K G.K (Fin r) rateMap ((C.map forgetPlace).map hTauNeZero) C' (is_unit_small g)
      (is_standard_map2 hMapGood hTauNeZero) hEstimateAux
  obtain ⟨ratWitness, -, -, -⟩ := hRatCase g S₀ Q co cell hg hD G.K r (C.map ρ') _ hMapRestrict hSpecialization hSl
  obtain ⟨e, heSpec, hS1, hS2⟩ := hSize g S₀ Q co cell hg hD G.K r (C.map ρ') _ hMapRestrict hSpecialization hSl
    G.O G.s hs1 fun a j w' h => exists_valuation_eq_zpow_pow hTauSpec hdisc ((C' a).c j w') h
  obtain ⟨n0, hn0Lower, hn0Upper⟩ := hWIntegral G R X ρ σ _ len ρ' (w 0) hN hScaledRel (hPairingNeZero 0)
  obtain ⟨n1, hn1Lower, hn1Upper⟩ := hWIntegral G R X ρ σ _ len ρ' (w 1) hN hScaledRel (hPairingNeZero 1)
  obtain ⟨n2, hL2, hn2Upper⟩ := hWIntegral G R X ρ σ _ len ρ' (w 2) hN hScaledRel (hPairingNeZero 2)
  obtain ⟨n3, hL3, hn3Upper⟩ := hWIntegral G R X ρ σ _ len ρ' (w 3) hN hScaledRel (hPairingNeZero 3)
  have hDvdOrder : ∀ {k : ℤ} {i : Fin 5}, AttainsValuationPower G.O G.s (ρ' ∘ w i) k → (m : ℤ) ∣ k := by
    intro k i h
    have h' := dvd_exponent_of_comp (b := fun l => hTauNeZero (forgetPlace (w i l))) hs1 hTauSpec hdisc h
    exact dvd_trans ⟨(small g : ℤ), by push_cast; ring⟩ h'
  have hValIff := ((hIndepAux G.O).2 ratWitness).1
  have key : ∀ j : ℤ, -e ≤ j ↔ n0 ≤ j * m + n1 := fun j =>
    (heSpec j).symm.trans ((hValIff _).trans (scaled_valuation_domination_iff hs1 hn0Lower hn1Lower j m))
  have hn0Le := (key (-e)).1 le_rfl
  have hNotLe : ¬ n0 ≤ (-e - 1) * m + n1 := fun h => by
    have := (key _).2 h
    omega
  obtain ⟨a0, rfl⟩ := hDvdOrder hn0Lower
  obtain ⟨a1, rfl⟩ := hDvdOrder hn1Lower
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
      ((m : ℝ)⁻¹ * (((m : ℤ) * a0 : ℤ) / ((m * small g * thetaScale : ℕ) : ℝ) -
        ((m : ℤ) * a1 : ℤ) / ((m * small g * thetaScale : ℕ) : ℝ))) :=
    smul3 _ (sub6 hn0Upper hn1Upper)
  refine ⟨?_, ?_⟩
  · obtain ⟨D, Φ, hDNe8, hPhiDef5, hPhiBound17, hPhiSpec, hPhiAux⟩ := hIteratedEstimate g S₀ Q co cell hg hD G.K r (C.map ρ') _
      hMapRestrict hSpecialization hSl G.O G.ev (G.s ^ e) scale hS1 hS2
    obtain ⟨C'', hMod, h0⟩ := hRealization G g _ e R C (ρ ∘ σ) ρ' D Φ hg hN hC.1 hScaledRel hDNe8 hPhiDef5 hPhiBound17
    refine ⟨_, e, C'', hMod, by rw [h0]; exact hPhiSpec, ?_, ?_⟩
    · convert hψ using 1
      have hd' : ((m : ℤ) * a0 : ℝ) - (m : ℤ) * a1 = -e * m := by exact_mod_cast hdiff
      rw [← sub_div]
      push_cast at hd' ⊢
      rw [hd']
      field_simp
    · intro he hLast15
      subst he
      have hGrowthNode := hPhiAux (zpow_zero _) (h0 ▸ hLast15)
      obtain ⟨l', hl'⟩ := ((hIndepAux G.O).2 ratWitness).2.1 hGrowthNode
      have h23 : n2 = n3 :=
        le_antisymm (exponent_le_of_valuation_domination2 hs1 hL3 hL2 (hIndepAux G.O).1) (exponent_le_of_valuation_domination2 hs1 hL2 hL3 fun l => ⟨l', hl' l⟩)
      have h := sub6 hn2Upper hn3Upper
      rw [h23, sub_self] at h
      exact h
  · intro hθ
    have h23 : n2 = n3 := by
      have h := unique7 (sub6 hn2Upper hn3Upper) hθ
      rw [← sub_div, div_eq_zero_iff] at h
      rcases h with h | h
      · exact_mod_cast sub_eq_zero.1 h
      · exact absurd h (Nat.cast_ne_zero.2 hN.ne')
    have hGrowthNode : Q.Good ((C.map ρ').coordValue3 co) G.O := by
      apply ((hIndepAux G.O).2 ratWitness).2.2
      obtain ⟨l', hl'⟩ := hL3.2
      exact ⟨l', fun l => (hL2.1 l).trans (le_of_eq (by rw [h23]; exact hl'.symm))⟩
    obtain ⟨D, Φ, hDNe8, hPhiDef5, hPhiBound17, hLast15⟩ := hGrowth g S₀ Q co cell hg hD G.K r (C.map ρ') _
      hMapRestrict hSpecialization hSl G.O G.ev scale hGrowthNode
    have hRelZero : (C.map ρ').EquivariantBasisChanges (D.map G.O.subtype) (G.s ^ (0 : ℤ)) Φ := by
      rw [zpow_zero]; exact hPhiBound17
    obtain ⟨C'', hMod, h0⟩ := hRealization G g _ 0 R C (ρ ∘ σ) ρ' D Φ hg hN hC.1 hScaledRel hDNe8 hPhiDef5 hRelZero
    exact ⟨_, C'', hMod, by rw [h0]; exact hLast15⟩

end ArithmeticCore.MilnorWood2.Genus2.LocalModelGrowth
