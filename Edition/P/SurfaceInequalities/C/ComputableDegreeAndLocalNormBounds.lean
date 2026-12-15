/- Reading edition
Extracts computable natural majorants from controlled real constants and combines
reduction estimates to derive admissible bounds, degree differences, and local logarithmic
norm bounds.
-/

import P.SurfaceInequalities.B.BmyEffectiveInputStatements
import P.SurfaceInequalities.S.SzpiroAndShafarevichAssembly
import P.SurfaceInequalities.H.HeightBoundTransfers

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ComputableCurveBounds
open CategoryTheory Module NumberField IsDedekindDomain SmoothCurveData Vojta

theorem comp₂ {f : ℕ × ℕ → ℝ} (h : ShiftChainCondition f) : ∃ A : ℕ × ℕ → ℕ, Computable A ∧ ∀ p, f p ≤ A p :=
  let ⟨B, c, _, b⟩ := h
  ⟨fun p => B (p.1 + p.2), c.comp (Primrec.nat_add.to_comp.comp Computable.fst Computable.snd),
    fun p => (le_abs_self _).trans (sz_le_iff_abs_le.1 (b p))⟩

theorem shift_chain_first_error_bound_inv_succ {α : Type} [HasSize α] {f : α → ℕ} (h : ShiftChainCondition f) : ShiftChainCondition fun a => ofReal2 (1 / (f a + 1)) :=
  ShiftChainCondition.bounded_mk_div (.const (ofReal2 1)) (by fun_prop) fun a => le_add_of_nonneg_left (f a).cast_nonneg

theorem computable_majorant_reciprocal_succ {f : ℕ × ℕ × RealWithInverse → ℝ} (h : ShiftChainCondition f) :
    ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ g d n : ℕ, f (g, d, ofReal2 (1 / (n + 1))) ≤ A (g, d, n) := by
  obtain ⟨B, c, -, b⟩ : ShiftChainCondition fun p : ℕ × ℕ × ℕ => f (p.1, p.2.1, ofReal2 (1 / (p.2.2 + 1))) :=
    h.comp (.pair2 (by fun_prop) (.pair2 (by fun_prop) (shift_chain_first_error_bound_inv_succ (by fun_prop))))
  exact ⟨fun p => B (p.1 + (p.2.1 + p.2.2)), c.comp (Primrec.nat_add.to_comp.comp Computable.fst
    (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))),
    fun g d n => (le_abs_self _).trans (sz_le_iff_abs_le.1 (b (g, d, n)))⟩

theorem degree_difference_discriminant_bound (f : ReductionIndexSupportAndVanishing) (h : DegreeDifferenceBound) : ∃ c : ℕ × ℕ × RealWithInverse → ℝ, ShiftChainCondition c ∧ ∀ (g d : ℕ) (ε : ℝ),
    2 ≤ g → 0 < ε → ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F), finrank ℚ F ≤ d → C.genus2 = g →
      degree3 C 2 - degree3 C 1 ≤ (2 * g - 2 + ε) * Real.log |(discr F : ℝ)| +
        ∑ᶠ (l) (_ : nodeSupport2 C l ≠ 0), (localSpreadWeight C l + ε) * Real.log (Ideal.absNorm l.asIdeal) + c (g, d, ofReal2 ε) := by
  obtain ⟨c, hCPos, h⟩ := h
  have t : ShiftChainCondition fun p : ℕ × ℕ × RealWithInverse => ofReal2 (p.2.2.val / 2) :=
    ShiftChainCondition.bounded_mk_div (by fun_prop) (by fun_prop) fun _ => one_le_two
  refine ⟨fun p => c (p.1, p.2.1, 2, ofReal2 (p.2.2.val / 2)),
    hCPos.comp (.pair2 (by fun_prop) (.pair2 (by fun_prop) (.pair2 (by fun_prop) t))), fun g d ε hg hε F _ _ C hd e => ?_⟩
  obtain ⟨A, rfl, hA⟩ := h g d 2 (ε / 2) hg le_rfl (half_pos hε)
  obtain ⟨f1, f2⟩ := f F C
  choose r hr hr' using fun l : HeightOneSpectrum (𝓞 F) => Real.lt_sInf_add_pos (Set.insert_nonempty
    (2 * C.genus2 - 2 : ℝ) (rescalingBound C.genus2 '' {s | HasModelWithSingularMass C (l.valuation F).valuationSubring s})) (half_pos hε)
  have h1 := hA F C f1.toFinset r hd e (fun l hl => (f2 l).1 (by simpa using hl)) fun l _ =>
    e ▸ (hr l).imp Eq.ge fun ⟨s, hs, t⟩ => ⟨s, hs, t.le⟩
  have h2 : ∑ l ∈ f1.toFinset, (r l + ε / 2) * Real.log (Ideal.absNorm l.asIdeal) ≤
      ∑ l ∈ f1.toFinset, (localSpreadWeight C l + ε) * Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_right (by linarith [show r l < localSpreadWeight C l + ε / 2 from hr' l]) (Real.log_natCast_nonneg _)
  have h3 : 0 ≤ ε * Real.log |(discr F : ℝ)| :=
    mul_nonneg hε.le (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  rw [← finsum_mem_eq_finite_toFinset_sum (fun l => (localSpreadWeight C l + ε) * Real.log (Ideal.absNorm l.asIdeal)) f1] at h2
  push_cast at h1
  change _ ≤ _ + ∑ᶠ l ∈ {l | nodeSupport2 C l ≠ 0}, _ + _
  linarith

theorem endpoint_cut_weight_bounds {F : Type} [Field F] [NumberField F] (C : SmoothCurveData F) {g : ℕ} (hg : 2 ≤ g) (e : C.genus2 = g)
    (l : HeightOneSpectrum (𝓞 F)) (hl : nodeSupport2 C l ≠ 0) : (1 : ℝ) ≤ cappedLocalBound C l ∧ (cappedLocalBound C l : ℝ) ≤ 2 * g - 2 := by
  have : 1 ≤ cappedLocalBound C l ∧ cappedLocalBound C l + 2 ≤ 2 * g := by
    obtain t | ⟨ν, -, s⟩ := IsAdmissible8.weight_eq_top_or_exists_witness C l
    · rw [cappedLocalBound, t, e, ENat.mul_top (by simp), min_eq_left le_top, ENat.toNat_coe]
      omega
    · have : ν ≠ 0 := fun z => hl (by rw [s, z, Nat.cast_zero])
      rw [show cappedLocalBound C l = min (2 * g - 2) (3 * ν) by
        rw [cappedLocalBound, s, e, ← ENat.toNat_coe (min _ _), Nat.mono_cast.map_min, Nat.cast_mul, Nat.cast_ofNat]]
      omega
  exact ⟨by exact_mod_cast this.1, le_sub_iff_add_le.2 (by exact_mod_cast this.2)⟩

theorem uniformCurveBounds (f : ReductionIndexSupportAndVanishing) (s : AmpleMassImpliesIndependentMass) (h : DegreeDifferenceBound) (h' : BmyHeightInequality) : ∃ c : ℕ × ℕ × RealWithInverse → ℝ, ShiftChainCondition c ∧
    ∀ (g d : ℕ) (ε A : ℝ) (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F), 2 ≤ g → 0 < ε →
      c (g, d, ofReal2 ε) ≤ A → finrank ℚ F ≤ d → C.genus2 = g → DegreeInequalities C g ε A := by
  obtain ⟨c₁, t₁, h⟩ := degree_difference_discriminant_bound f h
  obtain ⟨c₂, t₂, h'⟩ := h'
  obtain ⟨u, huChain, huEq3⟩ : ∃ u : ℕ × ℕ × RealWithInverse → RealWithInverse, ShiftChainCondition u ∧ ∀ p, u p = ofReal2 (p.2.2.val / 6) :=
    ⟨_, ShiftChainCondition.bounded_mk_div (by fun_prop) (by fun_prop) fun _ => by norm_num, fun _ => rfl⟩
  refine ⟨fun p => 5 * |c₁ (p.1, p.2.1, u p)| + |c₂ (p.1, p.2.1, u p)|, by fun_prop,
    fun g d ε A F _ _ C hg hε hA hd e => ?_⟩
  simp only [huEq3] at hA
  have δ0 : 0 < ε / 6 := by positivity
  obtain ⟨f1, f2⟩ := f F C
  have h1 := h g d _ hg δ0 F C hd e
  obtain ⟨_, rfl, h'⟩ := h' g d _ hg δ0
  have h2 := (h' F C f1.toFinset _ hd e (fun l hl => (f2 l).1 (by simpa using hl)) rfl).1
  generalize c₁ _ = A₁ at hA h1
  generalize c₂ _ = A₂ at hA h2
  obtain ⟨c, hCSpec, c0, hWidth, c1⟩ := ActiveKeysBounded.exists_pos_genus_ratio_le_five hg
  have fs (k : HeightOneSpectrum (𝓞 F) → ℝ) : ∑ᶠ (l) (_ : nodeSupport2 C l ≠ 0), k l = ∑ l ∈ f1.toFinset, k l :=
    finsum_mem_eq_finite_toFinset_sum k f1
  have sp (a b : ℝ) : ∑ l ∈ f1.toFinset, (a * localSpreadWeight C l + b) * Real.log (Ideal.absNorm l.asIdeal) =
      a * ∑ l ∈ f1.toFinset, localSpreadWeight C l * Real.log (Ideal.absNorm l.asIdeal) +
        b * ∑ l ∈ f1.toFinset, Real.log (Ideal.absNorm l.asIdeal) := by
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  have hSpOne := fun b => by simpa only [one_mul] using sp 1 b
  have hT : ∑ l ∈ f1.toFinset, localSpreadWeight C l * Real.log (Ideal.absNorm l.asIdeal) ≤
      (2 * g - 2) * ∑ l ∈ f1.toFinset, Real.log (Ideal.absNorm l.asIdeal) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_right ((IsAdmissible8.local_weight_bounds2 F C l (e ▸ hg)).2.1.trans
      (endpoint_cut_weight_bounds C hg e l (f1.mem_toFinset.1 hl)).2) (Real.log_natCast_nonneg _)
  have hC : ∑ l ∈ f1.toFinset, (localSpreadWeight C l + ε) * Real.log (Ideal.absNorm l.asIdeal) ≤
      (1 + ε) * ∑ᶠ l, cappedLocalBound C l * Real.log (Ideal.absNorm l.asIdeal) := by
    rw [finsum_eq_sum_of_support_subset (s := f1.toFinset) _ fun l hl => by
      simpa using fun z : nodeSupport2 C l = 0 => left_ne_zero_of_mul hl (by simp [cappedLocalBound, z]), Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
    linarith [(IsAdmissible8.local_weight_bounds2 F C l (e ▸ hg)).2.1,
      mul_le_mul_of_nonneg_left (endpoint_cut_weight_bounds C hg e l (f1.mem_toFinset.1 hl)).1 hε.le]
  have hL : 0 ≤ ∑ l ∈ f1.toFinset, Real.log (Ideal.absNorm l.asIdeal) :=
    Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hD := ActiveKeysBounded.normalizedCoordinate2 F
  have eL := mul_nonneg hε.le hL
  have hEpsD := mul_nonneg hε.le hD
  have a1 := le_abs_self A₁
  have a2 := le_abs_self A₂
  have a3 := abs_nonneg A₁
  have hEpsMul5 := abs_nonneg A₂
  rw [fs, hSpOne] at h1
  rw [hSpOne] at hC
  rw [hCSpec] at h2
  have hMulC := mul_le_mul_of_nonneg_left h1 c0.le
  have hMulL := mul_le_mul_of_nonneg_right hWidth eL
  have hMulA := mul_le_mul_of_nonneg_right hWidth hEpsD
  have hChain := (mul_le_mul_of_nonneg_left a1 c0.le).trans (mul_le_mul_of_nonneg_right hWidth a3)
  have hDiscrMul := congrArg (· * Real.log |(discr F : ℝ)|) c1
  have hTMul := mul_le_mul_of_nonneg_left hT c0.le
  have hMulLogSum := congrArg (· * ∑ l ∈ f1.toFinset, Real.log (Ideal.absNorm l.asIdeal)) c1
  refine ⟨by linarith, ?_, BoundedTensorSublattice.le s (ActiveKeysBounded.mono h2 ?_), BoundedTensorSublattice.le s (ActiveKeysBounded.mono h2 ?_)⟩
  · rw [fs, hSpOne]
    linarith
  · rw [fs]
    linarith
  · rw [fs, hCSpec, sp]
    linarith

theorem model_integral_pos (f : ReductionIndexSupportAndVanishing) (s : AmpleMassImpliesIndependentMass) (h : BmyHeightInequality) : EffectiveDegreeDifferenceBounds := by
  obtain ⟨c, t, h⟩ := h
  obtain ⟨A, hAProp3, hA⟩ := computable_majorant_reciprocal_succ t
  refine ⟨A, hAProp3, fun g d n F _ _ C e hg hd hC he => ?_⟩
  obtain ⟨f1, f2⟩ := f F C
  obtain ⟨_, rfl, h⟩ := h g d (1 / (n + 1)) hg (by positivity)
  obtain ⟨h1, h2⟩ := h F C f1.toFinset _ hd hC (fun l hl => (f2 l).1 (by simpa using hl)) rfl
  have fs (k : HeightOneSpectrum (𝓞 F) → ℝ) : ∑ᶠ (l) (_ : nodeSupport2 C l ≠ 0), k l = ∑ l ∈ f1.toFinset, k l :=
    finsum_mem_eq_finite_toFinset_sum k f1
  rw [fs, div_eq_mul_one_div] at he
  have := hA g d n
  exact ⟨BoundedTensorSublattice.le s (ActiveKeysBounded.mono h1 (by linarith)), by linarith⟩

theorem one_quarter_le_genus_expression {g m : ℕ} (hg : 2 ≤ g) (hm : 3 * (2 * g + 1) < m ^ 2 * (g - 1)) :
    (1 / 4 : ℝ) ≤ (g - 1) * m - (2 * g + 1) * 3 / m := by
  have m0 : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => by simp [h] at hm)
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have := (Nat.cast_le (α := ℝ)).2 (Nat.succ_le_of_lt hm)
  push_cast [Nat.cast_sub (by omega : 1 ≤ g)] at this
  rw [le_sub_comm, div_le_iff₀ m0]
  rcases le_total (m : ℝ) 4 with h | h
  · linarith
  · have h1 : 4 * (g - 1 : ℝ) - 1 / 4 ≤ (g - 1) * m - 1 / 4 := by nlinarith
    have h2 := mul_le_mul h1 h (by norm_num) (by linarith)
    linarith

theorem squareThickening (f : ReductionIndexSupportAndVanishing) {c : ℕ × ℕ × RealWithInverse → ℝ} (t : ShiftChainCondition c)
    (h : ∀ (g d : ℕ) (ε A : ℝ) (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F), 2 ≤ g → 0 < ε →
      c (g, d, ofReal2 ε) ≤ A → finrank ℚ F ≤ d → C.genus2 = g → DegreeInequalities C g ε A) : EffectiveLocalLogNormBound := by
  obtain ⟨u, huChain, huEq3⟩ : ∃ u : ℕ × ℕ → RealWithInverse, ShiftChainCondition u ∧ ∀ p, u p = ofReal2 (1 / ((8 * p.1 : ℕ) + 1)) :=
    ⟨_, shift_chain_first_error_bound_inv_succ (by fun_prop), fun _ => rfl⟩
  obtain ⟨A, hAProp3, hA⟩ := comp₂ (f := fun p => (8 * p.1 + 1) * (4 * p.1 + 3 + |c (p.1, p.2, u p)|)) (by fun_prop)
  refine ⟨A, hAProp3, fun g d m F _ _ C hg hd hC hm hν => ?_⟩
  have hA := hA (g, d)
  simp only [huEq3] at hA
  obtain ⟨ε, hEpsDef⟩ : ∃ ε : ℝ, ε = 1 / ((8 * g : ℕ) + 1) := ⟨_, rfl⟩
  rw [← hEpsDef] at hA
  have ε0 : 0 < ε := by rw [hEpsDef]; positivity
  have hEpsMul : ε * (8 * g + 1) = 1 := by rw [hEpsDef]; push_cast; field_simp
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have g1 : (0 : ℝ) < g - 1 := by linarith
  have hBase := one_quarter_le_genus_expression hg hm
  have mp : 0 < m := Nat.pos_of_ne_zero fun e => by simp [e] at hm
  obtain ⟨κ, e, -, -, c1⟩ := ActiveKeysBounded.exists_pos_genus_ratio_le_five hg
  have hk : ∀ l, nodeSupport2 C l ≠ 0 → ∃ k : ℕ, HasAmpleSingularMass C (l.valuation F).valuationSubring k ∧
      κ * localSpreadWeight C l + ε + ε ≤ k := fun l hl => by
    obtain ⟨ν, h1, h2⟩ := BoundedTensorSublattice.exists_simultaneous_scaled_bounds mp (hν l hl)
    have hNuGeOne : (1 : ℝ) ≤ ν := Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun h => hl
      (le_antisymm (iInf₂_le 0 (ActiveKeysBounded.zero_defect_regular_model (by simpa [h] using h1))) bot_le))
    have a1 := ((IsAdmissible8.local_weight_bounds2 F C l (hC ▸ hg)).2.2 _ h1).trans (IsAdmissible8.spread_penalty_bounds (hC ▸ hg) (by positivity)).2
    have a2 := mul_le_mul_of_nonneg_left a1 (show (0 : ℝ) ≤ 2 * g + 1 by positivity)
    have a3 := mul_le_mul_of_nonneg_left hNuGeOne (le_trans (by norm_num) hBase)
    refine ⟨_, h2, le_of_mul_le_mul_left ?_ g1⟩
    simp only [div_eq_mul_inv _ (m : ℝ)] at a2 a3 hBase
    push_cast
    linarith [congrArg (· * localSpreadWeight C l) c1]
  choose! k h1 h2 using hk
  obtain ⟨f1, -⟩ := f F C
  have fs (k : HeightOneSpectrum (𝓞 F) → ℝ) : ∑ᶠ (l) (_ : nodeSupport2 C l ≠ 0), k l = ∑ l ∈ f1.toFinset, k l :=
    finsum_mem_eq_finite_toFinset_sum k f1
  have a1 := (h g d ε _ F C hg ε0 (le_abs_self _) hd hC).weighted_local_curve_bound F C (𝟙 _) f1.toFinset k ActiveKeysBounded.self
    fun l hl => h1 l (f1.mem_toFinset.1 hl)
  rw [fs, e, finrank_self, Nat.cast_one, one_mul] at a1
  have a3 : ∑ l ∈ f1.toFinset, (κ * localSpreadWeight C l + ε) * Real.log (Ideal.absNorm l.asIdeal) + ε * ∑ l ∈ f1.toFinset,
      Real.log (Ideal.absNorm l.asIdeal) ≤ ∑ l ∈ f1.toFinset, k l * Real.log (Ideal.absNorm l.asIdeal) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (h2 l (f1.mem_toFinset.1 hl)) (Real.log_natCast_nonneg _)
  have hD := ActiveKeysBounded.normalizedCoordinate2 F
  have a0 := abs_nonneg (c (g, d, ofReal2 ε))
  rw [fs]
  refine le_trans (le_of_mul_le_mul_left ?_ ε0) (mul_le_mul_of_nonneg_right hA (by linarith))
  rw [← mul_assoc, ← mul_assoc, hEpsMul, one_mul]
  have hEpsMul5 := mul_le_mul_of_nonneg_right (show ε ≤ 1 by nlinarith) hD
  linarith [mul_nonneg a0 hD]

end ArithmeticCore.BogomolovMiyaokaYauTheory.ComputableCurveBounds

namespace ArithmeticCore.Vojta
open BogomolovMiyaokaYauTheory ComputableCurveBounds

theorem effective_degree_and_local_bounds : CombinedBoundsReduction := fun f s h h' => by
  obtain ⟨c, t, b⟩ := ComputableCurveBounds.uniformCurveBounds f s h h'
  obtain ⟨A, hAProp3, hA⟩ := computable_majorant_reciprocal_succ t
  exact ⟨⟨A, hAProp3, fun g d n F _ _ C hg hd e => b g d _ _ F C hg (by positivity) (hA g d n) hd e⟩, model_integral_pos f s h',
    squareThickening f t b⟩

end ArithmeticCore.Vojta
