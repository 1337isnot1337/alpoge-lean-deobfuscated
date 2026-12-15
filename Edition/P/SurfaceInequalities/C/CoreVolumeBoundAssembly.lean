/- Reading edition
Constructs weight functions on places with controlled total sum, then combines volume,
weight and spread estimates through elementary real inequalities to bound the normalized
volume and the final height inequality.
-/

import P.SurfaceInequalities.U.UniformSpreadGainAndRescaledBounds
import P.SurfaceInequalities.T.TangentCoordinateStatements

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module ValuedFunctionFields NumberField Coordinates4
open scoped Classical

def WeightFunctionBudget : Prop := ForallNumberField fun F _ _ _ => ForallNumberField fun E _ _ _ => ∀ (P : PrimeUniformizerData F) (T : Ext E) (D : ValuationComparison F T)
  (R : FinitePlace F →₀ ℝ) (n : ℕ) (χ a : ℝ), n ≠ 0 → 0 ≤ χ → ∃ y : AbsoluteValue Qbar ℝ → ℝ,
    (Function.support fun v => y (T.fin v)).Finite ∧ (∀ v, y (T.inf v) = a) ∧
    (∀ v, y (T.fin v) = D.t v * (R (D.fin v) * logAbsNorm (D.fin v) + χ * (P.ramificationIndex (D.fin v) - Real.log (D.fin v n)))) ∧
    T.total_layout_size_le y ≤ finrank ℚ E * ((R.sum (fun l k => k * logAbsNorm l) + χ * logAbsDiscriminant2 F) / finrank ℚ F + χ * Real.log n + a)

def CoreVolumeBound : Prop := ∀ g d N₀ J : ℕ, 2 ≤ g → ∃ A : ℝ, 0 ≤ A ∧ ∀ m ≥ 2, ∃ A' : ℝ, ForallCurveData fun F K _ _ _ _ _ _ C =>
  ForallNumberField fun E _ _ _ => ∀ (Y : Frame Qbar K) (n₀ n₁ s r : ℕ) (b : Fin s → Qbar) (u : Fin r → Fin s → Qbar)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F →₀ ℝ) (f : Fin (dim g m) → K)
  (γ : InfinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E)
  (γ' : FinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E) (A₀ η ε B : ℝ), IsInBaseField F ≤ IsInBaseField E → finrank ℚ F ≤ d →
  genus2 Qbar K = g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → r ≤ s → 0 ≤ η → HasArithmeticBounds C g n₀ n₁ N₀ Y b e A₀ →
  AdmissibleCoords F b u η → UniformSectionHeightBound g n₀ n₁ N₀ J m Y b e u ε B → (∀ l, SpreadPenaltyBound C Y g l J (R l)) →
  Submodule.span Qbar (.range f) = Y.R m 0 → AdmissibleLocalBasisMatrices C Y m f γ γ' → determinantNorm γ γ' / finrank ℚ E ≤
    m * (m - 1) / 2 * ((R.sum (fun l k => k * logAbsNorm l) + (2 * g - 2) * logAbsDiscriminant2 F) / finrank ℚ F + A * η) + A' + B +
      ε * (η + A * (A₀ * (C.H + 1) + logAbsDiscriminant2 F + 1))

theorem weight_function_budget_holds (pl : PlaceProperties) (hInput65 : LayoutSizeAllocation) : WeightFunctionBudget := by
  intro F _ _ _ E _ _ _ P T D R n χ a hn hχ
  obtain ⟨y, hzBound11, y2, hAddLe2, hY2⟩ := hInput65 F E P T D 0 n χ a hn hχ
  obtain ⟨z, hzMem, hzEq⟩ := (pl.plain E).1 T 0 fun v => D.t v * (R (D.fin v) * logAbsNorm (D.fin v))
  have s0 : (Function.support fun l => R l * logAbsNorm l) ⊆ R.support := fun l hl =>
    Finsupp.mem_support_iff.2 (left_ne_zero_of_mul hl)
  have hRFinite := R.support.finite_toSet.subset s0
  have f1 : (Function.support fun v => z (T.fin v)).Finite :=
    (hRFinite.preimage' fun w _ => D.fibre w).subset fun v hv => right_ne_zero_of_mul ((hzEq v).symm.trans_ne hv)
  have s1 := D.finsum_fibre_eq_finrank_mul _ hRFinite
  have d0 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  rw [finsum_eq_sum_of_support_subset _ s0, mul_comm, ← eq_div_iff d0.ne'] at s1
  refine ⟨y + z, (hzBound11.union f1).subset (Function.support_add _ _), fun v => by simp [y2, hzMem],
    fun v => by simp [hAddLe2, hzEq, mul_add, add_comm], ?_⟩
  simp only [Ext.total_layout_size_le, Pi.add_apply, hzMem, Pi.zero_apply, add_zero, Finsupp.sum_zero_index, zero_add] at hY2 ⊢
  rw [finsum_add_distrib hzBound11 f1, ← add_assoc]
  simp only [hzEq, s1]
  refine (add_le_add_left hY2 _).trans_eq ?_
  rw [Finsupp.sum]
  ring

private theorem bound_of_scaled_pair_count_estimates {V m e baseConst9 hBox12 ty Y c slope3 η A B t : ℝ} (he : 0 < e) (hm : 2 ≤ m)
    (hη : 0 ≤ η) (hA : slope3 ≤ A) (h1 : e * (V - baseConst9) ≤ hBox12) (h2 : hBox12 ≤ m * (m - 1) / 2 * ty + e * (B + t))
    (h3 : ty ≤ e * (Y + c + slope3 * η)) :
    V ≤ m * (m - 1) / 2 * (Y + A * η) + (baseConst9 + m * (m - 1) / 2 * c) + B + t := by
  have hSupLe7 : m * (m - 1) / 2 * ty ≤ m * (m - 1) / 2 * (e * (Y + c + slope3 * η)) :=
    mul_le_mul_of_nonneg_left h3 (by nlinarith)
  have hLe58 : m * (m - 1) / 2 * (Y + c + slope3 * η) ≤ m * (m - 1) / 2 * (Y + c + A * η) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by nlinarith)
  have hMulLe77 := mul_le_mul_of_nonneg_left hLe58 he.le
  refine le_of_mul_le_mul_left ?_ he
  nlinarith

theorem core_volume_bound_holds (pl : PlaceProperties) (hAtom2 : PointPrerequisites) (ch : MainInputs2) (st : SmallDataPrerequisites) (left : WeightedEvaluationDetVolumeBound) (hRight19 : rescaledSpreadBoundStatement)
    (psum : WeightFunctionBudget) : CoreVolumeBound := by
  intro g d N₀ J hg
  obtain ⟨heightConst6, hLeSum3, hHeight2⟩ := hRight19 d N₀ J
  choose coef3 hCoefNonneg3 hCoefBound2 using fun s => hAtom2.height d s
  have hχ : (0 : ℝ) ≤ 2 * g - 2 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have hS : 0 ≤ ∑ s ∈ Finset.range (N₀ + 1), coef3 s := Finset.sum_nonneg fun s _ => hCoefNonneg3 s
  refine ⟨heightConst6 * (d * d + 1) + ∑ s ∈ Finset.range (N₀ + 1), coef3 s + (2 * g - 2) * N₀, by positivity, fun m hm => ?_⟩
  obtain ⟨baseConst9, hleft⟩ := left N₀ m (dim g m) (by omega)
  refine ⟨baseConst9 + m * (m - 1) / 2 * ((2 * g - 2) * Real.log N₀.factorial + (2 * g - 2) * (N₀ * N₀)), ?_⟩
  intro F K _ _ _ _ _ _ n C E _ _ _ Y n₀ n₁ s r b u e R f γ γ' A₀ η ε B hFE hd hgen h₀ h₁ hodd hrs hη hData32 hmo hExtend17
    hR hSpanEq45 hno
  obtain ⟨hStageInput, hStageBound⟩ := st F K n C g n₀ n₁ N₀ s Y b e A₀ hData32
  obtain ⟨P⟩ := pl.exists_primes_under_ker_containing_and_avoiding F
  obtain ⟨c, q, ⟨hq, hq', hc⟩, hCQEstimate⟩ := hHeight2 F K n C hd P Y s r g n₀ n₁ b u η _ e R hStageInput hmo hgen hg h₀ h₁ hodd
    hData32.rat.2 hStageBound hR
  obtain ⟨Z, hZSpec⟩ := hExtend17 _ ((((ch K Y).2.2 Y).2.2 m).2.2 _ f hSpanEq45)
  obtain ⟨E', _, _, _, hExtension, hExtensionSpec⟩ := (pl.plain E).2.1 Z
  obtain ⟨T, hT⟩ := pl.ext E'
  obtain ⟨D⟩ := pl.below F E' T (hFE.trans hExtension)
  choose ι hι using fun a : F => (hFE.trans hExtension) (up a) ⟨a, rfl⟩
  obtain ⟨y, hy, hyi, hyf, hYBound⟩ := psum F E' P T D R N₀.factorial (2 * g - 2) ((2 * g - 2) * (N₀ * (N₀ + η)))
    N₀.factorial_ne_zero hχ
  obtain ⟨l, hl, hlv, hlt⟩ := hleft F K n C E E' T Y Y s b f γ γ' hT hExtension hStageInput
    (fun j => hSpanEq45 ▸ Submodule.subset_span ⟨j, rfl⟩) hno
  have hcNe9 : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  have hW := hData32.height
  have hL := (pl.plain F).2.2.2.1
  have hsN : s ≤ N₀ := by have := hData32.card; omega
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hE : (0 : ℝ) < finrank ℚ E' := by exact_mod_cast finrank_pos
  have hd' : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  generalize A₀ * (C.H + 1) = W at *
  have hWNonneg : 0 ≤ W := hcNe9.trans hW
  have x0 : 0 ≤ W + logAbsDiscriminant2 F + 1 := by positivity
  have x1 : 0 ≤ heightConst6 * (d * d + 1) * (W + logAbsDiscriminant2 F + 1) := by positivity
  have hNonneg67 := mul_nonneg hS x0
  have hGenusProductNonneg : 0 ≤ (2 * g - 2) * N₀ * (W + logAbsDiscriminant2 F + 1) := by positivity
  have hh : heightConst6 * (finrank ℚ F * (finrank ℚ F * W) + ht b + logAbsDiscriminant2 F + 1) ≤ η + (heightConst6 * (d * d + 1) +
      ∑ s ∈ Finset.range (N₀ + 1), coef3 s + (2 * g - 2) * N₀) * (W + logAbsDiscriminant2 F + 1) := by
    have hzBound11 : (finrank ℚ F : ℝ) * (finrank ℚ F * W) ≤ d * (d * W) := by gcongr
    have y2 : 0 ≤ (d : ℝ) * d * (logAbsDiscriminant2 F + 1) := by positivity
    have hAddLe2 : heightConst6 * (finrank ℚ F * (finrank ℚ F * W) + ht b + logAbsDiscriminant2 F + 1) ≤ heightConst6 * ((d * d + 1) * (W + logAbsDiscriminant2 F + 1)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hLeSum3
    nlinarith
  have key := hZSpec E' T (fun ν w => (c ν w).map ι) (fun _ => ι q) _ y l hExtensionSpec
    (fun ν => ⟨fun h => hq (by have := hι q; rw [h] at this; simpa [up] using this.symm), fun w hw =>
      ⟨fun h => (hc ν w hw).1 ?_, fun i => by simpa only [Matrix.map_apply, hι] using ((hc ν w hw).2 i).trans hh⟩⟩)
    (by simpa only [hι] using hq'.trans hh) (fun a => (hCoefBound2 s F hd b r u η hη hStageInput.points hmo a).trans ?_) hy hl hlv
    (fun v => ?_) (fun v => ?_)
  · refine bound_of_scaled_pair_count_estimates hE (by exact_mod_cast hm) (slope3 := (2 * g - 2) * N₀) hη ?_ hlt key (hYBound.trans (le_of_eq (by ring)))
    have : 0 ≤ heightConst6 * (d * d + 1) := by positivity
    linarith
  · have e1 : (algebraMap E' Qbar).mapMatrix ((c ν w).map ι) = (algebraMap F Qbar).mapMatrix (c ν w) := by
      ext i j; exact hι _
    have e2 := (algebraMap E' Qbar).map_det ((c ν w).map ι)
    rw [h, e1, ← RingHom.map_det, map_zero] at e2
    exact (map_eq_zero _).1 e2.symm
  · have hzBound11 : coef3 s ≤ ∑ s ∈ Finset.range (N₀ + 1), coef3 s :=
      Finset.single_le_sum (fun s _ => hCoefNonneg3 s) (Finset.mem_range.2 (by omega))
    have y2 : coef3 s * (ht b + logAbsDiscriminant2 F + 1) ≤ (∑ s ∈ Finset.range (N₀ + 1), coef3 s) * (W + logAbsDiscriminant2 F + 1) :=
      mul_le_mul hzBound11 (by linarith) (by positivity) hS
    nlinarith
  · obtain ⟨σ, hσ⟩ := hT.inf v
    have e1 : ⇑(T.inf v) = fun a => ‖σ a‖ := funext hσ
    have e2 := (hAtom2.pole (T.inf v) s r b u).1 η hη (e1 ▸ hmo.inf σ)
    have hProdBound13 : (r : ℝ) ≤ N₀ := by exact_mod_cast hrs.trans hsN
    rw [hyi]
    exact mul_le_mul_of_nonneg_left (e2.trans (by gcongr)) hχ
  · have := hCQEstimate (T.fin v) (D.fin v) (D.t v) (hT.fin v) (one_pos.trans_le (D.pos v)) (D.finPow v)
    rw [hyf]
    simpa only [changeBasisFamily, Matrix.map_apply, hι] using this


private theorem bound_with_baseline_and_epsilon_errors2 {V M baseTerm4 χ L f d coreConst η A' W V₀ heightConst6 errTerm9 ε ε₁ ε₂ a H hb : ℝ} (hM : 1 ≤ M) (hf : 0 < f) (hfd : f ≤ d)
    (hL : 0 ≤ L) (hConstNonneg9 : 0 ≤ coreConst) (hH : 0 ≤ H) (hε : 0 < ε) (h1 : 0 < ε₁) (h2 : 0 < ε₂)
    (hη : η = ε₁ * (hb + 1)) (hW : hb ≤ W) (hWLe20 : W ≤ a * (H + 1)) (hLeSum3 : heightConst6 ≤ errTerm9)
    (e1 : coreConst * ε₁ * a ≤ ε / 3) (e2 : ε₂ ≤ ε / 3) (hProdBound13 : ε₂ * (ε₁ + coreConst) * a ≤ ε / 3) (hEpsBound20 : ε₂ * coreConst * d ≤ ε)
    (h : V ≤ M * ((baseTerm4 + χ * L) / f + coreConst * η) + A' + (V₀ + ε₂ * (H + 1) + heightConst6) + ε₂ * (η + coreConst * (W + L + 1))) :
    V ≤ V₀ + M * ((baseTerm4 + (χ + ε) * L) / f + ε * H) +
      (M * (coreConst * ε₁ * (a + 1)) + A' + ε₂ + errTerm9 + ε₂ * (ε₁ + coreConst) * (a + 1)) := by
  have hMNonneg : 0 ≤ M := by linarith
  have hSupLe7 : η ≤ ε₁ * (a * (H + 1) + 1) := by
    rw [hη]; exact mul_le_mul_of_nonneg_left (by linarith) h1.le
  have hLe58 : coreConst * η ≤ ε / 3 * H + coreConst * ε₁ * (a + 1) := by
    have := mul_le_mul_of_nonneg_left hSupLe7 hConstNonneg9
    have := mul_le_mul_of_nonneg_right e1 hH
    nlinarith
  have hMulLe77 : M * (coreConst * η) ≤ M * (ε / 3 * H + coreConst * ε₁ * (a + 1)) := mul_le_mul_of_nonneg_left hLe58 hMNonneg
  have hEpsTwoLe : ε₂ * (H + 1) ≤ M * (ε / 3) * H + ε₂ := by
    have := mul_le_mul_of_nonneg_right e2 hH
    have : 0 ≤ (M - 1) * (ε / 3 * H) := mul_nonneg (by linarith) (by positivity)
    linarith
  have hEpsTwoMix : ε₂ * (η + coreConst * (W + 1)) ≤ M * (ε / 3) * H + ε₂ * (ε₁ + coreConst) * (a + 1) := by
    have c1 : coreConst * (W + 1) ≤ coreConst * (a * (H + 1) + 1) := mul_le_mul_of_nonneg_left (by linarith) hConstNonneg9
    have c2 : ε₂ * (η + coreConst * (W + 1)) ≤ ε₂ * ((ε₁ + coreConst) * (a * (H + 1) + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) h2.le
    have hMulH := mul_le_mul_of_nonneg_right hProdBound13 hH
    have hThirdLeM : ε / 3 * H ≤ M * (ε / 3) * H := by
      have : 0 ≤ (M - 1) * (ε / 3 * H) := mul_nonneg (by linarith) (by positivity)
      linarith
    nlinarith
  have hEpsTwoL : ε₂ * coreConst * L ≤ M * (ε * L / f) := by
    have c1 : ε₂ * coreConst ≤ ε / f := by
      rw [le_div_iff₀ hf]
      exact (mul_le_mul_of_nonneg_left hfd (by positivity)).trans hEpsBound20
    have c2 : ε₂ * coreConst * L ≤ ε * L / f := by
      have := mul_le_mul_of_nonneg_right c1 hL
      rwa [div_mul_eq_mul_div] at this
    have : 0 ≤ (M - 1) * (ε * L / f) := mul_nonneg (by linarith) (by positivity)
    linarith
  have hSplitDiv : (baseTerm4 + (χ + ε) * L) / f = (baseTerm4 + χ * L) / f + ε * L / f := by ring
  rw [hSplitDiv]
  nlinarith

private theorem small {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : ∃ e > 0, e * x ≤ y :=
  ⟨y / (x + 1), by positivity, by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith⟩

theorem final_height_inequality (pl : PlaceProperties) (hAtom2 : SmallCoverPolynomials) (ch : MainInputs2) (core : CoreVolumeBound) (ar : ExistsUniformFrameBound) :
    UniformWeightedVolumeBound := by
  intro g n hg
  obtain ⟨n₀, n₁, N₀, A₀, h₀, h₁, hodd, A, hAEq⟩ := ar g n hg
  refine ⟨N₀, A₀, fun J d m ε hm hε => ?_⟩
  obtain ⟨coreConst, hConstNonneg9, hCore⟩ := core g d N₀ J hg
  obtain ⟨ε₁, p1, e1⟩ := small (x := coreConst * |A₀|) (y := ε / 3) (by positivity) (by positivity)
  obtain ⟨ε₂, p2, e2⟩ := small (x := (ε₁ + coreConst) * |A₀| + coreConst * d + 1) (y := ε / 3) (by positivity) (by positivity)
  choose P hP using fun s => hAtom2 d s ε₁ p1
  obtain ⟨A', hc⟩ := hCore m hm
  refine ⟨m * (m - 1) / 2 * (coreConst * ε₁ * (|A₀| + 1)) + A' + ε₂ +
    (∑ s ∈ Finset.range (N₀ + 1), ∑ p ∈ P s, |A J m s p.1 p.2 ε₂|) + ε₂ * (ε₁ + coreConst) * (|A₀| + 1), ?_⟩
  intro F K _ _ _ _ _ _ C hd hgen
  obtain ⟨Y, s, b, e, V, hData32, hV, hExtend17⟩ := hAEq F K C hgen
  refine ⟨Y, s, b, V, ⟨hData32.branch, ⟨hData32.branch.inj, hData32.ne, hData32.stability_of_bounds⟩, hData32.rat.1, hData32.card⟩, hData32.height, hV, ?_⟩
  intro E _ _ _ R N f γ γ' hFE hR hli hSpanEq45 hno
  have hN : N = dim g m := by
    have := finrank_span_eq_card hli
    rw [hSpanEq45, ((ch K Y).1 g m hgen hg hm).1] at this
    simpa using this.symm
  subst hN
  obtain ⟨p, hp, r, u, huProp, hmo⟩ := hP s F hd b ⟨hData32.branch.inj, hData32.ne, hData32.stability_of_bounds⟩
  have hcNe9 : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  have hH : 0 ≤ C.H := (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨j, rfl⟩)).1
  have key := hc F K n C E Y n₀ n₁ s r b u e R f γ γ' A₀ _ ε₂ _ hFE hd hgen h₀ h₁ hodd (by have := huProp.1; omega)
    (by positivity) hData32 hmo (hExtend17 J m hm r p.1 p.2 u huProp ε₂ p2) hR hSpanEq45 hno
  have hE : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hTwoLeM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hLeSum3 : A J m s p.1 p.2 ε₂ ≤ ∑ s ∈ Finset.range (N₀ + 1), ∑ p ∈ P s, |A J m s p.1 p.2 ε₂| := by
    refine (le_abs_self _).trans ((Finset.single_le_sum (f := fun p => |A J m s p.1 p.2 ε₂|)
      (fun _ _ => abs_nonneg _) hp).trans ?_)
    exact Finset.single_le_sum (f := fun s => ∑ p ∈ P s, |A J m s p.1 p.2 ε₂|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by have := hData32.card; omega))
  have x1 : 0 ≤ ε₂ * (coreConst * d) := by positivity
  have hNonneg67 : 0 ≤ ε₂ * ((ε₁ + coreConst) * |A₀|) := by positivity
  have fin := bound_with_baseline_and_epsilon_errors2 (M := m * (m - 1) / 2) (d := d) (a := |A₀|) (H := C.H) (ε := ε) (by nlinarith) hF
    (by exact_mod_cast hd) (pl.plain F).2.2.2.1 hConstNonneg9 hH hε p1 p2 rfl hData32.height
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)) hLeSum3 (by linarith) (by linarith)
    (by linarith) (by linarith) key
  rw [div_le_iff₀' hE] at fin
  exact fin


end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
