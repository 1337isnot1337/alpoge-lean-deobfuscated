/- Reading edition
Assembles the height inequality by feeding place facts, base inputs, degree bound facts,
slope inputs and grid comparisons into the main combination theorem.
-/

import P.SurfaceInequalities.B.BmyEffectiveInputStatements
import P.SurfaceInequalities.A.ActiveKeysPlaceSelection
import P.SurfaceInequalities.S.ScalarExtensionAndBaseEstimates
import P.SurfaceInequalities.G.GaloisDescentForCurveFieldEmbeddings

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded.BmyHeightInequality
open Module ValuedFunctionFields NumberField Coordinates4 TangentFrame IsDedekindDomain Vojta
open scoped Classical

theorem pair2 (pl : PlaceProperties) (hBase2 : HodgeIndexProperty.Base) (hIndepExt4 : HodgeIndexProperty.PresentationPreservedUnderBaseChange) (hF : DegreeBoundsNonemptyAndBoundedBelow)
    (hSP : PlaneModelHeightBound) (hM : SegmentOutputBound2) (hS : NonarchimedeanSpreadShift) (hL : LocalReductionWronskianBound) (hD : GridPointHeightComparison) : BogomolovMiyaokaYauTheory.BmyHeightInequality := by
  obtain ⟨cn, hCnShift, hCnBound, ta, hSP⟩ := hSP
  obtain ⟨cN, c₀, cm, hCmShift, t₀, tm, hM⟩ := hM
  obtain ⟨cs, hCsShift, hS⟩ := hS
  obtain ⟨cd, hCdShift, hD⟩ := hD
  obtain ⟨ce, hCeShift, hCeEq⟩ : ∃ c : ℕ × ℕ × RealWithInverse → RealWithInverse, ShiftChainCondition c ∧ ∀ p, c p = ofReal2 (p.2.2.val /
      ((2 * p.1 + 2) * ((|c₀ (p.1, cn (p.1, p.2.1))| + 1) * (|hCnShift (p.1, p.2.1)| + 1)))) :=
    ⟨_, ShiftChainCondition.bounded_mk_div (by fun_prop) (by fun_prop) fun p => one_le_mul_of_one_le_of_one_le
      (by linarith [p.1.cast_nonneg (α := ℝ)]) (one_le_mul_of_one_le_of_one_le
        (le_add_of_nonneg_left (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))), fun _ => rfl⟩
  obtain ⟨cl, hClShift, el⟩ : ∃ c : ℕ × ℕ × RealWithInverse → ℝ, ShiftChainCondition c ∧ ∀ p, c p = Real.log (cs (p.1, cN (p.1, cn (p.1, p.2.1)))) :=
    ⟨_, ShiftChainCondition.log_natCast (by fun_prop), fun _ => rfl⟩
  refine ⟨fun p => p.2.2.val * (1 + p.2.1) + (8 * p.1 + 2) * (p.2.1 * (|cm (p.1, cn (p.1, p.2.1), ce p)| +
    |cd (cN (p.1, cn (p.1, p.2.1)), 33 * cN (p.1, cn (p.1, p.2.1)) ^ 2, 1, p.1, ce p)| +
    |cd (cN (p.1, cn (p.1, p.2.1)), 33 * cN (p.1, cn (p.1, p.2.1)) ^ 2, 2, p.1, ce p)| + cl p)), by fun_prop,
    fun g d ε hg hε => ?_⟩
  obtain ⟨n, bZero, en, hProjCast, hSPAux⟩ := hSP g d hg
  obtain ⟨N₀, A₀, hA0Bound, e₀, hm⟩ := hM g n hg
  obtain ⟨M, hMulError, hMAux, hs⟩ := hS g N₀
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (|A₀| + 1) * (|bZero| + 1) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  obtain ⟨η, eη, hη, hEtaEq⟩ : ∃ η : ℝ, η = ε / ((2 * g + 2) * c) ∧ 0 < η ∧ (2 * g + 2) * (η * c) = ε :=
    ⟨_, rfl, by positivity, by field_simp⟩
  obtain ⟨A, eA, hm⟩ := hm η hη
  have hN := Nat.le_self_pow two_ne_zero N₀
  obtain ⟨A₁, e₁, h₁⟩ := hD N₀ (33 * N₀ ^ 2) 1 g η hη (by omega) one_pos hg
  obtain ⟨A₂, e₂, h₂⟩ := hD N₀ (33 * N₀ ^ 2) 2 g η hη (by omega) two_pos hg
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hLogMNonneg := Real.log_natCast_nonneg M
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = d * (|A| + |A₁| + |A₂| + Real.log M) := ⟨_, rfl⟩
  refine ⟨ε * (1 + d) + (8 * g + 2) * B, by simp only [hB, hCeEq, el, eA, e₁, e₂, hMulError, eη, hc, hA0Bound, e₀, en, hProjCast],
    fun F _ _ C S N hd hgen hNBound hNe => ?_⟩
  clear hCeEq el eA e₁ e₂ hMulError eη hA0Bound e₀ en hProjCast
  obtain ⟨z, G, hLabelBound, hGSpec⟩ := hSPAux F C S hd hgen hNBound
  obtain ⟨K, _, _, _, _, j, P, hExistsX, hGenusAux, hH, hHNonneg, hLogHeightLe⟩ := hBase2 F C n z G hLabelBound
  have hg' : genus2 Qbar K = g := hGenusAux.trans hgen
  obtain ⟨X, s, b, V₁, V₂, Z, hXSpec, hb, v1, v2, hV2Spec, hlo⟩ := hm F K P hg'
  obtain ⟨a1, -⟩ := h₁ F K C j hExistsX n P X s b V₁ hg' hLogHeightLe hXSpec v1
  obtain ⟨-, a2⟩ := h₂ F K C j hExistsX n P X s b V₂ hg' hLogHeightLe hXSpec v2
  have e1 : degree3 C 1 ≤ _ := csInf_le (hF F C 1 (hgen ▸ hg) one_pos).2 a1
  have e2 : _ ≤ degree3 C 2 := le_csInf (hF F C 2 (hgen ▸ hg) two_pos).1 fun h hh => sub_le_iff_le_add.2 (a2 h hh)
  have hFinrankPos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hFinrankLeD : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have hLogSumNonneg : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hD0 := HodgeIndexProperty.log_abs_discr_nonneg44 F
  have hNNonneg : 0 ≤ N := by linarith
  have hQ : finrank ℚ F * P.H ≤ |bZero| * (N + 1) := by
    unfold SmoothCurveData.bound at hGSpec
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self bZero) hLogSumNonneg
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self bZero) hD0
    have h3 := le_abs_self bZero
    rw [hNe]
    linarith
  have p0 := abs_nonneg A₀
  have p1 := abs_nonneg bZero
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have hHeightLe : finrank ℚ F * P.H ≤ c * (N + 1 + d) :=
    hQ.trans (mul_le_mul (by rw [hc]; nlinarith [mul_nonneg p0 p1]) (by linarith) (by linarith) c0.le)
  have hHtLe : finrank ℚ F * ht b ≤ c * (N + 1 + d) := by
    have h1 := mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))) hFinrankPos.le
    have h2 := mul_le_mul_of_nonneg_left hQ p0
    have h3 := mul_le_mul_of_nonneg_left hFinrankLeD p0
    have h4 := mul_nonneg p0 hNNonneg
    have h5 := mul_nonneg p1 hNNonneg
    have hProdNonneg32 := mul_nonneg p1 d0
    have h7 := mul_nonneg p0 hProdNonneg32
    rw [hc]
    linarith
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = η * (c * (N + 1 + d)) := ⟨_, rfl⟩
  have hWNonneg : 0 ≤ W := by rw [hW]; positivity
  have hWEq : (2 * g + 2) * W = ε * N + ε * (1 + d) := by rw [hW, ← hEtaEq]; ring
  have hMulBound := hW ▸ mul_le_mul_of_nonneg_left hHeightLe hη.le
  have hMulBoundAlt := hW ▸ mul_le_mul_of_nonneg_left hHtLe hη.le
  have hBoundAux : ∀ x y : ℝ, x ≤ y → 0 ≤ y → y ≤ |A| + |A₁| + |A₂| + Real.log M → finrank ℚ F * x ≤ B := fun x y h h' h'' =>
    hB ▸ (mul_le_mul_of_nonneg_left h hFinrankPos.le).trans (mul_le_mul hFinrankLeD h'' h' d0)
  have hAbsNonneg := abs_nonneg A
  have r1 := abs_nonneg A₁
  have r2 := abs_nonneg A₂
  have hBoundA := hBoundAux _ _ (le_abs_self A) hAbsNonneg (by linarith)
  have hBoundAOne := hBoundAux _ _ (le_abs_self A₁) r1 (by linarith)
  have hBoundATwo := hBoundAux _ _ (le_abs_self A₂) r2 (by linarith)
  have hBoundLog := hBoundAux _ _ le_rfl hLogMNonneg (by linarith)
  have hBNonneg : 0 ≤ B := (mul_nonneg hFinrankPos.le hLogMNonneg).trans hBoundLog
  have hDiffBound : finrank ℚ F * (V₂ - V₁) ≤ degree3 C 2 - degree3 C 1 + (W + 2 * B) := by linarith
  have hMulNonneg := mul_nonneg (show (0 : ℝ) ≤ g by linarith) hWNonneg
  have hGBNonneg := mul_nonneg (show (0 : ℝ) ≤ g by linarith) hBNonneg
  refine ⟨fun E _ _ _ C' p S' m hp hS' => ?_, ?_⟩
  swap
  · have h1 := mul_le_mul_of_nonneg_left hV2Spec hFinrankPos.le
    have h2 := mul_le_mul_of_nonneg_left hDiffBound (show (0 : ℝ) ≤ g by linarith)
    have h3 := mul_le_mul_of_nonneg_left (show degree3 C 1 ≤ finrank ℚ F * V₁ + B by linarith)
      (show (0 : ℝ) ≤ 4 * (g - 1) by linarith)
    linarith
  have : Algebra.IsAlgebraic ℚ E := NumberField.isAlgebraic E
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let φ : E →ₐ[F] Qbar := IsAlgClosed.lift
  let _ : Algebra E Qbar := φ.toRingHom.toAlgebra
  have hcomp : ∀ a : F, up (algebraMap F E a) = up a := fun a => φ.commutes a
  obtain ⟨j', hJPrimeEmb, hRangeIff⟩ := hIndepExt4 F K C j hExistsX n P hLogHeightLe E C' p hcomp hp
  have hx : X.x ∈ Set.range j' := (hRangeIff _).1 fun γ _ => hXSpec.rat γ fun a => γ.commutes a
  obtain ⟨E', _, _, _, hE, hESpec⟩ := (pl.plain E).2.1 Z
  obtain ⟨T, hT⟩ := pl.ext E'
  obtain ⟨D⟩ := pl.below E E' T hE
  obtain ⟨plainInst⟩ := pl.exists_primes_under_ker_containing_and_avoiding E
  obtain ⟨R, hR, hRs⟩ := HodgeIndexProperty.slot_optional_label_card_le S' fun l => m l
  obtain ⟨S'', hS1, hS2⟩ := exists_places_weighted_log_bound pl D R hMAux
  have h1 := hlo E' T S'' _ hESpec fun v hvMem => by
    have hl : (D.fin v).maximalIdeal ∈ S' := by_contra fun h => hS1 v hvMem (by rw [hR, if_neg h])
    have hq := plainInst.size (D.fin v)
    have hnm : 0 < logAbsNorm (D.fin v) := (Real.log_pos (by exact_mod_cast (plainInst.prime _).one_lt)).trans_le (plainInst.le _)
    have h := hs F K n P X s b (T.fin v) _ hXSpec (hT.fin v) (hg' ▸ hL E K C' j' hJPrimeEmb X (D.fin v) _ (plainInst.π (D.fin v))
      (T.fin v) (hg' ▸ hg) hx ⟨hT.fin v, D.t v, one_pos.trans_le (D.pos v), D.finPow v⟩
      (fun h => by rw [h, map_zero] at hq; exact (Real.exp_pos _).ne hq)
      (by rw [hq]; exact Real.exp_lt_one_iff.2 (by linarith)) (plainInst.top _) (hS' _ hl))
    have e : T.fin v M = v M := by rw [← T.finPow v, up, map_natCast (algebraMap E' Qbar)]
    rw [D.finPow, hq, ← Real.exp_mul, Real.log_exp, e] at h
    show HasUniformBoxBound g (T.fin v) X b _ (D.t v * (R (D.fin v) * logAbsNorm (D.fin v)) + Real.log (v M))
    convert h using 2
    rw [hR, if_pos hl]
    ring
  have hFinrankPos2 : (0 : ℝ) < finrank ℚ E' := by exact_mod_cast Module.finrank_pos
  have hEF : (finrank ℚ E : ℝ) = finrank F E * finrank ℚ F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm.trans (mul_comm _ _)
  have g1 : (0 : ℝ) < g - 1 := by linarith
  have h2 : (g - 1) * (∑ l ∈ S', m l * Real.log (Ideal.absNorm l.asIdeal) - finrank ℚ E * Real.log M) ≤
      finrank ℚ E * ((2 * g + 1) * (V₂ - V₁) + η * P.H + A) := by
    refine le_of_mul_le_mul_left ?_ hFinrankPos2
    have h3 := mul_le_mul_of_nonneg_left hS2 g1.le
    have h4 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (finrank ℚ E))
    rw [hRs] at h3
    linarith
  refine le_of_mul_le_mul_left ?_ g1
  have h3 := mul_le_mul_of_nonneg_left hDiffBound (show (0 : ℝ) ≤ 2 * g + 1 by linarith)
  have h4 := mul_le_mul_of_nonneg_left hBoundLog g1.le
  have h5 : 0 ≤ (g - 2) * (ε * N + (ε * (1 + d) + (8 * g + 2) * B)) := mul_nonneg (by linarith) (by positivity)
  have hProdNonneg32 : finrank ℚ F * ((2 * g + 1) * (V₂ - V₁) + η * P.H + A) + (g - 1) * (finrank ℚ F * Real.log M) ≤ (g - 1) *
      ((2 * g + 1) / (g - 1) * (degree3 C 2 - degree3 C 1) + (ε * N + (ε * (1 + d) + (8 * g + 2) * B))) := by
    rw [mul_add (g - 1 : ℝ) (_ * _), ← mul_assoc _ (_ / _), mul_div_cancel₀ _ g1.ne']
    linarith
  have h7 := mul_le_mul_of_nonneg_left hProdNonneg32 (Nat.cast_nonneg (α := ℝ) (finrank F E))
  rw [hEF] at h2
  linarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded.BmyHeightInequality

namespace ArithmeticCore.Vojta
open BogomolovMiyaokaYauTheory

theorem bmy_height_inequality_assembly : BmyInequalityReduction := fun g f l p m s d =>
  ActiveKeysBounded.BmyHeightInequality.pair2 g.place (HodgeIndexProperty.base_estimates_of_scheme_inputs g.scheme_inputs_hold g.schemeData2 g.isGalois2 g.varietyBounds g.towerInput3 g.expTower)
    (HodgeIndexProperty.curve_field_embedding_after_base_change g.scheme_inputs_hold g.place) f p m s l d

end ArithmeticCore.Vojta
