/- Reading edition
Derives an explicit bound g ≤ 10³⁰·k from a numerical inequality on genus and dimensions,
shows unit subobject norms are positive on nonzero vectors, and assembles the core.
-/

import P.Arithmetic.P.PairArgumentStepStatements
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas
import P.Arithmetic.P.PlaceOrderAndDivisorDegreeBasics

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Pair

open Module IntermediateField
open scoped NNReal

theorem genus_le_of_numeric_bound {g k n s h m twelveLambdaSubMeanDelta : ℝ} (hg : 10 ^ 20 ≤ g) (hk : 0 ≤ k) (hh : 0 ≤ h) (hm : h + 2 ≤ k * m)
    (hm0 : 0 ≤ m) (hka : twelveLambdaSubMeanDelta ≤ 20 * h) (hn : 400 * g ≤ n) (hs : s ≤ 399 * g) (hn' : n ≤ 2 * s)
    (H : -(100 * (200 * (2 * 10 ^ 18 * h + 1) / g + 1 / g) * n) + (n - s) * m ≤ n * (200 * twelveLambdaSubMeanDelta / (2 * g - 2))) :
    g ≤ 10 ^ 30 * k := by
  have hgPos4 : 0 < g := by linarith [show (0 : ℝ) < 10 ^ 20 by positivity]
  have g2 : 2 ≤ g := by linarith [show (2 : ℝ) < 10 ^ 20 by norm_num]
  have e1 : 200 * twelveLambdaSubMeanDelta / (2 * g - 2) ≤ 4000 * h / g := div_le_div₀ (by positivity) (by linarith) hgPos4 (by linarith)
  have e2 : n / g ≤ 800 := by rw [div_le_iff₀ hgPos4]; linarith
  have hProdLe32 : g * m ≤ n / g * (4 * 10 ^ 22 * h + 20100 + 4000 * h) := by
    have a1 : g * m ≤ (n - s) * m := mul_le_mul_of_nonneg_right (by linarith) hm0
    have a2 : n * (200 * twelveLambdaSubMeanDelta / (2 * g - 2)) ≤ n * (4000 * h / g) := mul_le_mul_of_nonneg_left e1 (by linarith)
    have a3 : n / g * (4 * 10 ^ 22 * h + 20100 + 4000 * h) =
        100 * (200 * (2 * 10 ^ 18 * h + 1) / g + 1 / g) * n + n * (4000 * h / g) := by field_simp; ring
    linarith
  have hGMulLe : g * m ≤ 10 ^ 30 * (h + 2) := by
    have : n / g * (4 * 10 ^ 22 * h + 20100 + 4000 * h) ≤ 800 * (4 * 10 ^ 22 * h + 20100 + 4000 * h) :=
      mul_le_mul_of_nonneg_right e2 (by positivity)
    linarith
  have hGMulHLe : g * (h + 2) ≤ 10 ^ 30 * k * (h + 2) := by
    have := mul_le_mul_of_nonneg_left hm hgPos4.le
    have := mul_le_mul_of_nonneg_left hGMulLe hk
    nlinarith
  exact le_of_mul_le_mul_right hGMulHLe (by linarith)

theorem pos_of_unitSubobject_ne_zero {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
    {W : Submodule Ω V} (h : HasOrthogonalBasis b ν W) {v : V} (hWitness : v ∈ W) (h0 : v ≠ 0) : 0 < ν v := by
  obtain ⟨r, e, rfl, he⟩ := h
  obtain ⟨a, rfl⟩ := IsOrthonormal2.mem_span_of v hWitness
  rw [he a, pos_iff_ne_zero]
  refine fun hz => h0 (Finset.sum_eq_zero fun i _ => ?_)
  have : b (a i) ≤ 0 := hz ▸ Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
  rw [(Valuation.zero_iff b).1 (le_zero_iff.1 this), zero_smul]

theorem core_of_auxiliary_results : CoreOfAuxiliaryResults := by
  intro cl al bu bu2 co two twist choose cut conj hExistsNu diag dual exists_nu_prime L Ω F _ _ _ _ _ _ t hb h2 C hg r d₀ d a₀ a hS hσ
  obtain ⟨h0, hka, hV, hint⟩ := co L Ω F t hb h2 C hg r d₀ d a₀ a hS
  obtain ⟨-, -, -, hTwist⟩ := bu2 L Ω F t hb h2 C
  obtain ⟨hPairNorm, h1, hPairing⟩ := choose L Ω t hb C.N
  obtain ⟨σ, hMapEq, hm⟩ := hPairing fun h => by linarith [h1 h]
  obtain ⟨F', _, _, _, X', j, hj, hg', hR⟩ := twist Ω F C.X σ.toRingEquiv
  obtain ⟨ν', hNuMem, hNuSpec⟩ := exists_nu_prime L Ω F t hb h2 C σ F' j hMapEq hj
  obtain ⟨e, hLinIndep, hEMem, hef, hValueLift⟩ := dual L Ω F t hb h2 C r d₀ d a₀ a hS
  have hb2 := bu L Ω F t hb h2 C
  have hMean := al.mean L Ω t hb
  have heR : ∀ i, e i ∈ C.X.R 2 0 := fun i => by simpa [Pi.single_apply] using (hValueLift (Pi.single i 1)).1
  have T := (hNuMem 2 le_rfl r e hLinIndep heR hef).1
  obtain ⟨hD, hD0⟩ := diag L Ω t hb C.N σ F F' r _ _ _ e T fun b c i => by
    obtain ⟨hBoundedPreds, hIsFormula, hEvalAd⟩ := hValueLift c
    exact (hEvalAd i ▸ hint b i _ hBoundedPreds hIsFormula).trans ((hb2 2 le_rfl).2.2.2.1 b _ hBoundedPreds).1
  set D := Submodule.span Ω (Set.range fun i => (e i, j.toAddEquiv (e i))) with hDDef
  have hConj := (conj L Ω t hb C.N σ F F' r _ _ _ e T).1
  have hDBound : D ≤ both Ω j.toAddEquiv e := by
    rw [hDDef, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨Submodule.subset_span ⟨i, rfl⟩, Submodule.subset_span ⟨i, rfl⟩⟩
  have hDegreeSub := (al.degree L Ω t hb (F × F') F F).sub _ _ _ (hExistsNu L Ω t hb C.N σ F F' r _ _ _ e T).1 hDBound
  have hFinrankD : finrank Ω D = r := by
    have : LinearIndependent Ω fun i => (e i, j.toAddEquiv (e i)) := .of_comp (LinearMap.fst Ω F F') hLinIndep
    rw [hDDef, finrank_span_eq_card this, Fintype.card_fin]
  set g := genus2 Ω F with hgDef
  have hGLarge : (10 : ℝ) ^ 20 ≤ g := by exact_mod_cast hg
  have hgPos4 : (0 : ℝ) < g := by linarith [show (0 : ℝ) < 10 ^ 20 by positivity]
  obtain ⟨U, hU, hc, hCut⟩ := (cut L Ω t hb _ _ D hDegreeSub).1 (200 * (2 * 10 ^ 18 * C.N.degreeDefect + 1) / g) (1 / g)
    (by positivity) (by positivity) hD0
  have hRankBound : 200 * r ≤ 200 * finrank Ω U + g := by
    have e1 : 1 / (g : ℝ) ≤ 1 := by rw [div_le_one hgPos4]; linarith [show (1 : ℝ) < 10 ^ 20 by norm_num]
    rw [hFinrankD, div_mul_eq_mul_div, div_le_iff₀ hgPos4] at hc
    rw [← hEMem] at hV
    have e2 : (2 * 10 ^ 18 * C.N.degreeDefect + 1) * (200 * ((r : ℝ) - finrank Ω U)) ≤ (2 * 10 ^ 18 * C.N.degreeDefect + 1) * g := by
      refine le_trans (le_of_eq (by ring)) (hc.trans (mul_le_mul_of_nonneg_right (by linarith) hgPos4.le))
    have hProdLe32 := le_of_mul_le_mul_left e2 (by positivity)
    have : (200 : ℝ) * r ≤ 200 * finrank Ω U + g := by linarith
    exact_mod_cast this
  have hGood : AdmissibleFramePair C.X X' g U := by
    refine ⟨⟨rfl, hg'⟩, ⟨fun ψ => ?_⟩, hU.trans ?_, fun u hu h => ?_⟩
    · obtain ⟨c, hCMem, hc'⟩ := hMapEq
      refine hc' (hσ σ (j.trans ψ.symm.toRingEquiv) (fun c => ?_) c hCMem)
      simp [hj]
    · rw [hDDef, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨heR i, (hR 2 _).1 (heR i)⟩
    · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hU hu)
      have : ∀ i, c i = 0 := by
        rcases h with h | h
        · exact Fintype.linearIndependent_iff.1 hLinIndep c (by simpa [Prod.fst_sum] using h)
        · exact Fintype.linearIndependent_iff.1 hConj c (by simpa [Prod.snd_sum] using h)
      simp [this]
  have hcard := hS.card
  have hrank := two Ω F F' C.X X' g U hGood (g / 100) (by omega) (by omega) (by omega)
  obtain ⟨s, f, hfi, hInj, hff, hle, hN⟩ := hNuSpec r e U _ hLinIndep heR hef (hU.trans hDBound) hCut 99
  rw [show (2 : ℤ) * (((99 : ℕ) : ℤ) + 1) = 200 by norm_num] at hInj hN
  rw [show 99 + 1 = 100 from rfl] at hle hN
  generalize (U ^ 100 : Submodule Ω (F × F')) = J at hle hN hrank
  have T' := (hNuMem 200 (by norm_num) s f hfi (fun i => hInj ▸ Submodule.subset_span ⟨i, rfl⟩) hff).1
  obtain ⟨hPa, -, hP⟩ := hExistsNu L Ω t hb C.N σ F F' s _ _ _ f T'
  obtain ⟨hν, hBound, -, hcmp, -⟩ := hb2 200 (by norm_num)
  have g1 : (0 : ℝ) < 2 * g - 2 := by linarith [show (2 : ℝ) < 10 ^ 20 by norm_num]
  have key := hP _ hle (200 * C.twelveLambdaSubMeanDelta / (2 * g - 2)) fun v hWitness hWLe => by
    rw [hInj] at hWitness
    have dl := al.degree L Ω t hb F F F
    have m1 : vectorDegree (C.hat 200) v ≤ vectorDegree (C.ν 200) v := hMean.linear2.mono hMean.both (dl.line _ _ v hBound hWitness hWLe).1
      (dl.line _ _ v hν hWitness hWLe).1 fun b => neg_log_le_of_le (pos_of_unitSubobject_ne_zero (hν.1 b) hWitness hWLe) (hcmp b v hWitness).1
    have hValBound := hTwist 200 (by norm_num) v hWitness hWLe
    rw [le_div_iff₀ g1]
    push_cast at hValBound
    nlinarith
  have hbot := hN ⊥ bot_le
  rw [(cut L Ω t hb _ _ _ hPa).2.2.2, finrank_bot] at hbot
  have hs : (s : ℤ) ≤ 399 * g := by
    have e1 : ((200 : ℤ) • C.X.K + 0).indexWeight = 200 * (2 * g - 2) := by rw [add_zero, Divisor2.degree_zsmul, cl.degreeAdd]
    have e2 := cl.weightData Ω F ((200 : ℤ) • C.X.K + 0) (by rw [e1]; omega)
    have hProdLe32 : finrank Ω (C.X.R 200 0) = s := by rw [← hInj, finrank_span_eq_card hfi, Fintype.card_fin]
    rw [e1, show finrank Ω (riemannRochSpace2 Ω ((200 : ℤ) • C.X.K + 0)) = s from hProdLe32] at e2
    omega
  have hn' : finrank Ω J ≤ 2 * s := by
    have e1 : both Ω j.toAddEquiv f ≤ .span Ω (Set.range (Sum.elim (fun i => (f i, 0)) fun i => (0, j (f i)))) := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hx
      obtain ⟨c', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hy
      exact (Submodule.mem_span_range_iff_exists_fun Ω).2 ⟨Sum.elim c c', by
        simp [Fintype.sum_sum_type, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]⟩
    have := Module.Finite.span_of_finite Ω
      (Set.finite_range (Sum.elim (fun i => ((f i, 0) : F × F')) fun i => (0, j (f i))))
    refine (Submodule.finrank_mono (hle.trans e1)).trans ((finrank_range_le_card _).trans ?_)
    simp [two_mul]
  have hm0 : 0 ≤ mean2 (symmetricScale C.N σ) := hMean.linear2.nonneg _ (hPairNorm σ hMapEq) fun b => by
    unfold symmetricScale
    split_ifs
    exacts [(hMean.exists_local_uniformizer_pow_factorization C.N b).1.le, le_rfl]
  have fin := genus_le_of_numeric_bound (n := finrank Ω J) (s := s) hGLarge (Nat.cast_nonneg _) h0 hm hm0 hka
    (by exact_mod_cast hrank) (by exact_mod_cast hs) (by exact_mod_cast hn') (by
      push_cast at hbot key
      linarith)
  exact_mod_cast fin

end ArithmeticCore.ValuedFunctionFields.Pair
