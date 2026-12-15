/- Reading edition
Shows that a factorial with unit absolute value forces smaller factorials to be units, and
assembles curve height data into a uniform archimedean entropy bound.
-/

import P.SurfaceInequalities.P.ProofPlanStatementsForCurveBounds
import P.SurfaceInequalities.W.WeightSetsBoxesAndHeightBounds

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

structure PlaneCurveData (g n : ℕ) : Type 1 where
  (F K : Type)
  [i₁ : Field F]
  [i₂ : NumberField F]
  [i₃ : Algebra F Qbar]
  [i₄ : Field K]
  [i₅ : Algebra Qbar K]
  [i₆ : IsCurveFunctionField Qbar K]
  C : GaloisEquivariantPlaneModel F K n
  genus2 : genus2 Qbar K = g

attribute [instance] PlaneCurveData.i₁ PlaneCurveData.i₂ PlaneCurveData.i₃ PlaneCurveData.i₄ PlaneCurveData.i₅ PlaneCurveData.i₆

theorem factorial_val_eq_one_of_le {v : AbsoluteValue Qbar ℝ} (hWitness : IsNonarchimedean v) {L N : ℕ} (h : L ≤ N)
    (h1 : v (N.factorial : Qbar) = 1) : v (L.factorial : Qbar) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h
  have le (n : ℕ) : v (n : Qbar) ≤ 1 := hWitness.apply_natCast_le_one_of_isNonarchimedean (by simp) (by simp)
  rw [hc, Nat.cast_mul, map_mul] at h1
  nlinarith [le L.factorial, le c, v.nonneg (L.factorial : Qbar), v.nonneg (c : Qbar)]

theorem archimedean_from_scales : UniformFrameOfControlledApprox := by
  intro hp hTendstoCoeffSumSmul sp hBoundsPull hDown hAevalMemReduction cl g n n₀ n₁ hg h₀ h₁
  suffices h : ∃ N : ℕ, ∀ c : PlaneCurveData g n, ∃ (L : ℕ) (X : Frame Qbar c.K) (s : ℕ) (b : Fin s → Qbar)
      (e : ∀ w, Fin (dim g w) → c.K), IsNormalizedFrameData g n₀ n₁ N L c.C.z X b e ∧ HasArithmeticBounds c.C g n₀ n₁ N X b e N by
    obtain ⟨N, h⟩ := h
    exact ⟨N, N, N.cast_nonneg, fun F K _ _ _ _ _ _ C hC => h ⟨F, K, C, hC⟩⟩
  by_contra hc
  rw [not_exists] at hc
  choose c hc using fun N => not_forall.mp (hc N)
  obtain ⟨k₀, F₀, _, _, _, _, _, φ, Φ, z₀, a₀, hl, hz₀, hz, halg⟩ := sp.construct2 ℕ (hyperfilter ℕ) Qbar (fun i => (c i).K)
    (fun i => (c i).C.z) (fun i => (c i).C.G) n (Fin (n + 1) × Fin (n + 1)) (fun t i => (c i).C.G.coeff (box t))
    (fun i => (c i).C.coeff_bounds2) fun μ h0 h1 => by
      obtain ⟨t, rfl⟩ := exists_box_eq μ h0 h1
      exact ⟨t, fun _ => rfl⟩
  have : IsAlgClosed k₀ := IsCurveFunctionField.isAlgClosed2 F₀
  obtain ⟨σ, hσ⟩ := sp.slot_optional_label_card_le ℕ _ k₀ F₀ Qbar _ φ Φ hl
  obtain ⟨N, L, X₀, s, b, e, hex, hf⟩ := hBoundsPull k₀ F₀ z₀ g n₀ n₁ hz₀ (fun X₀ => by
    obtain ⟨X, hX⟩ := sp.frames ℕ _ k₀ F₀ Qbar _ φ Φ hl X₀
    obtain ⟨i, hi⟩ := (sp.canon ℕ _ k₀ F₀ Qbar _ φ Φ hl X₀ X σ hX hσ).2.2.exists
    exact hi.symm.trans (c i).genus2) hg h₀ h₁
  obtain ⟨X, hX⟩ := sp.frames ℕ _ k₀ F₀ Qbar _ φ Φ hl X₀
  obtain ⟨C₁, hC₁⟩ := cl ℕ _ k₀ φ _ a₀ hl.const halg _ F₀ _ Φ X₀ X g n₀ n₁ N L z₀ s b e rfl hl hX hf
  obtain ⟨C₂, hC₂⟩ := hTendstoCoeffSumSmul.exists_const_bound ℕ _ k₀ φ _ a₀ hl.const halg _ b
  obtain ⟨i, h1, h2, h3, h4, h5, hIndexAux, h7, hAuxBound⟩ := (hz.and <| hC₁.and <| hC₂.and <|
    (hDown ℕ _ k₀ F₀ Qbar _ φ Φ hl X₀ X σ hX hσ g n₀ n₁ N L z₀ s b e hf).and <|
    ((sp.selection4 ℕ _ k₀ F₀ Qbar _ φ Φ hl X₀ X σ hX hσ s b).2 hex).and <|
    (eventually_ge_hyperfilter C₁).and <| (eventually_ge_hyperfilter C₂).and (eventually_ge_hyperfilter N)).exists
  rw [funext h1.1] at h4
  rw [funext h1.2] at h2 h3
  have hN : N ≤ i := by exact_mod_cast hAuxBound
  have hMonoBound := h4.mono hN
  obtain ⟨r1, r2⟩ := hAevalMemReduction n _ _ (c i).C g n₀ n₁ N L _ s _ _ h4 h5
  obtain ⟨t1, t2⟩ := coeff_height_nonneg_le hp (c i).C (box (n := n))
  have le (C : ℝ) (hC : C ≤ i) : C * (ht (fun t => (c i).C.G.coeff (box (n := n) t)) + 1) ≤ i * ((c i).C.H + 1) :=
    mul_le_mul hC (by linarith) (by linarith) (by positivity)
  obtain ⟨M, m1, hMSpec, hMAux⟩ := h2 (c i).F fun t => (h1.2 t).symm ▸ (c i).C.rat _
  exact hc i ⟨L, _, s, _, _, hMonoBound, h4.branch, hMonoBound.card, h4.ne, r1, r2, h3.trans (le _ h7), M, m1,
    hMSpec.trans (mul_le_mul_of_nonneg_left (le _ hIndexAux) (by positivity)),
    fun v hWitness h => hMAux v hWitness (factorial_val_eq_one_of_le hWitness hMonoBound.vanishing_weights.2 h)⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData
