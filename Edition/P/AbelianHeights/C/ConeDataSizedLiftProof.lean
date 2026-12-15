/- Reading edition
Shows restricted polynomial ideals are monotone in the degree bound and uses this to prove
the sized cone data lift statement.
-/

module
public import P.AbelianHeights.T.ThetaConeIngredientInterfaces
public import P.Vojta.B.BoundedIntegerPolynomialClosure
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem

open MvPolynomial ArithmeticCore.V.Vojta Fintype

private theorem restrictedPolynomial_mono2 {σ : Type} {g g' : ℕ} (h : g ≤ g') {I : Ideal (MvPolynomial σ ℤ)}
    (hI : Specialization12.BoundedGeneratorsAfterInvertingFactorial g I) : Specialization12.BoundedGeneratorsAfterInvertingFactorial g' I := by
  obtain ⟨f, hf, hfProp⟩ := hI
  refine ⟨fun j => if hj : (j : ℕ) < g then f ⟨j, hj⟩ else 0, fun j => ?_, fun F hF => ?_⟩
  · by_cases hj : (j : ℕ) < g
    · simp only [hj, dite_true]
      exact ⟨(hf _).1, (polynomial_bound_properties2 σ σ g g' _ 0).1 h (hf _).2⟩
    · simp only [hj, dite_false]
      exact ⟨I.zero_mem, by simp [Bounded2]⟩
  · obtain ⟨a, ha⟩ := hfProp F hF
    obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial h
    have hle : Ideal.span (Set.range f) ≤ Ideal.span (Set.range fun j : Fin g' =>
        if hj : (j : ℕ) < g then f ⟨j, hj⟩ else 0) := by
      refine Ideal.span_mono ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨⟨j, j.2.trans_le h⟩, ?_⟩
      simp [j.2]
    refine ⟨a, ?_⟩
    have : Nat.factorial g' ^ a • F = ((q ^ a : ℕ) : MvPolynomial σ ℤ) * (Nat.factorial g ^ a • F) := by
      rw [nsmul_eq_mul, nsmul_eq_mul, hq, mul_pow]
      push_cast
      ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (hle ha)

public theorem coneDataSizedLift_holds : ConeDataSizedLift := by
  classical
  intro G G' hG g M s T R U hL hT hR hU
  have h := hG.1
  obtain ⟨_, _, _, _, -, hι, -⟩ := hT.sized
  have hCardLe : card (T.cone.θ ⊕ T.cone.η) + card (ThetaCharacteristic g M) ≤ s := by
    simpa only [Fintype.card_sum] using hι
  have hΦ : card T.cone.Φ ≤ s := by
    rw [Fintype.card_congr T.frameEquiv]
    have := hT.level
    omega
  have hgs : g ≤ s := by
    have := hT.level
    omega
  have hE : card (EvenChar g M) ≤ card (ThetaCharacteristic g M) := Fintype.card_subtype_le _
  have hk : T.cone.k₁ ≤ s * s + 3 * s + 3 := by
    rw [T.k₁_eq, thetaFrameExponent]
    have h1 := Nat.div_le_self (g * (g + 1)) 2
    have h2 : g * (g + 1) ≤ s * s + s := by nlinarith
    linarith
  have h1 : s ≤ G^[2] s := h.le_growth_iterate 2 s
  have hsG : s ≤ G' s := hG.le h1 (by norm_num)
  have hsq : (s + 3) * (s + 3) ≤ G' s := hG.le (h.val_prod_le_add (h.add_le_iterate 3 s) (h.add_le_iterate 3 s)) (by norm_num)
  have hss : s + s * s ≤ G' s := hG.le (h.val_add_le (h.up h1 (by norm_num)) (h.val_prod_le_add h1 h1)) (by norm_num)
  have mono : ∀ {σ : Type} {P : MvPolynomial σ ℤ} {t : ℕ}, t ≤ G' s → Bounded2 t P → Bounded2 (G' s) P :=
    fun {σ} {P} {t} ht hP => (polynomial_bound_properties2 σ σ t (G' s) P 0).1 ht hP
  refine ⟨?_, ⟨fun f => mono hsG (hT.forms2.1 f), fun E => mono hsG (hT.forms2.2.1 _), fun a e e' c => ?_,
    fun α => mono hsG (hU α).1⟩, ?_, fun y => ?_⟩
  · show card (T.cone.θ ⊕ T.cone.η) + card T.cone.Φ + card (EvenChar g M) + g + T.cone.k₁ ≤ G' s
    nlinarith
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hA, -⟩ :=
      polynomial_bound_properties2 (Option (ThetaCharacteristic g M)) (T.cone.θ ⊕ T.cone.η) s s (R (T.thetaEquiv a) e e' (T.thetaEquiv c)) 0
    obtain ⟨-, -, hX, -⟩ := polynomial_bound_properties2 (T.cone.θ ⊕ T.cone.η) (T.cone.θ ⊕ T.cone.η) 1 s 0 0
    refine mono hss (hA ((hR (T.thetaEquiv a) e e').1 (T.thetaEquiv c)).1 _ fun o => ?_)
    cases o with
    | none => exact hT.forms2.2.2.2
    | some b => exact (polynomial_bound_properties2 (T.cone.θ ⊕ T.cone.η) (T.cone.θ ⊕ T.cone.η) 1 s (X (Sum.inl (T.thetaEquiv.symm b))) 0).1 (by have := hL.1; omega) (hX _)
  · obtain ⟨f, hf, hfProp2, -⟩ := hT.toChartAtlas
    exact restrictedPolynomial_mono2 hsG ⟨f, fun j => ⟨(hf j).1, (hf j).2.1⟩, hfProp2⟩
  · obtain ⟨f, hf, -, hint, -⟩ := hT.toChartAtlas
    obtain ⟨q, hq, hqb, hmem⟩ := hint y
    refine ⟨q, hq, ⟨hqb.1.trans hsG, fun k => mono hsG (hqb.2 k)⟩, Ideal.span_le.2 ?_ hmem⟩
    rintro _ ⟨j, rfl⟩
    exact (hf j).1

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
