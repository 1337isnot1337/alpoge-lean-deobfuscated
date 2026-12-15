/- Reading edition
Bounds symmetric coordinate norms by matrix entries and recovers any symmetric period as a
perturbation of another, then combines covering inputs into a uniform level statement.
-/

module
public import P.AbelianHeights.T.ThetaValueLocalApproximation

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g : ℕ}

private def diagWeight2 (p : SymmetricIndex g) : ℂ := if p.1.1 = p.1.2 then 1 / 2 else 1

private def symmetricCoord2 (p : SymmetricIndex g) (X : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  diagWeight2 p * X p.1.1 p.1.2

private lemma sum_symmetricCoord_smul_direction2 {X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm) :
    ∑ p : SymmetricIndex g, symmetricCoord2 p X • symmetricDirection p = X := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single (⟨(min a b, max a b), min_le_max⟩ : SymmetricIndex g)]
  · simp only [Matrix.smul_apply, symmetricDirection, Matrix.add_apply, Matrix.single_apply,
      symmetricCoord2, diagWeight2, smul_eq_mul]
    rcases lt_trichotomy a b with h | rfl | h
    · simp [min_eq_left h.le, max_eq_right h.le, h.ne, h.ne']
    · simp; ring
    · simp [min_eq_right h.le, max_eq_left h.le, h.ne, h.ne', hX.apply a b]
  · rintro ⟨⟨j, k⟩, hjk⟩ _ hEntry
    simp only [Matrix.smul_apply, symmetricDirection, Matrix.add_apply, Matrix.single_apply,
      smul_eq_mul]
    have h1 : ¬ (j = a ∧ k = b) := by
      rintro ⟨rfl, rfl⟩; exact hEntry (Subtype.ext (by simp [min_eq_left hjk, max_eq_right hjk]))
    have h2 : ¬ (k = a ∧ j = b) := by
      rintro ⟨rfl, rfl⟩; exact hEntry (Subtype.ext (by simp [min_eq_right hjk, max_eq_left hjk]))
    simp [h1, h2]
  · simp

private lemma norm_diagWeight_le_one (p : SymmetricIndex g) : ‖diagWeight2 p‖ ≤ 1 := by
  unfold diagWeight2
  split_ifs <;> norm_num

private lemma norm_symmetricCoords_lt {X : Matrix (Fin g) (Fin g) ℂ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ i j, ‖X i j‖ < ε) : ‖fun p : SymmetricIndex g => symmetricCoord2 p X‖ < ε := by
  rw [pi_norm_lt_iff hε]
  intro p
  unfold symmetricCoord2
  rw [norm_mul]
  calc ‖diagWeight2 p‖ * ‖X p.1.1 p.1.2‖ ≤ 1 * ‖X p.1.1 p.1.2‖ := by
        gcongr
        exact norm_diagWeight_le_one p
    _ < ε := by rw [one_mul]; exact h _ _

private lemma perturbedPeriod_symmetricCoords_diff {τ τ'' : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hSymm14 : τ''.IsSymm) : perturbedPeriod τ (fun p => symmetricCoord2 p (τ'' - τ)) = τ'' := by
  unfold perturbedPeriod
  rw [sum_symmetricCoord_smul_direction2 (hSymm14.sub hτ)]
  abel

theorem period_cover_assembly : localLiftImpliesConclusion := by
  intro hReach hExistsT hReductionInput g
  obtain ⟨M₁, hM₁, hFirstCover⟩ := hReach g
  obtain ⟨M₂, hM₂, hSecondCover⟩ := hReductionInput g
  refine ⟨4 * M₁ * M₂, Nat.mul_pos (Nat.mul_pos (by norm_num) hM₁) hM₂,
    fun M hM hdvd τ z₀ hτ hz₀ U hU => ?_⟩
  have h1 : M₁ ∣ M := dvd_trans ⟨4 * M₂, by ring⟩ hdvd
  have h2 : M₂ ∣ M := dvd_trans (Dvd.intro_left _ rfl) hdvd
  have h4 : 4 ∣ M := dvd_trans ⟨M₁ * M₂, by ring⟩ hdvd
  obtain ⟨T, hT, hTSpec⟩ := hExistsT g M hM h4 τ hτ
  obtain ⟨c, hc⟩ := hz₀
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨O₂, hO2Open, hO2Spec⟩ := hSecondCover M hM h2 τ z₀ hτ ⟨c, hc⟩ ε hε
  let O₁ : Set (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → ℂ) :=
    {x | eval (fun c => x (Sum.inl c)) (characteristicMonomial T) ≠ 0} ∩ {x | x (Sum.inr c) ≠ 0}
  have hO1Open : IsOpen O₁ := by
    refine IsOpen.inter (isOpen_ne_fun ?_ continuous_const)
      (isOpen_ne_fun (continuous_apply _) continuous_const)
    exact (MvPolynomial.continuous_eval (characteristicMonomial T)).comp
      (continuous_pi fun c => continuous_apply _)
  have hp₀ : thetaConstantsAndValues M τ z₀ ∈ O₁ := ⟨hTSpec, hc⟩
  refine ⟨O₁ ∩ O₂, Filter.inter_mem (hO1Open.mem_nhds hp₀) hO2Open, ?_⟩
  rintro x ⟨hXBound, hxConditions, hxExtra⟩
  obtain ⟨τ', hτ', z, s, r, rfl⟩ := hFirstCover M hM h1 x hXBound ⟨T, hT, hxConditions.1⟩ ⟨c, hxConditions.2⟩
  obtain ⟨τ'', z', s', r', hSymm14, heq, hSPrime, hRPrime, hZPrime, hrε⟩ := hO2Spec τ' z s r hτ' hxExtra
  refine ⟨(fun p => symmetricCoord2 p (τ'' - τ), z', s', r'), hball ?_, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff, Prod.dist_eq,
      max_lt_iff, dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm, sub_zero]
    refine ⟨norm_symmetricCoords_lt hε fun i j => ?_, (pi_norm_lt_iff hε).2 fun j => ?_, hZPrime, hrε⟩
    · simpa only [Matrix.sub_apply] using hSPrime i j
    · simpa only [Pi.sub_apply] using hRPrime j
  · show scaledThetaConstantsAndValues M (perturbedPeriod τ _) z' s' r' = _
    rw [perturbedPeriod_symmetricCoords_diff hτ.1 hSymm14.1]
    exact heq

end ArithmeticCore.AbelianHeights2
