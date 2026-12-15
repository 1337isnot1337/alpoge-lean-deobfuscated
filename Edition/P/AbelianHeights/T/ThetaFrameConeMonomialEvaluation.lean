/- Reading edition
Places theta frame coordinates in the scaled cone and evaluates lifted characteristic
monomials on their theta coordinates to combine the assumed level and existence
conditions.
-/

module

public import P.AbelianHeights.T.ThetaFrameConeIdealAndClosure

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex MvPolynomial

private theorem source_siegel_I_smul_one2 (g : ℕ) : sourceSiegel (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨(Matrix.isSymm_one).smul I, ?_⟩
  have h : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [h]
  exact Matrix.PosDef.one

private theorem thetaFrameCoordinates_mem_cone {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : sourceSiegel τ) : thetaFrameCoordinates M τ ∈ thetaConeSet g M := by
  refine ⟨τ, hτ, 1, ?_⟩
  funext y
  cases y <;> simp [thetaFrameCoordinates]

private theorem eval_rename_characteristicMonomial {g M : ℕ} (T : Finset (ThetaCharacteristic g M))
    (x : ThetaCharacteristic g M ⊕ Frame g M → ℂ) :
    eval x (rename Sum.inl (characteristicMonomial T)) = eval (fun c => x (Sum.inl c)) (characteristicMonomial T) := by
  rw [eval_rename]
  rfl

theorem theta_cone_monomial_of_level_data : zeroLocusDescriptionConsequence := by
  intro hBaseLevel hExistsT g
  obtain ⟨M₀, hBaseLevelPos, hM⟩ := hBaseLevel g
  refine ⟨4 * M₀, by omega, fun M hMPos hdvd => ?_⟩
  have h4 : 4 ∣ M := dvd_trans (dvd_mul_right 4 M₀) hdvd
  have hBaseLevelDvdM : M₀ ∣ M := dvd_trans (dvd_mul_left M₀ 4) hdvd
  obtain ⟨T, hT, hTSpec⟩ := hExistsT g M hMPos h4 _ (source_siegel_I_smul_one2 g)
  refine ⟨rename Sum.inl (characteristicMonomial T), ⟨_, source_siegel_I_smul_one2 g, ?_⟩, fun x hx hxh => ?_⟩
  · rw [eval_rename_characteristicMonomial]
    exact hTSpec
  · have hz : x ∈ zeroLocus ℂ (thetaConeIdeal g M) := by
      intro p hp
      change eval x p = 0
      exact hx p fun τ hτ => hp _ (thetaFrameCoordinates_mem_cone (M := M) hτ)
    rw [eval_rename_characteristicMonomial] at hxh
    obtain ⟨τ, hτ, s, hs⟩ := hM M hMPos hBaseLevelDvdM x hz ⟨T, hT, hxh⟩
    exact ⟨τ, hτ, s, hs⟩

end ArithmeticCore.AbelianHeights2
