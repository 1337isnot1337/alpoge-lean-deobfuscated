/- Reading edition
Establishes congruence and block multiplication facts for integer symplectic matrices,
shows the mod four sign character is multiplicative on level two, and assembles the theta
transformation law from generators.
-/

module
public import P.AbelianHeights.T.ThetaMultiplierGeneratorReduction
public import P.AbelianHeights.T.ThetaLevelTwoTransformation

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

private lemma congruent_iff_map_zmod_eq_one {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (γ : Matrix ι ι ℤ) : IsCongruentToIdentity n γ ↔ γ.map (Int.cast : ℤ → ZMod n) = 1 := by
  constructor
  · intro h
    ext i j
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).2 (h i j)
    rw [Matrix.sub_apply, Int.cast_sub, sub_eq_zero] at this
    rw [Matrix.map_apply, this]
    by_cases hij : i = j <;> simp [one_apply, hij]
  · intro h i j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1
    have := congrFun (congrFun h i) j
    rw [Matrix.map_apply] at this
    rw [Matrix.sub_apply, Int.cast_sub, this]
    by_cases hij : i = j <;> simp [one_apply, hij]

private lemma congruent_mul {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {γ δ : Matrix ι ι ℤ} (hγ : IsCongruentToIdentity n γ) (hδ : IsCongruentToIdentity n δ) :
    IsCongruentToIdentity n (γ * δ) := by
  rw [congruent_iff_map_zmod_eq_one] at hγ hδ ⊢
  have := Matrix.map_mul (f := Int.castRingHom (ZMod n)) (L := γ) (M := δ)
  simp only [Int.coe_castRingHom] at this
  rw [this, hγ, hδ, Matrix.one_mul]

private lemma fromBlocks_congruent_mod_two {A B C D : Matrix (Fin g) (Fin g) ℤ}
    (hA : IsCongruentToIdentity 2 A) (hB : ∀ i j, (2 : ℤ) ∣ B i j) (hC : ∀ i j, (2 : ℤ) ∣ C i j)
    (hD : IsCongruentToIdentity 2 D) : IsCongruentToIdentity 2 (fromBlocks A B C D) := by
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · simpa [one_apply] using hA i j
  · simpa [one_apply] using hB i j
  · simpa [one_apply] using hC i j
  · simpa [one_apply] using hD i j

private lemma toBlocks22_mul_int (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (M * N).toBlocks₂₂ = M.toBlocks₂₁ * N.toBlocks₁₂ + M.toBlocks₂₂ * N.toBlocks₂₂ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma toBlocks21_mul (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) :
    (M * N).toBlocks₂₁ = M.toBlocks₂₁ * N.toBlocks₁₁ + M.toBlocks₂₂ * N.toBlocks₂₁ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₁, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma toBlocks22_mul (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) :
    (M * N).toBlocks₂₂ = M.toBlocks₂₁ * N.toBlocks₁₂ + M.toBlocks₂₂ * N.toBlocks₂₂ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma automorphy_factor_cocycle (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hu : IsUnit (siegelDenominator γ₂ τ).det) :
    siegelDenominator (γ₁ * γ₂) τ = siegelDenominator γ₁ (siegelAction γ₂ τ) * siegelDenominator γ₂ τ := by
  have hMapMul : (γ₁ * γ₂).map (Int.cast : ℤ → ℂ) =
      γ₁.map (Int.cast : ℤ → ℂ) * γ₂.map (Int.cast : ℤ → ℂ) := by
    simpa using Matrix.map_mul (f := Int.castRingHom ℂ) (L := γ₁) (M := γ₂)
  set G₁ := γ₁.map (Int.cast : ℤ → ℂ) with hG₁
  set G₂ := γ₂.map (Int.cast : ℤ → ℂ) with hG₂
  set τ₂ := siegelAction γ₂ τ with hτ₂
  set Q₂ := siegelDenominator γ₂ τ with hQ₂
  have h1 : τ₂ * Q₂ = G₂.toBlocks₁₁ * τ + G₂.toBlocks₁₂ := by
    rw [hτ₂, siegelAction, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
  have hDenomEq : siegelDenominator γ₁ τ₂ = G₁.toBlocks₂₁ * τ₂ + G₁.toBlocks₂₂ := rfl
  have hQ2Eq : Q₂ = G₂.toBlocks₂₁ * τ + G₂.toBlocks₂₂ := rfl
  have h2 : (G₁.toBlocks₂₁ * τ₂ + G₁.toBlocks₂₂) * Q₂ =
      G₁.toBlocks₂₁ * (τ₂ * Q₂) + G₁.toBlocks₂₂ * Q₂ := by noncomm_ring
  rw [siegelDenominator, hMapMul, toBlocks21_mul, toBlocks22_mul, hDenomEq, h2, h1, hQ2Eq]
  noncomm_ring

private def signModFour (a : ZMod 4) : ℂ := if a = 1 then 1 else -1

private lemma theta_sign_eq_sign_mod_four (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    detMod4Sign γ = signModFour ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) := rfl

private lemma sign_mod_four_mul_of_odd {a b : ZMod 4} (ha : a = 1 ∨ a = 3) (hb : b = 1 ∨ b = 3) :
    signModFour (a * b) = signModFour a * signModFour b := by
  have e : (3 : ZMod 4) * 3 = 1 := by decide
  have n : (3 : ZMod 4) ≠ 1 := by decide
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [signModFour, e, n]

private lemma congruent_toBlocks22 {n : ℕ} {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : IsCongruentToIdentity n γ) : IsCongruentToIdentity n γ.toBlocks₂₂ := fun i j => by
  simpa [toBlocks₂₂, one_apply] using h (Sum.inr i) (Sum.inr j)

private lemma det_cast_eq_one_of_congruent {n : ℕ} {D : Matrix (Fin g) (Fin g) ℤ}
    (h : IsCongruentToIdentity n D) : ((D.det : ℤ) : ZMod n) = 1 := by
  rw [congruent_iff_map_zmod_eq_one] at h
  have := RingHom.map_det (Int.castRingHom (ZMod n)) D
  simp only [Int.coe_castRingHom, RingHom.mapMatrix_apply] at this
  rw [this, h, det_one]

private lemma det_block22_mod_four_odd {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : IsCongruentToIdentity 2 γ) :
    ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) = 1 ∨ ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) = 3 := by
  have h2 := det_cast_eq_one_of_congruent (congruent_toBlocks22 h)
  have h2' : γ.toBlocks₂₂.det % 2 = 1 := by
    have := (ZMod.intCast_eq_intCast_iff' (γ.toBlocks₂₂.det) 1 2).1 (by simpa using h2)
    simpa using this
  have h4 : γ.toBlocks₂₂.det % 4 = 1 ∨ γ.toBlocks₂₂.det % 4 = 3 := by omega
  rw [← ZMod.intCast_mod (γ.toBlocks₂₂.det) 4]
  have hFourCast : ((4 : ℕ) : ℤ) = 4 := rfl
  rcases h4 with h4 | h4 <;> rw [hFourCast, h4] <;> simp

private lemma four_dvd_mul_of_even_entries {M N : Matrix (Fin g) (Fin g) ℤ} (hM : ∀ i j, (2 : ℤ) ∣ M i j)
    (hN : ∀ i j, (2 : ℤ) ∣ N i j) (i j : Fin g) : (4 : ℤ) ∣ (M * N) i j := by
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => by
    have := mul_dvd_mul (hM i k) (hN k j)
    norm_num at this
    exact this

private lemma theta_sign_mul {γ δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : IsCongruentToIdentity 2 γ) (hδ : IsCongruentToIdentity 2 δ) :
    detMod4Sign (γ * δ) = detMod4Sign γ * detMod4Sign δ := by
  have hC : ∀ i j, (2 : ℤ) ∣ γ.toBlocks₂₁ i j := fun i j => by
    simpa [toBlocks₂₁, one_apply] using hγ (Sum.inr i) (Sum.inl j)
  have hB : ∀ i j, (2 : ℤ) ∣ δ.toBlocks₁₂ i j := fun i j => by
    simpa [toBlocks₁₂, one_apply] using hδ (Sum.inl i) (Sum.inr j)
  have hBlockProdZero : (γ.toBlocks₂₁ * δ.toBlocks₁₂).map (Int.cast : ℤ → ZMod 4) = 0 := by
    ext i j
    rw [Matrix.map_apply, Matrix.zero_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 (by exact_mod_cast four_dvd_mul_of_even_entries hC hB i j)
  have hmul : ∀ M N : Matrix (Fin g) (Fin g) ℤ,
      (M * N).map (Int.cast : ℤ → ZMod 4) =
        M.map (Int.cast : ℤ → ZMod 4) * N.map (Int.cast : ℤ → ZMod 4) := fun M N => by
    simpa using Matrix.map_mul (f := Int.castRingHom (ZMod 4)) (L := M) (M := N)
  have hDetOne5 : ∀ M : Matrix (Fin g) (Fin g) ℤ,
      ((M.det : ℤ) : ZMod 4) = (M.map (Int.cast : ℤ → ZMod 4)).det := fun M => by
    simpa using RingHom.map_det (Int.castRingHom (ZMod 4)) M
  have key : (((γ * δ).toBlocks₂₂.det : ℤ) : ZMod 4) =
      ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) * ((δ.toBlocks₂₂.det : ℤ) : ZMod 4) := by
    rw [hDetOne5, hDetOne5, hDetOne5, toBlocks22_mul_int, Matrix.map_add _ Int.cast_add, hBlockProdZero, zero_add, hmul, det_mul]
  rw [theta_sign_eq_sign_mod_four, theta_sign_eq_sign_mod_four, theta_sign_eq_sign_mod_four, key,
    sign_mod_four_mul_of_odd (det_block22_mod_four_odd hγ) (det_block22_mod_four_odd hδ)]

private lemma theta_sign_eq_one_of_level_four {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : IsCongruentToIdentity 4 γ) : detMod4Sign γ = 1 := by
  rw [theta_sign_eq_sign_mod_four, det_cast_eq_one_of_congruent (congruent_toBlocks22 h)]
  simp [signModFour]

private lemma congruent_of_dvd {n m : ℕ} {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hnm : n ∣ m) (h : IsCongruentToIdentity m γ) : IsCongruentToIdentity n γ := fun i j =>
  dvd_trans (Int.natCast_dvd_natCast.2 hnm) (h i j)

private lemma inv_transpose_congruent_mod_two {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det)
    (h : IsCongruentToIdentity 2 U) : IsCongruentToIdentity 2 (U⁻¹)ᵀ := by
  rw [congruent_iff_map_zmod_eq_one] at h ⊢
  have hm := Matrix.map_mul (f := Int.castRingHom (ZMod 2)) (L := U) (M := U⁻¹)
  rw [mul_nonsing_inv _ hU] at hm
  have hm' : (U⁻¹).map (Int.cast : ℤ → ZMod 2) = 1 := by
    have h' : U.map (Int.castRingHom (ZMod 2)) = 1 := by simpa using h
    rw [h', Matrix.one_mul] at hm
    simpa using hm.symm
  rw [Matrix.transpose_map, hm', transpose_one]

private lemma generator_symplectic_level_two {δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : isLevelTwoGenerator δ) : δ ∈ symplecticGroup (Fin g) ℤ ∧ IsCongruentToIdentity 2 δ := by
  have h1 : IsCongruentToIdentity 2 (1 : Matrix (Fin g) (Fin g) ℤ) := fun i j => by simp
  have h0 : ∀ i j, (2 : ℤ) ∣ (0 : Matrix (Fin g) (Fin g) ℤ) i j := fun i j => by simp
  have h2 : ∀ (B : Matrix (Fin g) (Fin g) ℤ) i j, (2 : ℤ) ∣ (2 • B) i j := fun B i j => by
    simp [Matrix.smul_apply]
  rcases h with ⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩ | ⟨U, hU, hNorm9, rfl⟩
  · exact ⟨SymplecticGroup.fromBlocks_mem_iff.2
      ⟨by simp, by simp [hB.eq, (Commute.ofNat_right B 2).eq], by simp⟩,
      fromBlocks_congruent_mod_two h1 (h2 B) h0 h1⟩
  · exact ⟨SymplecticGroup.fromBlocks_mem_iff.2
      ⟨by simp [hB.eq, (Commute.ofNat_right B 2).eq], by simp, by simp⟩,
      fromBlocks_congruent_mod_two h1 h0 (h2 B) h1⟩
  · have hinv : U * U⁻¹ = 1 := mul_nonsing_inv _ hU
    exact ⟨SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp, by
      rw [← transpose_mul, mul_eq_one_comm.1 hinv]; simp⟩,
      fromBlocks_congruent_mod_two hNorm9 h0 h0 (inv_transpose_congruent_mod_two hU hNorm9)⟩

private lemma generator_theta_transform (hT : upperTranslationMultiplier)
    (hL : lowerTranslationMultiplier) (hU : diagonalUnitMultiplier)
    {δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (h : isLevelTwoGenerator δ) :
    ∃ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ ∧ ∃ s : ℂ, isThetaMultiplier δ τ s ∧
      s ^ 2 = detMod4Sign δ * (siegelDenominator δ τ).det := by
  rcases h with ⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩ | ⟨U, hDetOne5, hNorm9, rfl⟩
  · obtain ⟨τ, hτ, s, hs, hWitness⟩ := hT g B hB
    refine ⟨τ, hτ, s, hs, ?_⟩
    rw [hWitness, theta_sign_eq_sign_mod_four, toBlocks_fromBlocks₂₂, det_one]
    simp [signModFour]
  · obtain ⟨τ, hτ, s, hs, hWitness⟩ := hL g B hB
    refine ⟨τ, hτ, s, hs, ?_⟩
    rw [hWitness, theta_sign_eq_sign_mod_four, toBlocks_fromBlocks₂₂, det_one]
    simp [signModFour]
  · obtain ⟨τ, hτ, s, hs, hWitness⟩ := hU g U hDetOne5 hNorm9
    refine ⟨τ, hτ, s, hs, ?_⟩
    rw [hWitness, theta_sign_eq_sign_mod_four, toBlocks_fromBlocks₂₂, det_transpose]
    have hm : U.det * (U⁻¹).det = 1 := by rw [← det_mul, mul_nonsing_inv _ hDetOne5, det_one]
    congr 1
    rcases Int.isUnit_iff.1 hDetOne5 with h1 | h1
    · have : (U⁻¹).det = 1 := by rw [h1] at hm; omega
      rw [this, h1]
      simp [signModFour]
    · have : (U⁻¹).det = -1 := by rw [h1] at hm; omega
      have n : (-1 : ZMod 4) ≠ 1 := by decide
      rw [this, h1]
      simp [signModFour, n]

private lemma source_siegel_I_smul_one (g : ℕ) : sourceSiegel (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul _, ?_⟩
  have e : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [e]
  exact PosDef.one

theorem theta_level_two_transform2 : normalizedMultiplierFromGenerators := by
  intro hC hFirstAux hSecondAux hT hL hU g
  have hDeltaClaim : ∀ δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, isLevelTwoGenerator δ →
      ∀ τ, sourceSiegel τ → ∀ s, isThetaMultiplier δ τ s →
        s ^ 2 = detMod4Sign δ * (siegelDenominator δ τ).det := by
    intro δ hδ τ hτ s hs
    obtain ⟨hDeltaSymp, h2⟩ := generator_symplectic_level_two hδ
    obtain ⟨c, hc⟩ := hC g δ hDeltaSymp h2
    obtain ⟨τ₀, hTau0Mem, s₀, hs₀, hWitness⟩ := generator_theta_transform hT hL hU hδ
    have hDenomDetNe : (siegelDenominator δ τ₀).det ≠ 0 :=
      (symplectic_action_well_defined g δ hDeltaSymp τ₀ hTau0Mem).1.ne_zero
    have hc0 : c = detMod4Sign δ := by
      have h := hc τ₀ hTau0Mem s₀ hs₀
      rw [hWitness] at h
      exact (mul_right_cancel₀ hDenomDetNe h).symm
    rw [hc τ hτ s hs, hc0]
  have key : ∀ δ ∈ Submonoid.closure {δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ |
      isLevelTwoGenerator δ}, δ ∈ symplecticGroup (Fin g) ℤ ∧ IsCongruentToIdentity 2 δ ∧
        ∀ τ, sourceSiegel τ → ∀ s, isThetaMultiplier δ τ s →
          s ^ 2 = detMod4Sign δ * (siegelDenominator δ τ).det := by
    intro δ hδ
    induction hδ using Submonoid.closure_induction_left with
    | one =>
      have h1 : isLevelTwoGenerator (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :=
        Or.inl ⟨0, Matrix.isSymm_zero, by simp [fromBlocks_one]⟩
      exact ⟨(generator_symplectic_level_two h1).1, (generator_symplectic_level_two h1).2, hDeltaClaim 1 h1⟩
    | mul_left x hx y hy ih =>
      obtain ⟨hySymplectic, hy2, hyRest⟩ := ih
      obtain ⟨hxSymplectic, hx2⟩ := generator_symplectic_level_two hx
      have hxy : x * y ∈ symplecticGroup (Fin g) ℤ := mul_mem hxSymplectic hySymplectic
      have hxy2 : IsCongruentToIdentity 2 (x * y) := congruent_mul hx2 hy2
      refine ⟨hxy, hxy2, fun τ hτ s hs => ?_⟩
      obtain ⟨hDenomUnit, hySiegel, -⟩ := symplectic_action_well_defined g y hySymplectic τ hτ
      have hDetUnit : IsUnit (siegelDenominator y τ).det := hDenomUnit
      have hyS : sourceSiegel (siegelAction y τ) := hySiegel
      obtain ⟨s₂, -, hs₂⟩ := exists_nonzero_theta_scalar hySymplectic hy2 hτ
      obtain ⟨s₁, -, hs₁⟩ := exists_nonzero_theta_scalar hxSymplectic hx2 hyS
      have h12 := hFirstAux g x y hxSymplectic hySymplectic τ hτ s₁ s₂ hs₁ hs₂
      obtain ⟨c, hc⟩ := hC g (x * y) hxy hxy2
      have hss : s ^ 2 = (s₁ * s₂) ^ 2 := by rw [hc τ hτ s hs, hc τ hτ _ h12]
      rw [hss, mul_pow, hDeltaClaim x hx _ hyS s₁ hs₁, hyRest τ hτ s₂ hs₂, automorphy_factor_cocycle x y τ hDetUnit,
        det_mul, theta_sign_mul hx2 hy2]
      ring
  refine ⟨4, by norm_num, fun γ hγ h4 => ?_⟩
  have h2 : IsCongruentToIdentity 2 γ := congruent_of_dvd (by norm_num) h4
  obtain ⟨-, -, hQ⟩ := key γ (hSecondAux g γ hγ h2)
  have hτ := source_siegel_I_smul_one g
  obtain ⟨s, -, hs⟩ := exists_nonzero_theta_scalar hγ h2 hτ
  refine ⟨_, hτ, s, hs, ?_⟩
  rw [hQ _ hτ s hs, theta_sign_eq_one_of_level_four h4, one_mul]

end ArithmeticCore.AbelianHeights2
