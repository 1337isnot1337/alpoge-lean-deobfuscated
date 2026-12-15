/- Reading edition
Combines quotient height estimates, factorial bounds for section mass defects, and
logarithmic scale estimates to bound torsion cut parameters under the growth hypotheses.
-/

import P.Arithmetic.P.PairedTorsionEvaluationConditions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta HeightElimination
open ArithmeticCore.NumberFields ArithmeticCore.UniformExplicitBoundsForm
open StatementData (ht)

private theorem ht_nonneg4 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem ht_div_le2 {F : Type} [Field F] [NumberField F] (x y : F) :
    ht (x / y) ≤ ht x + ht y := by
  unfold StatementData.ht
  rw [← add_div, div_eq_mul_inv x y]
  gcongr
  calc Height.logHeight₁ (x * y⁻¹) ≤ Height.logHeight₁ x + Height.logHeight₁ y⁻¹ :=
        Height.logHeight₁_mul_le _ _
    _ = Height.logHeight₁ x + Height.logHeight₁ y := by rw [Height.logHeight₁_inv]

private theorem one_le_fieldHeightConstant (F : Type) [Field F] [NumberField F] : 1 ≤ fieldConstant2 F := by
  unfold fieldConstant2 logRootDiscriminant
  have h1 : 0 ≤ Real.log (finrank ℚ F) :=
    Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  have h2 : 0 ≤ Real.log |(discr F : ℝ)| / finrank ℚ F := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Real.log_nonneg
    have h := Int.one_le_abs (NumberField.discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast h
  linarith

private theorem exists_level_bound (hF : GrowthIterationProperties) (g : ℕ) : ∃ N : ℕ, g ≤ N ∧
    importedProjectiveLevelBound 0 1 ((g + 1) ^ 3) ≤ N ∧ ∀ x, x ≤ (N + 2) ^ 14 → x ≤ importedProjectiveLevelBound 0 2 g := by
  obtain ⟨hGrowth2, -, hGrowthAux3⟩ := hF 0
  obtain ⟨hmono, hPowBound8, -, -⟩ := hGrowthAux3 (baseGrowth 0) hGrowth2
  have h1 : (g + 1) ^ 3 ≤ (baseGrowth 0)^[0 + 1] g :=
    hPowBound8 0 g (g + 1) 3 (by simp only [Function.iterate_zero, id_eq]; omega) (by norm_num)
  refine ⟨(baseGrowth 0)^[10] g, hmono 0 10 g g (by norm_num) le_rfl, ?_, ?_⟩
  · calc importedProjectiveLevelBound 0 1 ((g + 1) ^ 3) = (baseGrowth 0)^[9] ((g + 1) ^ 3) := rfl
      _ ≤ (baseGrowth 0)^[9] ((baseGrowth 0)^[1] g) := hmono 9 9 _ _ le_rfl h1
      _ = (baseGrowth 0)^[10] g := (Function.iterate_add_apply _ 9 1 g).symm
  · intro x hx
    have h2 := hPowBound8 10 g ((baseGrowth 0)^[10] g + 2) 14 (by omega) (by norm_num)
    calc x ≤ _ := hx
      _ ≤ (baseGrowth 0)^[11] g := h2
      _ ≤ (baseGrowth 0)^[81] g := hmono 11 81 g g (by norm_num) le_rfl
      _ = importedProjectiveLevelBound 0 2 g := rfl

private theorem arith_bound_pow_fourteen (N : ℕ) :
    (N * N + 1 + N + 3) * ((N * N * (N + 1) * (N + 1) + 2 + N ^ 2) * 10 * N * N) ≤
      (N + 2) ^ 14 := by
  have hm : 2 ≤ N + 2 := by omega
  calc (N * N + 1 + N + 3) * ((N * N * (N + 1) * (N + 1) + 2 + N ^ 2) * 10 * N * N)
      ≤ ((N + 2) * (N + 2)) * ((2 * ((N + 2) * (N + 2) * (N + 2) * (N + 2))) * 10 *
          (N + 2) * (N + 2)) := by
        gcongr ?_ * ((?_ * 10) * ?_ * ?_)
        · nlinarith
        · have ha : N * N * (N + 1) * (N + 1) ≤ (N + 2) * (N + 2) * (N + 2) * (N + 2) := by
            gcongr <;> omega
          have hb : 2 + N ^ 2 ≤ (N + 2) * (N + 2) * (N + 2) * (N + 2) := by
            have : 2 + N ^ 2 ≤ (N + 2) * (N + 2) := by nlinarith
            calc 2 + N ^ 2 ≤ (N + 2) * (N + 2) * 1 * 1 := by simpa using this
              _ ≤ _ := by gcongr <;> omega
          omega
        · omega
        · omega
    _ = 20 * (N + 2) ^ 8 := by ring
    _ ≤ 64 * (N + 2) ^ 8 := Nat.mul_le_mul_right _ (by norm_num)
    _ ≤ (N + 2) ^ 6 * (N + 2) ^ 8 := by
        apply Nat.mul_le_mul_right
        calc 64 = 2 ^ 6 := by norm_num
          _ ≤ (N + 2) ^ 6 := Nat.pow_le_pow_left hm 6
    _ = (N + 2) ^ 14 := by ring

section Data
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : HeightSetup F s r)

private theorem section_mass_defect_at_end : d.sectionMassDefect s = d.y := by
  rw [HeightSetup.sectionMassDefect]
  simp

private theorem shifted_defect_le_next {j : ℕ} (hj : j < s) :
    d.sectionMassDefect j + 12 * (d.K + 1) ≤ 2 * (j + 3) * (d.sectionMassDefect (j + 1) + 12 * (d.K + 1)) := by
  have hn : ¬ s ≤ j := by omega
  conv_lhs => rw [HeightSetup.sectionMassDefect]
  simp only [hn, ↓reduceIte]
  nlinarith [Nat.zero_le (j * d.K), Nat.zero_le (d.sectionMassDefect (j + 1))]

private theorem shifted_defect_factorial_bound (n : ℕ) : ∀ j, s - j = n → j ≤ s →
    (j + 2).factorial * (d.sectionMassDefect j + 12 * (d.K + 1)) ≤
      2 ^ n * (s + 2).factorial * (d.y + 12 * (d.K + 1)) := by
  induction n with
  | zero =>
    intro j hn hj
    obtain rfl : j = s := by omega
    rw [section_mass_defect_at_end]
    simp
  | succ n ih =>
    intro j hn hj
    have hjs : j < s := by omega
    have h := ih (j + 1) (by omega) (by omega)
    calc (j + 2).factorial * (d.sectionMassDefect j + 12 * (d.K + 1))
        ≤ (j + 2).factorial * (2 * (j + 3) * (d.sectionMassDefect (j + 1) + 12 * (d.K + 1))) :=
          Nat.mul_le_mul_left _ (shifted_defect_le_next d hjs)
      _ = 2 * ((j + 1 + 2).factorial * (d.sectionMassDefect (j + 1) + 12 * (d.K + 1))) := by
          rw [show j + 1 + 2 = (j + 2) + 1 by ring, Nat.factorial_succ (j + 2)]
          ring
      _ ≤ 2 * (2 ^ n * (s + 2).factorial * (d.y + 12 * (d.K + 1))) :=
          Nat.mul_le_mul_left _ h
      _ = 2 ^ (n + 1) * (s + 2).factorial * (d.y + 12 * (d.K + 1)) := by ring

private theorem sectionMassDefect_le {k : ℕ} (hk : 0 < k)
    (hT : 20 * k * (d.K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1))) ≤ d.T)
    (j : ℕ) : d.sectionMassDefect j ≤ d.T := by
  have key : d.sectionMassDefect j ≤ 2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1)) := by
    rcases le_or_gt s j with h | h
    · rw [HeightSetup.sectionMassDefect]
      simp only [h, ↓reduceIte]
      exact le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by positivity))
    · have h1 := shifted_defect_factorial_bound d (s - j) j rfl h.le
      calc d.sectionMassDefect j ≤ (j + 2).factorial * (d.sectionMassDefect j + 12 * (d.K + 1)) :=
            le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
        _ ≤ 2 ^ (s - j) * (s + 2).factorial * (d.y + 12 * (d.K + 1)) := h1
        _ ≤ 2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1)) := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)))
  calc d.sectionMassDefect j ≤ _ := key
    _ ≤ 20 * k * (d.K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1))) :=
        Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ d.T := hT

private theorem log_scale_lower_bound : d.J / (10 * d.K * d.T) ≤ d.logScale5 := by
  unfold HeightSetup.logScale5 HeightSetup.scale_transfer_props
  calc d.J / (10 * d.K * d.T) = Real.log (Real.exp (d.J / (10 * d.K * d.T))) :=
        (Real.log_exp _).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos _) (Nat.le_ceil _)

private theorem ceil_div_log_scale_le {x : ℝ} {C : ℕ} (hK : 0 < d.K) (hT : 0 < d.T) (hIndexJ : 0 < d.J)
    (hx : x ≤ C * d.J) : ⌈x / d.logScale5⌉₊ ≤ C * 10 * d.K * d.T := by
  have hK' : (0 : ℝ) < d.K := by exact_mod_cast hK
  have hT' : (0 : ℝ) < d.T := by exact_mod_cast hT
  have hq : 0 < d.J / (10 * d.K * d.T) := by positivity
  have hs := log_scale_lower_bound d
  have hpos : 0 < d.logScale5 := lt_of_lt_of_le hq hs
  rw [Nat.ceil_le, div_le_iff₀ hpos]
  push_cast
  have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  calc x ≤ C * d.J := hx
    _ = C * 10 * d.K * d.T * (d.J / (10 * d.K * d.T)) := by field_simp
    _ ≤ C * 10 * d.K * d.T * d.logScale5 := by gcongr

private theorem size_le2 {B : ℕ} (hK : 0 < d.K) (hT : 0 < d.T) (hIndexJ : 1 ≤ d.J)
    (hsr : s + r ≤ d.K) (hL : ∀ a, d.L a ≤ B * d.J) (j : ℕ) (k : Fin (s + r)) :
    d.size j k ≤ (B + d.K ^ 2) * 10 * d.K * d.T := by
  have hJNonneg : (0 : ℝ) < d.J := by linarith
  have hB : (0 : ℝ) ≤ B * d.J := by positivity
  have hlog : (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ (d.K : ℝ) ^ 2 * d.J := by
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have h3 : (((s + r) ^ 2 : ℕ) : ℝ) ≤ (d.K : ℝ) ^ 2 := by
      exact_mod_cast Nat.pow_le_pow_left hsr 2
    have h0 : (0 : ℝ) ≤ ((s + r) ^ 2 : ℕ) := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ (d.K : ℝ) ^ 2 := by positivity
    calc (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ (((s + r) ^ 2 : ℕ) : ℝ) * 1 := by gcongr
      _ ≤ (d.K : ℝ) ^ 2 * 1 := by linarith
      _ ≤ (d.K : ℝ) ^ 2 * d.J := by gcongr
  unfold HeightSetup.size
  split_ifs with h
  · apply ceil_div_log_scale_le d hK hT hJNonneg
    have hm : max (d.L ⟨k, h.2⟩) 0 ≤ B * d.J := max_le (hL _) hB
    push_cast at hlog ⊢
    linarith
  · apply ceil_div_log_scale_le d hK hT hJNonneg
    push_cast at hlog ⊢
    linarith

private theorem power_le_bound {Z : ℕ} (hDataZ : ∀ j k, d.size j k ≤ Z) (hy : ∀ j, d.sectionMassDefect j ≤ d.T)
    (j : ℕ) : d.power2 j ≤ d.T * ((s + r) * Z) + Z + (d.T + 3) * Z := by
  have hsum : ∑ i, d.size j i ≤ (s + r) * Z := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (d.size j) Z (fun i _ => hDataZ j i)
  have hsup : Finset.univ.sup (d.size j) ≤ Z := Finset.sup_le fun i _ => hDataZ j i
  have hAbsBound : d.firstColumnSize j ≤ Z := by
    unfold HeightSetup.firstColumnSize
    split_ifs
    · exact hDataZ _ _
    · exact Nat.zero_le _
  have hlast : d.previousColumnSize j ≤ Z := by
    unfold HeightSetup.previousColumnSize
    split_ifs
    · exact hDataZ _ _
    · exact Nat.zero_le _
  have h1 : d.T * ∑ i, d.size j i ≤ d.T * ((s + r) * Z) := Nat.mul_le_mul_left _ hsum
  have hyAux6 := hy j
  unfold HeightSetup.power2
  split_ifs
  · have : (d.sectionMassDefect j + 3) * d.firstColumnSize j ≤ (d.T + 3) * Z :=
      Nat.mul_le_mul (by omega) hAbsBound
    omega
  · have : d.sectionMassDefect j * d.previousColumnSize j ≤ (d.T + 3) * Z :=
      Nat.mul_le_mul (by omega) hlast
    omega

end Data

private theorem length_le_of_quotient_height_bound {F : Type} [Field F] [NumberField F] {s r g : ℕ} (d : HeightSetup F s r)
    {γ : Type} [Fintype γ] (c : γ → F) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
    {G : ℕ → ℕ} (hGrowth6 : QuotientHeightBound G)
    (hQ : ∀ a l, QuotOfSize2 ((g + 1) ^ 3) (Sum.elim c d.x) (V a l))
    (hx : ∑ l, ht (d.x l) ≤ d.K * d.J) (hsr : s + r ≤ d.K)
    (hIndexJ : height2 c + fieldConstant2 F ≤ d.J)
    (hLBound8 : ∀ a, d.L a ≤ ∑ l, ∑ b, ht (logTangentMatrix d.x V l b) + 2 * fieldConstant2 F) (a : Fin s) :
    d.L a ≤ ((d.K * d.K * (G ((g + 1) ^ 3) + 1) * (d.K + 1) + 2 : ℕ) : ℝ) * d.J := by
  set M : ℕ := G ((g + 1) ^ 3) with hMDef
  have hfe := one_le_fieldHeightConstant F
  have hc0 : 0 ≤ ∑ q, ht (c q) := Finset.sum_nonneg fun q _ => ht_nonneg4 _
  have hx0 : ∀ l, 0 ≤ ht (d.x l) := fun l => ht_nonneg4 _
  have hxl : ∀ l, ht (d.x l) ≤ d.K * d.J := fun l =>
    (Finset.single_le_sum (fun l _ => hx0 l) (Finset.mem_univ l)).trans hx
  have hWitness2 : ∑ q, ht (c q) + 1 + fieldConstant2 F ≤ d.J := by
    unfold height2 at hIndexJ; linarith
  have hJ1 : 1 ≤ d.J := by linarith
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ d.K := Nat.cast_nonneg _
  have hPointwise : ∀ l b, ht (logTangentMatrix d.x V l b) ≤ (((M + 1) * (d.K + 1) : ℕ) : ℝ) * d.J := by
    intro l b
    have h1 := hGrowth6 ((g + 1) ^ 3) F _ (Sum.elim c d.x) (V b l) (hQ b l)
    rw [Fintype.sum_sum_type] at h1
    simp only [Sum.elim_inl, Sum.elim_inr] at h1
    have h2 := ht_div_le2 (V b l) (d.x l)
    have h3 : ht (V b l) ≤ M * (d.J + d.K * d.J) := by
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hM)
    show ht (V b l / d.x l) ≤ _
    have h4 := hxl l
    push_cast
    nlinarith
  have hsum : ∑ l, ∑ b, ht (logTangentMatrix d.x V l b) ≤
      (((s + r) * s : ℕ) : ℝ) * ((((M + 1) * (d.K + 1) : ℕ) : ℝ) * d.J) := by
    calc ∑ l, ∑ b, ht (logTangentMatrix d.x V l b)
        ≤ ∑ _l : Fin s ⊕ Fin r, ∑ _b : Fin s, (((M + 1) * (d.K + 1) : ℕ) : ℝ) * d.J :=
          Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun b _ => hPointwise l b
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          ring
  have hss : (((s + r) * s : ℕ) : ℝ) ≤ ((d.K * d.K : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul hsr (by omega)
  have hP0 : (0 : ℝ) ≤ (((M + 1) * (d.K + 1) : ℕ) : ℝ) * d.J := by positivity
  have h5 := mul_le_mul_of_nonneg_right hss hP0
  have h6 : fieldConstant2 F ≤ d.J := by linarith
  calc d.L a ≤ _ := hLBound8 a
    _ ≤ ((d.K * d.K : ℕ) : ℝ) * ((((M + 1) * (d.K + 1) : ℕ) : ℝ) * d.J) + 2 * d.J := by
        linarith
    _ = _ := by push_cast; ring

theorem torsion_cut_parameter_bound : TorsionCutParameterBound := by
  intro hF hGrowth6 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC
  obtain ⟨hk, hs, hr, hsr, hDT, hApproximation, hKW, hθ, hTLowerTen, hNatDeg2, -, -, hIndexJ, hx, -, hQ, -, hMin, -, -⟩ :=
    hP
  obtain ⟨-, hmono, -, hLBound8, -⟩ := hMin
  obtain ⟨hKLower8, -, -, -⟩ := hC
  have hK : 0 < d.K := by omega
  have hT : 0 < d.T := by omega
  obtain ⟨N, hgEq2, hMN, hN⟩ := exists_level_bound hF g
  have hComp2 : (1 : ℝ) ≤ importedProjectiveLevelBound 0 2 g := by
    have : 1 ≤ importedProjectiveLevelBound 0 2 g := hN 1 (Nat.one_le_pow _ _ (by omega))
    exact_mod_cast this
  have hfe := one_le_fieldHeightConstant F
  have hc1 : 1 ≤ height2 c := by
    unfold height2
    have : 0 ≤ ∑ q, ht (c q) := Finset.sum_nonneg fun q _ => ht_nonneg4 _
    linarith
  have hJ' : height2 c + fieldConstant2 F ≤ d.J :=
    le_trans (le_mul_of_one_le_left (by linarith) hComp2) hIndexJ
  have hL := length_le_of_quotient_height_bound d c V hGrowth6 hQ hx hsr hJ' hLBound8
  have hDataZ := size_le2 d hK hT (by linarith) hsr hL
  have hy := sectionMassDefect_le d hk hTLowerTen
  have hKAux2 : d.K + 1 ≤ (d.K + 1) ^ d.K := Nat.le_self_pow hK.ne' _
  have hKN : d.K ≤ N := by omega
  have hTAux : d.T ≤ N := by omega
  have hZAux9 : (d.K * d.K * (importedProjectiveLevelBound 0 1 ((g + 1) ^ 3) + 1) * (d.K + 1) + 2 + d.K ^ 2) * 10 * d.K *
      d.T ≤ (N * N * (N + 1) * (N + 1) + 2 + N ^ 2) * 10 * N * N := by
    gcongr
  have hPolyBound4 := arith_bound_pow_fourteen N
  have hOneLeFirst : 1 ≤ d.first := le_max_left _ _
  have hFirstLe3 : d.first ≤ s := by
    refine max_le hs ?_
    calc _ ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_filter_le _ _
      _ = s := by simp
  have hScale9 : 0 ≤ d.logScale5 := by
    have := log_scale_lower_bound d
    have : 0 ≤ d.J / (10 * d.K * d.T) := by
      apply div_nonneg (by linarith)
      positivity
    linarith
  simp only [Wiring.CutParameters, HeightSetup.exists_routing]
  refine ⟨hOneLeFirst, hFirstLe3, by rw [section_mass_defect_at_end]; exact hθ, hKLower8, ?_, ?_, ?_⟩
  · intro j
    refine ⟨hN _ ?_, fun i => hN _ ?_⟩
    · refine le_trans (power_le_bound d hDataZ hy j) (le_trans ?_ hPolyBound4)
      calc d.T * ((s + r) * _) + _ + (d.T + 3) * _
          ≤ N * (N * ((N * N * (N + 1) * (N + 1) + 2 + N ^ 2) * 10 * N * N)) +
            (N * N * (N + 1) * (N + 1) + 2 + N ^ 2) * 10 * N * N +
            (N + 3) * ((N * N * (N + 1) * (N + 1) + 2 + N ^ 2) * 10 * N * N) := by
            gcongr
            omega
        _ = _ := by ring
    · refine le_trans (hDataZ j i) (le_trans hZAux9 (le_trans ?_ hPolyBound4))
      exact Nat.le_mul_of_pos_left _ (by omega)
  · intro i hi1 hDivUpper
    have hNonzero : (i : ℕ) + 1 ≠ d.first := by omega
    have hlast : d.previousColumnSize (i + 1) = d.size (i + 1) i := by
      unfold HeightSetup.previousColumnSize
      rw [dite_eq_left_of_eq_true (eq_true (by omega))]
      congr 1
    unfold HeightSetup.power2
    rw [ite_eq_right_of_eq_false _ _ (eq_false hNonzero), hlast, Nat.add_sub_cancel]
    exact le_tsub_add
  · refine ⟨d.firstColumnSize d.first, ?_, ?_⟩
    · intro i hi
      have h0 : 0 < s + r := by omega
      unfold HeightSetup.firstColumnSize
      rw [dite_eq_left_of_eq_true (eq_true h0)]
      unfold HeightSetup.size
      have ha : ((⟨0, h0⟩ : Fin (s + r)) : ℕ) < d.first ∧ ((⟨0, h0⟩ : Fin (s + r)) : ℕ) < s :=
        ⟨hOneLeFirst, hs⟩
      have hb : (i : ℕ) < d.first ∧ (i : ℕ) < s := ⟨hi, by omega⟩
      rw [dite_eq_left_of_eq_true (eq_true ha), dite_eq_left_of_eq_true (eq_true hb)]
      apply Nat.ceil_mono
      apply div_le_div_of_nonneg_right _ hScale9
      gcongr
      exact hmono (Fin.mk_le_mk.2 (Nat.zero_le _))
    · unfold HeightSetup.power2
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      exact le_tsub_add

end ArithmeticCore.FixedDegree2
