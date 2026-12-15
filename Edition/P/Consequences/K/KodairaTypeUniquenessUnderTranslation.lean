/- Reading edition
Organizes coefficient divisibility conditions into nested stages and uses translation
invariants and assumed separation results to establish uniqueness of the assigned
reduction type.
-/

module

public import P.Consequences.T.TateReductionAndConductorSpecifications

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem IsStrictChange.symm {W W' : WeierstrassCurve ℤ_[p]} (h : IsStrictChange W W') :
    IsStrictChange W' W := by
  obtain ⟨r, s, t, rfl⟩ := h
  set C : VariableChange ℤ_[p] := ⟨1, r, s, t⟩
  have hu : C⁻¹.u = 1 := inv_one
  have hC : (⟨1, C⁻¹.r, C⁻¹.s, C⁻¹.t⟩ : VariableChange ℤ_[p]) = C⁻¹ := by rw [← hu]
  exact ⟨C⁻¹.r, C⁻¹.s, C⁻¹.t, by rw [hC, inv_smul_smul]⟩

private theorem IsStrictChange.deltaEq {W W' : WeierstrassCurve ℤ_[p]} (h : IsStrictChange W W') :
    W'.Δ = W.Δ := by
  obtain ⟨r, s, t, rfl⟩ := h
  simp [variableChange_Δ]

private theorem IsStrictChange.c4_eq {W W' : WeierstrassCurve ℤ_[p]} (h : IsStrictChange W W') :
    W'.c₄ = W.c₄ := by
  obtain ⟨r, s, t, rfl⟩ := h
  simp [variableChange_c₄]

private theorem HasCoefficientOrders2.mono {W : WeierstrassCurve ℤ_[p]}
    {i₁ i₂ i₃ i₄ i₆ j₁ j₂ j₃ j₄ hLiftBase3 : ℕ} (h : HasCoefficientOrders2 W j₁ j₂ j₃ j₄ hLiftBase3)
    (h₁ : i₁ ≤ j₁ := by omega) (h₂ : i₂ ≤ j₂ := by omega) (h₃ : i₃ ≤ j₃ := by omega)
    (h₄ : i₄ ≤ j₄ := by omega) (h₆ : i₆ ≤ hLiftBase3 := by omega) :
    HasCoefficientOrders2 W i₁ i₂ i₃ i₄ i₆ :=
  ⟨(pow_dvd_pow _ h₁).trans h.1, (pow_dvd_pow _ h₂).trans h.2.1, (pow_dvd_pow _ h₃).trans h.2.2.1,
    (pow_dvd_pow _ h₄).trans h.2.2.2.1, (pow_dvd_pow _ h₆).trans h.2.2.2.2⟩

private theorem HasCuspAtOrigin2.dvd_disc_and_c_four {W : WeierstrassCurve ℤ_[p]} (h : HasCuspAtOrigin2 W) :
    (p : ℤ_[p]) ∣ W.Δ ∧ (p : ℤ_[p]) ∣ W.c₄ := by
  obtain ⟨⟨x₃, h₃⟩, ⟨x₄, h₄⟩, ⟨x₆, h₆⟩, ⟨y₂, hb₂⟩⟩ := h
  have hB4 : W.b₄ = p * (2 * x₄ + W.a₁ * x₃) := by rw [b₄, h₃, h₄]; ring
  have hB6_2 : W.b₆ = p * (p * x₃ ^ 2 + 4 * x₆) := by rw [b₆, h₃, h₆]; ring
  refine ⟨⟨-p * y₂ ^ 2 * W.b₈ - 8 * p ^ 2 * (2 * x₄ + W.a₁ * x₃) ^ 3 -
      27 * p * (p * x₃ ^ 2 + 4 * x₆) ^ 2 + 9 * p ^ 2 * y₂ * (2 * x₄ + W.a₁ * x₃) *
      (p * x₃ ^ 2 + 4 * x₆), ?_⟩, ⟨p * y₂ ^ 2 - 24 * (2 * x₄ + W.a₁ * x₃), ?_⟩⟩
  · rw [Δ, hb₂, hB4, hB6_2]; ring
  · rw [c₄, hb₂, hB4]; ring

private theorem HasCoefficientOrders2.cusp_of_orders_11223 {W : WeierstrassCurve ℤ_[p]}
    (h : HasCoefficientOrders2 W 1 1 2 2 3) : HasCuspAtOrigin2 W := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ :=
    HasCoefficientOrders2.mono (i₁ := 1) (i₂ := 1) (i₃ := 1) (i₄ := 1) (i₆ := 1) h
  rw [pow_one] at h₁ h₂ h₃ h₄ h₆
  exact ⟨h₃, h₄, h₆, dvd_add (dvd_pow h₁ two_ne_zero) (h₂.mul_left 4)⟩

private theorem HasCoefficientOrders2.cube_dvd_b8_of_orders_11223 {W : WeierstrassCurve ℤ_[p]}
    (h : HasCoefficientOrders2 W 1 1 2 2 3) : (p : ℤ_[p]) ^ 3 ∣ W.b₈ := by
  obtain ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩, ⟨x₃, h₃⟩, ⟨x₄, h₄⟩, ⟨x₆, h₆⟩⟩ := h
  refine ⟨p ^ 2 * x₁ ^ 2 * x₆ + 4 * p * x₂ * x₆ - p ^ 2 * x₁ * x₃ * x₄ + p ^ 2 * x₂ * x₃ ^ 2 -
    p * x₄ ^ 2, ?_⟩
  rw [b₈, h₁, h₂, h₃, h₄, h₆]; ring

private theorem HasCoefficientOrders2.cube_dvd_b6_of_orders_11223 {W : WeierstrassCurve ℤ_[p]}
    (h : HasCoefficientOrders2 W 1 1 2 2 3) : (p : ℤ_[p]) ^ 3 ∣ W.b₆ := by
  obtain ⟨-, -, ⟨x₃, h₃⟩, -, ⟨x₆, h₆⟩⟩ := h
  exact ⟨p * x₃ ^ 2 + 4 * x₆, by rw [b₆, h₃, h₆]; ring⟩

private theorem HasCoefficientOrders2.fifth_pow_dvd_b6_of_orders_12335 {W : WeierstrassCurve ℤ_[p]}
    (h : HasCoefficientOrders2 W 1 2 3 3 5) : (p : ℤ_[p]) ^ 5 ∣ W.b₆ := by
  obtain ⟨-, -, ⟨x₃, h₃⟩, -, ⟨x₆, h₆⟩⟩ := h
  exact ⟨p * x₃ ^ 2 + 4 * x₆, by rw [b₆, h₃, h₆]; ring⟩

private theorem HasCoefficientOrders2.seventh_pow_dvd_cubic_discriminant {W : WeierstrassCurve ℤ_[p]}
    (h : HasCoefficientOrders2 W 1 1 2 3 4) : (p : ℤ_[p]) ^ 7 ∣ cubicDisc2 W := by
  obtain ⟨-, ⟨x₂, h₂⟩, -, ⟨x₄, h₄⟩, ⟨x₆, h₆⟩⟩ := h
  refine ⟨p * x₂ ^ 2 * x₄ ^ 2 - 4 * p ^ 2 * x₄ ^ 3 - 4 * x₂ ^ 3 * x₆ + 18 * p * x₂ * x₄ * x₆ -
    27 * p * x₆ ^ 2, ?_⟩
  rw [cubicDisc2, h₂, h₄, h₆]; ring

private def reductionStage (W : WeierstrassCurve ℤ_[p]) : ℕ → Prop
  | 0 => True
  | 1 => HasCuspAtOrigin2 W
  | 2 => HasCuspAtOrigin2 W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆
  | 3 => HasCuspAtOrigin2 W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆ ∧ (p : ℤ_[p]) ^ 3 ∣ W.b₈
  | 4 => HasCoefficientOrders2 W 1 1 2 2 3
  | 5 => HasCoefficientOrders2 W 1 1 2 3 4
  | 6 => HasCoefficientOrders2 W 1 2 2 3 4
  | 7 => HasCoefficientOrders2 W 1 2 3 3 5
  | 8 => HasCoefficientOrders2 W 1 2 3 4 5
  | _ + 9 => HasCoefficientOrders2 W 1 2 3 4 6

private theorem reductionStage.of_succ2 {W : WeierstrassCurve ℤ_[p]} :
    ∀ {i : ℕ}, reductionStage W (i + 1) → reductionStage W i
  | 0, _ => trivial
  | 1, h => h.1
  | 2, h => ⟨h.1, h.2.1⟩
  | 3, h => ⟨HasCoefficientOrders2.cusp_of_orders_11223 h,
      (pow_dvd_pow _ (by norm_num)).trans (h : HasCoefficientOrders2 W 1 1 2 2 3).2.2.2.2,
      HasCoefficientOrders2.cube_dvd_b8_of_orders_11223 h⟩
  | 4, h => HasCoefficientOrders2.mono (j₄ := 3) (hLiftBase3 := 4) h
  | 5, h => HasCoefficientOrders2.mono (j₂ := 2) (j₃ := 2) h
  | 6, h => HasCoefficientOrders2.mono (j₃ := 3) (j₄ := 3) (hLiftBase3 := 5) h
  | 7, h => HasCoefficientOrders2.mono (j₄ := 4) (hLiftBase3 := 5) h
  | 8, h => HasCoefficientOrders2.mono (hLiftBase3 := 6) h
  | _ + 9, h => h

private theorem reductionStage.mono {W : WeierstrassCurve ℤ_[p]} {i j : ℕ} (h : reductionStage W j)
    (hij : i ≤ j) : reductionStage W i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => exact h
  | succ k ih => exact ih (reductionStage.of_succ2 h) (by omega)

private def kodairaSymbolRank : KodairaSymbol2 → ℕ
  | .importedTypeI _ => 0
  | .importedTypeII => 1
  | .importedTypeIII => 2
  | .importedTypeIV => 3
  | .importedTypeIStar 0 => 4
  | .importedTypeIStar (_ + 1) => 5
  | .importedTypeIVStar => 6
  | .importedTypeIIIStar => 7
  | .importedTypeIIStar => 8

private theorem kodaira_symbol_rank_le_eight (κ : KodairaSymbol2) : kodairaSymbolRank κ ≤ 8 := by
  unfold kodairaSymbolRank; split <;> omega

private theorem reduction_stage_of_type {W : WeierstrassCurve ℤ_[p]} :
    ∀ {κ : KodairaSymbol2}, IsTateForm2 W κ → reductionStage W (kodairaSymbolRank κ)
  | .importedTypeI _, _ => trivial
  | .importedTypeII, h => h.1
  | .importedTypeIII, h => ⟨h.1, h.2.1⟩
  | .importedTypeIV, h => ⟨h.1, h.2.1, h.2.2.1⟩
  | .importedTypeIStar 0, h => h.1
  | .importedTypeIStar (_ + 1), h => HasCoefficientOrders2.mono (i₃ := 2) (i₄ := 3) (i₆ := 4) h.1.1
  | .importedTypeIVStar, h => h.1
  | .importedTypeIIIStar, h => h.1
  | .importedTypeIIStar, h => h.1

private theorem not_next_stage_of_translated_type (hcusp : CuspTestPreservation) (hTwoCubicEq : CubicDiscAndA2Preservation)
    (hPullbackData : LateAdditiveTestPreservation) {W W' : WeierstrassCurve ℤ_[p]} (hT : IsStrictChange W' W) :
    ∀ {κ : KodairaSymbol2}, IsTateForm2 W κ → ¬ reductionStage W' (kodairaSymbolRank κ + 1)
  | .importedTypeI n, h, h' => by
    obtain ⟨hΔ, hc₄⟩ := HasCuspAtOrigin2.dvd_disc_and_c_four (W := W') h'
    rw [← hT.deltaEq] at hΔ
    rw [← hT.c4_eq] at hc₄
    obtain ⟨-, hn, rfl | hn'⟩ := h
    · exact hn (by rwa [zero_add, pow_one])
    · exact hn' hc₄
  | .importedTypeII, h, h' => h.2 ((hcusp p W' W hT h'.1 h.1).1 h'.2)
  | .importedTypeIII, h, h' => h.2.2 ((hcusp p W' W hT h'.1 h.1).2.1 h'.2.1 h'.2.2)
  | .importedTypeIV, h, h' => by
    obtain ⟨hc, haSix, hbEight⟩ : reductionStage W' 3 := reductionStage.of_succ2 h'
    exact h.2.2.2 ((hcusp p W' W hT hc h.1).2.2 haSix hbEight (HasCoefficientOrders2.cube_dvd_b6_of_orders_11223 h'))
  | .importedTypeIStar 0, h, h' => h.2 ((hTwoCubicEq p W' W hT).1 (HasCoefficientOrders2.mono h') h.1
      (HasCoefficientOrders2.seventh_pow_dvd_cubic_discriminant h'))
  | .importedTypeIStar (_ + 1), h, h' => h.1.2 ((hTwoCubicEq p W' W hT).2 (HasCoefficientOrders2.mono h')
      (HasCoefficientOrders2.mono h.1.1) (h' : HasCoefficientOrders2 W' 1 2 2 3 4).2.1)
  | .importedTypeIVStar, h, h' => h.2 ((hPullbackData p W' W hT).1 (HasCoefficientOrders2.mono h') h.1
      (HasCoefficientOrders2.fifth_pow_dvd_b6_of_orders_12335 h'))
  | .importedTypeIIIStar, h, h' => h.2 ((hPullbackData p W' W hT).2.1 (HasCoefficientOrders2.mono h') h.1
      (h' : HasCoefficientOrders2 W' 1 2 3 4 5).2.2.2.1)
  | .importedTypeIIStar, h, h' => h.2 ((hPullbackData p W' W hT).2.2 (HasCoefficientOrders2.mono h') h.1
      (h' : HasCoefficientOrders2 W' 1 2 3 4 6).2.2.2.2)

private theorem HasStarOrders2.lower_depth_and_not_terminal {W : WeierstrassCurve ℤ_[p]} {n m : ℕ} (h : HasStarOrders2 W m)
    (hnm : n < m) : HasStarOrders2 W n ∧ ¬ SatisfiesStarCondition2 W n := by
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, ha₂⟩ := h
  refine ⟨⟨HasCoefficientOrders2.mono ⟨h₁, h₂, h₃, h₄, h₆⟩, ha₂⟩, ?_⟩
  unfold SatisfiesStarCondition2
  split_ifs with hn
  · obtain ⟨k, rfl⟩ := hn
    rw [not_not, b₆]
    refine dvd_add ((pow_dvd_pow _ (by omega : 2 * k + 1 + 4 ≤ (m + 4) / 2 * 2)).trans ?_)
      ((pow_dvd_pow _ (by omega)).trans (h₆.mul_left 4))
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd h₃ 2
  · rw [not_not]
    refine dvd_sub ((pow_dvd_pow _ (by omega : n + 5 ≤ (m + 5) / 2 * 2)).trans ?_)
      ((pow_dvd_pow _ (by omega : n + 5 ≤ 1 + (m + 3))).trans ?_)
    · rw [pow_mul]
      exact pow_dvd_pow_of_dvd h₄ 2
    · rw [pow_add]
      exact (mul_dvd_mul h₂ h₆).trans ⟨4, by ring⟩

private theorem type_i_index_eq_of_translation {W W' : WeierstrassCurve ℤ_[p]} (hT : IsStrictChange W W') {n m : ℕ}
    (h : IsTateForm2 W (.importedTypeI n)) (h' : IsTateForm2 W' (.importedTypeI m)) : n = m := by
  obtain ⟨hn, hn', -⟩ := h
  obtain ⟨hm, hm', -⟩ := h'
  rw [hT.deltaEq] at hm hm'
  rcases lt_trichotomy n m with hlt | rfl | hlt
  · exact (hn' ((pow_dvd_pow _ hlt).trans hm)).elim
  · rfl
  · exact (hm' ((pow_dvd_pow _ hlt).trans hn)).elim

private theorem type_i_star_index_not_lt (hStarEq : StarConditionPreservation) {W W' : WeierstrassCurve ℤ_[p]}
    (hT : IsStrictChange W W') {n m : ℕ} (h : IsTateForm2 W (.importedTypeIStar (n + 1)))
    (h' : IsTateForm2 W' (.importedTypeIStar (m + 1))) : ¬ n < m := fun hnm =>
  have h'' := HasStarOrders2.lower_depth_and_not_terminal h'.1 (n := n + 1) (by omega)
  h''.2 (hStarEq p W W' (n + 1) hT (by omega) h.1 h''.1 h.2)

theorem type_uniqueness_of_stage_separation : TateRigidityFromTestPreservation := by
  intro hcusp hTwoCubicEq hPullbackData hStarEq p _ W W' κ hT hW
  have hT' := hT.symm
  refine ⟨fun κ' hW' => ?_, fun h => not_next_stage_of_translated_type hcusp hTwoCubicEq hPullbackData hT' hW
    (reductionStage.mono (j := 9) h (by have := kodaira_symbol_rank_le_eight κ; omega))⟩
  rcases lt_trichotomy (kodairaSymbolRank κ) (kodairaSymbolRank κ') with hlt | heq | hlt
  · exact (not_next_stage_of_translated_type hcusp hTwoCubicEq hPullbackData hT' hW
      (reductionStage.mono (reduction_stage_of_type hW') hlt)).elim
  · rcases κ with n | _ | _ | _ | (_ | n) | _ | _ | _ <;>
      rcases κ' with m | _ | _ | _ | (_ | m) | _ | _ | _ <;>
      simp only [kodairaSymbolRank] at heq <;> first | rfl | omega | skip
    · rw [type_i_index_eq_of_translation hT hW hW']
    · rw [le_antisymm (not_lt.1 (type_i_star_index_not_lt hStarEq hT' hW' hW))
        (not_lt.1 (type_i_star_index_not_lt hStarEq hT hW hW'))]
  · exact (not_next_stage_of_translated_type hcusp hTwoCubicEq hPullbackData hT hW'
      (reductionStage.mono (reduction_stage_of_type hW) hlt)).elim

end ArithmeticResults.ConductorCount2
