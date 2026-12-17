/- Reading edition
Defines `levelCountNat` as the natural-number form of `levelCount2`. A nonzero coordinate of an
admissible profile lies in `0 ≤ k < levelCountNat β₁ η`, and `(levelCountNat β₁ η : ℝ) * η < β₁ +
η`. Each fiber of `D.ρ n` over `some t` has cardinality `D.Q n`. The `averagedProfile` lies between
`0` and `n`, vanishes when `depth2 ≤ j`, and its `η`-weighted sum over `Finset.range (J + 1)` is
given exactly in terms of `averageProfileMass`.
-/

module

public import P.Zeta.P.ProfileLabelBucketing
public import P.Zeta.D.DepthProfileConstructionStatements

@[expose] public section

namespace ZetaTheory.ParameterEstimates

open ZeroEstimates ZeroEstimates.Field.Quantitative2

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

noncomputable def levelCountNat (β₁ η : ℝ) : ℕ := (levelCount2 β₁ η).toNat

theorem admissible_support_lt_levelCount {β₁ η : ℝ} (hβ₁ : 0 < β₁) (hη : 0 < η) {n : ℕ} {f : ℤ → ℕ}
    (hf : isAdmissibleProfile β₁ η n f) :
    (∀ k, f k ≠ 0 → 0 ≤ k ∧ k < levelCountNat β₁ η) ∧ (levelCountNat β₁ η : ℝ) * η < β₁ + η := by
  have hpos : (0 : ℝ) < β₁ / η := div_pos hβ₁ hη
  have hT : (0 : ℤ) < levelCount2 β₁ η := by unfold levelCount2; exact Int.ceil_pos.mpr hpos
  have hE : ((levelCountNat β₁ η : ℕ) : ℤ) = levelCount2 β₁ η := by unfold levelCountNat; exact Int.toNat_of_nonneg hT.le
  refine ⟨fun k hk => ?_, ?_⟩
  · obtain ⟨h0, hFkAux⟩ := hf.2 k hk
    refine ⟨h0, ?_⟩
    rw [hE]
    have h2 : ((k : ℝ) + 1) ≤ β₁ / η := (le_div_iff₀ hη).mpr hFkAux
    unfold levelCount2
    rw [Int.lt_ceil]
    linarith
  · have hR : ((levelCountNat β₁ η : ℕ) : ℝ) = ((levelCount2 β₁ η : ℤ) : ℝ) := by rw [← hE, Int.cast_natCast]
    rw [hR]
    unfold levelCount2
    have h1 := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (β₁ / η)) hη
    have h2 : β₁ / η * η = β₁ := div_mul_cancel₀ _ hη.ne'
    rw [add_mul, h2, one_mul] at h1
    exact h1

theorem card_rho_fiber_eq_Q (D : ProfileCodeData F) (n : ℕ) (t : Fin (D.rowCount n)) :
    (Finset.univ.filter fun u => D.ρ n u = some t).card = D.Q n := by
  classical
  have hFilterEq : (Finset.univ.filter fun u => D.ρ n u = some t) =
      Finset.univ.image (fun r : Fin (D.Q n) => D.y n (t, r)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      unfold ProfileCodeData.ρ at h
      split_ifs at h with hex
      · refine ⟨(Classical.choose hex).2, ?_⟩
        have hc := Classical.choose_spec hex
        have h' : (Classical.choose hex).1 = t := Option.some.inj h
        rw [← h']
        exact hc
    · rintro ⟨r, rfl⟩
      unfold ProfileCodeData.ρ
      split_ifs with hex
      · rw [D.yInjective n (Classical.choose_spec hex)]
      · exact absurd ⟨_, rfl⟩ hex
  rw [hFilterEq, Finset.card_image_of_injective _ fun a b h => congrArg Prod.snd (D.yInjective n h)]
  simp

theorem averagedProfile_nonneg {G : Type*} (D : ProfileCodeData F) (depth2 : ℕ)
    (hg : ∀ n t k, D.g n t k ≤ n) (τ : G) (b n j : ℕ) :
    0 ≤ averagedProfile (G := G) (fun n => Fin (D.rowCount n)) (reversedProfileReal D depth2) D.ρ τ b n j ∧
      averagedProfile (G := G) (fun n => Fin (D.rowCount n)) (reversedProfileReal D depth2) D.ρ τ b n j ≤ n := by
  have hCoordBounds : ∀ o : Option (Fin (D.rowCount n)),
      0 ≤ optionProfile (reversedProfileReal D depth2 n) o j ∧ optionProfile (reversedProfileReal D depth2 n) o j ≤ n := by
    rintro (_ | t)
    · simp [optionProfile]
    · simp only [optionProfile, reversedProfileReal, reverseShift]
      exact ⟨by positivity, by exact_mod_cast hg n t _⟩
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  simp only [averagedProfile]
  constructor
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => (hCoordBounds _).1)
  · calc (Fintype.card F : ℝ)⁻¹ * ∑ y, optionProfile (reversedProfileReal D depth2 n) (D.ρ n y) j
          ≤ (Fintype.card F : ℝ)⁻¹ * ∑ _y : F, (n : ℝ) := by
            gcongr with y
            exact (hCoordBounds _).2
      _ = n := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp

theorem averagedProfile_eq_zero_of_depth_le {G : Type*} (D : ProfileCodeData F) (depth2 : ℕ)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k) (τ : G) (b n j : ℕ) (hj : depth2 ≤ j) :
    averagedProfile (G := G) (fun n => Fin (D.rowCount n)) (reversedProfileReal D depth2) D.ρ τ b n j = 0 := by
  simp only [averagedProfile]
  rw [Finset.sum_eq_zero, mul_zero]
  intro y _
  generalize D.ρ n y = o
  cases o with
  | none => rfl
  | some t =>
    simp only [optionProfile, reversedProfileReal, reverseShift]
    have : D.g n t ((depth2 : ℤ) - 1 - j) = 0 := by
      by_contra h
      have := hg n t _ h
      omega
    simp [this]

theorem sum_averagedProfile_le {G : Type*} (D : ProfileCodeData F) {β₁ η : ℝ} (hη : 0 < η) (n : ℕ)
    (hg : ∀ t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < levelCountNat β₁ η) (hK : 1 ≤ D.rowCount n) (J : ℕ)
    (hIndexJ : levelCountNat β₁ η ≤ J + 1) (τ : G) (b : ℕ) :
    η * ∑ j ∈ Finset.range (J + 1),
        averagedProfile (G := G) (fun n => Fin (D.rowCount n)) (reversedProfileReal D (levelCountNat β₁ η)) D.ρ τ b n j =
      (D.Q n * D.rowCount n : ℕ) / (Fintype.card F : ℝ) * averageProfileMass β₁ η (D.g n) := by
  classical
  let f : ℤ → ℝ := fun k => ∑ t, (D.g n t k : ℝ)
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hKc : (D.rowCount n : ℝ) ≠ 0 := by exact_mod_cast (by omega : D.rowCount n ≠ 0)
  have ha : ∀ j, averagedProfile (G := G) (fun n => Fin (D.rowCount n)) (reversedProfileReal D (levelCountNat β₁ η)) D.ρ τ b n j =
      (Fintype.card F : ℝ)⁻¹ * (D.Q n * f ((levelCountNat β₁ η : ℤ) - 1 - j)) := by
    intro j
    simp only [averagedProfile]
    rw [sum_balanced_partial_map (card_rho_fiber_eq_Q D n) (fun o => optionProfile (reversedProfileReal D (levelCountNat β₁ η) n) o j) rfl]
    rfl
  have h0 : ∀ k : ℤ, k < 0 → f k = 0 := by
    intro k hk
    refine Finset.sum_eq_zero fun t _ => ?_
    by_contra h
    have hGNeZero : D.g n t k ≠ 0 := fun h' => h (by rw [h']; simp)
    have := (hg t k hGNeZero).1
    omega
  have s1 : ∑ j ∈ Finset.range (J + 1), f ((levelCountNat β₁ η : ℤ) - 1 - j) =
      ∑ j ∈ Finset.range (levelCountNat β₁ η), f ((levelCountNat β₁ η : ℤ) - 1 - j) := by
    symm
    refine Finset.sum_subset
      (fun x hx => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) hIndexJ)) fun j hj hjCond => h0 _ ?_
    simp only [Finset.mem_range] at hj hjCond
    omega
  have s2 : ∑ j ∈ Finset.range (levelCountNat β₁ η), f ((levelCountNat β₁ η : ℤ) - 1 - j) =
      ∑ j ∈ Finset.range (levelCountNat β₁ η), f j := by
    refine (Finset.sum_congr rfl fun j hj => ?_).trans
      (Finset.sum_range_reflect (fun j : ℕ => f j) (levelCountNat β₁ η))
    have := Finset.mem_range.mp hj
    show f _ = f _
    congr 1
    omega
  have hSumRangeIco : ∑ j ∈ Finset.range (levelCountNat β₁ η), f j = ∑ k ∈ Finset.Ico 0 (levelCount2 β₁ η), f k := by
    refine Finset.sum_nbij' (fun j : ℕ => (j : ℤ)) (fun k : ℤ => k.toNat) ?_ ?_ ?_ ?_ ?_ <;>
      intros <;> simp_all [Finset.mem_Ico, Finset.mem_range, levelCountNat]
  simp only [ha]
  rw [← Finset.mul_sum, ← Finset.mul_sum, s1, s2, hSumRangeIco]
  simp only [averageProfileMass, f]
  rw [← Finset.sum_div]
  push_cast
  field_simp

end ZetaTheory.ParameterEstimates
