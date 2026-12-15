/- Reading edition
Establishes adjacent coefficient and level inequalities for scaled linear and transformed
tables, together with domination and pairing identities for the zero table.
-/

module

public import P.Zeta.L.LinearAndTiltedStageWeights

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GridApproximation.BinomialConeFamilies

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells

variable {p : ℕ}

private theorem rho_cast_succ_eq_succ_add_one {r : ℕ} (i : Fin r) : ZetaTheory.ProjectiveLineShells.rho2 r i.castSucc = ZetaTheory.ProjectiveLineShells.rho2 r i.succ + 1 := by
  simp only [ZetaTheory.ProjectiveLineShells.rho2]
  rw [show ((i.castSucc : Fin (r + 1)) : ℕ) = (i : ℕ) from rfl,
    show ((i.succ : Fin (r + 1)) : ℕ) = (i : ℕ) + 1 from rfl]
  push_cast
  ring

private theorem rho_coeff_succ_le_cast_succ {r : ℕ} {k : ℝ} (hCardNe2 : 0 ≤ k) (i : Fin r) :
    ((r : ℝ) / 2 + k * ZetaTheory.ProjectiveLineShells.rho2 r i.succ).toNNReal ≤ ((r : ℝ) / 2 + k * ZetaTheory.ProjectiveLineShells.rho2 r i.castSucc).toNNReal := by
  apply Real.toNNReal_le_toNNReal
  rw [rho_cast_succ_eq_succ_add_one]
  have : k * (ZetaTheory.ProjectiveLineShells.rho2 r i.succ + 1) = k * ZetaTheory.ProjectiveLineShells.rho2 r i.succ + k := by ring
  linarith

private theorem rho_cast_succ_le_succ_add_one {r : ℕ} {k : ℝ} (hKCondition : k ≤ 1) (i : Fin r) :
    ((r : ℝ) / 2 + k * ZetaTheory.ProjectiveLineShells.rho2 r i.castSucc).toNNReal ≤ ((r : ℝ) / 2 + k * ZetaTheory.ProjectiveLineShells.rho2 r i.succ).toNNReal + 1 := by
  rw [rho_cast_succ_eq_succ_add_one]
  have e : k * (ZetaTheory.ProjectiveLineShells.rho2 r i.succ + 1) = k * ZetaTheory.ProjectiveLineShells.rho2 r i.succ + k := by ring
  calc ((r : ℝ) / 2 + k * (ZetaTheory.ProjectiveLineShells.rho2 r i.succ + 1)).toNNReal
      ≤ ((r : ℝ) / 2 + k * ZetaTheory.ProjectiveLineShells.rho2 r i.succ + 1).toNNReal := Real.toNNReal_le_toNNReal (by linarith)
    _ ≤ ((r : ℝ) / 2 + k * ZetaTheory.ProjectiveLineShells.rho2 r i.succ).toNNReal + (1 : ℝ).toNNReal := Real.toNNReal_add_le
    _ = ((r : ℝ) / 2 + k * ZetaTheory.ProjectiveLineShells.rho2 r i.succ).toNNReal + 1 := by rw [Real.toNNReal_one]

theorem scaled_linear_table_moduli_dominated (r : ℕ) (a : ℝ≥0) (b c : ℕ → ℝ → ℝ≥0) : isModuliDominated p (a • linearStageWeights r b c) := by
  intro i j μ _
  simp only [Pi.smul_apply, smul_eq_mul, linearStageWeights]
  have h : r - ((i.succ : Fin (r + 1)) : ℕ) ≤ r - ((i.castSucc : Fin (r + 1)) : ℕ) := by
    show r - ((i : ℕ) + 1) ≤ r - (i : ℕ)
    omega
  have h' : ((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) ≤ ((r - ((i.castSucc : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) :=
    Nat.cast_le.2 h
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h' zero_le) le_rfl) zero_le

theorem linear_table_adjacent_le_add_mu (r : ℕ) (a : ℝ≥0) {b c : ℕ → ℝ → ℝ≥0} (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → (a : ℝ) ≤ μ) (i : Fin r) (l : ℕ) (μ : ℝ) :
    (a • linearStageWeights r b c) i.castSucc l μ ≤ (a • linearStageWeights r b c) i.succ l μ + μ.toNNReal := by
  simp only [Pi.smul_apply, smul_eq_mul, linearStageWeights]
  have e : ((r - ((i.castSucc : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) =
      ((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) + 1 := by
    have : r - (i : ℕ) = r - ((i : ℕ) + 1) + 1 := by have := i.2; omega
    exact_mod_cast this
  rw [e]
  rcases hb01 l μ with h0 | h1
  · rw [h0]
    simp
  · rw [h1]
    have haLeMuNNReal : a ≤ μ.toNNReal :=
      calc a = (a : ℝ).toNNReal := (Real.toNNReal_coe).symm
        _ ≤ μ.toNNReal := Real.toNNReal_le_toNNReal (hbs l μ (by rw [h1]; exact one_ne_zero))
    calc a * ((((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) + 1) * 1 + c l μ)
        = a * (((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) * 1 + c l μ) + a := by ring
      _ ≤ a * (((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) * 1 + c l μ) + μ.toNNReal :=
        add_le_add le_rfl haLeMuNNReal

theorem transformed_table_dominated_interlaces (r : ℕ) {n : ℕ} {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0} (hb : ZeroEstimates.IsDecreasingProfile n b)
    (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1) (hbs : ∀ j μ, b j μ ≠ 0 → (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ j μ, b j μ + c (j + 1) μ ≤ c j μ) : isInterlaced p ((3 * a) • tiltedStageWeights r a b c) := by
  have ha' : (0 : ℝ) < a := ha
  have hk : ∀ j μ, b j μ ≠ 0 → 0 ≤ 1 - 2 * μ / (3 * (a : ℝ)) ∧ 1 - 2 * μ / (3 * (a : ℝ)) ≤ 1 := by
    intro j μ hJMu
    obtain ⟨h1, h2⟩ := hbs j μ hJMu
    constructor
    · rw [sub_nonneg, div_le_one (by positivity)]
      linarith
    · have : 0 ≤ 2 * μ / (3 * (a : ℝ)) := div_nonneg (by linarith) (by positivity)
      linarith
  have key : ∀ x y z w : ℝ≥0, 1 + x ≤ z → y ≤ w + 1 → x + y ≤ z + w := fun x y z w h1 h2 =>
    calc x + y ≤ x + (w + 1) := add_le_add le_rfl h2
      _ = (1 + x) + w := by ring
      _ ≤ z + w := add_le_add h1 le_rfl
  refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, tiltedStageWeights]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) zero_le
    rcases hb01 j μ with h0 | h1
    · rw [h0, mul_zero, mul_zero]
    · rw [h1, mul_one, mul_one]
      exact rho_coeff_succ_le_cast_succ (hk j μ (by rw [h1]; exact one_ne_zero)).1 i
  · simp only [Pi.smul_apply, smul_eq_mul, tiltedStageWeights]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rcases hb01 (j + 1) μ with h0 | h1
    · rw [h0, mul_zero, add_zero]
      exact (le_add_self.trans (hcb j μ)).trans le_self_add
    · have hbj : b j μ = 1 := by
        rcases hb01 j μ with h | h
        · have := hb.2.2.1 j μ
          rw [h1, h] at this
          exact absurd this (by norm_num)
        · exact h
      have hc' := hcb j μ
      rw [hbj] at hc'
      rw [h1, hbj, mul_one, mul_one]
      exact key _ _ _ _ hc' (rho_cast_succ_le_succ_add_one (hk (j + 1) μ (by rw [h1]; exact one_ne_zero)).2 i)

theorem zero_is_decreasing_table (n r : ℕ) : IsDecreasingTable n (0 : ProfileFamily r) :=
  fun _ => ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem zero_table_moduli_dominated (r : ℕ) : isModuliDominated p (0 : ProfileFamily r) := fun _ _ _ _ => le_rfl

theorem reversed_pairing_zero_left [Fact p.Prime] (n : ℕ) {r : ℕ} (σ : ProfileFamily r) : tableGramRev p n 0 σ = 0 := by
  simp [tableGramRev, tableGram, ZeroEstimates.Cone.blockMinGram, ZeroEstimates.cut2, logInner]

end ZetaTheory.GridApproximation.BinomialConeFamilies
