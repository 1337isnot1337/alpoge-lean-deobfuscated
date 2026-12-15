/- Reading edition
Characterizes grid-cell constancy and boundary jump conditions for shifted step functions
and dyadic complement blocks, reducing real-variable constancy to integer floor steps and
bounding the combined discontinuity count.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs

@[expose] public section

noncomputable section

namespace ZetaTheory.JumpCount

theorem first_variable_coeff_ne_zero_imp {η β₀ : ℝ} {ψ : ℕ → ℕ} {s : ℕ} (hη : 0 < η)
    (hz : ∀ j : ℕ, β₀ < ((j : ℝ) + 1) * η → ψ j = 0) {u : ℝ}
    (h : shiftedStepFunction η (fun j => (ψ j : ℝ)) s u ≠ 0) :
    (s : ℝ) * η ≤ u ∧ u < s * η + β₀ ∧ ∃ j, ψ j ≠ 0 := by
  unfold shiftedStepFunction at h
  split_ifs at h with h1
  · have h' : ((ψ ⌊(u - s * η) / η⌋₊ : ℕ) : ℝ) ≠ 0 := h
    have hj : ψ ⌊(u - s * η) / η⌋₊ ≠ 0 := by exact_mod_cast h'
    have hle : ((⌊(u - s * η) / η⌋₊ : ℝ) + 1) * η ≤ β₀ := by
      by_contra hc; exact hj (hz _ (not_le.mp hc))
    have hlt : (u - s * η) / η < (⌊(u - s * η) / η⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hη] at hlt
    exact ⟨h1, by linarith, _, hj⟩
  · exact absurd rfl h

theorem map_vector_nonneg (η : ℝ) (ψ : ℕ → ℕ) (s : ℕ) (u : ℝ) : 0 ≤ shiftedStepFunction η (fun j => (ψ j : ℝ)) s u := by
  unfold shiftedStepFunction; split_ifs <;> positivity

theorem exists_nat_eq_step (η : ℝ) (ψ : ℕ → ℕ) (s : ℕ) (u : ℝ) : ∃ m : ℕ, shiftedStepFunction η (fun j => (ψ j : ℝ)) s u = m := by
  unfold shiftedStepFunction; split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨0, by simp⟩

theorem image_le_of_bound {η : ℝ} {ψ : ℕ → ℕ} {s M : ℕ} (hM : ∀ j, ψ j ≤ M) (u : ℝ) :
    shiftedStepFunction η (fun j => (ψ j : ℝ)) s u ≤ M := by
  unfold shiftedStepFunction; split_ifs
  · show ((ψ _ : ℕ) : ℝ) ≤ M
    exact_mod_cast hM _
  · positivity

theorem step_eq_of_no_grid_point_between {η β₀ : ℝ} {ψ : ℕ → ℕ} {s : ℕ} (hη : 0 < η) (m : ℕ) (hm : β₀ ≤ m * η)
    (hz : ∀ j : ℕ, β₀ < ((j : ℝ) + 1) * η → ψ j = 0) {u u' : ℝ} (hULeU : u ≤ u')
    (hWitness : ∀ j ∈ Finset.range (m + 1), ((s : ℝ) + j) * η < u ∨ u' < ((s : ℝ) + j) * η) :
    shiftedStepFunction η (fun j => (ψ j : ℝ)) s u = shiftedStepFunction η (fun j => (ψ j : ℝ)) s u' := by
  have h0 := hWitness 0 (by simp)
  simp only [Nat.cast_zero, add_zero] at h0
  by_cases hu : (s : ℝ) * η ≤ u
  · have hu' : (s : ℝ) * η ≤ u' := hu.trans hULeU
    unfold shiftedStepFunction
    simp only [hu, hu', ↓reduceIte]
    set j := ⌊(u - s * η) / η⌋₊ with hjDef2
    set j' := ⌊(u' - s * η) / η⌋₊ with hJDef4
    have hJLeJPrime : j ≤ j' := Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hη.le)
    rcases hJLeJPrime.lt_or_eq with hlt | heq
    · have hQuotientLtJSucc : (u - s * η) / η < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hη] at hQuotientLtJSucc
      have hJLe5 : (j' : ℝ) ≤ (u' - s * η) / η := Nat.floor_le (div_nonneg (by linarith) hη.le)
      rw [le_div_iff₀ hη] at hJLe5
      have hj1 : ((j : ℝ) + 1) ≤ j' := by exact_mod_cast hlt
      by_cases hjm : j + 1 ≤ m
      · rcases hWitness (j + 1) (Finset.mem_range.2 (by omega)) with h | h
        · push_cast at h; nlinarith
        · push_cast at h; nlinarith
      · have hMSuccLeJSucc : (m : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast (show m + 1 ≤ j + 1 by omega)
        have e1 : ψ j = 0 := hz j (by nlinarith)
        have e2 : ψ j' = 0 := hz j' (by nlinarith)
        simp [e1, e2]
    · rw [heq]
  · have hu' : ¬ (s : ℝ) * η ≤ u' := by
      rcases h0 with h | h
      · exact absurd h.le hu
      · exact not_le.mpr h
    unfold shiftedStepFunction; simp only [hu, hu', ↓reduceIte]

theorem eq_of_floor_step_eq {η' : ℝ} (hη : 0 < η') (g : ℤ → ℝ) {u u' : ℝ} (hULeU : u ≤ u')
    (hg : ∀ k : ℤ, ⌊u / η'⌋ ≤ k → k < ⌊u' / η'⌋ → g k = g (k + 1)) :
    g ⌊u / η'⌋ = g ⌊u' / η'⌋ := by
  have hle : ⌊u / η'⌋ ≤ ⌊u' / η'⌋ := Int.floor_le_floor (div_le_div_of_nonneg_right hULeU hη.le)
  suffices h : ∀ k, ⌊u / η'⌋ ≤ k → k ≤ ⌊u' / η'⌋ → g ⌊u / η'⌋ = g k from h _ hle le_rfl
  intro k hk
  induction k, hk using Int.le_induction with
  | base => intro _; rfl
  | succ k hk ih => intro hSuccBound; rw [ih (by omega), hg k hk (by omega)]

theorem grid_point_mem_Ioc_of_floor_lt {η' : ℝ} (hη : 0 < η') {u u' : ℝ} {k : ℤ} (hk : ⌊u / η'⌋ ≤ k) (hk' : k < ⌊u' / η'⌋) :
    u < ((k : ℝ) + 1) * η' ∧ ((k : ℝ) + 1) * η' ≤ u' := by
  constructor
  · have h1 : u / η' < (⌊u / η'⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have h2 : (⌊u / η'⌋ : ℝ) ≤ k := by exact_mod_cast hk
    rw [div_lt_iff₀ hη] at h1; nlinarith
  · have h1 : ((k : ℝ) + 1) ≤ (⌊u' / η'⌋ : ℝ) := by exact_mod_cast hk'
    have h2 : (⌊u' / η'⌋ : ℝ) ≤ u' / η' := Int.floor_le _
    rw [le_div_iff₀ hη] at h2
    nlinarith

theorem sub_div_eq_iff_Ico {a c0 W : ℤ} (i : ℕ) (hW : 0 < W) :
    (c0 ≤ a ∧ (a - c0) / W = i) ↔ (c0 + i * W ≤ a ∧ a < c0 + (i + 1) * W) := by
  have h1 := Int.le_ediv_iff_mul_le hW (a := (i : ℤ)) (b := a - c0)
  have h2 := Int.ediv_lt_iff_lt_mul hW (a := a - c0) (b := (i : ℤ) + 1)
  have hi : (0 : ℤ) ≤ i := Int.natCast_nonneg i
  have hIWNonneg : 0 ≤ (i : ℤ) * W := mul_nonneg hi hW.le
  have hP : ((i : ℤ) + 1) * W = i * W + W := by ring
  generalize (a - c0) / W = q at *
  generalize (i : ℤ) * W = hMulBound6 at *
  rw [hP] at h2 ⊢
  omega

def complementCell {G : Type*} [Group G] [Fintype G] (η' L : ℝ) (n : ℕ) (F : G → ℝ → ℝ) (i : ℕ) (τ : G) (k : ℤ) : ℝ :=
  if ⌈L / η'⌉ ≤ k ∧ (k - ⌈L / η'⌉) / (blockLength η' : ℤ) = i then
    (if L ≤ k * η' ∧ (k + 1) * η' ≤ 2 * L then
      (n : ℝ) - max (F τ (k * η' - L)) (F τ ((k + 1) * η' - L)) else 0) else 0

theorem complement_block_eq_cell_floor {G : Type*} [Group G] [Fintype G] (η' L : ℝ) (n : ℕ) (F : G → ℝ → ℝ) (i : ℕ)
    (τ : G) (u : ℝ) :
    complementBlock η' L n F i τ u = complementCell η' L n F i τ ⌊u / η'⌋ := rfl

theorem complement_cell_eq_succ {G : Type*} [Group G] [Fintype G] {η' L : ℝ} (hη : 0 < η') {n : ℕ} {F : G → ℝ → ℝ}
    {i : ℕ} {τ : G} (hW : 0 < (blockLength η' : ℤ)) {k : ℤ}
    (h1 : k + 1 ≠ ⌈L / η'⌉ + i * (blockLength η' : ℤ)) (h2 : k + 1 ≠ ⌈L / η'⌉ + (i + 1) * (blockLength η' : ℤ))
    (h3 : k + 1 ≠ ⌈L / η'⌉) (h4 : k + 1 ≠ ⌊2 * L / η'⌋)
    (hStepEq11 : F τ (k * η' - L) = F τ ((k + 1) * η' - L)) (hNextStepEq : F τ ((k + 1) * η' - L) = F τ ((k + 2) * η' - L)) :
    complementCell η' L n F i τ k = complementCell η' L n F i τ (k + 1) := by
  unfold complementCell
  show (if _ then _ else _) = (if _ then _ else _)
  have eB : ∀ z : ℤ, (L ≤ z * η' ∧ (z + 1) * η' ≤ 2 * L) ↔ (⌈L / η'⌉ ≤ z ∧ z + 1 ≤ ⌊2 * L / η'⌋) := by
    intro z
    rw [Int.ceil_le, Int.le_floor, div_le_iff₀ hη, le_div_iff₀ hη]
    push_cast; rfl
  have eA : ∀ z : ℤ, (⌈L / η'⌉ ≤ z ∧ (z - ⌈L / η'⌉) / (blockLength η' : ℤ) = i) ↔
      (⌈L / η'⌉ + i * (blockLength η' : ℤ) ≤ z ∧ z < ⌈L / η'⌉ + (i + 1) * (blockLength η' : ℤ)) :=
    fun z => sub_div_eq_iff_Ico i hW
  have hA : (⌈L / η'⌉ ≤ k ∧ (k - ⌈L / η'⌉) / (blockLength η' : ℤ) = i) ↔
      (⌈L / η'⌉ ≤ k + 1 ∧ (k + 1 - ⌈L / η'⌉) / (blockLength η' : ℤ) = i) := by
    rw [eA, eA]
    generalize (i : ℤ) * (blockLength η' : ℤ) = hMulBound6 at *
    generalize ((i : ℤ) + 1) * (blockLength η' : ℤ) = BinaryPolynomial2 at *
    omega
  have hB : (L ≤ k * η' ∧ (k + 1) * η' ≤ 2 * L) ↔ (L ≤ ((k + 1 : ℤ) : ℝ) * η' ∧ (((k + 1 : ℤ) : ℝ) + 1) * η' ≤ 2 * L) := by
    rw [eB, eB]; omega
  have hWitness : max (F τ (k * η' - L)) (F τ ((k + 1) * η' - L)) =
      max (F τ (((k + 1 : ℤ) : ℝ) * η' - L)) (F τ ((((k + 1 : ℤ) : ℝ) + 1) * η' - L)) := by
    push_cast
    rw [show ((k : ℝ) + 1 + 1) = k + 2 by ring, ← hNextStepEq, ← hStepEq11]
  by_cases hCond5 : ⌈L / η'⌉ ≤ k ∧ (k - ⌈L / η'⌉) / (blockLength η' : ℤ) = i
  · rw [ite_cond_eq_true _ _ (eq_true hCond5), ite_cond_eq_true _ _ (eq_true (hA.mp hCond5))]
    by_cases hB0 : L ≤ k * η' ∧ (k + 1) * η' ≤ 2 * L
    · rw [ite_cond_eq_true _ _ (eq_true hB0), ite_cond_eq_true _ _ (eq_true (hB.mp hB0)), hWitness]
    · rw [ite_cond_eq_false _ _ (eq_false hB0), ite_cond_eq_false _ _ (eq_false (fun h => hB0 (hB.mpr h)))]
  · rw [ite_cond_eq_false _ _ (eq_false hCond5), ite_cond_eq_false _ _ (eq_false (fun h => hCond5 (hA.mpr h)))]

theorem sum_counts_le_rpow {x a E β₀ η : ℝ} {P Dc Sc : ℕ} (hx1 : 1 ≤ x) (hxC : 15 + 3 * E ≤ x) (hENonneg : 0 ≤ E)
    (ha : 0 ≤ a) (hBetaPos8 : 0 < β₀) (hβ : β₀ ≤ 1 / 10) (hXPowLe5 : x ^ (-a) ≤ η) (hη : 0 < η)
    (hD : (Dc : ℝ) ≤ x * (⌈β₀ / η⌉₊ + 1)) (hP : (P : ℝ) ≤ 3 + 3 * E * x) (hS : Sc ≤ P + 3 + 3 * Dc) :
    ((Dc + Sc : ℕ) : ℝ) ≤ x ^ (a + 3) := by
  have hx0 : 0 < x := by linarith
  have hX : 1 ≤ x ^ a := Real.one_le_rpow hx1 ha
  have hpos : 0 < x ^ a := by positivity
  have h3 : 1 ≤ x ^ a * η := by
    rw [Real.rpow_neg hx0.le] at hXPowLe5
    calc (1 : ℝ) = x ^ a * (x ^ a)⁻¹ := (mul_inv_cancel₀ hpos.ne').symm
      _ ≤ x ^ a * η := by gcongr
  have h2 : β₀ / η ≤ β₀ * x ^ a := by
    rw [div_le_iff₀ hη]
    have := mul_le_mul_of_nonneg_left h3 hBetaPos8.le
    calc β₀ = β₀ * 1 := by ring
      _ ≤ β₀ * (x ^ a * η) := this
      _ = β₀ * x ^ a * η := by ring
  have h1 : ((⌈β₀ / η⌉₊ : ℕ) : ℝ) < β₀ / η + 1 := Nat.ceil_lt_add_one (div_nonneg hBetaPos8.le hη.le)
  have h4 : β₀ * x ^ a ≤ 1 / 10 * x ^ a := mul_le_mul_of_nonneg_right hβ hpos.le
  have hm1 : ((⌈β₀ / η⌉₊ : ℕ) : ℝ) + 1 ≤ x ^ a / 10 + 2 := by linarith
  have hS' : (Sc : ℝ) ≤ P + 3 + 3 * Dc := by exact_mod_cast hS
  have hx3 : x ^ (a + 3) = x ^ a * x ^ 3 := by
    rw [Real.rpow_add hx0]; norm_cast
  push_cast
  rw [hx3]
  set X := x ^ a with hLiftEq
  have t1 : (Dc : ℝ) ≤ x * (X / 10 + 2) := hD.trans (mul_le_mul_of_nonneg_left hm1 hx0.le)
  have hXLeScaledX : x ≤ X * x := by nlinarith
  have hOneLeScaledX : 1 ≤ X * x := by nlinarith
  have t2 : 4 * (x * (X / 10 + 2)) + (3 + 3 * E * x) + 3 ≤ (15 + 3 * E) * (X * x) := by
    nlinarith [mul_nonneg hENonneg (sub_nonneg.2 hXLeScaledX)]
  have hCoeffMulLeXMul : (15 + 3 * E) * (X * x) ≤ x * (X * x) := mul_le_mul_of_nonneg_right hxC (by positivity)
  have hXMulLeScaledCube : x * (X * x) ≤ X * x ^ 3 := by
    have : 0 ≤ X * x ^ 2 * (x - 1) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  linarith

end ZetaTheory.JumpCount
