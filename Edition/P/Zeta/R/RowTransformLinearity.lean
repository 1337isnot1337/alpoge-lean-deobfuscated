/- Reading edition
Proves that row transforms and prefix rows are additive, subtractive and homogeneous, and
describes how they interact with extension by zero in shifted and reversed cases.
-/

module
public import P.Zeta.F.FrameGramDefinitions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.RowTransformLinear

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

variable {Φ : Type} {κ m k : ℕ}

private theorem rowTransform_add (v : IntegralProjectivePoint) (Z Z' : Fin (m + 1) → ℤ) : rowTransform v (Z + Z') = rowTransform v Z + rowTransform v Z' := by
  cases v with
  | none => rfl
  | some s => exact Matrix.mulVec_add (pascalShiftMatrix m s) Z Z'

private theorem rowTransform_sub (v : IntegralProjectivePoint) (Z Z' : Fin (m + 1) → ℤ) : rowTransform v (Z - Z') = rowTransform v Z - rowTransform v Z' := by
  cases v with
  | none => rfl
  | some s => exact Matrix.mulVec_sub (pascalShiftMatrix m s) Z Z'

private theorem rowTransform_smul (v : IntegralProjectivePoint) (c : ℤ) (Z : Fin (m + 1) → ℤ) : rowTransform v (c • Z) = c • rowTransform v Z := by
  cases v with
  | none => rfl
  | some s => exact Matrix.mulVec_smul (pascalShiftMatrix m s) c Z

theorem prefixRows_add (v : IntegralProjectivePoint) (i : ℕ) (x y : Φ × Fin (m + 1) → ℤ) :
    prefixRows v i (x + y) = prefixRows v i x + prefixRows v i y := by
  funext p
  exact congrFun (rowTransform_add v (fun l => x (p.1, l)) (fun l => y (p.1, l))) p.2

theorem prefixRows_sub (v : IntegralProjectivePoint) (i : ℕ) (x y : Φ × Fin (m + 1) → ℤ) :
    prefixRows v i (x - y) = prefixRows v i x - prefixRows v i y := by
  funext p
  exact congrFun (rowTransform_sub v (fun l => x (p.1, l)) (fun l => y (p.1, l))) p.2

theorem prefixRows_smul (v : IntegralProjectivePoint) (i : ℕ) (c : ℤ) (x : Φ × Fin (m + 1) → ℤ) :
    prefixRows v i (c • x) = c • prefixRows v i x := by
  funext p
  exact congrFun (rowTransform_smul v c (fun l => x (p.1, l))) p.2

private theorem rowTransform_some_extendByZero (s : ℤ) (hkm2 : k ≤ m) (D : CoordIndex2 κ k → ℤ) (φ : Fin κ) (l : Fin (m + 1))
    (hl : (l : ℕ) ≤ k) :
    rowTransform (some s) (fun j => extendByZero15 (m := m) k D (φ, j)) l =
      rowTransform (some s) (fun j => D (φ, j)) ⟨l, Nat.lt_succ_of_le hl⟩ := by
  set g : ℕ → ℤ := fun j => if h : j ≤ k then ((j.choose l : ℕ) : ℤ) * s ^ (j - l) * D (φ, ⟨j, Nat.lt_succ_of_le h⟩)
    else 0 with hg
  have h1 : rowTransform (some s) (fun j => extendByZero15 (m := m) k D (φ, j)) l = ∑ j : Fin (m + 1), g j := by
    simp only [rowTransform, binomialMatrix, Matrix.mulVec, dotProduct, pascalShiftMatrix, extendByZero15, hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have h2 : rowTransform (some s) (fun j => D (φ, j)) ⟨l, Nat.lt_succ_of_le hl⟩ = ∑ j : Fin (k + 1), g j := by
    simp only [rowTransform, binomialMatrix, Matrix.mulVec, dotProduct, pascalShiftMatrix, hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Nat.lt_succ_iff.mp j.2, ↓reduceDIte]
  rw [h1, h2, Fin.sum_univ_eq_sum_range g, Fin.sum_univ_eq_sum_range g]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
  simp only [Finset.mem_range] at hj
  have hjk : ¬ j ≤ k := by omega
  simp only [hg, hjk, ↓reduceDIte]

theorem prefixRows_some_extend_eq (s : ℤ) {i : ℕ} (hi : i ≤ k) (hkm2 : k ≤ m) {D D' : CoordIndex2 κ k → ℤ}
    (h : prefixRows (some s) i D = prefixRows (some s) i D') :
    prefixRows (some s) i (extendByZero15 (m := m) k D) = prefixRows (some s) i (extendByZero15 (m := m) k D') := by
  funext p
  have hl : ((p.2 : Fin (m + 1)) : ℕ) ≤ k := le_trans p.2.2 hi
  have e := congrFun h (p.1, ⟨⟨p.2, Nat.lt_succ_of_le hl⟩, p.2.2⟩)
  simp only [prefixRows] at e ⊢
  rw [rowTransform_some_extendByZero s hkm2 D p.1 p.2 hl, rowTransform_some_extendByZero s hkm2 D' p.1 p.2 hl]
  exact e

private theorem rowTransform_none_extendByZero (D : CoordIndex2 κ k → ℤ) (φ : Fin κ) (l : Fin (m + 1)) :
    rowTransform none (fun j => extendByZero15 (m := m) k D (φ, j)) l =
      if h : m - (l : ℕ) ≤ k then D (φ, ⟨m - l, Nat.lt_succ_of_le h⟩) else 0 := by
  simp only [rowTransform, Function.comp, extendByZero15, Fin.val_rev]
  split_ifs with h1 h2 h2
  · congr 3; omega
  · omega
  · omega
  · rfl

theorem prefixRows_none_extend_eq_zero {i : ℕ} (hi : i + k < m) (D : CoordIndex2 κ k → ℤ) :
    prefixRows none i (extendByZero15 (m := m) k D) = 0 := by
  funext p
  have hl := p.2.2
  simp only [prefixRows, Pi.zero_apply]
  have hk : ¬ m - ((p.2 : Fin (m + 1)) : ℕ) ≤ k := by omega
  rw [rowTransform_none_extendByZero]
  simp only [hk, ↓reduceDIte]

theorem prefixRows_none_extend_eq {i : ℕ} (hi : m ≤ i + k) (hkm2 : k ≤ m) {D D' : CoordIndex2 κ k → ℤ}
    (h : prefixRows none (i + k - m) D = prefixRows none (i + k - m) D') :
    prefixRows none i (extendByZero15 (m := m) k D) = prefixRows none i (extendByZero15 (m := m) k D') := by
  funext p
  have hl := p.2.2
  have hlm := p.2.1.2
  simp only [prefixRows]
  rw [rowTransform_none_extendByZero, rowTransform_none_extendByZero]
  by_cases hk : m - ((p.2 : Fin (m + 1)) : ℕ) ≤ k
  · simp only [hk, ↓reduceDIte]
    have e := congrFun h (p.1, ⟨⟨(p.2 : ℕ) - (m - k), by omega⟩, by simp only; omega⟩)
    simp only [prefixRows, rowTransform, Function.comp, Fin.rev] at e
    have hidx : k - ((p.2 : ℕ) - (m - k)) = m - (p.2 : ℕ) := by omega
    convert e using 3 <;> simp [hidx]
  · simp only [hk, ↓reduceDIte]

end ZetaTheory.BlockIndex3.RowTransformLinear
