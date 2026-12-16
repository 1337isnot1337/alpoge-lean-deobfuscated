/- Reading edition
Shows that bounded coordinate ratio conditions commute with ring maps between fields,
finds a number field supporting a finite family, combines local logarithmic
inequalities over a common number field into a global bound, and records that the
absolute logarithmic height is nonnegative.
-/

import P.Vojta.H.HeightBoundStatementsAndImplications

noncomputable section

namespace ArithmeticCore.Vojta.CoordinateRatioHeights

open Module Coordinates4 BogomolovMiyaokaYauTheory SearchHeights2
open scoped Classical

def coneGenerators {k : Type} [Field k] (r : ℕ) (x : ℕ → k) (i j u : ℕ) : k :=
  if u % 2 = 0 then truncateCoordinates r x u / x (2 * i) else prepend 1 (truncateCoordinates r x) (u / 2) / prepend 1 x j

def CoordinateRatioWitness {k : Type} [Field k] (r : ℕ) (x : ℕ → k) (m n N : ℕ) (f : k) : Prop :=
  ∀ i < r, ∀ j ≤ 2 * r, ∀ l < r, x (2 * i) * prepend 1 x j = 0 ∨
    ApproximationCondition N (f * x (2 * l + 1) ^ (m * n + 1) / (x (2 * i) ^ (m * n) * prepend 1 x j ^ n)) (coneGenerators r x i j)

theorem slot_index_iff_exists_nonzero_witness {k : Type} [Field k] {r : ℕ} {x : ℕ → k} {m n N : ℕ} :
    HasBoundedScaledRatios r x m n N ↔ ∃ f ≠ (0 : k), CoordinateRatioWitness r x m n N f := Iff.rfl

section
variable {k k' : Type} [Field k] [Field k'] (σ : k →+* k') {r : ℕ} {x : ℕ → k} {x' : ℕ → k'}

theorem map_truncate_coordinates (h : ∀ u < 2 * r, x' u = σ (x u)) (u : ℕ) : truncateCoordinates r x' u = σ (truncateCoordinates r x u) := by
  unfold truncateCoordinates
  split_ifs with hu
  · exact h u hu
  · simp

theorem map_prepend_one_of_le (h : ∀ u < 2 * r, x' u = σ (x u)) {j : ℕ} (hj : j ≤ 2 * r) : prepend 1 x' j = σ (prepend 1 x j) := by
  cases j with
  | zero => exact (map_one σ).symm
  | succ j => exact h j hj

theorem map_coordinate_ratios (h : ∀ u < 2 * r, x' u = σ (x u)) {i j : ℕ} (hi : i < r) (hj : j ≤ 2 * r) :
    coneGenerators r x' i j = σ ∘ coneGenerators r x i j := by
  funext u
  simp only [coneGenerators, Function.comp]
  split_ifs
  · rw [map_div₀, map_truncate_coordinates σ h, h _ (by omega)]
  · rw [map_div₀, map_prepend_one_of_le σ h hj]
    congr 1
    cases u / 2 with
    | zero => exact (map_one σ).symm
    | succ j => exact map_truncate_coordinates σ h j

theorem map_ratio_witness_iff (hC : IntegralityBoundAxioms) (h : ∀ u < 2 * r, x' u = σ (x u)) {m n N : ℕ} {f : k} :
    CoordinateRatioWitness r x' m n N (σ f) ↔ CoordinateRatioWitness r x m n N f := by
  refine forall₂_congr fun i hi => forall₂_congr fun j hj => forall₂_congr fun l hl => ?_
  rw [map_coordinate_ratios σ h hi hj, map_prepend_one_of_le σ h hj, h (2 * i) (by omega), h (2 * l + 1) (by omega), ← hC.map σ, ← map_mul,
    map_eq_zero]
  simp only [map_div₀, map_mul, map_pow]

end

theorem prepend_truncate_eq_of_le {k : Type} [Field k] {r : ℕ} (x : ℕ → k) {j : ℕ} (hj : j ≤ 2 * r) :
    prepend 1 (truncateCoordinates r x) j = prepend 1 x j := by
  cases j with
  | zero => rfl
  | succ j => exact ite_eq_left hj

theorem prepend_truncate_eq_zero_of_lt {k : Type} [Field k] {r : ℕ} (x : ℕ → k) {j : ℕ} (hj : 2 * r < j) :
    prepend 1 (truncateCoordinates r x) j = 0 := by
  cases j with
  | zero => omega
  | succ j => exact ite_eq_right (by omega)

theorem exists_number_field_supporting_family (hP : TangentFrame.PlaceProperties) (ι : Type) [Finite ι] (a : ι → Qbar) : ∃ (E : Type) (_ : Field E)
    (_ : NumberField E) (_ : Algebra E Qbar) (_ : Ext E), ∀ i, IsInBaseField E (a i) := by
  have := Fintype.ofFinite ι
  obtain ⟨E, _, _, _, -, h⟩ := (hP.plain ℚ).2.1 (Finset.univ.image a)
  obtain ⟨T, -⟩ := hP.ext E
  exact ⟨E, _, inferInstance, _, T, fun i => h _ (Finset.mem_image_of_mem a (Finset.mem_univ i))⟩

theorem height_le_of_local_log_bounds (hProductFormula : CyclicGraphData.ProductFormulaAxioms) {E : Type} [Field E] [NumberField E] [Algebra E Qbar] (T : Ext E)
    {A B C : AbsoluteValue Qbar ℝ → ℝ} {a b c p q n e : ℝ} {g : Qbar} (hg : IsInBaseField E g)
    (hA : T.total_layout_size_le A = finrank ℚ E * a ∧ CyclicGraphData.HasFinitePlaceSupport T A) (hB : T.total_layout_size_le B = finrank ℚ E * b ∧ CyclicGraphData.HasFinitePlaceSupport T B)
    (hC : T.total_layout_size_le C = finrank ℚ E * c ∧ CyclicGraphData.HasFinitePlaceSupport T C)
    (h : ∀ v : AbsoluteValue Qbar ℝ, Real.log (v g) + p * A v ≤ q * B v + n * C v + e ∧
      (IsNonarchimedean v → Real.log (v g) + p * A v ≤ q * B v + n * C v)) : p * a ≤ q * b + n * c + e := by
  obtain ⟨baseData, s1, s2, -, hSplit⟩ := hProductFormula E T
  obtain ⟨g1, g2⟩ := hSplit g hg
  obtain ⟨a1, a2⟩ := s2 A p hA.2
  obtain ⟨bFst, bSnd⟩ := s2 B q hB.2
  obtain ⟨c1, c2⟩ := s2 C n hC.2
  obtain ⟨l1, hLeftSpec, -⟩ := s1 _ _ g1 a1
  obtain ⟨r1, r2, -⟩ := s1 _ _ bFst c1
  have := (s1 _ _ l1 r1).2.2 e (fun v => (h _).1) fun v => (h _).2 (baseData v)
  rw [hLeftSpec, r2, g2, a2, bSnd, c2, hA.1, hB.1, hC.1] at this
  have hd : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  exact le_of_mul_le_mul_left (by linarith) hd

theorem height_nonneg24 {ι : Type} [Finite ι] (a : ι → Qbar) : 0 ≤ absoluteLogHeight2 a :=
  div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)

end ArithmeticCore.Vojta.CoordinateRatioHeights
