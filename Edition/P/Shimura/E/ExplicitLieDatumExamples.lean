/- Reading edition
Constructs explicit Lie lattice data, a trivial datum and a five-dimensional example with
computed bracket, invariant form and eigenspaces, and verifies the example has a nonempty
set of period points.
-/

import P.Shimura.M.MixedPeriodDomainsAndIndexedForms

set_option autoImplicit false
noncomputable section
namespace MixedShimura3
open Matrix Complex PureShimura2
variable {n : ℕ}

def zilberPinkTransfer : Prop := ZilberPink2 → PureShimura2.ZilberPink2
def zilberPinkConsequences : Prop := ZilberPink2 → MixedShimura2.MixedOptimalityStatement ∧ MixedShimura2.JacobiOptimalityStatement

theorem mem_eigenspace_zero_iff (L : LieLattice2 n) (R : Type) [Field R] (k : ℕ) (x : Fin n → R) : x ∈ inducedMap L 0 R k ↔ (k : R) • x = 0 := by
  simp [inducedMap, splitting_map, ad, eq_comm]

def trivialDatum (L : LieLattice2 n) : ActionCompatibilityData n where
  L := L
  w := 0
  u := ⊥
  deg := by simp [ad]
  lieCenter := by
    intro x _ _ s hs
    have : s = 0 := by simpa using (mem_eigenspace_zero_iff L ℚ 2 s).1 hs
    simp [this]
  low := by
    intro x hx
    have : x = 0 := by simpa using hx
    exact (mem_eigenspace_zero_iff L ℚ 2 x).2 (by simp [this])

theorem period_point_of_trivial (L : LieLattice2 n) (J : Fin n → ℝ) (h : J ∈ PureShimura2.periodPoints2 L) : (fun i => -I * J i) ∈ periodPoints2 (trivialDatum L) := by
  refine ⟨J, 0, 0, ⟨(mem_eigenspace_zero_iff L ℝ 0 J).2 (by simp), fun x _ => ⟨?_, fun hx _ => ?_⟩, ⟨0, fun v hWitness => ?_⟩, fun s hs => ?_⟩,
    (mem_eigenspace_zero_iff L ℝ 1 0).2 (by simp), (mem_eigenspace_zero_iff L ℂ 2 0).2 (by simp), ?_⟩
  · show (ad L ℝ J ^ 3) *ᵥ x = -(ad L ℝ J *ᵥ x)
    rw [h.1, neg_mulVec]
  · have := h.2.dotProduct_mulVec_pos hx
    rw [neg_mulVec, dotProduct_neg, star_trivial] at this
    exact neg_pos.1 this
  · have : v = 0 := by simpa using (mem_eigenspace_zero_iff L ℝ 1 v).1 hWitness
    simp [this]
  · have : s = 0 := by simpa using (mem_eigenspace_zero_iff L ℝ 2 s).1 hs
    simp [this]
  · simp [trivialDatum, ad]

def hExpLe8 : LieLattice2 5 where
  c := ![!![0,0,0,0,0; 0,0,0,0,0; 0,0,1,0,0; 0,0,0,1,0; 0,0,0,0,2], !![0,0,0,0,0; 0,0,0,0,0; 0,0,0,-1,0; 0,0,1,0,0; 0,0,0,0,0],
    !![0,0,0,0,0; 0,0,0,0,0; -1,0,0,0,0; 0,-1,0,0,0; 0,0,0,1,0], !![0,0,0,0,0; 0,0,0,0,0; 0,1,0,0,0; -1,0,0,0,0; 0,0,-1,0,0],
    !![0,0,0,0,0; 0,0,0,0,0; 0,0,0,0,0; 0,0,0,0,0; -2,0,0,0,0]]
  alt := by decide
  jac := by decide +kernel

theorem ad_five_mulVec (R : Type) [CommRing R] (x y : Fin 5 → R) : ad hExpLe8 R x *ᵥ y = ![0, 0, -x 2 * y 0 + x 3 * y 1 + x 0 * y 2 - x 1 * y 3,
    -x 3 * y 0 - x 2 * y 1 + x 1 * y 2 + x 0 * y 3, -2 * x 4 * y 0 - x 3 * y 2 + x 2 * y 3 + 2 * x 0 * y 4] := by
  ext i; fin_cases i <;> simp [ad, hExpLe8, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem five_form_eq (R : Type) [CommRing R] (x y : Fin 5 → R) : x ⬝ᵥ killingMatrix2 hExpLe8 R *ᵥ y = 6 * x 0 * y 0 - 2 * x 1 * y 1 := by
  have : ∀ i j : Fin 5, (hExpLe8.c i * hExpLe8.c j).trace = if i = 0 ∧ j = 0 then 6 else if i = 1 ∧ j = 1 then -2 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [hExpLe8, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ]
  simp [killingMatrix2, this, mulVec, dotProduct, Fin.sum_univ_succ]; ring

theorem mem_eigenspace_five_iff (R : Type) [Field R] (k : ℕ) (x : Fin 5 → R) : x ∈ inducedMap hExpLe8 ![1,0,0,0,0] R k ↔
    0 = k * x 0 ∧ 0 = k * x 1 ∧ x 2 = k * x 2 ∧ x 3 = k * x 3 ∧ 2 * x 4 = k * x 4 := by
  simp [inducedMap, ad_five_mulVec, splitting_map, funext_iff, Fin.forall_fin_succ]

def fiveDimDatum : ActionCompatibilityData 5 where
  L := hExpLe8
  w := ![1,0,0,0,0]
  u := ⊥
  deg := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    have h2 : ∀ y : Fin 5 → ℚ, (2 : Matrix (Fin 5) (Fin 5) ℚ) *ᵥ y = y + y := fun y => by
      rw [← one_add_one_eq_two, add_mulVec, one_mulVec]
    generalize (Pi.single i 1 : Fin 5 → ℚ) = y
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, h2, ad_five_mulVec, zero_mulVec]
    ext k; fin_cases k <;> simp [vecHead, vecTail] <;> ring
  lieCenter := by
    intro x hx h0 s hs
    rw [mem_eigenspace_five_iff] at hx hs; rw [five_form_eq] at h0
    obtain ⟨-, -, a2, a3, hLastCoord⟩ := hx; obtain ⟨hSBase, hSCondition, hCoordTwo, hCoordThree, -⟩ := hs
    have : x 0 = 0 := by simpa using h0
    have c0 : s 0 = 0 := by simpa using hSBase
    have c1 : s 1 = 0 := by simpa using hSCondition
    have c2 : s 2 = 0 := by push_cast at hCoordTwo; linarith
    have hSThreeZero : s 3 = 0 := by push_cast at hCoordThree; linarith
    simp [ad_five_mulVec, this, c0, c1, c2, hSThreeZero]
  low := by
    intro x hx
    have : x = 0 := by simpa using hx
    simp [this, inducedMap]

theorem five_datum_complex_structure : IsHodgeGenerator fiveDimDatum ![0, 1 / 2, 0, 0, 0] := by
  refine ⟨(mem_eigenspace_five_iff ℝ 0 _).2 (by simp), fun x hx => ?_, ⟨![0,0,0,0,1], fun v hWitness => ?_⟩, fun s hs => ?_⟩
  · obtain ⟨-, -, a2, a3, hLastCoord⟩ := (mem_eigenspace_five_iff ℝ 0 x).1 hx
    simp only [Nat.cast_zero, zero_mul] at a2 a3 hLastCoord
    have h : ad hExpLe8 ℝ ![0, 1 / 2, 0, 0, 0] *ᵥ x = 0 := by simp [ad_five_mulVec, a2, a3]
    refine ⟨?_, fun hNonzero h0 => ?_⟩
    · show (ad hExpLe8 ℝ _ ^ 3) *ᵥ x = -(ad hExpLe8 ℝ _ *ᵥ x)
      rw [pow_succ, ← mulVec_mulVec, h]; simp
    · show x ⬝ᵥ (killingMatrix2 hExpLe8 ℝ * (1 + (2 : ℝ) • ad hExpLe8 ℝ _ ^ 2)) *ᵥ x < 0
      have hXZeroEqZero : x 0 = 0 := by
        have : x ⬝ᵥ killingMatrix2 hExpLe8 ℝ *ᵥ splitting_map ℝ ![1,0,0,0,0] = 0 := h0
        rw [five_form_eq] at this; simpa [splitting_map] using this
      have h1 : x 1 ≠ 0 := fun h1 => hNonzero (by ext k; fin_cases k <;> simp [*]; linarith)
      rw [← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h, mulVec_zero, smul_zero, add_zero,
        five_form_eq, hXZeroEqZero]
      have := mul_self_pos.2 h1
      nlinarith
  · obtain ⟨a0, a1, -, -, hLastCoord⟩ := (mem_eigenspace_five_iff ℝ 1 v).1 hWitness
    simp only [Nat.cast_one, one_mul] at a0 a1 hLastCoord
    have hVFourEqZero : v 4 = 0 := by linarith
    refine ⟨?_, fun hNonzero => ?_⟩
    · show ((4 : ℝ) • ad hExpLe8 ℝ _ ^ 2) *ᵥ v = -v
      rw [smul_mulVec, pow_two, ← mulVec_mulVec, ad_five_mulVec, ad_five_mulVec]
      ext k; fin_cases k <;> simp [← a0, ← a1, hVFourEqZero] <;> ring
    · show 0 < _ ⬝ᵥ ad hExpLe8 ℝ v *ᵥ ad hExpLe8 ℝ _ *ᵥ v
      rw [ad_five_mulVec, ad_five_mulVec]
      have : v 2 ≠ 0 ∨ v 3 ≠ 0 := by
        by_contra hc; push_neg at hc
        exact hNonzero (by ext k; fin_cases k <;> simp [← a0, ← a1, hVFourEqZero, hc.1, hc.2])
      simp [dotProduct, Fin.sum_univ_succ]
      rcases this with h | h <;> have := mul_self_pos.2 h <;> nlinarith [mul_self_nonneg (v 2), mul_self_nonneg (v 3)]
  · obtain ⟨-, -, hCoordTwo, hCoordThree, -⟩ := (mem_eigenspace_five_iff ℝ 2 s).1 hs
    have c2 : s 2 = 0 := by push_cast at hCoordTwo; linarith
    have hSThreeZero : s 3 = 0 := by push_cast at hCoordThree; linarith
    show ad hExpLe8 ℝ _ *ᵥ s = 0
    simp [ad_five_mulVec, c2, hSThreeZero]

theorem five_period_points_nonempty : (periodPoints2 fiveDimDatum).Nonempty :=
  ⟨_, _, 0, 0, five_datum_complex_structure, by simp [inducedMap], by simp [inducedMap], rfl⟩

end MixedShimura3
