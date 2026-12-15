/- Reading edition
Shows that differentials preserve graded pieces and that exactness from degree d0 on is
equivalent to having homogeneous preimages of the same degree for every graded cycle.
-/

module
public import P.AbelianHeights.C.CechComplexStatementCatalog

@[expose] public section

universe u

namespace ArithmeticCore.AbelianHeights2.AlgebraicTools

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {ι B : Type*} [CommRing B]

private lemma homogeneousComponent_mul_of_le {φ ψ : MvPolynomial ι B} {n m : ℕ}
    (hφ : φ.IsHomogeneous n) (h : n ≤ m) :
    homogeneousComponent m (φ * ψ) = φ * homogeneousComponent (m - n) ψ := by
  rw [← decomposition.decompose'_apply, ← decomposition.decompose'_apply]
  exact DirectSum.coe_decompose_mul_of_left_mem_of_le (homogeneousSubmodule ι B) hφ h

private lemma homogeneousComponent_mul_of_lt {φ ψ : MvPolynomial ι B} {n m : ℕ}
    (hφ : φ.IsHomogeneous n) (h : m < n) : homogeneousComponent m (φ * ψ) = 0 := by
  rw [← decomposition.decompose'_apply]
  exact DirectSum.coe_decompose_mul_of_left_mem_of_not_le (homogeneousSubmodule ι B) hφ
    (not_le.2 h)

private noncomputable def degreeSubmodule (e : ℤ) : Submodule B (MvPolynomial ι B) :=
  if 0 ≤ e then homogeneousSubmodule ι B e.toNat else ⊥

private lemma mem_gradedPiece_iff3 (C : GradedFreeComplex ι B) {j : ℕ} {d : ℤ}
    {v : Fin (C.rank j) → MvPolynomial ι B} :
    v ∈ C.gradedPiece j d ↔ ∀ l, v l ∈ degreeSubmodule (d - C.twist j l) := by
  simp [GradedFreeComplex.gradedPiece, degreeSubmodule, Submodule.mem_pi]

private lemma isHomogeneous_of_mem_degreeSubmodule {e : ℤ} {p : MvPolynomial ι B}
    (hp : p ∈ degreeSubmodule e) (he : 0 ≤ e) : p.IsHomogeneous e.toNat := by
  simpa [degreeSubmodule, he] using hp

private lemma eq_zero_of_mem_degreeSubmodule_neg {e : ℤ} {p : MvPolynomial ι B}
    (hp : p ∈ degreeSubmodule e) (he : e < 0) : p = 0 := by
  simpa [degreeSubmodule, not_le.2 he] using hp

private lemma mul_mem_degreeSubmodule {a p : MvPolynomial ι B} {s t d : ℤ}
    (ha : a ≠ 0 → ∃ n : ℕ, (n : ℤ) = s - t ∧ a.IsHomogeneous n)
    (hp : p ∈ degreeSubmodule (d - s)) : a * p ∈ degreeSubmodule (d - t) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  obtain ⟨n, hn, hna⟩ := ha ha0
  rcases lt_or_ge (d - s) 0 with hs | hs
  · simp [eq_zero_of_mem_degreeSubmodule_neg hp hs]
  have hpe := isHomogeneous_of_mem_degreeSubmodule hp hs
  have ht : 0 ≤ d - t := by omega
  simp only [degreeSubmodule, ht, ↓reduceIte, mem_homogeneousSubmodule]
  convert hna.mul hpe using 1
  omega

private lemma diff_mulVec_mem_gradedPiece (C : GradedFreeComplex ι B) (j : ℕ) {d : ℤ}
    {v : Fin (C.rank (j + 1)) → MvPolynomial ι B} (hWitness : v ∈ C.gradedPiece (j + 1) d) :
    (C.diff j).mulVec v ∈ C.gradedPiece j d := by
  rw [mem_gradedPiece_iff3] at hWitness ⊢
  intro k
  rw [Matrix.mulVec, dotProduct]
  exact Submodule.sum_mem _ fun l _ ↦ mul_mem_degreeSubmodule (C.homogeneous j k l) (hWitness l)

private lemma exists_graded_preimage (C : GradedFreeComplex ι B) (j : ℕ) {d : ℤ}
    {v : Fin (C.rank (j + 1)) → MvPolynomial ι B} (hWitness : v ∈ C.gradedPiece (j + 1) d)
    {u : Fin (C.rank (j + 2)) → MvPolynomial ι B} (hu : (C.diff (j + 1)).mulVec u = v) :
    ∃ u' ∈ C.gradedPiece (j + 2) d, (C.diff (j + 1)).mulVec u' = v := by
  classical
  set u' : Fin (C.rank (j + 2)) → MvPolynomial ι B := fun l ↦
    if 0 ≤ d - C.twist (j + 2) l then homogeneousComponent (d - C.twist (j + 2) l).toNat (u l)
    else 0
  have hmem : u' ∈ C.gradedPiece (j + 2) d := by
    rw [mem_gradedPiece_iff3]
    intro l
    by_cases hl : 0 ≤ d - C.twist (j + 2) l
    · simp only [u', hl, ↓reduceIte, degreeSubmodule, mem_homogeneousSubmodule]
      exact homogeneousComponent_isHomogeneous _ _
    · simp only [u', hl, ↓reduceIte]
      exact zero_mem _
  refine ⟨u', hmem, funext fun k ↦ ?_⟩
  have hwj := (mem_gradedPiece_iff3 C).1 hWitness k
  have hwk := (mem_gradedPiece_iff3 C).1 (diff_mulVec_mem_gradedPiece C (j + 1) hmem) k
  rcases lt_or_ge (d - C.twist (j + 1) k) 0 with hk | hk
  · rw [eq_zero_of_mem_degreeSubmodule_neg hwk hk, eq_zero_of_mem_degreeSubmodule_neg hwj hk]
  rw [← homogeneousComponent_eq_self (isHomogeneous_of_mem_degreeSubmodule hwj hk), ← hu]
  simp only [Matrix.mulVec, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rcases eq_or_ne (C.diff (j + 1) k l) 0 with h0 | h0
  · simp [h0]
  obtain ⟨n, hn, hHomog⟩ := C.homogeneous (j + 1) k l h0
  replace hn : (n : ℤ) = C.twist (j + 2) l - C.twist (j + 1) k := hn
  rcases lt_or_ge (d - C.twist (j + 1) k).toNat n with hlt | hle
  · have hl : ¬0 ≤ d - C.twist (j + 2) l := by omega
    rw [homogeneousComponent_mul_of_lt hHomog hlt]
    simp only [u', hl, ↓reduceIte, mul_zero]
  · have hl : 0 ≤ d - C.twist (j + 2) l := by omega
    rw [homogeneousComponent_mul_of_le hHomog hle]
    simp only [u', hl, ↓reduceIte]
    congr 3
    omega

theorem graded_exactness_criterion : GradedExactnessCriterion.{u} := by
  intro ι B _ _ C j
  refine ⟨fun d v hWitness ↦ diff_mulVec_mem_gradedPiece C j hWitness, fun d₀ ↦ ⟨fun h d hd v hWitness hNotMem63 ↦ ?_, ?_⟩⟩
  · obtain ⟨u, hu⟩ := h d hd v hWitness hNotMem63
    exact exists_graded_preimage C j hWitness hu
  · intro h d hd v hWitness hNotMem63
    obtain ⟨u, -, hu⟩ := h d hd v hWitness hNotMem63
    exact ⟨u, hu⟩

end ArithmeticCore.AbelianHeights2.AlgebraicTools
