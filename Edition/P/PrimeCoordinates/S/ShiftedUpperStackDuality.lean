/- Reading edition
Derives Gram and norm formulas for shifted images of upper stacks and uses them to
establish opposition and orthogonality relations for hyperplane kernels.
-/

module

public import P.PrimeCoordinates.U.UpperStackDimensionAndGramBounds
public import P.PrimeCoordinates.C.ConjugationLimitExtensionsPart2

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.Top
open MetricCone
variable {K : Type} [Field K] {M N : FiniteRankModel.{0} K} {c : FiniteRankModel.DimensionPreservingMap M N} {V' : N.F}

section Shift
variable {V : M.F} (h : FiniteRankModel.AsymptoticCompatibility c V V')
include h
theorem gram_image_opposite_eq_neg (x : M.F) : pairing2 (c.toFiltration3 x) V' = -pairing2 x V := by
  linarith [(h.of_equiv2.compatible_iff_inner_add_eq_zero _).1 (h.eval_pairing_cancels x), h.inner_eq_integral_mul x]
theorem gram_image_translated_image (x y : M.F) : pairing2 (c.toFiltration3 x) (c.toFiltration3 y ⊞₂ V') = pairing2 (c.toFiltration3 x) (c.toFiltration3 y) - pairing2 x V := by
  rw [h.of_equiv2.symm.inner_box_left_of_compatible (h.eval_pairing_cancels y).symm (h.eval_pairing_cancels x).symm, gram_image_opposite_eq_neg h x]; ring
theorem norm_opposite_eq : norm2 V' = norm2 V := by
  rw [(norm_inner_dist_of_box_eq_zero h.of_equiv2).1, norm_toFiltration]
theorem gram_eq2 (x y : M.F) : pairing2 (c.toFiltration3 x ⊞₂ V') (c.toFiltration3 y ⊞₂ V') =
    pairing2 (c.toFiltration3 x) (c.toFiltration3 y) - pairing2 x V - pairing2 y V + norm2 V ^ 2 := by
  have o := h.of_equiv2.symm
  have hPairingX := (h.eval_pairing_cancels x).symm
  have hPairingY := (h.eval_pairing_cancels y).symm
  rw [o.inner_box_left_of_compatible hPairingY (o.compatible_box hPairingX o.compatible_left), inner_comm _ (c.toFiltration3 y), o.inner_box_left_of_compatible hPairingX hPairingY,
    inner_comm (c.toFiltration3 x ⊞₂ V') V', o.inner_box_left_of_compatible hPairingX o.compatible_left, inner_self, norm_opposite_eq h,
    inner_comm V' (c.toFiltration3 x), gram_image_opposite_eq_neg h, gram_image_opposite_eq_neg h, inner_comm (c.toFiltration3 y)]; ring
theorem opposite_and_cancels_translated {n n' x : M.F} (ho : Filtration2.IsOpposite n n') (hV : Filtration2.CancelsOnSteps n n' V)
    (hx : Filtration2.CancelsOnSteps n n' x) :
    Filtration2.IsOpposite (c.toFiltration3 n) (c.toFiltration3 n') ∧ Filtration2.CancelsOnSteps (c.toFiltration3 n) (c.toFiltration3 n') (c.toFiltration3 x ⊞₂ V') := by
  obtain ⟨o, -, hBoxCompat⟩ := opposite_cancels_map h ho hV
  exact ⟨o, o.compatible_box (map_cancellation_and_gram c o hx).1 hBoxCompat⟩

end Shift

variable {p : ℕ} [Fact p.Prime] {a : GroupAction2 (finitaryGL p) M} {Q : VectorFiltrationSystem a} (hQ : Q.AvoidsZeroDirection) {E B B' C : SubFamily p}
  [FiniteDimensional (ZMod p) E] (h : FiniteRankModel.AsymptoticCompatibility c (UpperStack Q E) V') {u v : CoordSpace p} {φ ψ : CoordDual p}
include hQ h
theorem norm_low_of_eventual_dist_eq (le : B ≤ E) :
    norm2 (c.toFiltration3 (UpperStack Q B) ⊞₂ V') ^ 2 = exists_lattice_matrix_factorization Q * (finrank (ZMod p) E - finrank (ZMod p) B) := by
  have : FiniteDimensional (ZMod p) B := finiteDimensional_of_le le
  rw [normOf_box_sq, norm_toFiltration, norm_opposite_eq h, norm_upperStack_sq hQ, norm_upperStack_sq hQ, gram_image_opposite_eq_neg h, gram_upperStack_of_le hQ le]
  ring
theorem gram_translated_stacks_lower_bound (le : B ≤ E) (le' : B' ≤ E) (hC : C ≤ B) (hC' : C ≤ B') :
    exists_lattice_matrix_factorization Q * (finrank (ZMod p) C - finrank (ZMod p) B - finrank (ZMod p) B' + finrank (ZMod p) E) ≤
      pairing2 (c.toFiltration3 (UpperStack Q B) ⊞₂ V') (c.toFiltration3 (UpperStack Q B') ⊞₂ V') := by
  have : FiniteDimensional (ZMod p) B := finiteDimensional_of_le le
  have : FiniteDimensional (ZMod p) B' := finiteDimensional_of_le le'
  rw [gram_eq2 h, norm_upperStack_sq hQ, gram_upperStack_of_le hQ le, gram_upperStack_of_le hQ le']
  linarith [(common_rank_le_gram_upperStack hQ hC hC').trans (gram_le_gram_toFiltration c (UpperStack Q B) (UpperStack Q B'))]
theorem gram_vector_translated_stack_nonneg (le : B ≤ E) (hu : u ∈ B) (u0 : u ≠ 0) :
    0 ≤ pairing2 (c.toFiltration3 (Q.F u)) (c.toFiltration3 (UpperStack Q B) ⊞₂ V') := by
  have : FiniteDimensional (ZMod p) B := finiteDimensional_of_le le
  have hl : joinedRays u ≤ B := (span_singleton_le_iff_mem u B).mpr hu
  have h1 := gram_upperStack_of_le hQ hl
  have h2 := gram_upperStack_of_le hQ (hl.trans le)
  rw [upperStack_line hQ u0] at h1 h2; rw [gram_image_translated_image h]
  linarith [gram_le_gram_toFiltration c (Q.F u) (UpperStack Q B)]
theorem eventually_opposite_low (hu : u ∈ E) (hφ : φ u ≠ 0) :
    Filtration2.IsOpposite (c.toFiltration3 (Q.F u)) (c.toFiltration3 (UpperStack Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') := by
  have hd : u ∉ E ⊓ LinearMap.ker φ := fun m => hφ m.2
  have u0 : u ≠ 0 := fun e => hφ (e ▸ map_zero φ)
  have hsum := upperStack_sup_line hQ hd
  rw [line_sup_inf_ker_eq hu hφ] at hsum
  have hdim := finrank_eq_finrank_inf_ker_add_one (B := E) hu hφ
  have h0 := (frame_upperStack Q _).trace_zero_on_real_span hQ hd
  have hu1 := gram_upperStack_of_le hQ ((span_singleton_le_iff_mem u E).2 hu)
  rw [upperStack_line hQ u0, finrank_span_singleton u0] at hu1
  have hUpperStackEq : pairing2 (UpperStack Q E) (Q.F u ⊞₂ UpperStack Q (E ⊓ LinearMap.ker φ)) =
      pairing2 (UpperStack Q E) (Q.F u) + pairing2 (UpperStack Q E) (UpperStack Q (E ⊓ LinearMap.ker φ)) := by
    rw [← hsum, inner_self, norm_upperStack_sq hQ, inner_comm _ (Q.F u), hu1, inner_comm (UpperStack Q E),
      gram_upperStack_of_le hQ inf_le_left, hdim]; ring
  have hip : pairing2 (c.toFiltration3 (Q.F u)) (c.toFiltration3 (UpperStack Q (E ⊓ LinearMap.ker φ))) = 0 := by
    simp only [MetricCone.pairing2, norm_toFiltration, h.preserves_pairing_of_additivity hUpperStackEq]
    simpa [MetricCone.pairing2] using h0
  refine box_eq_zero_of_norm_eq_inner_le ?_ ?_
  · rw [← pow_left_inj₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero, norm_low_of_eventual_dist_eq hQ h inf_le_left,
      norm_toFiltration, norm_from_zero_filtration_eq Q u0, hdim]; ring
  · rw [gram_image_translated_image h, hip, norm_toFiltration, norm_from_zero_filtration_eq Q u0, hu1]; simp
theorem gram_vector_vector_and_dual_zero (hu : u ∈ E) (hWitness : v ∈ E) (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    pairing2 (c.toFiltration3 (Q.F u)) (c.toFiltration3 (Q.F v)) = 0 ∧
      pairing2 (c.toFiltration3 (Q.F u)) (c.toFiltration3 (UpperStack Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') = 0 := by
  have ha := (gram_vectors_nonneg Q u0 fun e : v = 0 => h₁ (e ▸ map_zero ψ)).trans
    (gram_le_gram_toFiltration c (Q.F u) (Q.F v))
  have hb := gram_vector_translated_stack_nonneg hQ h inf_le_left (⟨hu, h₀⟩ : u ∈ E ⊓ LinearMap.ker ψ) u0
  have hs := (eventually_opposite_low hQ h hWitness h₁).inner_add_inner_nonpos (c.toFiltration3 (Q.F u))
  constructor <;> linarith
theorem dual_gram_zero_and_box_eq (hu : u ∈ E) (hWitness : v ∈ E) (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    pairing2 (c.toFiltration3 (UpperStack Q (E ⊓ LinearMap.ker φ)) ⊞₂ V')
             (c.toFiltration3 (UpperStack Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') = 0 ∧
      (c.toFiltration3 (UpperStack Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') ⊞₂
          (c.toFiltration3 (UpperStack Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') =
        c.toFiltration3 (UpperStack Q (E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ)) ⊞₂ V' := by
  have hu' : u ∈ E ⊓ LinearMap.ker ψ := ⟨hu, h₀⟩
  have hFinrankKerPhi := finrank_eq_finrank_inf_ker_add_one (B := E) hu hφ
  have hFinrankKerPsi := finrank_eq_finrank_inf_ker_add_one (B := E) hWitness h₁
  have hFinrankRestrictedKerPhi := finrank_eq_finrank_inf_ker_add_one hu' hφ
  obtain ⟨hInfKerPhiLeE, hInfKerPsiLeE⟩ : E ⊓ LinearMap.ker φ ≤ E ∧ E ⊓ LinearMap.ker ψ ≤ E := ⟨inf_le_left, inf_le_left⟩
  have hInfKersLeE : E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E := inf_le_left.trans hInfKerPsiLeE
  have hInfKersLeInfKerPhi := le_inf hInfKersLeE (inf_le_right : _ ≤ LinearMap.ker φ)
  have lo := gram_translated_stacks_lower_bound hQ h hInfKerPhiLeE hInfKerPsiLeE hInfKersLeInfKerPhi inf_le_left
  have a1 := gram_translated_stacks_lower_bound hQ h hInfKersLeE hInfKerPhiLeE le_rfl hInfKersLeInfKerPhi
  have a2 := gram_translated_stacks_lower_bound hQ h hInfKersLeE hInfKerPsiLeE le_rfl inf_le_left
  have n1 := norm_low_of_eventual_dist_eq hQ h hInfKersLeE
  have hNormLowKerPhi := norm_low_of_eventual_dist_eq hQ h hInfKerPhiLeE
  have hNormLowKerPsi := norm_low_of_eventual_dist_eq hQ h hInfKerPsiLeE
  have hs := (eventually_opposite_low hQ h hu hφ).inner_add_inner_nonpos (c.toFiltration3 (UpperStack Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V')
  have h0 := (gram_vector_vector_and_dual_zero hQ h hu hWitness (fun e => hφ (e ▸ map_zero φ)) h₀ h₁).2
  simp only [eq_sub_of_add_eq hFinrankRestrictedKerPhi.symm, eq_sub_of_add_eq hFinrankKerPhi.symm,
    eq_sub_of_add_eq hFinrankKerPsi.symm] at lo a1 a2 n1 hNormLowKerPhi hNormLowKerPsi
  rw [inner_comm] at h0; rw [h0, zero_add, inner_comm] at hs
  have ho := le_antisymm hs (by linarith)
  refine ⟨ho, (eq_add_of_norm_le (le_of_pow_le_pow_left₀ two_ne_zero (normOf_nonneg _) ?_) ?_).symm⟩
  · rw [n1, normOf_box_sq]; linarith
  · rw [normOf_box_sq]; linarith

end AuxiliaryTheory.PrimeCoordinates.Top
