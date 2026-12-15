/- Reading edition
Proves by induction, pivoting on a largest coefficient, that two norms on one subspace
admit a common basis orthonormal for the first and orthonormal after scaling for the
second. It expresses the norm drop as a sum.
-/

import P.Arithmetic.A.AdelicGeometryStatementsOverScaledPoints
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas
import P.Arithmetic.V.ValuedOrthonormalFamilies

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.OrthonormalBases

open Module
open scoped NNReal

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν ν' : V → ℝ≥0}

theorem common_basis_succ_step {n : ℕ}
    (ih : ∀ e f : Fin n → V, IsOrthonormal2 b ν e → IsOrthonormal2 b ν' f →
      Submodule.span Ω (Set.range f) = Submodule.span Ω (Set.range e) →
      ∃ (E : Fin n → V) (C : Fin n → Ω), Submodule.span Ω (Set.range E) = Submodule.span Ω (Set.range e) ∧
        IsOrthonormal2 b ν E ∧ IsOrthonormal2 b ν' fun i => C i • E i)
    (e f : Fin (n + 1) → V) (g : Fin (n + 1) → Fin (n + 1) → Ω) (he : IsOrthonormal2 b ν e) (hf : IsOrthonormal2 b ν' f)
    (hfg : ∀ i, f i = ∑ j, g i j • e j) (hmax : ∀ i j, b (g i j) ≤ b (g 0 0)) (h0 : g 0 0 ≠ 0) :
    ∃ (E : Fin (n + 1) → V) (C : Fin (n + 1) → Ω),
      Submodule.span Ω (Set.range E) = Submodule.span Ω (Set.range e) ∧
        IsOrthonormal2 b ν E ∧ IsOrthonormal2 b ν' fun i => C i • E i := by
  have hPivotPos : 0 < b (g 0 0) := (Valuation.pos_iff b).mpr h0
  have hq : ∀ i j, b (g i j / g 0 0) ≤ 1 := fun i j => by
    rw [map_div₀]
    exact div_le_one_of_le₀ (hmax i j) hPivotPos.le
  have hOrthoCons : IsOrthonormal2 b ν (Fin.cons (e 0) fun j : Fin n => e j.succ : Fin (n + 1) → V) := by
    have h1 : (Fin.cons (e 0) fun j : Fin n => e j.succ : Fin (n + 1) → V) = e := Fin.cons_self_tail e
    rwa [h1]
  have hf' : IsOrthonormal2 b ν' (Fin.cons (f 0) fun j : Fin n => f j.succ : Fin (n + 1) → V) := by
    have h1 : (Fin.cons (f 0) fun j : Fin n => f j.succ : Fin (n + 1) → V) = f := Fin.cons_self_tail f
    rwa [h1]
  set u := e 0 + ∑ j : Fin n, (g 0 j.succ / g 0 0) • e j.succ with huDef
  have hOrthoShear := IsOrthonormal2.cons_add_tail_combination hOrthoCons (t := fun j : Fin n => g 0 j.succ / g 0 0) fun j => hq 0 j.succ
  have hOrthoElim := IsOrthonormal2.tail_add_head_multiple hf' (t := fun i : Fin n => -(g i.succ 0 / g 0 0)) fun i => by
    rw [Valuation.map_neg]; exact hq i.succ 0
  set fs : Fin n → V := fun i => f i.succ + -(g i.succ 0 / g 0 0) • f 0 with hFsDef2
  set tailVecs : Fin n → V := fun j => e j.succ with hTailDef2
  have hu : g 0 0 • u = f 0 := by
    rw [hfg 0, Fin.sum_univ_succ, huDef, smul_add, Finset.smul_sum]
    simp only [smul_smul, mul_div_cancel₀ _ h0]
  have hmem : ∀ i, fs i ∈ Submodule.span Ω (Set.range tailVecs) := by
    intro i
    have hc : g i.succ 0 • e 0 + -(g i.succ 0 / g 0 0) • (g 0 0 • e 0) = 0 := by
      rw [smul_smul, ← add_smul, neg_mul, div_mul_cancel₀ _ h0, add_neg_cancel, zero_smul]
    have hsum : ∀ c : Fin n → Ω, ∑ j : Fin n, c j • e j.succ ∈ Submodule.span Ω (Set.range tailVecs) := fun c =>
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hx : fs i = (g i.succ 0 • e 0 + -(g i.succ 0 / g 0 0) • (g 0 0 • e 0)) +
        (∑ j : Fin n, g i.succ j.succ • e j.succ + -(g i.succ 0 / g 0 0) • ∑ j : Fin n, g 0 j.succ • e j.succ) := by
      rw [hFsDef2]
      simp only
      rw [hfg, hfg, Fin.sum_univ_succ, Fin.sum_univ_succ, smul_add]
      abel
    rw [hx, hc, zero_add]
    exact Submodule.add_mem _ (hsum _) (Submodule.smul_mem _ _ (hsum _))
  have hOrthoE : IsOrthonormal2 b ν tailVecs := IsOrthonormal2.tail5 hOrthoCons
  have hOrthoF : IsOrthonormal2 b ν' fs := IsOrthonormal2.tail5 hOrthoElim
  have hSpanEq : Submodule.span Ω (Set.range fs) = Submodule.span Ω (Set.range tailVecs) :=
    span_eq_of_independent_mem hOrthoF.linear_independent2 hOrthoE.linear_independent2 hmem
  obtain ⟨E', C', hInductSpec, hTailBasis, hTailSpan⟩ := ih tailVecs fs hOrthoE hOrthoF hSpanEq
  have hBasis7 : IsOrthonormal2 b ν (Fin.cons u E' : Fin (n + 1) → V) := IsOrthonormal2.cons_replace_tail hOrthoShear hTailBasis hInductSpec
  have hCE : (fun i => (Fin.cons (g 0 0) C' : Fin (n + 1) → Ω) i • (Fin.cons u E' : Fin (n + 1) → V) i) =
      Fin.cons (f 0) fun i => C' i • E' i := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hu
    · simp
  refine ⟨Fin.cons u E', Fin.cons (g 0 0) C', ?_, hBasis7, ?_⟩
  · refine span_eq_of_independent_mem hBasis7.linear_independent2 he.linear_independent2 fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
        (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, rfl⟩))
    · simp only [Fin.cons_succ]
      have h1 : E' i ∈ Submodule.span Ω (Set.range tailVecs) := hInductSpec ▸ Submodule.subset_span ⟨i, rfl⟩
      exact Submodule.span_mono (Set.range_comp_subset_range Fin.succ e) h1
  · rw [hCE]
    refine IsOrthonormal2.cons_replace_tail (x := fs) hOrthoElim hTailSpan ?_
    refine span_eq_of_independent_mem hTailSpan.linear_independent2 hOrthoF.linear_independent2 fun i => ?_
    rw [hSpanEq, ← hInductSpec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem exists_simultaneous_orthonormal_scaling (n : ℕ) :
    ∀ e f : Fin n → V, IsOrthonormal2 b ν e → IsOrthonormal2 b ν' f →
      Submodule.span Ω (Set.range f) = Submodule.span Ω (Set.range e) →
      ∃ (E : Fin n → V) (C : Fin n → Ω), Submodule.span Ω (Set.range E) = Submodule.span Ω (Set.range e) ∧
        IsOrthonormal2 b ν E ∧ IsOrthonormal2 b ν' fun i => C i • E i := by
  induction n with
  | zero =>
    intro e f he hf _
    refine ⟨e, fun _ => 0, rfl, he, ?_⟩
    have h1 : (fun i : Fin 0 => (0 : Ω) • e i) = f := funext fun i => i.elim0
    rw [h1]
    exact hf
  | succ n ih =>
    intro e f he hf hs
    have hmem : ∀ i, f i ∈ Submodule.span Ω (Set.range e) := fun i => hs ▸ Submodule.subset_span ⟨i, rfl⟩
    choose g hg using fun i => IsOrthonormal2.mem_span_of (f i) (hmem i)
    obtain ⟨⟨k, l⟩, -, hMaxEntry⟩ := Finset.exists_max_image Finset.univ
      (fun p : Fin (n + 1) × Fin (n + 1) => b (g p.1 p.2)) Finset.univ_nonempty
    have h0 : g k l ≠ 0 := by
      intro h
      have hz : ∀ j, g 0 j = 0 := fun j => (Valuation.zero_iff b).mp
        (le_antisymm ((hMaxEntry (0, j) (Finset.mem_univ _)).trans (by rw [h, Valuation.map_zero])) (by positivity))
      have h1 := hf.apply 0
      rw [hg 0] at h1
      simp only [hz, zero_smul, Finset.sum_const_zero] at h1
      rw [hf.apply_zero2] at h1
      exact zero_ne_one h1
    let σ := Equiv.swap (0 : Fin (n + 1)) k
    let τ := Equiv.swap (0 : Fin (n + 1)) l
    have hrange : Set.range (e ∘ τ) = Set.range e := τ.surjective.range_comp e
    obtain ⟨E, C, hE, hBasis7, hOrthoScaled⟩ := common_basis_succ_step ih (e ∘ τ) (f ∘ σ) (fun i j => g (σ i) (τ j))
      (IsOrthonormal2.comp_equiv3 he τ) (IsOrthonormal2.comp_equiv3 hf σ)
      (fun i => by
        simp only [Function.comp_apply]
        rw [hg (σ i)]
        exact (Equiv.sum_comp τ fun j => g (σ i) j • e j).symm)
      (fun i j => by
        simp only [σ, τ, Equiv.swap_apply_left]
        exact hMaxEntry (σ i, τ j) (Finset.mem_univ _))
      (by simpa [σ, τ] using h0)
    exact ⟨E, C, hE.trans (by rw [hrange]), hBasis7, hOrthoScaled⟩

theorem drop_eq_sum_dim {r : ℕ} {W : Submodule Ω V} {E : Fin r → V} {C : Fin r → Ω} (hSubmoduleInput : VolumeTransformByDet)
    (hE : Submodule.span Ω (Set.range E) = W) (hBasis7 : IsOrthonormal2 b ν E) (hOrthoScaled : IsOrthonormal2 b ν' fun i => C i • E i) :
    drop ν ν' W = ∑ i, size2 (b (C i)) := by
  have : FiniteDimensional Ω W := HasOrthogonalBasis.finite_dimensional2 ⟨r, E, hE, hBasis7⟩
  have hCNeZero : ∀ i, C i ≠ 0 := by
    intro i hi
    have h1 := hOrthoScaled.apply i
    simp only [hi, zero_smul] at h1
    rw [hOrthoScaled.apply_zero2] at h1
    exact zero_ne_one h1
  let τ := finCongr (HasOrthogonalBasis.finrank_eq_of_span_eq hBasis7 hE)
  have hSpanW : Submodule.span Ω (Set.range (E ∘ τ)) = W := by
    rw [τ.surjective.range_comp E, hE]
  have hm : ∀ i, base_proof W i ∈ Submodule.span Ω (Set.range (E ∘ τ)) := fun i => by
    rw [hSpanW]; exact basis_vector_mem W i
  choose G' hG using fun i => IsOrthonormal2.mem_span_of (base_proof W i) (hm i)
  let G : Matrix (Fin (finrank Ω W)) (Fin (finrank Ω W)) Ω := G'
  have hv1 : determinantNorm Ω ν (base_proof W) = b G.det := by
    rw [show base_proof W = fun i => ∑ j, G i j • (E ∘ τ) j from funext hG]
    exact hSubmoduleInput Ω V b ν _ (E ∘ τ) G (IsOrthonormal2.comp_equiv3 hBasis7 τ)
  let D : Matrix (Fin (finrank Ω W)) (Fin (finrank Ω W)) Ω := Matrix.diagonal fun j => (C (τ j))⁻¹
  have hFormDet : determinantNorm Ω ν' (base_proof W) = b (G * D).det := by
    have h1 : base_proof W = fun i => ∑ j, (G * D) i j • ((fun i => C i • E i) ∘ τ) j := by
      funext i
      rw [hG i]
      refine Finset.sum_congr rfl fun j _ => ?_
      show G' i j • E (τ j) = (G * Matrix.diagonal fun j => (C (τ j))⁻¹) i j • (C (τ j) • E (τ j))
      rw [smul_smul, Matrix.mul_diagonal, mul_assoc, inv_mul_cancel₀ (hCNeZero _), mul_one]
    rw [h1]
    exact hSubmoduleInput Ω V b ν' _ ((fun i => C i • E i) ∘ τ) (G * D) (IsOrthonormal2.comp_equiv3 hOrthoScaled τ)
  have hDetNeZero : G.det ≠ 0 := by
    intro h
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
    refine hw0 (funext (Fintype.linearIndependent_iff.mp (linearIndependent_and_span_base W).1 w ?_))
    simp_rw [hG, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj := congrFun hw j
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hj
    rw [hj, zero_smul]
  have hbG : b G.det ≠ 0 := (Valuation.ne_zero_iff b).mpr hDetNeZero
  have hP : ∀ j ∈ Finset.univ, b (C (τ j))⁻¹ ≠ 0 := fun j _ =>
    (Valuation.ne_zero_iff b).mpr (inv_ne_zero (hCNeZero _))
  unfold drop
  rw [hv1, hFormDet, Matrix.det_mul, Matrix.det_diagonal, map_mul, map_prod, neg_log_mul hbG
    (Finset.prod_ne_zero_iff.mpr hP), dim_prod2 _ _ hP]
  simp only [map_inv₀, neg_log_inv, Finset.sum_neg_distrib, sub_add_cancel_left, neg_neg]
  exact Equiv.sum_comp τ fun i => size2 (b (C i))

end OrthonormalBases

open OrthonormalBases in
theorem common_refinement : NormComparisonCriterion := by
  intro _ hSubmoduleInput Ω V _ _ _ b ν ν' W hν hν'
  obtain ⟨r, e, hOrthoE, hSubobjE⟩ := hν
  obtain ⟨r', f, hOrthoF, hSubobjF⟩ := hν'
  obtain rfl : r' = r := (HasOrthogonalBasis.finrank_eq_of_span_eq hSubobjF hOrthoF).symm.trans (HasOrthogonalBasis.finrank_eq_of_span_eq hSubobjE hOrthoE)
  obtain ⟨E, C, hE, hBasis7, hOrthoScaled⟩ := exists_simultaneous_orthonormal_scaling r' e f hSubobjE hSubobjF (hOrthoF.trans hOrthoE.symm)
  exact ⟨r', E, C, hE.trans hOrthoE, hBasis7, hOrthoScaled, drop_eq_sum_dim hSubmoduleInput (hE.trans hOrthoE) hBasis7 hOrthoScaled⟩

end ArithmeticCore.ValuedFunctionFields
