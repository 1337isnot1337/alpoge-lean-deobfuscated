/- Reading edition
Gives matrixAction and membership formulas. Injective integer matrices admit rational
left inverses and preserve relativeDimension. A left inverse over ℤ forces zero
globalMapDefect. Under composition the defect is bounded by the sum along the two maps.
-/

module

public import P.Auxiliary.C.ConeEliminationEntropyBound

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace SubmoduleMatrixLemmas
universe u
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

section MatrixActionAndSize
variable {R : Type} [CommRing R]

theorem matrixAction_apply {W : Type u} [AddCommGroup W] [Module R W] {κ : Type} (t : Matrix κ ι R) (x : ι → W) (k : κ) :
    matrixAction W t x k = ∑ i, t k i • x i := rfl

theorem matrixAction_mul_apply {W : Type u} [AddCommGroup W] [Module R W] {μ : Type} (s : Matrix μ κ R) (t : Matrix κ ι R)
    (x : ι → W) : matrixAction W (s * t) x = matrixAction W s (matrixAction W t x) := by
  funext m
  simp only [matrixAction_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem matrixAction_one_apply {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq ι] (x : ι → W) :
    matrixAction W (1 : Matrix ι ι R) x = x := by
  funext i
  simp [matrixAction_apply, Matrix.one_apply]

variable {M : SubmoduleModel.{u} R}

theorem mem_map2 {t : Matrix κ ι R} {S : M.Sub ι} {y : κ → M.W} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, matrixAction M.W t x = y := Submodule.mem_map

theorem mem_comap2 {t : Matrix κ ι R} {S : M.Sub κ} {x : ι → M.W} :
    x ∈ (S.comap2 t).1 ↔ matrixAction M.W t x ∈ S.1 := Submodule.mem_comap

theorem mem_inf2 {S S' : M.Sub ι} {x : ι → M.W} : x ∈ (S ⊓ S').1 ↔ x ∈ S.1 ∧ x ∈ S'.1 := Submodule.mem_inf

theorem mem_bot2 {x : ι → M.W} : x ∈ (⊥ : M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot R

theorem mem_prod2 {S : M.Sub ι} {S' : M.Sub κ} {x : ι ⊕ κ → M.W} :
    x ∈ (S.blockSum S').1 ↔ (fun i => x (.inl i)) ∈ S.1 ∧ (fun k => x (.inr k)) ∈ S'.1 := Iff.rfl

omit [Fintype ι] in
theorem sub_ext {S S' : M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' := Subtype.ext (Submodule.ext h)

theorem map_map2 (s : Matrix μ κ R) (t : Matrix κ ι R) (S : M.Sub ι) : (S.map t).map s = S.map (s * t) := by
  refine sub_ext fun z => ?_
  simp only [mem_map2, matrixAction_mul_apply]
  exact ⟨fun ⟨_, ⟨x, hx, e⟩, e'⟩ => ⟨x, hx, e ▸ e'⟩, fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩⟩

theorem map_one2 [DecidableEq ι] (S : M.Sub ι) : S.map (1 : Matrix ι ι R) = S := by
  refine sub_ext fun z => ?_
  simp only [mem_map2, matrixAction_one_apply]
  exact ⟨fun ⟨_, hx, e⟩ => e ▸ hx, fun h => ⟨z, h, rfl⟩⟩

theorem inf_comap_bot_eq_bot_of_left_inv [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (S : M.Sub ι) : S ⊓ SubmoduleModel.Sub.comap2 t ⊥ = ⊥ := by
  refine sub_ext fun x => ?_
  rw [mem_inf2, mem_comap2, mem_bot2, mem_bot2]
  refine ⟨fun ⟨_, hx⟩ => ?_, fun hx => ?_⟩
  · rw [← matrixAction_one_apply (R := R) x, ← h, matrixAction_mul_apply, hx, map_zero]
  · rw [hx, map_zero]
    exact ⟨S.1.zero_mem, rfl⟩

theorem eq_bot_of_isEmpty [IsEmpty ι] (S : M.Sub ι) : S = ⊥ :=
  sub_ext fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => mem_bot2.2 rfl, fun _ => S.1.zero_mem⟩

theorem rel_le_rel_map_of_left_inv (N : MeasuredSystem.{u} R) [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (X Y : N.toSubmoduleModel.Sub ι) : N.rel X Y ≤ N.rel (X.map t) (Y.map t) := by
  have := N.rel_map_le s (X.map t) (Y.map t)
  rwa [map_map2, map_map2, h, map_one2, map_one2] at this

theorem dim_nonneg {N : FiniteRankModel.{u} R} (S : N.Sub ι) : 0 ≤ FiniteRankModel.relativeDimension S := ENNReal.toReal_nonneg

theorem dim_map_le {N : FiniteRankModel.{u} R} (t : Matrix κ ι R) (S : N.Sub ι) : FiniteRankModel.relativeDimension (M := N) (S.map t) ≤ FiniteRankModel.relativeDimension S := by
  rw [FiniteRankModel.dim_eq_map_add_ker t S]
  exact le_add_of_nonneg_right (dim_nonneg _)

theorem dim_map_eq_of_left_inv {N : FiniteRankModel.{u} R} [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (S : N.Sub ι) : FiniteRankModel.relativeDimension (M := N) (S.map t) = FiniteRankModel.relativeDimension S := by
  rw [FiniteRankModel.dim_eq_map_add_ker t S, inf_comap_bot_eq_bot_of_left_inv h, FiniteRankModel.dim_bot, add_zero]

end MatrixActionAndSize

omit [Fintype ι] [Fintype μ] in
theorem castMatrix_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : intMatrixCast ℚ (s * t) = intMatrixCast ℚ s * intMatrixCast ℚ t :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

omit [Fintype ι] in
theorem castMatrix_one [DecidableEq ι] : intMatrixCast ℚ (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem exists_left_inv_of_injective [DecidableEq ι] {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    ∃ s : Matrix ι κ ℚ, s * intMatrixCast ℚ g = 1 := by
  have hGramDetNeZero : (g.transpose * g).det ≠ 0 := by
    intro h0
    obtain ⟨v, hvNeZero, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hsq : g.mulVec v ⬝ᵥ g.mulVec v = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h, zero_dotProduct]
    exact hvNeZero (hg (by rw [dotProduct_self_eq_zero.1 hsq, Matrix.mulVec_zero]))
  have hunit : IsUnit (intMatrixCast ℚ (g.transpose * g)).det := by
    rw [isUnit_iff_ne_zero, ← Int.cast_det]
    exact_mod_cast hGramDetNeZero
  refine ⟨(intMatrixCast ℚ (g.transpose * g))⁻¹ * intMatrixCast ℚ g.transpose, ?_⟩
  rw [Matrix.mul_assoc, ← castMatrix_mul, Matrix.nonsing_inv_mul _ hunit]

variable {A : ArithmeticModel}
open ArithmeticModel

theorem intMap_intMap (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : integerMatrixImage s (integerMatrixImage t S) = integerMatrixImage (s * t) S := by
  rw [integerMatrixImage, integerMatrixImage, integerMatrixImage, map_map2, castMatrix_mul]

theorem dim_intMap_of_injective {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (S : A.M.Sub ι) :
    FiniteRankModel.relativeDimension (integerMatrixImage g S) = FiniteRankModel.relativeDimension S := by
  classical
  obtain ⟨s, hs⟩ := exists_left_inv_of_injective hg
  exact dim_map_eq_of_left_inv hs S

theorem defect_eq_zero_of_left_inv [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.globalMapDefect t S = 0 := by
  simp [globalMapDefect, extendedLocalDefect_of_left_inverse _ h]

theorem tsum_log_weighted_add_le {f₁ f₂ g₁ g₂ : Nat.Primes → ℝ≥0∞} (h : ∀ ℓ, f₁ ℓ + f₂ ℓ ≤ g₁ ℓ + g₂ ℓ) :
    ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f₁ ℓ + ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f₂ ℓ ≤
    ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * g₁ ℓ + ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * g₂ ℓ := by
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_right (h ℓ) _

theorem defect_mul_le (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.globalMapDefect (s * t) S ≤ A.globalMapDefect s (integerMatrixImage t S) + A.globalMapDefect t S := by
  rw [globalMapDefect, globalMapDefect, globalMapDefect, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  rw [← mul_add]
  exact mul_le_mul_right (extendedLocalDefect_mul_le ℓ s t S) _

theorem defect_zero_of_reindex (e : κ ≃ ι) {t : Matrix κ ι ℤ} (ht : t = equivMatrix ℤ e.symm) {S : A.M.Sub ι}
    {a : κ → ℝ} {c : κ → ℕ} {X y} (h : A.Elimination2 κ (integerMatrixImage t S) a c X y) :
    A.globalMapDefect t S = 0 ∧ A.Elimination2 ι S (fun i => a (e.symm i)) (fun i => c (e.symm i)) X y := by
  classical
  have hinv : equivMatrix ℤ e * t = 1 := by
    ext i j
    simp [ht, equivMatrix, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  have hcast : equivMatrix ℚ e = intMatrixCast ℚ (equivMatrix ℤ e) := by
    ext i j
    simp [equivMatrix]
  have hS : reindexSub e (integerMatrixImage t S) = S := by
    rw [reindexSub, hcast, ← integerMatrixImage, intMap_intMap, hinv, integerMatrixImage, castMatrix_one, map_one2]
  refine ⟨defect_eq_zero_of_left_inv hinv S, ?_⟩
  have := h.perm_matrix e
  rwa [hS] at this

end SubmoduleMatrixLemmas
end AuxiliaryTheory
