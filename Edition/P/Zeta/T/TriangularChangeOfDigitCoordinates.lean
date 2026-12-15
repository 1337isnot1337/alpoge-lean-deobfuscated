/- Reading edition
Shows triangular matrices with unit diagonals have unit determinant, nondegeneracy
survives reversal and binomial maps, and cone sums are invariant under reversal and
dominated row updates.
-/

module
public import P.Zeta.P.PascalShiftMatrixAlgebra
public import P.ZeroEstimates.P.PartitionPairingsAndSignedDigits
public import P.CoordinateModels.W.WindowSchemeGeneratorCone
public import P.Auxiliary.F.FiniteBoxSumsAndGramPairings
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.PrimeCoordinates.I.IndependenceAndDeterminacy
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.Rational2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone Matrix ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n r : ℕ}

theorem is_unit_det_block_tri_dual {R : Type*} [CommRing R] {M : Matrix (Fin (r + 1)) (Fin (r + 1)) R}
    (h : M.BlockTriangular OrderDual.toDual) (hu : ∀ i, IsUnit (M i i)) : IsUnit M.det := by
  rw [Matrix.det_of_isLowerTriangular M h]
  exact Finset.prod_induction _ IsUnit (fun _ _ h₁ h₂ => h₁.mul h₂) isUnit_one fun i _ => hu i

theorem is_unit_det_block_tri {R : Type*} [CommRing R] {M : Matrix (Fin (r + 1)) (Fin (r + 1)) R}
    (h : M.BlockTriangular id) (hu : ∀ i, IsUnit (M i i)) : IsUnit M.det := by
  rw [Matrix.det_of_isUpperTriangular h]
  exact Finset.prod_induction _ IsUnit (fun _ _ h₁ h₂ => h₁.mul h₂) isUnit_one fun i _ => hu i

theorem nondegenerate_mul_vec_of_is_unit_det {F : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hF : Uniform2 F)
    {C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))} (hC : IsUnit C.det) :
    Uniform2 fun ω => C *ᵥ F ω := by
  let e : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n)) :=
    { toFun := fun x => C *ᵥ x
      invFun := fun x => C⁻¹ *ᵥ x
      left_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hC]
      right_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hC] }
  exact hF.comp (uniform_fibers_equiv e)

theorem nondegenerate_comp_rev {F : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hF : Uniform2 F) :
    Uniform2 fun ω => F ω ∘ Fin.rev := by
  let e : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n)) :=
    { toFun := fun x => x ∘ Fin.rev
      invFun := fun x => x ∘ Fin.rev
      left_inv := fun x => by funext i; simp
      right_inv := fun x => by funext i; simp }
  exact hF.comp (uniform_fibers_equiv e)

theorem nondegenerate_coord_family {F : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hF : Uniform2 F) (α : Fin (r + 1)) :
    Uniform2 fun ω => F ω α :=
  ((nondegenerate_family_iff (E := fun α ω => F ω α)).1 hF).1 α

theorem nondegenerate_binomialMatrix_map {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) (s : ZMod (p ^ n)) :
    Uniform2 fun ω => binomialMatrix s (Z ω) :=
  nondegenerate_mul_vec_of_is_unit_det hDataZ (by rw [det_binomial_matrix]; exact isUnit_one)

theorem cone_sum_rev_eq {a : ProfileFamily r} (ha : IsDecreasingTable n a) {Y : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}
    (hY : Uniform2 Y) :
    ZeroEstimates.Cone.coneSum2 S n a Y = ZeroEstimates.Cone.coneSum2 S n (a ∘ Fin.rev) fun ω => Y ω ∘ Fin.rev := by
  obtain ⟨ℒ, hFamily, hmem, -, -⟩ := S.exists_common_flat_orthogonal_cone (E := fun α ω => Y ω α) hY
  unfold ZeroEstimates.Cone.coneSum2
  conv_lhs => rw [← Finset.map_univ_equiv Fin.revPerm]
  rw [hFamily.cone_sum_map _ fun i _ => hmem _ _ (ZeroEstimates.Cone.layered_digit_sum_mem_cone S (ha _))]
  rfl

theorem transvection_mul_vec_update {R : Type*} [CommRing R] {α γ : Fin (r + 1)} (h : α ≠ γ) (x : R)
    (v : Fin (r + 1) → R) : transvection α γ x *ᵥ v = Function.update v α (v α + x * v γ) := by
  rw [transvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec]
  ext k
  by_cases hk : k = α
  · subst hk
    simp
  · simp [Function.update_of_ne hk]

omit [Fact p.Prime] in
theorem dominated_table_antitone_index {a : ProfileFamily r} (hTableCondition : isModuliDominated p a) {j m : Fin (r + 1)} (hjm : j ≤ m) (k : ℕ) :
    ∀ μ ∈ admissibleWindow p, a m k μ ≤ a j k μ := by
  obtain ⟨d, hd⟩ : ∃ d, (m : ℕ) = j + d := ⟨m - j, by have := Fin.le_def.1 hjm; omega⟩
  induction d generalizing m with
  | zero =>
    intro μ _
    have : m = j := Fin.ext (by omega)
    subst this
    exact le_rfl
  | succ d ih =>
    intro μ hμ
    have hm := m.isLt
    let i : Fin r := ⟨(m : ℕ) - 1, by omega⟩
    have h1 : i.succ = m := Fin.ext (by simp [i]; omega)
    have h2 : j ≤ i.castSucc := Fin.le_def.2 (by simp [i]; omega)
    calc a m k μ = a i.succ k μ := by rw [h1]
      _ ≤ a i.castSucc k μ := hTableCondition i k μ hμ
      _ ≤ a j k μ := ih h2 (by simp [i]; omega) μ hμ

omit [Fact p.Prime] in
theorem rev_increasing_of_dominated {a : ProfileFamily r} (hTableCondition : isModuliDominated p a) : isRowIncreasing p (a ∘ Fin.rev) := by
  intro i j μ hμ
  simp only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ]
  exact hTableCondition (Fin.rev i) j μ hμ

omit [Fact p.Prime] in
theorem dominated_rev_of_increasing {a : ProfileFamily r} (hra : isRowIncreasing p a) : isModuliDominated p (a ∘ Fin.rev) := by
  intro i j μ hμ
  simp only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ]
  exact hra (Fin.rev i) j μ hμ

theorem cone_sum_update_row_invariant {a : ProfileFamily r} (ha : IsDecreasingTable n a) (α : Fin (r + 1)) (β : (ZMod (p ^ n))ˣ)
    (c : Fin (r + 1) → ZMod (p ^ n)) (hcZero3 : c α = 0)
    (hc : ∀ γ, c γ ≠ 0 → ∀ m, ∀ μ ∈ admissibleWindow p, a α m μ ≤ a γ m μ) :
    ∀ (s : Finset (Fin (r + 1))) (G : SampleDomain → Fin (r + 1) → ZMod (p ^ n)), Uniform2 G →
      ZeroEstimates.Cone.coneSum2 S n a (fun ω => Function.update (G ω) α (β * G ω α + ∑ γ ∈ s, c γ * G ω γ)) =
        ZeroEstimates.Cone.coneSum2 S n a G := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro G hG
    simp only [Finset.sum_empty, add_zero]
    unfold ZeroEstimates.Cone.coneSum2
    refine finsetBoxSum_congr fun j _ => ?_
    by_cases hj : j = α
    · subst hj
      simp only [Function.update_self]
      exact ZeroEstimates.Cone.layered_digit_sum_mul_unit S (ha j) β (nondegenerate_coord_family hG j)
    · simp only [Function.update_of_ne hj]
  | insert γ s hγs ih =>
    intro G hG
    simp only [Finset.sum_insert hγs]
    by_cases hcNe5 : c γ = 0
    · simp only [hcNe5, zero_mul, zero_add]
      exact ih G hG
    have hαγ : α ≠ γ := fun h => hcNe5 (h ▸ hcZero3)
    set χ : ZMod (p ^ n) := (↑β⁻¹ : ZMod (p ^ n)) * c γ with hχ
    have hG' : Uniform2 fun ω => Function.update (G ω) α (G ω α + χ * G ω γ) := by
      have := nondegenerate_mul_vec_of_is_unit_det hG (C := transvection α γ χ) (by rw [show (transvection α γ χ).det = 1 from Matrix.det_transvection_of_ne α γ hαγ χ]; exact isUnit_one)
      simpa only [transvection_mul_vec_update hαγ] using this
    have hCombinationUpdate := ZeroEstimates.Cone.cone_update_eq S ha hαγ 0 (fun m μ hμ => by simpa using hc γ hcNe5 m μ hμ) 1 χ hG
    simp only [Units.val_one, one_mul, Fin.val_zero, pow_zero] at hCombinationUpdate
    rw [← hCombinationUpdate, ← ih _ hG']
    congr 1
    funext ω
    simp only [Function.update_idem, Function.update_self]
    congr 1
    have hs : ∑ j ∈ s, c j * Function.update (G ω) α (G ω α + χ * G ω γ) j = ∑ j ∈ s, c j * G ω j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = α
      · subst hj
        simp [hcZero3]
      · rw [Function.update_of_ne hj]
    rw [hs, hχ, mul_add, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, add_assoc]

def truncatedRows2 (T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) (k : ℕ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)) :=
  Matrix.of fun i => if k ≤ (i : ℕ) then T i else (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) i

omit [Fact p.Prime] in
theorem truncated_rows_mul_vec (T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) (k : ℕ)
    (v : Fin (r + 1) → ZMod (p ^ n)) (i : Fin (r + 1)) :
    (truncatedRows2 T k *ᵥ v) i = if k ≤ (i : ℕ) then (T *ᵥ v) i else v i := by
  by_cases hk : k ≤ (i : ℕ)
  · simp only [Matrix.mulVec, truncatedRows2, Matrix.of_apply, if_pos hk]
  · simp only [Matrix.mulVec, truncatedRows2, Matrix.of_apply, if_neg hk]
    exact congrFun (Matrix.one_mulVec v) i

omit [Fact p.Prime] in
theorem is_unit_det_truncated_rows {T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))}
    (hT : T.BlockTriangular OrderDual.toDual) (hDiagUnit2 : ∀ i, IsUnit (T i i)) (k : ℕ) :
    IsUnit (truncatedRows2 T k).det := by
  refine is_unit_det_block_tri_dual (fun i j hij => ?_) fun i => ?_
  · by_cases hk : k ≤ (i : ℕ)
    · simp only [truncatedRows2, Matrix.of_apply, if_pos hk]
      exact hT hij
    · simp only [truncatedRows2, Matrix.of_apply, if_neg hk]
      exact Matrix.one_apply_ne fun h => by subst h; exact lt_irrefl _ hij
  · by_cases hk : k ≤ (i : ℕ)
    · simp only [truncatedRows2, Matrix.of_apply, if_pos hk]
      exact hDiagUnit2 i
    · simp only [truncatedRows2, Matrix.of_apply, if_neg hk, Matrix.one_apply_eq]
      exact isUnit_one

end ZetaTheory.ProjectiveLineShells.Rational2
