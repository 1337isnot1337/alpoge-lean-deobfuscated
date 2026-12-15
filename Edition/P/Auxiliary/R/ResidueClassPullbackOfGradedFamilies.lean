/- Reading edition
Splits indices by residue modulo q to compute dimensions of pulled back graded families
and shows that shift stability and saturation persist under pullback by Frobenius-type
expansion.
-/

module
public import P.Auxiliary.P.PolynomialMultiplicationMatrixIdentities

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace Truncation
open SubmoduleModel.Sub FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ι : Type} {q : ℕ}

abbrev residueCount (q r e : ℕ) : ℕ := (e + q - 1 - r) / q

private theorem mul_add_eq_mul_add_iff {j j' r r' : ℕ} (hr : r < q) (hr' : r' < q) :
    q * j + r = q * j' + r' ↔ j = j' ∧ r = r' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have hq : 0 < q := by omega
  have h1 := congrArg (· / q) h
  have h2 := congrArg (· % q) h
  simp only [Nat.mul_add_div hq, Nat.mul_add_mod, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hr',
    Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr', add_zero] at h1 h2
  exact ⟨h1, h2⟩

theorem lt_residue_count_iff {r : ℕ} (hr : r < q) {e j : ℕ} : j < residueCount q r e ↔ q * j + r < e := by
  rw [Nat.lt_iff_add_one_le, residueCount, Nat.le_div_iff_mul_le (by omega), add_mul, one_mul, mul_comm j]
  generalize q * j = m
  omega

theorem residue_count_add_modulus {r : ℕ} (hr : r < q) (e : ℕ) : residueCount q r (e + q) = residueCount q r e + 1 := by
  rw [residueCount, residueCount, ← Nat.add_div_right _ (by omega : 0 < q)]
  congr 1
  omega

theorem residue_count_mul {r : ℕ} (hr : r < q) (m : ℕ) : residueCount q r (q * m) = m := by
  rw [residueCount, show q * m + q - 1 - r =
      (q - 1 - r) + q * m by omega, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt (by omega), zero_add]

def stepIndex (e : ℕ) (r : Fin q) (j : Fin (residueCount q r e)) : Fin e := ⟨q * j + r, (lt_residue_count_iff r.2).1 j.2⟩

theorem step_index_bijective (hq : 0 < q) (e : ℕ) :
    Function.Bijective fun p : Σ r : Fin q, Fin (residueCount q r e) => stepIndex e p.1 p.2 := by
  refine ⟨fun ⟨r, j⟩ ⟨r', j'⟩ h => ?_, fun i => ?_⟩
  · obtain ⟨hj, hr⟩ := (mul_add_eq_mul_add_iff r.2 r'.2).1 (congrArg Fin.val h)
    obtain rfl : r = r' := Fin.ext hr
    obtain rfl : j = j' := Fin.ext hj
    rfl
  · have hi : q * (i / q) + i % q < e := by rw [Nat.div_add_mod]; exact i.2
    exact ⟨⟨⟨i % q, Nat.mod_lt _ hq⟩, ⟨i / q, (lt_residue_count_iff (Nat.mod_lt _ hq)).2 hi⟩⟩,
        Fin.ext (Nat.div_add_mod _ _)⟩

theorem sum_eq_total (hq : 0 < q) (e : ℕ) : ∑ r : Fin q, residueCount q r e = e := by
  simpa using Fintype.card_congr (Equiv.ofBijective _ (step_index_bijective hq e))

private theorem residue_count_eq_of_lt_iff {r n : ℕ} (hr : r < q) (e : ℕ) (h : ∀ j, j < n ↔ q * j + r < e) : residueCount
    q r e = n :=
  le_antisymm (not_lt.1 fun hc => lt_irrefl n ((h n).2 ((lt_residue_count_iff hr).1 hc)))
    (not_lt.1 fun hc => lt_irrefl _ ((lt_residue_count_iff hr).2 ((h _).1 hc)))

theorem residue_count_succ_cases (hq : 0 < q) (r : Fin q) (e : ℕ) :
    (r = ⟨e % q, Nat.mod_lt _ hq⟩ → residueCount q r e = e / q ∧ residueCount q r (e + 1) = e / q + 1) ∧
      (r ≠ ⟨e % q, Nat.mod_lt _ hq⟩ → residueCount q r (e + 1) = residueCount q r e) := by
  have hd := Nat.div_add_mod e q
  have hm := Nat.mod_lt e hq
  refine ⟨fun h => ?_, fun h => residue_count_eq_of_lt_iff r.2 _ fun j => ?_⟩
  · subst h
    refine ⟨residue_count_eq_of_lt_iff hm e fun j => ?_, residue_count_eq_of_lt_iff hm (e + 1) fun j => ?_⟩ <;>
      constructor <;> intro hj <;> nlinarith
  · rw [lt_residue_count_iff r.2]
    refine ⟨fun hj => by omega, fun hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · exact hj
    · have hr : (r : ℕ) = e % q := by rw [← hj, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
      exact absurd (Fin.ext hr) h

theorem pull_eq_reindexed_stack (a : StructuralData M) (e : ℕ) : a.pull q e = blockProduct (stepIndex e) fun r : Fin q =>
    a (residueCount q r e) := by
  unfold StructuralData.pull blockProduct
  congr 1
  funext r
  congr 1
  ext j i
  simp only [representativeOrZero, selectionMatrix, stepIndex]
  by_cases h : (i : ℕ) = q * j + r <;> simp [h, Fin.ext_iff]

theorem dimension_pull (hq : 0 < q) (a : StructuralData M) (e : ℕ) : size2 (a.pull q e) = ∑ r : Fin q,
    size2 (a (residueCount q r e)) := by
  rw [pull_eq_reindexed_stack, dim_blockProduct_eq_sum (step_index_bijective hq e)]

theorem map_pull_le_of_submatrix (hq : 0 < q) {a a' : StructuralData M} {e e' : ℕ} {t : Matrix (Fin e') (Fin e) K}
    (h : ∀ r' r : Fin q, (a (residueCount q r e)).map (t.submatrix (stepIndex e' r') (stepIndex e r)) ≤
        a' (residueCount q r' e')) :
    (a.pull q e).map t ≤ a'.pull q e' := by
  rw [pull_eq_reindexed_stack, pull_eq_reindexed_stack]
  exact map_le_blockProduct _ fun r' => map_blockProduct_le (step_index_bijective hq e) fun r => h r' r

theorem coeff_mul_expand {P : K[X]} (hP : P.natDegree < q) (u : K[X]) (j : ℕ) {r : ℕ} (hr : r < q) :
    (P * expand K q u).coeff (q * j + r) = P.coeff r * u.coeff j := by
  have hq : 0 < q := by omega
  rw [coeff_mul, Finset.sum_eq_single (r, q * j)]
  · rw [mul_comm q j, coeff_expand_mul hq]
  · rintro ⟨b, c⟩ hbc hNonzero
    replace hbc : b + c = q * j + r := by simpa using hbc
    by_cases hb : b < q
    · rw [coeff_expand hq]
      split_ifs with hd
      · obtain ⟨d, rfl⟩ := hd
        obtain ⟨h1, h2⟩ := (mul_add_eq_mul_add_iff (j := d) (j' := j) hb hr).1 (by omega)
        exact absurd (by rw [h1, h2]) hNonzero
      · exact mul_zero _
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  · intro h
    simp [add_comm] at h

theorem coeff_matrix_mul_expand_submatrix {f u : ι → K[X]} {P : K[X]} (hP : P.natDegree < q)
    (h : ∀ j, f j = P * expand K q (u j))
    (n : ℕ) (r : Fin q) : (sigmaMatrices f n).submatrix (stepIndex n r) id = P.coeff r • sigmaMatrices u (residueCount q r n) := by
  ext j k
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, sigmaMatrices, stepIndex, id, h]
  exact coeff_mul_expand hP _ _ r.2

theorem mult_matrix_X_pow_submatrix (hq : 0 < q) (k e e' : ℕ) (r' r : Fin q) :
    (multMatrix (X ^ k : K[X]) e e').submatrix (stepIndex e' r') (stepIndex e r) =
      (X ^ ((k + r) % q) : K[X]).coeff r' • multMatrix (X ^ ((k + r) / q)) (residueCount q r e)
          (residueCount q r' e') := by
  ext j' j
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, multMatrix, stepIndex]
  have hd := Nat.div_add_mod (k + r) q
  rw [show (X ^ k * X ^ (q * (j : ℕ) + r) : K[X]) =
      X ^ ((k + r) % q) * expand K q (X ^ ((k + r) / q) * X ^ (j : ℕ)) by
    rw [map_mul, _root_.map_pow, _root_.map_pow, expand_X, ← pow_mul, ← pow_mul, ← pow_add,
        ← pow_add, ← pow_add]
    congr 1; omega]
  exact coeff_mul_expand (by rw [natDegree_X_pow]; exact Nat.mod_lt _ hq) _ _ r'.2

theorem mult_matrix_expand_submatrix (u : K[X]) (e e' : ℕ) (r' r : Fin q) :
    (multMatrix (expand K q u) e e').submatrix (stepIndex e' r') (stepIndex e r) =
      (X ^ (r : ℕ) : K[X]).coeff r' • multMatrix u (residueCount q r e) (residueCount q r' e') := by
  ext j' j
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, multMatrix, stepIndex]
  rw [show expand K q u * X ^ (q * (j : ℕ) + r) = X ^ (r : ℕ) * expand K q (u * X ^ (j : ℕ)) by
    rw [map_mul, _root_.map_pow, expand_X, ← pow_mul, pow_add]; ring]
  exact coeff_mul_expand (by rw [natDegree_X_pow]; exact r.2) _ _ r'.2

variable {a : StructuralData M}

theorem map_pull_X_pow_le (hq : 0 < q) (h : a.IsShiftStable) {k e e' : ℕ} (hk : k + e ≤ e') :
    (a.pull q e).map (multMatrix (X ^ k) e e') ≤ a.pull q e' := by
  refine map_pull_le_of_submatrix hq fun r' r => ?_
  rw [mult_matrix_X_pow_submatrix hq, coeff_X_pow]
  split_ifs with ht
  · rw [one_smul]
    refine map_mult_matrix_le h fun j hj => ?_
    rw [natDegree_X_pow]
    refine (lt_residue_count_iff r'.2).2 ?_
    have h1 := (lt_residue_count_iff r.2).1 hj
    have hd := Nat.div_add_mod (k + r) q
    rw [ht, mul_add]
    omega
  · rw [zero_smul]
    refine le_iff_mem.2 fun x hx => ?_
    obtain ⟨y, -, rfl⟩ := mem_map2.1 hx
    rw [arithmeticAction_zero_apply]
    exact zero_mem _

theorem is_shift_stable_pull (hq : 0 < q) (h : a.IsShiftStable) : (a.pull q).IsShiftStable := by
  intro α β e
  have hs : shiftMatrix α β e = α • multMatrix (X ^ 1 : K[X]) e (e + 1) + β • multMatrix (X ^ 0 : K[X]) e
      (e + 1) := by
    ext i j
    simp only [shiftMatrix, multMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← pow_add,
        coeff_X_pow]
    split_ifs <;> simp_all <;> omega
  rw [hs]
  refine (map_add_le_sup _ _ _).trans (sup_le ?_ ?_) <;>
    exact (map_smul_matrix_le _ _ _).trans (map_pull_X_pow_le hq h (by omega))

theorem comap_pull_expand_le (hq : 0 < q) {u : K[X]} (h : ExactPolynomialComap a u 1) (e : ℕ) :
    (a.pull q (e + q)).comap2 (multMatrix (expand K q u) e (e + q)) ≤ a.pull q e := by
  rw [pull_eq_reindexed_stack, pull_eq_reindexed_stack]
  refine le_iff_mem.2 fun x hx => (mem_blockProduct _).2 fun r => ?_
  have hx' := (mem_blockProduct _).1 (mem_comap2.1 hx) r
  show x ∘ stepIndex e r ∈ (a (residueCount q r e)).1
  rw [← h.comap_eq _ _ (residue_count_add_modulus r.2 e), mem_comap2]
  convert hx' using 1
  rw [show act2 M.W (multMatrix (expand K q u) e (e + q)) x ∘ stepIndex (e + q) r =
      act2 M.W ((multMatrix (expand K q u) e (e + q)).submatrix (stepIndex (e + q) r) id) x from rfl,
    arithmeticAction_eq_sum_blocks (step_index_bijective hq e), Finset.sum_eq_single r]
  · rw [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp, mult_matrix_expand_submatrix,
      coeff_X_pow]
    simp
  · intro r'' _ hNonzero
    have hr : (r : ℕ) ≠ r'' := fun h => hNonzero (Fin.ext h.symm)
    rw [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp, mult_matrix_expand_submatrix,
        coeff_X_pow]
    simp [hr]
  · intro h
    exact absurd (Finset.mem_univ r) h

theorem linear_pow_eq_expand_frobenius (Λ : FrobeniusData K) (α β : K) :
    (C α * X + C β) ^ Λ.q = expand K Λ.q (C (Λ.φ α) * X + C (Λ.φ β)) := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp [Λ.hPointwiseEq3, Λ.q_pos.ne']
  have hφ : Λ.φ α ≠ 0 := (map_ne_zero Λ.φ).2 hα
  have h1 : α * (-β / α) = -β := by field_simp
  have h2 : Λ.φ α * (-Λ.φ β / Λ.φ α) = -Λ.φ β := by field_simp
  rw [show C α * X + C β = C α * (X - C (-β / α))
      by rw [mul_sub, ← C_mul, h1, C_neg, sub_neg_eq_add],
    mul_pow, Λ.poly, ← C_pow, ← Λ.hPointwiseEq3 α]
  simp only [map_add, map_mul, expand_C, expand_X, map_div₀, map_neg]
  rw [mul_sub, ← C_mul, h2, C_neg, sub_neg_eq_add]

theorem frobenius_pair_ne_zero (Λ : FrobeniusData K) {α β : K} (h : (α, β) ≠ 0) : (Λ.φ α, Λ.φ β) ≠ 0 := by
  simpa using h

theorem is_saturated_pull (Λ : FrobeniusData K) (h : a.IsSaturated2) : (a.pull Λ.q).IsSaturated2 := by
  intro α β e hαβ
  have hq := Λ.q_pos
  have hm : (a.pull Λ.q).IsShiftStable := is_shift_stable_pull hq (stable_of_isSaturated h)
  refine le_antisymm ?_ (map_le_iff_le_comap3.1 (hm α β e))
  have hl := natDegree_linear_le_one α β
  have hT : multMatrix ((C α * X + C β) ^ (Λ.q - 1)) (e + 1) (e + Λ.q) * shiftMatrix α β e =
      multMatrix (expand K Λ.q (C (Λ.φ α) * X + C (Λ.φ β))) e (e + Λ.q) := by
    rw [shiftMatrix_eq_multMatrix, mulMatrix_mul_mulMatrix (p := C α * X + C β) _ (by omega),
        pow_sub_one_mul hq.ne', linear_pow_eq_expand_frobenius]
  refine le_trans ?_ (comap_pull_expand_le hq (ExactPolynomialComap.ratio_scalar_descends h (frobenius_pair_ne_zero Λ hαβ)) e)
  rw [← hT, ← comap_comap2]
  refine comap_mono2 _ (map_le_iff_le_comap3.1 (map_mult_matrix_le hm fun j hj => ?_))
  have := natDegree_pow_le_of_le (Λ.q - 1) hl
  omega

end Truncation
end LocalModels
end AuxiliaryTheory
