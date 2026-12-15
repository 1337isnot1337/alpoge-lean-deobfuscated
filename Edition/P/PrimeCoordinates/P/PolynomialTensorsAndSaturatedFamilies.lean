/- Reading edition
Embeds finite vector tuples as polynomial tensors in the rational function extension,
relates them to matrix actions and specialization, and proves denominator-clearing closure
for shift-stable and saturated graded families.
-/

module

public import P.PrimeCoordinates.R.RegularTensorsAndLocalLattices
public import P.Auxiliary.S.SaturatedFamilyGrowthAndDegree
public import P.Auxiliary.P.PolynomialCoefficientActionsAndSupport

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.RationalSections
open LocalModels
variable {K : Type} [Field K]

section Module
variable {W : Type} [AddCommGroup W] [Module K W]
variable (K) in
def copyIndex (e : ℕ) : (Fin e → W) →ₗ[K] RatFunc K ⊗[K] W :=
  ∑ i : Fin e, TensorProduct.mk K (RatFunc K) W (right_base_of_compatible_forms (X ^ (i : ℕ))) ∘ₗ LinearMap.proj i
theorem polyTensor_apply (e : ℕ) (x : Fin e → W) : copyIndex K e x = ∑ i : Fin e, right_base_of_compatible_forms (X ^ (i : ℕ) : K[X]) ⊗ₜ x i := by
  simp only [copyIndex, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, mk_apply]

theorem polyTensor_arithmeticAction {J : Type} [Fintype J] {e : ℕ} (f : J → K[X]) (t : Matrix (Fin e) J K)
    (ht : ∀ r j, t r j = (f j).coeff r) (x : J → W) (h : ∀ j, (f j).degree < e ∨ x j = 0) :
    copyIndex K e (act2 W t x) = ∑ j, right_base_of_compatible_forms (f j) ⊗ₜ x j := by
  simp only [polyTensor_apply, arithmeticAction_apply, tmul_sum, ← smul_tmul, ht]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h j with hj | hj
  · rw [← sum_tmul]
    congr 1
    conv_rhs => rw [← (f j).sum_C_mul_X_pow_eq, ← sum_fin _ (by simp) hj, map_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [map_mul, RatFunc.algebraMap_C, RatFunc.smul_eq_C_mul]
  · simp [hj]

theorem polyTensor_multMatrix {q : K[X]} {e e' : ℕ} (h : e + q.natDegree ≤ e') (x : Fin e → W) :
    copyIndex K e' (act2 W (multMatrix q e e') x) = right_base_of_compatible_forms q • copyIndex K e x := by
  rw [polyTensor_arithmeticAction (fun i : Fin e => q * X ^ (i : ℕ)) (multMatrix q e e') (fun _ _ => rfl) x
    fun j => .inl (PolynomialAction.degree_mul_lt_of_natDegree_le le_rfl (PolynomialAction.degree_X_pow_lt j.2) h), polyTensor_apply, Finset.smul_sum]
  simp only [map_mul, smul_tmul', smul_eq_mul]

theorem polyTensor_chartMatrix_symPow (c : K) (e : ℕ) (u : Fin e → W) :
    copyIndex K e (act2 W (symPowMatrix (chartMatrix (c : OnePoint K)) e) u) = ∑ j : Fin e, right_base_of_compatible_forms ((X - C c) ^ (j : ℕ)) ⊗ₜ u j := by
  refine polyTensor_arithmeticAction _ _ (fun r j => ?_) u fun j => .inl (PolynomialAction.degree_lt_of_natDegree_lt (by simp [natDegree_pow]))
  simp [symPowMatrix, linearForm, chartMatrix, sub_eq_add_neg]

theorem specializesTo_polyTensor_evalRow (c : K) (e : ℕ) (x : Fin e → W) : SpecializesTo c (copyIndex K e x) (act2 W (evalRow (c, 1) e) x ()) := by
  rw [polyTensor_apply, arithmeticAction_apply]
  exact specializesTo_sum _ fun i _ => by simpa [evalRow] using specializesTo_poly_tmul c (X ^ (i : ℕ)) (x i)

theorem exists_polyTensor_degree_bound {e' : ℕ} (y : Fin e' → W) {q : K[X]} (hq : q ≠ 0) {c : ℤ} {e : ℕ}
    (he : (q.natDegree : ℤ) < c + e)
    (h : (RatFunc.X ^ c * (right_base_of_compatible_forms q)⁻¹) • copyIndex K e' y ∈ regularTensorSubmodule OnePoint.infty (⊤ : Submodule K W)) :
    ∃ x : Fin e → W, copyIndex K e x = copyIndex K e' y := by
  refine ⟨act2 W (multMatrix (1 : K[X]) e' e) y, ?_⟩
  rw [polyTensor_arithmeticAction (fun j : Fin e' => (X : K[X]) ^ (j : ℕ)) (multMatrix 1 e' e) (fun _ _ => by simp [multMatrix]) y, polyTensor_apply]
  intro j
  refine (lt_or_ge (j : ℕ) e).imp PolynomialAction.degree_X_pow_lt fun hj => (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_
  have hφ := co_mem φ h
  rw [map_smul, polyTensor_apply, co_sum_tmul, smul_eq_mul, mul_assoc, mul_comm _⁻¹, ← div_eq_mul_inv] at hφ
  set p := ∑ i : Fin e', φ (y i) • (X ^ (i : ℕ) : K[X]) with hp
  have hc : p.coeff j = φ (y j) := by simp [hp, finsetSum_coeff, coeff_X_pow, Fin.val_inj]
  rw [← hc]
  rcases eq_or_ne p 0 with h₀ | h₀
  · simp [h₀]
  · have := (X_zpow_mul_div_mem_infty_iff c h₀ hq).1 hφ
    exact coeff_eq_zero_of_natDegree_lt (by omega)
end Module

variable {M : FiniteRankModel.{0} K} {a : StructuralData M}

def InGradedFamily (a : StructuralData M) (w : RatFunc K ⊗[K] M.W) : Prop := ∃ e, ∃ y ∈ (a e).1, w = copyIndex K e y

theorem InGradedFamily.poly_smul_add (h : a.IsShiftStable) {w w'} (hw : InGradedFamily a w) (hw' : InGradedFamily a w') (q q' : K[X]) :
    InGradedFamily a (right_base_of_compatible_forms q • w + right_base_of_compatible_forms q' • w') := by
  obtain ⟨e, y, hy, rfl⟩ := hw
  obtain ⟨e', y', hy', rfl⟩ := hw'
  have he : e + q.natDegree ≤ e + q.natDegree + (e' + q'.natDegree) := by omega
  have hRightDegreeLeSum : e' + q'.natDegree ≤ e + q.natDegree + (e' + q'.natDegree) := by omega
  exact ⟨_, _, add_mem (PolynomialAction.map_mul_polynomial_le h he ⟨y, hy, rfl⟩) (PolynomialAction.map_mul_polynomial_le h hRightDegreeLeSum ⟨y', hy', rfl⟩),
    by rw [map_add, polyTensor_multMatrix he, polyTensor_multMatrix hRightDegreeLeSum]⟩

theorem InGradedFamily.of_xSubC_smul (h : a.IsSaturated2) {c : K} {w} (hw : w ∈ regularTensorSubmodule (c : OnePoint K) (⊤ : Submodule K M.W))
    (h' : InGradedFamily a (wittVariables c • w)) : InGradedFamily a w := by
  obtain ⟨e, y, hy, he⟩ := h'
  have inj : ∀ {u u' : RatFunc K ⊗[K] M.W}, wittVariables c • u = wittVariables c • u' → u = u' := fun h =>
    smul_right_injective _ (xSubC_ne_zero c) h
  cases e with
  | zero => exact ⟨0, y, hy, inj (by simp [he, polyTensor_apply])⟩
  | succ e =>
    have h₀ : act2 M.W (evalRow (c, 1) (e + 1)) y () = 0 := (he ▸ specializesTo_polyTensor_evalRow c _ y).unique2 (specializesTo_xSubC_smul_zero hw)
    have hk : y ∈ (SubmoduleModel.Sub.comap2 (M := M.toSubmoduleModel) (evalRow (c, 1) (e + 1)) ⊥).1 := funext fun _ => h₀
    rw [comap_evalRow_bot_eq_map_shiftMatrix (by simp)] at hk
    obtain ⟨y', -, rfl⟩ := hk
    refine ⟨e, y', by rw [← h 1 (-c) e (by simp)]; exact hy, inj ?_⟩
    rw [he, shiftMatrix_eq_multMatrix, polyTensor_multMatrix (Nat.add_le_add_left natDegree_linear_le e), ← algebraMap_X_sub_C]
    simp [sub_eq_add_neg]

theorem InGradedFamily.of_scalar [IsAlgClosed K] (h : a.IsSaturated2) {q : K[X]} (hq : q ≠ 0) {w}
    (hw : ∀ c, q.eval c = 0 → w ∈ regularTensorSubmodule (c : OnePoint K) (⊤ : Submodule K M.W)) (h' : InGradedFamily a (right_base_of_compatible_forms q • w)) :
    InGradedFamily a w := by
  induction hn : q.natDegree generalizing q with
  | zero =>
    obtain ⟨r, rfl⟩ := natDegree_eq_zero.1 hn
    have := h'.poly_smul_add h.mul h' (C r⁻¹) 0
    rwa [map_zero, zero_smul, add_zero, smul_smul, ← map_mul, ← C_mul, inv_mul_cancel₀ (C_ne_zero.1 hq), C_1, map_one,
      one_smul] at this
  | succ n ih =>
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q (degree_ne_of_natDegree_ne (n := 0) (by omega))
    obtain ⟨q', rfl⟩ := dvd_iff_isRoot.2 hc
    have hq' : q' ≠ 0 := right_ne_zero_of_mul hq
    rw [map_mul, algebraMap_X_sub_C, mul_smul] at h'
    refine ih hq' (fun c' hc' => hw c' (by simp [hc'])) (h'.of_xSubC_smul h (smul_mem_regularTensor (algebraMap_mem_regularSubalgebra c q') (hw c hc))) ?_
    rw [natDegree_mul (X_sub_C_ne_zero c) hq', natDegree_X_sub_C] at hn
    omega

def clear (h : a.IsShiftStable) : Submodule (RatFunc K) (RatFunc K ⊗[K] M.W) where
  carrier := {w | ∃ q : K[X], q ≠ 0 ∧ InGradedFamily a (right_base_of_compatible_forms q • w)}
  zero_mem' := ⟨1, one_ne_zero, 0, 0, zero_mem _, by rw [smul_zero, map_zero]⟩
  add_mem' := by
    rintro w w' ⟨q, hq, hw⟩ ⟨q', hq', hw'⟩
    refine ⟨q * q', mul_ne_zero hq hq', ?_⟩
    convert hw.poly_smul_add h hw' q' q using 1
    simp only [smul_add, smul_smul, map_mul, mul_comm]
  smul_mem' := by
    rintro r w ⟨q, hq, hw⟩
    refine ⟨q * r.denom, mul_ne_zero hq r.denom_ne_zero, ?_⟩
    convert hw.poly_smul_add h hw r.num 0 using 1
    simp only [smul_smul, map_mul, map_zero, zero_mul, zero_smul, add_zero, ← denom_mul_eq_num r]
    congr 1; ring

theorem exists_polynomial_of_regular_at_finite [IsAlgClosed K] {w : RatFunc K ⊗[K] M.W}
    (hw : ∀ c : K, w ∈ regularTensorSubmodule (c : OnePoint K) (⊤ : Submodule K M.W)) : ∃ e y, w = copyIndex K e y := by
  have hs : StructuralData.IsSaturated2 (M := M) fun _ => ⊤ := fun _ _ _ _ => SubmoduleModel.Sub.comap_top2 _
  have : w ∈ clear hs.mul := by
    clear hw
    induction w with
    | add _ _ h h' => exact add_mem h h'
    | tmul r x =>
      have : (1 : RatFunc K) ⊗ₜ[K] x ∈ clear hs.mul := ⟨1, one_ne_zero, 1, fun _ => x, trivial, by simp [polyTensor_apply]⟩
      simpa [smul_tmul'] using Submodule.smul_mem _ r this
  obtain ⟨q, hq, h⟩ := this
  obtain ⟨e, y, -, h⟩ := h.of_scalar hs hq fun c _ => hw c
  exact ⟨e, y, h⟩

def toSubmodule2 (A : M.Sub Unit) : Submodule K M.W := A.1.comap (LinearMap.pi fun _ => LinearMap.id)
theorem mem_to_submodule_iff_const_mem {A : M.Sub Unit} {x : M.W} : x ∈ toSubmodule2 A ↔ (fun _ => x) ∈ A.1 := Iff.rfl
theorem toSubmodule_mono {A B : M.Sub Unit} (h : A ≤ B) : toSubmodule2 A ≤ toSubmodule2 B := Submodule.comap_mono h
theorem le_of_to_submodule_le {A B : M.Sub Unit} (h : ∀ x ∈ toSubmodule2 A, x ∈ toSubmodule2 B) : A ≤ B := fun x hx => h (x ()) hx

theorem eval_mem_generic_fiber [IsAlgClosed K] (𝔟 : SaturatedFamily M) {s : K} {w} (hw : w ∈ clear 𝔟.sat.mul) {x : M.W} (hx : SpecializesTo s w x) :
    x ∈ toSubmodule2 (𝔟.eval2 (s, 1)) := by
  obtain ⟨q, hq, h⟩ := hw
  obtain ⟨q', e', hq'⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq s
  rw [e', map_mul, mul_smul] at h
  have hQAux := specializesTo_poly_smul q' hx
  obtain ⟨e, y, hy, he⟩ := h.of_scalar 𝔟.sat (pow_ne_zero _ (X_sub_C_ne_zero s)) fun c hc => by
    obtain rfl : c = s := by
      rw [eval_pow] at hc
      simpa [sub_eq_zero] using pow_eq_zero_iff'.1 hc |>.1
    exact mem_regularTensor_of_specializesTo hQAux
  have hy' : act2 M.W (evalRow (s, 1) e) y () ∈ toSubmodule2 (𝔟.eval2 (s, 1)) :=
    toSubmodule_mono (le_iSup (fun e => (𝔟.b e).map (evalRow (s, 1) e)) e) ⟨y, hy, rfl⟩
  rw [he] at hQAux
  rw [← hQAux.unique2 (specializesTo_polyTensor_evalRow s e y)] at hy'
  exact (Submodule.smul_mem_iff _ fun h₀ => hq' (dvd_iff_isRoot.2 h₀)).1 hy'

end AuxiliaryTheory.PrimeCoordinates.RationalSections
