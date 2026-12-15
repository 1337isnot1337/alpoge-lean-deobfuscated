/- Reading edition
Builds bivariate polynomials from coefficient arrays, bounds heights of monomial
evaluation vectors, and applies a Siegel-type small solution lemma to show most curve
points of bounded height satisfy a linear height inequality.
-/

import Mathlib
import P.AdditionalResults.B.BidegreeBoxesAndPlaneCurves
import P.AdditionalResults.B.BidegreeBoxSubmoduleAndCoordinates
import P.AdditionalResults.D.DivisibilityAndRestrictionToCurves

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TwoEmbeddingInterpolation

open Polynomial Height

namespace C.sourceSiegel

variable {L : Type} [Field L]

open Classical in
noncomputable def extendByZero {κ : Type} (S : Finset κ) (c : S → L) : κ → L :=
  fun j => if h : j ∈ S then c ⟨j, h⟩ else 0

theorem dotProduct_extendBySubset {κ : Type} [Fintype κ] (S : Finset κ) (c : S → L) (r : κ → L) :
    r ⬝ᵥ extendByZero S c = (fun j : S => r j) ⬝ᵥ c := by
  classical
  unfold dotProduct
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by simp [extendByZero, hj]),
    ← Finset.sum_attach S, Finset.univ_eq_attach]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp [extendByZero, j.2]

theorem logHeight_extendBySubset [NumberField L] {κ : Type} [Fintype κ] (S : Finset κ) (c : S → L) :
    logHeight (extendByZero S c) = logHeight c := by
  classical
  have h : extendByZero S c ∘ Equiv.sumCompl (fun j => j ∈ S) = Sum.elim c (0 : {j // ¬ j ∈ S} → L) := by
    funext x
    cases x with
    | inl j => simp [extendByZero, j.2]
    | inr j => simp [extendByZero, j.2]
  rw [← logHeight_comp_equiv (Equiv.sumCompl (fun j => j ∈ S)) (extendByZero S c), h,
    logHeight_sumElim_zero_eq]

theorem logHeight_signVector_nonpos [NumberField L] {ι : Type} [Finite ι] (x : ι → L)
    (hx : ∀ i, x i = 0 ∨ x i = -1 ∨ x i = 1) : logHeight x ≤ 0 := by
  classical
  let y : Fin 3 → L := ![0, -1, 1]
  let g : ι → Fin 3 := fun i => if x i = 0 then 0 else if x i = -1 then 1 else 2
  have hxy : x = y ∘ g := by
    funext i
    simp only [Function.comp_apply, g, y]
    rcases hx i with h | h | h <;> split_ifs <;> simp_all
  rw [hxy]
  refine (logHeight_comp_le g y).trans (le_of_eq ?_)
  show logHeight (Matrix.vecCons 0 ![-1, 1]) = 0
  rw [logHeight_cons_zero, ← logHeight₁_eq_logHeight, logHeight₁_neg, logHeight₁_one]

end C.sourceSiegel

theorem exists_small_height_kernel_vector {L : Type} [Field L] [NumberField L] {ι κ : Type} [Fintype κ]
    (R : ι → κ → L) (J : ℝ) (hIndexJ : 0 ≤ J) (hR : ∀ i, logHeight (R i) ≤ J)
    (hKer : ∃ v : κ → L, v ≠ 0 ∧ ∀ i, R i ⬝ᵥ v = 0) :
    ∃ v : κ → L, v ≠ 0 ∧ (∀ i, R i ⬝ᵥ v = 0) ∧
      logHeight v ≤ (Fintype.card κ : ℝ) * J +
        (Module.finrank ℚ L : ℝ) * Real.log ((Fintype.card κ).factorial : ℝ) := by
  classical
  let supp : (κ → L) → Finset κ := fun w => Finset.univ.filter (fun j => w j ≠ 0)
  have hP : ∃ n, ∃ w : κ → L, w ≠ 0 ∧ (∀ i, R i ⬝ᵥ w = 0) ∧ (supp w).card = n := by
    obtain ⟨w, hw, hwk⟩ := hKer
    exact ⟨_, w, hw, hwk, rfl⟩
  obtain ⟨v, hWitness, hRepr3, hvs⟩ := Nat.find_spec hP
  have hMin2 : ∀ w : κ → L, w ≠ 0 → (∀ i, R i ⬝ᵥ w = 0) → (supp v).card ≤ (supp w).card := by
    intro w hw hwk
    rw [hvs]
    exact Nat.find_min' hP ⟨w, hw, hwk, rfl⟩
  set S := supp v with hS
  have hMemS : ∀ j, j ∈ S ↔ v j ≠ 0 := fun j => by simp [hS, supp]
  obtain ⟨hInvJNonneg, hj0⟩ : ∃ hInvJNonneg, v hInvJNonneg ≠ 0 := by
    by_contra h
    push Not at h
    exact hWitness (funext h)
  have hMemErase3 : hInvJNonneg ∈ S := (hMemS hInvJNonneg).mpr hj0
  have hSAux : ∀ w : κ → L, (∀ i, R i ⬝ᵥ w = 0) → (∀ j, j ∉ S → w j = 0) →
      w = (w hInvJNonneg / v hInvJNonneg) • v := by
    intro w hwk hwAux4
    by_contra hNonzero
    have hu : w - (w hInvJNonneg / v hInvJNonneg) • v ≠ 0 := sub_ne_zero.mpr hNonzero
    have hQuot2 : ∀ i, R i ⬝ᵥ (w - (w hInvJNonneg / v hInvJNonneg) • v) = 0 := by
      intro i
      rw [dotProduct_sub, dotProduct_smul, hwk i, hRepr3 i, smul_zero, sub_zero]
    have h1 := hMin2 _ hu hQuot2
    have h2 : supp (w - (w hInvJNonneg / v hInvJNonneg) • v) ⊆ S.erase hInvJNonneg := by
      intro j hj
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul] at hj
      rw [Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · rintro rfl
        apply hj
        rw [div_mul_cancel₀ _ hj0, sub_self]
      · by_contra hjS
        apply hj
        have hvAux4 : v j = 0 := by
          by_contra h'
          exact hjS ((hMemS j).mpr h')
        rw [hwAux4 j hjS, hvAux4, mul_zero, sub_zero]
    have h3 := Finset.card_le_card h2
    rw [Finset.card_erase_of_mem hMemErase3] at h3
    have h4 := Finset.card_pos.mpr ⟨hInvJNonneg, hMemErase3⟩
    omega
  let B : ι → (S → L) := fun i j => R i j
  let vS : S → L := fun j => v j
  have hExtEq : C.sourceSiegel.extendByZero S vS = v := by
    funext j
    by_cases h : j ∈ S
    · simp [C.sourceSiegel.extendByZero, h, vS]
    · have hvAux4 : v j = 0 := by
        by_contra h'
        exact h ((hMemS j).mpr h')
      simp [C.sourceSiegel.extendByZero, h, hvAux4]
  have hDotExt : ∀ i (u : S → L), R i ⬝ᵥ C.sourceSiegel.extendByZero S u = B i ⬝ᵥ u :=
    fun i u => C.sourceSiegel.dotProduct_extendBySubset S u (R i)
  let dotMap : (S → L) → ((S → L) →ₗ[L] L) := fun c =>
    { toFun := fun u => u ⬝ᵥ c
      map_add' := fun u w => add_dotProduct u w c
      map_smul' := fun a u => by simp [smul_dotProduct] }
  obtain ⟨b, hSubfamily, hSpanAux8, hLinearIndependent3⟩ := exists_linearIndependent L (Set.range B)
  have hbFinite : b.Finite := hLinearIndependent3.setFinite
  have : Fintype b := hbFinite.fintype
  set t := Fintype.card b with ht
  let e := Fintype.equivFin b
  let A : Fin t → (S → L) := fun k => ((e.symm k : b) : S → L)
  have hA : LinearIndependent L A := hLinearIndependent3.comp _ e.symm.injective
  have hRange9 : Set.range A = b := by
    ext u
    constructor
    · rintro ⟨k, rfl⟩
      exact (e.symm k).2
    · intro hu
      exact ⟨e ⟨u, hu⟩, by simp [A]⟩
  have hSpan : Submodule.span L (Set.range A) = Submodule.span L (Set.range B) := by
    rw [hRange9, hSpanAux8]
  have hAB : ∀ k, ∃ i, B i = A k := fun k => hSubfamily (e.symm k).2
  have hOrtho : ∀ c : S → L, (∀ k, A k ⬝ᵥ c = 0) →
      ∀ u ∈ Submodule.span L (Set.range B), u ⬝ᵥ c = 0 := by
    intro c hc u hu
    rw [← hSpan] at hu
    have hle : Submodule.span L (Set.range A) ≤ LinearMap.ker (dotMap c) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact (LinearMap.mem_ker.mpr (hc k) : A k ∈ LinearMap.ker (dotMap c))
    exact LinearMap.mem_ker.mp (hle hu)
  have hCardEq : Fintype.card S = S.card := Fintype.card_coe S
  have hFinrank6 : Module.finrank L (S → L) = S.card := by
    rw [Module.finrank_fintype_fun_eq_card, hCardEq]
  have hne_top : Submodule.span L (Set.range A) ≠ ⊤ := by
    intro htop
    have hmem : (Pi.single ⟨hInvJNonneg, hMemErase3⟩ 1 : S → L) ∈ Submodule.span L (Set.range B) := by
      rw [← hSpan, htop]
      exact Submodule.mem_top
    have hz := hOrtho vS (fun k => ?_) _ hmem
    · rw [single_dotProduct, one_mul] at hz
      exact hj0 hz
    · obtain ⟨i, hi⟩ := hAB k
      rw [← hi, ← hDotExt, hExtEq, hRepr3 i]
  have htS : t < S.card := by
    have h1 := Submodule.finrank_lt hne_top
    rw [finrank_span_eq_card hA, Fintype.card_fin, hFinrank6] at h1
    exact h1
  let φ : (S → L) →ₗ[L] (Fin t → L) := Matrix.mulVecLin (Matrix.of A)
  have hφ : ∀ u k, φ u k = A k ⬝ᵥ u := fun u k => rfl
  have hKer3 : LinearMap.ker φ ≤ Submodule.span L {vS} := by
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have hAAux2 : ∀ k, A k ⬝ᵥ u = 0 := fun k => by rw [← hφ]; exact congrFun hu k
    have hBAux3 : ∀ i, B i ⬝ᵥ u = 0 :=
      fun i => hOrtho u hAAux2 (B i) (Submodule.subset_span ⟨i, rfl⟩)
    have hl := hSAux (C.sourceSiegel.extendByZero S u) (fun i => by rw [hDotExt]; exact hBAux3 i)
      (fun j hj => by simp [C.sourceSiegel.extendByZero, hj])
    rw [Submodule.mem_span_singleton]
    refine ⟨C.sourceSiegel.extendByZero S u hInvJNonneg / v hInvJNonneg, ?_⟩
    funext j
    have h1 := congrFun hl j.1
    rw [Pi.smul_apply, smul_eq_mul] at h1
    have hj : C.sourceSiegel.extendByZero S u j.1 = u j := by simp [C.sourceSiegel.extendByZero, j.2]
    rw [hj] at h1
    rw [Pi.smul_apply, smul_eq_mul]
    exact h1.symm
  have hMem : vS ≠ 0 := by
    intro h
    apply hj0
    exact congrFun h ⟨hInvJNonneg, hMemErase3⟩
  have hSumBound2 : S.card ≤ t + 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    have h2 : Module.finrank L (LinearMap.range φ) ≤ t :=
      (Submodule.finrank_le _).trans (by simp)
    have h3 : Module.finrank L (LinearMap.ker φ) ≤ 1 :=
      (Submodule.finrank_mono hKer3).trans (finrank_span_singleton hMem).le
    rw [hFinrank6] at h1
    omega
  have hst : S.card = t + 1 := by omega
  have hSRel : Fintype.card S = t + 1 := by rw [hCardEq, hst]
  let σ : Fin (t + 1) ≃ S := (Fintype.equivFinOfCardEq hSRel).symm
  let WeightControlled : Fin (t + 1) × Equiv.Perm (Fin t) → L :=
    fun x => ∏ k, A k (σ (x.1.succAbove (x.2 k)))
  let BigradedExtensionSystem : S × (Fin (t + 1) × Equiv.Perm (Fin t)) → L := fun p =>
    if σ p.2.1 = p.1 then (-1 : L) ^ (p.2.1 : ℕ) * ((Equiv.Perm.sign p.2.2 : ℤ) : L) else 0
  let c : S → L := fun j => ∑ x, BigradedExtensionSystem (j, x) * WeightControlled x
  let weights5 : (S → L) → Matrix (Fin (t + 1)) (Fin (t + 1)) L := fun u =>
    Matrix.of fun k l => (Fin.cons u A : Fin (t + 1) → S → L) k (σ l)
  have hDetAux4 : ∀ u : S → L, u ⬝ᵥ c = (weights5 u).det := by
    intro u
    rw [Matrix.det_succ_row_zero]
    simp only [dotProduct, c, Finset.mul_sum]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [← Matrix.det_transpose, Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun π _ => ?_)
    rw [Finset.sum_eq_single (σ l)]
    · simp [BigradedExtensionSystem, WeightControlled, weights5, Matrix.submatrix_apply, Units.smul_def]
      ring
    · intro j _ hj
      have hNonzero : ¬ σ l = j := fun h => hj h.symm
      simp [BigradedExtensionSystem, hNonzero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hCeilBound3 : ∀ k, A k ⬝ᵥ c = 0 := by
    intro k
    rw [hDetAux4]
    apply Matrix.det_zero_of_row_eq (Fin.succ_ne_zero k).symm
    funext l
    simp [weights5]
  have hc : c ≠ 0 := by
    obtain ⟨u, hu⟩ : ∃ u : S → L, u ∉ Submodule.span L (Set.range A) := by
      by_contra h
      push Not at h
      exact hne_top (eq_top_iff.mpr (fun u _ => h u))
    have hli : LinearIndependent L (Fin.cons u A : Fin (t + 1) → S → L) :=
      linearIndependent_finCons.mpr ⟨hA, hu⟩
    let f := LinearEquiv.funCongrLeft L L σ
    have hColIndep : LinearIndependent L (fun k => weights5 u k) := by
      have heq : (fun k => weights5 u k) = f.toLinearMap ∘ Fin.cons u A := by
        funext k l
        rfl
      rw [heq]
      exact hli.map' f.toLinearMap f.ker
    have hunit := Matrix.linearIndependent_rows_iff_isUnit.mp hColIndep
    have hd : (weights5 u).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
    intro h0
    apply hd
    rw [← hDetAux4, h0, dotProduct_zero]
  refine ⟨C.sourceSiegel.extendByZero S c, ?_, ?_, ?_⟩
  · intro h0
    apply hc
    funext j
    have := congrFun h0 j.1
    simpa [C.sourceSiegel.extendByZero, j.2] using this
  · intro i
    rw [hDotExt]
    exact hOrtho c hCeilBound3 (B i) (Submodule.subset_span ⟨i, rfl⟩)
  · rw [C.sourceSiegel.logHeight_extendBySubset]
    have h1 : logHeight c ≤ (totalWeight L : ℝ) *
        Real.log (Nat.card (Fin (t + 1) × Equiv.Perm (Fin t))) + logHeight BigradedExtensionSystem + logHeight WeightControlled :=
      logHeight_linearMap_apply_le BigradedExtensionSystem WeightControlled
    have h2 : logHeight BigradedExtensionSystem ≤ 0 := by
      refine C.sourceSiegel.logHeight_signVector_nonpos BigradedExtensionSystem (fun p => ?_)
      simp only [BigradedExtensionSystem]
      split_ifs
      · right
        rcases neg_one_pow_eq_or L (p.2.1 : ℕ) with h | h <;>
          rcases Int.units_eq_one_or (Equiv.Perm.sign p.2.2) with h' | h' <;> simp [h, h']
      · left
        rfl
    have h3 : logHeight WeightControlled ≤ logHeight (fun f : Fin t → S => ∏ k, A k (f k)) := by
      have := logHeight_comp_le (fun x : Fin (t + 1) × Equiv.Perm (Fin t) =>
        fun k => σ (x.1.succAbove (x.2 k))) (fun f : Fin t → S => ∏ k, A k (f k))
      exact this
    rw [logHeight_fun_prod_eq (x := A) (ι := fun _ => S) (fun k => hA.ne_zero k)] at h3
    have h4 : ∀ k, logHeight (A k) ≤ J := by
      intro k
      obtain ⟨i, hi⟩ := hAB k
      rw [← hi]
      exact (logHeight_comp_le Subtype.val (R i)).trans (hR i)
    have h5 : ∑ k, logHeight (A k) ≤ t * J := by
      calc ∑ k, logHeight (A k) ≤ ∑ _k : Fin t, J := Finset.sum_le_sum (fun k _ => h4 k)
        _ = t * J := by simp
    have hPowAux5 : S.card ≤ Fintype.card κ := Finset.card_le_univ S
    have h6 : (Nat.card (Fin (t + 1) × Equiv.Perm (Fin t)) : ℝ) ≤
        ((Fintype.card κ).factorial : ℝ) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_perm,
        Fintype.card_fin, ← Nat.factorial_succ]
      exact_mod_cast Nat.factorial_le (by omega)
    have h7 : (t : ℝ) ≤ Fintype.card κ := by exact_mod_cast (by omega : t ≤ Fintype.card κ)
    have hpos : (0 : ℝ) < Nat.card (Fin (t + 1) × Equiv.Perm (Fin t)) := by
      exact_mod_cast Nat.card_pos
    have hAuxBound := Real.log_le_log hpos h6
    rw [NumberField.totalWeight_eq_finrank] at h1
    have hGrowth : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
    have hA1 := mul_le_mul_of_nonneg_left hAuxBound hGrowth
    have hA2 := mul_le_mul_of_nonneg_right h7 hIndexJ
    linarith

namespace C.sourceSiegel

variable {L : Type} [Field L]

noncomputable def ofBoxCoeffs (k scaleK : ℕ) (c : Fin (k + 1) × Fin (scaleK + 1) → L) : L[X][X] :=
  ∑ ij, monomial (ij.2 : ℕ) (monomial (ij.1 : ℕ) (c ij))

theorem coeffPoly_mem_box (k scaleK : ℕ) (c : Fin (k + 1) × Fin (scaleK + 1) → L) : ofBoxCoeffs k scaleK c ∈ box k scaleK := by
  rw [← TwoEmbeddingInterpolation.C.mem_boxSubmodule_iff]
  refine Submodule.sum_mem _ (fun ij _ => ?_)
  rw [TwoEmbeddingInterpolation.C.mem_boxSubmodule_iff]
  exact TwoEmbeddingInterpolation.C.monomial_mem_box (Nat.lt_succ_iff.mp ij.1.2) (Nat.lt_succ_iff.mp ij.2.2) _

theorem evalEval_coeffPoly (k scaleK : ℕ) (c : Fin (k + 1) × Fin (scaleK + 1) → L) (x y : L) :
    evalEval x y (ofBoxCoeffs k scaleK c) = ∑ ij, c ij * (x ^ (ij.1 : ℕ) * y ^ (ij.2 : ℕ)) := by
  unfold ofBoxCoeffs
  rw [evalEval_finsetSum]
  refine Finset.sum_congr rfl (fun ij _ => ?_)
  simp [evalEval, eval_monomial]
  ring

theorem coeff_coeff_of_box_coeffs (k scaleK : ℕ) (c : Fin (k + 1) × Fin (scaleK + 1) → L) (i0 : Fin (k + 1))
    (hInvJNonneg : Fin (scaleK + 1)) : ((ofBoxCoeffs k scaleK c).coeff hInvJNonneg).coeff i0 = c (i0, hInvJNonneg) := by
  simp only [ofBoxCoeffs, finsetSum_coeff]
  rw [Finset.sum_eq_single (i0, hInvJNonneg)]
  · simp
  · rintro ⟨i, j⟩ _ hij
    by_cases hj : (j : ℕ) = hInvJNonneg
    · have hi : (i : ℕ) ≠ i0 := fun hi => hij (Prod.ext (Fin.ext hi) (Fin.ext hj))
      simp [coeff_monomial, hj, hi]
    · simp [coeff_monomial, hj]
  · simp

theorem coeffPoly_eq_zero_imp {k scaleK : ℕ} {c : Fin (k + 1) × Fin (scaleK + 1) → L}
    (h : ofBoxCoeffs k scaleK c = 0) : c = 0 := by
  funext ij
  rw [← coeff_coeff_of_box_coeffs k scaleK c ij.1 ij.2, h]
  simp

theorem coeffPoly_add (k scaleK : ℕ) (f g : Fin (k + 1) × Fin (scaleK + 1) → L) :
    ofBoxCoeffs k scaleK (fun ij => f ij + g ij) = ofBoxCoeffs k scaleK f + ofBoxCoeffs k scaleK g := by
  simp only [ofBoxCoeffs, map_add, Finset.sum_add_distrib]

theorem coeffPoly_smul (k scaleK : ℕ) (a : L) (f : Fin (k + 1) × Fin (scaleK + 1) → L) :
    ofBoxCoeffs k scaleK (fun ij => a • f ij) = a • ofBoxCoeffs k scaleK f := by
  simp only [ofBoxCoeffs, Finset.smul_sum, smul_monomial]

noncomputable def yPowerCombination (k scaleK n : ℕ) : (Fin 2 × (Fin (k + 1) × Fin (scaleK + 1)) → L) →ₗ[L] L[X][X] where
  toFun c := ofBoxCoeffs k scaleK (fun ij => c (1, ij)) * (X : L[X][X]) ^ n - ofBoxCoeffs k scaleK (fun ij => c (0, ij))
  map_add' c d := by
    simp only [Pi.add_apply, coeffPoly_add]
    ring
  map_smul' a c := by
    simp only [Pi.smul_apply, coeffPoly_smul, RingHom.id_apply]
    rw [smul_sub, smul_mul_assoc]

theorem yPowerCombination_apply (k scaleK n : ℕ) (c : Fin 2 × (Fin (k + 1) × Fin (scaleK + 1)) → L) :
    yPowerCombination k scaleK n c = ofBoxCoeffs k scaleK (fun ij => c (1, ij)) * (X : L[X][X]) ^ n -
      ofBoxCoeffs k scaleK (fun ij => c (0, ij)) := rfl

theorem yPow_mem_box (n : ℕ) : (X : L[X][X]) ^ n ∈ box 0 n := by
  refine ⟨?_, ?_⟩
  · show (Bivariate.swap ((X : L[X][X]) ^ n)).natDegree ≤ 0
    rw [map_pow, Bivariate.swap_Y, ← C_pow, natDegree_C]
  · show ((X : L[X][X]) ^ n).natDegree ≤ n
    rw [natDegree_X_pow]

theorem yPowerCombination_mem_box (k scaleK n : ℕ) (c : Fin 2 × (Fin (k + 1) × Fin (scaleK + 1)) → L) :
    yPowerCombination k scaleK n c ∈ box k (n + scaleK) := by
  rw [yPowerCombination_apply, ← TwoEmbeddingInterpolation.C.mem_boxSubmodule_iff]
  refine Submodule.sub_mem _ ?_ ?_
  · have := TwoEmbeddingInterpolation.C.mul_mem_box (coeffPoly_mem_box k scaleK (fun ij => c (1, ij))) (yPow_mem_box (L := L) n)
    exact TwoEmbeddingInterpolation.C.box_mono (by omega) (by omega) this
  · exact TwoEmbeddingInterpolation.C.box_mono le_rfl (by omega) (coeffPoly_mem_box k scaleK _)

def evaluationVector (x y : L) (k scaleK n : ℕ) : Fin 2 × (Fin (k + 1) × Fin (scaleK + 1)) → L := fun p =>
  if p.1 = 0 then -(x ^ (p.2.1 : ℕ) * y ^ (p.2.2 : ℕ)) else x ^ (p.2.1 : ℕ) * y ^ (p.2.2 : ℕ) * y ^ n

theorem evaluationVector_dotProduct (x y : L) (k scaleK n : ℕ) (c : Fin 2 × (Fin (k + 1) × Fin (scaleK + 1)) → L) :
    evaluationVector x y k scaleK n ⬝ᵥ c = evalEval x y (yPowerCombination k scaleK n c) := by
  rw [yPowerCombination_apply, evalEval_sub, evalEval_mul, evalEval_pow, evalEval_X, evalEval_coeffPoly, evalEval_coeffPoly]
  unfold dotProduct
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_mul, sub_eq_neg_add,
    ← Finset.sum_neg_distrib]
  congr 1 <;> refine Finset.sum_congr rfl (fun ij _ => ?_) <;> simp [evaluationVector] <;> ring

theorem prod_ite_lt_eq_pow2 (x : L) (p i : ℕ) (hi : i ≤ p) :
    ∏ a : Fin p, (if (a : ℕ) < i then x else 1) = x ^ i := by
  rw [Fin.prod_univ_eq_prod_range (fun a => if a < i then x else 1) p, Finset.prod_ite,
    Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  have : (Finset.range p).filter (fun a => a < i) = Finset.range i := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]

theorem log_height_box_monomials_le [NumberField L] (x y : L) (p q : ℕ) :
    logHeight (fun ij : Fin (p + 1) × Fin (q + 1) => x ^ (ij.1 : ℕ) * y ^ (ij.2 : ℕ)) ≤
      p * logHeight₁ x + q * logHeight₁ y := by
  classical
  let W : Fin p ⊕ Fin q → Fin 2 → L := fun a => Sum.elim (fun _ => ![x, 1]) (fun _ => ![y, 1]) a
  let g : Fin (p + 1) × Fin (q + 1) → (Fin p ⊕ Fin q → Fin 2) := fun ij a =>
    Sum.elim (fun a : Fin p => if (a : ℕ) < ij.1 then (0 : Fin 2) else 1)
      (fun b : Fin q => if (b : ℕ) < ij.2 then (0 : Fin 2) else 1) a
  have hW : ∀ a, W a ≠ 0 := by
    intro a h
    have := congrFun h 1
    cases a <;> simp [W] at this
  have hcomp : (fun ij : Fin (p + 1) × Fin (q + 1) => x ^ (ij.1 : ℕ) * y ^ (ij.2 : ℕ)) =
      (fun I : Fin p ⊕ Fin q → Fin 2 => ∏ a, W a (I a)) ∘ g := by
    funext ij
    simp only [Function.comp_apply, Fintype.prod_sum_type, W, g, Sum.elim_inl, Sum.elim_inr]
    rw [← prod_ite_lt_eq_pow2 x p ij.1 (Nat.lt_succ_iff.mp ij.1.2),
      ← prod_ite_lt_eq_pow2 y q ij.2 (Nat.lt_succ_iff.mp ij.2.2)]
    congr 1 <;> refine Finset.prod_congr rfl (fun a _ => ?_) <;> split_ifs <;> simp
  rw [hcomp]
  refine (logHeight_comp_le g _).trans (le_of_eq ?_)
  rw [logHeight_fun_prod_eq (x := W) (ι := fun _ => Fin 2) hW, Fintype.sum_sum_type]
  simp [W, ← logHeight₁_eq_logHeight]

theorem logHeight_evaluationVector_le [NumberField L] (x y : L) (k scaleK n : ℕ) :
    logHeight (evaluationVector x y k scaleK n) ≤ k * logHeight₁ x + ((n + scaleK : ℕ) : ℝ) * logHeight₁ y := by
  classical
  let g : Fin 2 × (Fin (k + 1) × Fin (scaleK + 1)) → Fin (k + 1) × Fin (n + scaleK + 1) := fun p =>
    (p.2.1, if p.1 = 0 then ⟨p.2.2, by have := p.2.2.isLt; omega⟩
      else ⟨p.2.2 + n, by have := p.2.2.isLt; omega⟩)
  let sg : Fin 2 × (Fin (k + 1) × Fin (scaleK + 1)) → L := fun p => if p.1 = 0 then -1 else 1
  have heq : evaluationVector x y k scaleK n =
      sg * ((fun ij : Fin (k + 1) × Fin (n + scaleK + 1) => x ^ (ij.1 : ℕ) * y ^ (ij.2 : ℕ)) ∘ g) := by
    funext p
    by_cases h : p.1 = 0
    · simp [evaluationVector, sg, g, h]
    · simp [evaluationVector, sg, g, h, pow_add, mul_assoc]
  rw [heq]
  refine (logHeight_mul_le _ _).trans ?_
  have h1 : logHeight sg ≤ 0 := logHeight_signVector_nonpos sg (fun p => by
    by_cases h : p.1 = 0 <;> simp [sg, h])
  have h2 := (logHeight_comp_le g _).trans (log_height_box_monomials_le x y k (n + scaleK))
  linarith

theorem log_factorial_le_sq3 (N : ℕ) : Real.log (N.factorial : ℝ) ≤ (N : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
  have h2 := Real.log_le_log (by exact_mod_cast Nat.factorial_pos N) h1
  rw [Real.log_pow] at h2
  have h3 : Real.log (N : ℝ) ≤ N := (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
  nlinarith

end C.sourceSiegel

theorem generic_curve_height_upper_bound {L : Type} [Field L] [NumberField L] {m M : ℕ} {U : ℝ} {SampleDomain : L[X][X]}
    (hMeas3 : IsAdmissibleCurve m SampleDomain) (hU : (Module.finrank ℚ L : ℝ) ≤ U)
    (pulledZeroSet : Finset (L × L)) (hDataZ : ∀ z ∈ pulledZeroSet, z ∈ zeroLocus3 SampleDomain)
    (hh : ∀ z ∈ pulledZeroSet, logHeight₁ z.1 ≤ 2 * U ∧ logHeight₁ z.2 ≤ 2 * U)
    (hcard : 3 * m ^ 3 * M < pulledZeroSet.card) :
    ∃ ExponentVector : Finset (L × L), ExponentVector.card ≤ 3 * m ^ 3 * M ∧ ∀ z ∈ zeroLocus3 SampleDomain, z ∉ ExponentVector →
      (yDegree SampleDomain : ℝ) * ((M : ℝ) - 1) * logHeight₁ z.2 ≤
        (degreeInX SampleDomain : ℝ) * M * logHeight₁ z.1 + 44 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 * U := by
  classical
  obtain ⟨hirr, hA7, ham, hb1, hSizeEq2⟩ := hMeas3
  have hPointProps : IsAdmissibleCurve m SampleDomain := ⟨hirr, hA7, ham, hb1, hSizeEq2⟩
  have hPointNe2 : SampleDomain ≠ 0 := hirr.ne_zero
  have hnNonneg : (0 : ℝ) < Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hU3 : 0 < U := lt_of_lt_of_le hnNonneg hU
  by_cases hM : M ≤ 1
  · refine ⟨∅, by simp, fun z _ _ => ?_⟩
    have hx := zero_le_logHeight₁ z.1
    have hy := zero_le_logHeight₁ z.2
    have hMr : (M : ℝ) ≤ 1 := by exact_mod_cast hM
    have hb : (0 : ℝ) ≤ yDegree SampleDomain := Nat.cast_nonneg _
    have h2 : 0 ≤ (degreeInX SampleDomain : ℝ) * M * logHeight₁ z.1 := by positivity
    have h3 : (0 : ℝ) ≤ 44 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 * U := by positivity
    nlinarith [mul_nonneg hb hy]
  have hM2 : 2 ≤ M := by omega
  obtain ⟨a, ha⟩ : ∃ a, degreeInX SampleDomain = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, yDegree SampleDomain = b := ⟨_, rfl⟩
  rw [ha] at hA7 ham
  rw [hb] at hb1 hSizeEq2
  obtain ⟨scaleK, rfl⟩ : ∃ scaleK, b = scaleK + 1 := ⟨b - 1, by omega⟩
  rw [ha, hb]
  obtain ⟨k, hk⟩ : ∃ k, k = a * M := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = (scaleK + 1) * M := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := le_trans hA7 ham
  have hkm2 : k ≤ m * M := by rw [hk]; exact Nat.mul_le_mul_right M ham
  have hnm : n ≤ m * M := by rw [hn]; exact Nat.mul_le_mul_right M hSizeEq2
  have hak : a ≤ k := by rw [hk]; exact Nat.le_mul_of_pos_right a (by omega)
  have hOneLe12 : scaleK + 1 ≤ n := by rw [hn]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hmM : m ≤ m * M := Nat.le_mul_of_pos_right m (by omega)
  let hOrderAux := C.sourceSiegel.yPowerCombination (L := L) k scaleK n
  have hEvalZero : ∀ c, SampleDomain ∣ hOrderAux c → ∀ z ∈ zeroLocus3 SampleDomain, evalEval z.1 z.2 (hOrderAux c) = 0 := by
    intro c hd z hz
    obtain ⟨r, hr⟩ := hd
    rw [hr, evalEval_mul, show evalEval z.1 z.2 SampleDomain = 0 from hz, zero_mul]
  have hW : (k + 1) * (n + scaleK + 1) - (k + 1 - degreeInX SampleDomain) * (n + scaleK + 1 - yDegree SampleDomain) <
      Module.finrank L (Fin 2 × (Fin (k + 1) × Fin (scaleK + 1)) → L) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ha, hb]
    have e1 : n + scaleK + 1 - (scaleK + 1) = n := by omega
    rw [e1]
    obtain ⟨d, hd⟩ : ∃ d, k + 1 = d + a := ⟨k + 1 - a, by omega⟩
    rw [hd, Nat.add_sub_cancel]
    have e2 : (d + a) * (n + scaleK + 1) = d * n + (a * n + (d + a) * (scaleK + 1)) := by ring
    rw [e2, Nat.add_sub_cancel_left]
    have e3 : a * n = k * (scaleK + 1) := by rw [hn, hk]; ring
    have hEstimate12 : (d + a) * (scaleK + 1) = k * (scaleK + 1) + (scaleK + 1) := by rw [← hd]; ring
    rw [e3, hEstimate12]
    generalize k * (scaleK + 1) = P
    omega
  obtain ⟨c0, hc0, hc0Spec⟩ := exists_ne_zero_dvd_of_finrank_lt2 hPointNe2 (p := k) (q := n + scaleK) (by rw [ha]; exact hak)
    (by rw [hb]; omega) hOrderAux (C.sourceSiegel.yPowerCombination_mem_box k scaleK n) hW
  let R : pulledZeroSet → (Fin 2 × (Fin (k + 1) × Fin (scaleK + 1)) → L) :=
    fun z => C.sourceSiegel.evaluationVector z.1.1 z.1.2 k scaleK n
  let J : ℝ := 2 * U * ((k : ℝ) + ((n + scaleK : ℕ) : ℝ))
  have hJDef2 : J = 2 * U * ((k : ℝ) + ((n + scaleK : ℕ) : ℝ)) := rfl
  have hIndexJ : 0 ≤ J := by positivity
  have hR : ∀ z, logHeight (R z) ≤ J := by
    intro z
    obtain ⟨h1, h2⟩ := hh z.1 z.2
    have h0 := C.sourceSiegel.logHeight_evaluationVector_le z.1.1 z.1.2 k scaleK n
    have hkReal : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hZeroAux2 : (0 : ℝ) ≤ ((n + scaleK : ℕ) : ℝ) := Nat.cast_nonneg _
    have e1 := mul_le_mul_of_nonneg_left h1 hkReal
    have e2 := mul_le_mul_of_nonneg_left h2 hZeroAux2
    show logHeight (C.sourceSiegel.evaluationVector z.1.1 z.1.2 k scaleK n) ≤ 2 * U * ((k : ℝ) + ((n + scaleK : ℕ) : ℝ))
    nlinarith
  obtain ⟨c, hc, hHeightBound, hch⟩ := exists_small_height_kernel_vector R J hIndexJ hR ⟨c0, hc0, fun z => by
    show C.sourceSiegel.evaluationVector z.1.1 z.1.2 k scaleK n ⬝ᵥ c0 = 0
    rw [C.sourceSiegel.evaluationVector_dotProduct]
    exact hEvalZero c0 hc0Spec z.1 (hDataZ z.1 z.2)⟩
  have hCount : m ^ 2 * (k + (n + scaleK)) ≤ 3 * m ^ 3 * M := by
    have h1 : k + (n + scaleK) ≤ 3 * (m * M) := by linarith
    calc m ^ 2 * (k + (n + scaleK)) ≤ m ^ 2 * (3 * (m * M)) := Nat.mul_le_mul_left _ h1
      _ = 3 * m ^ 3 * M := by ring
  have hdvd : SampleDomain ∣ hOrderAux c := by
    by_contra hnd
    have h1 := card_common_zeros_le_of_not_dvd hPointProps (C.sourceSiegel.yPowerCombination_mem_box k scaleK n c) hnd pulledZeroSet (fun z hz => ⟨hDataZ z hz, by
      show evalEval z.1 z.2 (hOrderAux c) = 0
      rw [← C.sourceSiegel.evaluationVector_dotProduct]
      exact hHeightBound ⟨z, hz⟩⟩)
    exact absurd (h1.trans hCount) (not_le.mpr hcard)
  have hUpper : ∀ G ∈ box k scaleK, SampleDomain ∣ G → G = 0 := by
    intro G hG hd
    by_contra hGNonneg
    obtain ⟨r, rfl⟩ := hd
    have hr : r ≠ 0 := right_ne_zero_of_mul hGNonneg
    have h1 := hG.2
    rw [TwoEmbeddingInterpolation.C.yDegree_mul hPointNe2 hr, hb] at h1
    omega
  set hMulBound6 := C.sourceSiegel.ofBoxCoeffs k scaleK (fun ij => c (1, ij)) with hP1Def
  set P0 := C.sourceSiegel.ofBoxCoeffs k scaleK (fun ij => c (0, ij)) with hP0Def
  have hPolyEq2 : hOrderAux c = hMulBound6 * (X : L[X][X]) ^ n - P0 := C.sourceSiegel.yPowerCombination_apply k scaleK n c
  have hP1 : hMulBound6 ≠ 0 := by
    intro h0
    have hdNonneg : SampleDomain ∣ P0 := by
      have h1 : hOrderAux c = -P0 := by rw [hPolyEq2, h0, zero_mul, zero_sub]
      rw [h1] at hdvd
      exact dvd_neg.mp hdvd
    have hZero := C.sourceSiegel.coeffPoly_eq_zero_imp (hUpper P0 (C.sourceSiegel.coeffPoly_mem_box k scaleK _) hdNonneg)
    have hLt := C.sourceSiegel.coeffPoly_eq_zero_imp h0
    apply hc
    funext p
    obtain ⟨r, ij⟩ := p
    fin_cases r
    · exact congrFun hZero ij
    · exact congrFun hLt ij
  have hNotDvd2 : ¬ SampleDomain ∣ hMulBound6 := fun hd => hP1 (hUpper hMulBound6 (C.sourceSiegel.coeffPoly_mem_box k scaleK _) hd)
  have hSmallSumBound : m ^ 2 * (k + scaleK) ≤ 3 * m ^ 3 * M :=
    (Nat.mul_le_mul_left _ (by omega)).trans hCount
  have hfin : {z : L × L | z ∈ zeroLocus3 SampleDomain ∧ z ∈ zeroLocus3 hMulBound6}.Finite := by
    by_contra hinf
    obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (m ^ 2 * (k + scaleK) + 1)
    have h1 := card_common_zeros_le_of_not_dvd hPointProps (C.sourceSiegel.coeffPoly_mem_box k scaleK _) hNotDvd2 t
      (fun z hz => ht (Finset.mem_coe.mpr hz))
    rw [htc] at h1
    exact Nat.not_succ_le_self _ h1
  refine ⟨hfin.toFinset, ?_, fun z hz hNormLe6 => ?_⟩
  · exact (card_common_zeros_le_of_not_dvd hPointProps (C.sourceSiegel.coeffPoly_mem_box k scaleK _) hNotDvd2 hfin.toFinset
      (fun z hz => (Set.Finite.mem_toFinset hfin).mp hz)).trans hSmallSumBound
  have hLeadNe : evalEval z.1 z.2 hMulBound6 ≠ 0 := by
    intro h0
    exact hNormLe6 ((Set.Finite.mem_toFinset hfin).mpr ⟨hz, h0⟩)
  have hRootEval4 := hEvalZero c hdvd z hz
  rw [hPolyEq2, evalEval_sub, evalEval_mul, evalEval_pow, evalEval_X, sub_eq_zero] at hRootEval4
  have hyAux3 : z.2 ^ n = evalEval z.1 z.2 P0 / evalEval z.1 z.2 hMulBound6 := by
    rw [eq_div_iff hLeadNe, mul_comm, hRootEval4]
  have hMainBound : (n : ℝ) * logHeight₁ z.2 ≤ (Module.finrank ℚ L : ℝ) *
      Real.log (((k + 1) * (scaleK + 1) : ℕ) : ℝ) + logHeight c +
        ((k : ℝ) * logHeight₁ z.1 + (scaleK : ℝ) * logHeight₁ z.2) := by
    rw [← logHeight₁_pow, hyAux3, logHeight₁_div_eq_logHeight]
    have thetaLevel : ![evalEval z.1 z.2 P0, evalEval z.1 z.2 hMulBound6] = fun r : Fin 2 =>
        ∑ ij : Fin (k + 1) × Fin (scaleK + 1), c (r, ij) * (z.1 ^ (ij.1 : ℕ) * z.2 ^ (ij.2 : ℕ)) := by
      funext r
      fin_cases r
      · simp [P0, C.sourceSiegel.evalEval_coeffPoly]
      · simp [hMulBound6, C.sourceSiegel.evalEval_coeffPoly]
    rw [thetaLevel]
    have h1 := logHeight_linearMap_apply_le c
      (fun ij : Fin (k + 1) × Fin (scaleK + 1) => z.1 ^ (ij.1 : ℕ) * z.2 ^ (ij.2 : ℕ))
    have h2 := C.sourceSiegel.log_height_box_monomials_le z.1 z.2 k scaleK
    rw [NumberField.totalWeight_eq_finrank, Nat.card_eq_fintype_card, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin] at h1
    linarith
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin] at hch
  have hxNonneg := zero_le_logHeight₁ z.1
  have hHeightNonneg11 := zero_le_logHeight₁ z.2
  have hNuPow2 : 2 * ((k + 1) * (scaleK + 1)) ≤ 3 * m ^ 2 * M := by
    have h1 : (k + 1) * (scaleK + 1) ≤ (m * M + 1) * m := Nat.mul_le_mul (by omega) hSizeEq2
    nlinarith [Nat.mul_le_mul_left (m ^ 2) hM2, Nat.mul_le_mul_left m hm1]
  have hMPowLe2 : m ^ 2 * M ≤ m ^ 4 * M ^ 2 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right hm1 (by norm_num)) (Nat.le_self_pow (by norm_num) M)
  have hLinearBound : 2 * ((k + 1) * (scaleK + 1)) ≤ 3 * m ^ 4 * M ^ 2 := by nlinarith
  have hSqBound7 : (2 * ((k + 1) * (scaleK + 1))) ^ 2 ≤ 9 * m ^ 4 * M ^ 2 := by
    calc (2 * ((k + 1) * (scaleK + 1))) ^ 2 ≤ (3 * m ^ 2 * M) ^ 2 := Nat.pow_le_pow_left hNuPow2 2
      _ = 9 * m ^ 4 * M ^ 2 := by ring
  have hTotalBound3 : 2 * ((k + 1) * (scaleK + 1)) * (k + (n + scaleK)) ≤ 9 * m ^ 4 * M ^ 2 := by
    have h1 : k + (n + scaleK) ≤ 3 * (m * M) := by linarith
    have hThreeLtFour : m ^ 3 ≤ m ^ 4 := Nat.pow_le_pow_right hm1 (by norm_num)
    calc 2 * ((k + 1) * (scaleK + 1)) * (k + (n + scaleK)) ≤ (3 * m ^ 2 * M) * (3 * (m * M)) :=
          Nat.mul_le_mul hNuPow2 h1
      _ = 9 * m ^ 3 * M ^ 2 := by ring
      _ ≤ 9 * m ^ 4 * M ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 hThreeLtFour)
  have hCastBound2 : ((2 * ((k + 1) * (scaleK + 1)) : ℕ) : ℝ) ≤ 3 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 := by
    exact_mod_cast hLinearBound
  have hCastSqBound : ((2 * ((k + 1) * (scaleK + 1)) : ℕ) : ℝ) ^ 2 ≤ 9 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 := by
    exact_mod_cast hSqBound7
  have hMulBound17 : ((2 * ((k + 1) * (scaleK + 1)) : ℕ) : ℝ) * ((k : ℝ) + ((n + scaleK : ℕ) : ℝ)) ≤
      9 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 := by
    exact_mod_cast hTotalBound3
  have hLogBound2 : Real.log (((k + 1) * (scaleK + 1) : ℕ) : ℝ) ≤ ((2 * ((k + 1) * (scaleK + 1)) : ℕ) : ℝ) := by
    have hp : (0 : ℝ) < (((k + 1) * (scaleK + 1) : ℕ) : ℝ) := by positivity
    have h1 := Real.log_le_sub_one_of_pos hp
    have h2 : (((k + 1) * (scaleK + 1) : ℕ) : ℝ) ≤ ((2 * ((k + 1) * (scaleK + 1)) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (k + 1) * (scaleK + 1) ≤ 2 * ((k + 1) * (scaleK + 1)))
    linarith
  have hLogNonneg46 : 0 ≤ Real.log (((k + 1) * (scaleK + 1) : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hLogTwo := C.sourceSiegel.log_factorial_le_sq3 (2 * ((k + 1) * (scaleK + 1)))
  have hLogTwoLt : 0 ≤ Real.log (((2 * ((k + 1) * (scaleK + 1))).factorial : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
  have p1 : (Module.finrank ℚ L : ℝ) * Real.log (((k + 1) * (scaleK + 1) : ℕ) : ℝ) ≤
      U * ((2 * ((k + 1) * (scaleK + 1)) : ℕ) : ℝ) := mul_le_mul hU hLogBound2 hLogNonneg46 hU3.le
  have p2 : (Module.finrank ℚ L : ℝ) * Real.log (((2 * ((k + 1) * (scaleK + 1))).factorial : ℕ) : ℝ) ≤
      U * ((2 * ((k + 1) * (scaleK + 1)) : ℕ) : ℝ) ^ 2 := mul_le_mul hU hLogTwo hLogTwoLt hU3.le
  have hStep16 : ((2 * ((k + 1) * (scaleK + 1)) : ℕ) : ℝ) * J ≤ 18 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 * U := by
    rw [hJDef2]
    have := mul_le_mul_of_nonneg_left hMulBound17 hU3.le
    linarith
  have hSucc := mul_le_mul_of_nonneg_left hCastBound2 hU3.le
  have hAux12 := mul_le_mul_of_nonneg_left hCastSqBound hU3.le
  have hpos : (0 : ℝ) ≤ (m : ℝ) ^ 4 * (M : ℝ) ^ 2 * U := by positivity
  have unmatchedRankBits : (n : ℝ) = ((scaleK : ℝ) + 1) * M := by rw [hn]; push_cast; ring
  have rk : (k : ℝ) = (a : ℝ) * M := by rw [hk]; push_cast; ring
  rw [unmatchedRankBits, rk] at hMainBound
  push_cast
  linarith

theorem generic_curve_height_upper_bound.swap {L : Type} [Field L] [NumberField L] {m M : ℕ} {U : ℝ} {SampleDomain : L[X][X]}
    (hMeas3 : IsAdmissibleCurve m SampleDomain) (hU : (Module.finrank ℚ L : ℝ) ≤ U)
    (pulledZeroSet : Finset (L × L)) (hDataZ : ∀ z ∈ pulledZeroSet, z ∈ zeroLocus3 SampleDomain)
    (hh : ∀ z ∈ pulledZeroSet, logHeight₁ z.1 ≤ 2 * U ∧ logHeight₁ z.2 ≤ 2 * U)
    (hcard : 3 * m ^ 3 * M < pulledZeroSet.card) :
    ∃ ExponentVector : Finset (L × L), ExponentVector.card ≤ 3 * m ^ 3 * M ∧ ∀ z ∈ zeroLocus3 SampleDomain, z ∉ ExponentVector →
      (degreeInX SampleDomain : ℝ) * ((M : ℝ) - 1) * logHeight₁ z.1 ≤
        (yDegree SampleDomain : ℝ) * M * logHeight₁ z.2 + 44 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 * U := by
  classical
  obtain ⟨ExponentVector, hExistsE, hImg⟩ := generic_curve_height_upper_bound (TwoEmbeddingInterpolation.C.isCurve_swap_iff.mpr hMeas3) hU (pulledZeroSet.image Prod.swap)
    (fun z hz => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      rw [TwoEmbeddingInterpolation.C.mem_zeroLocus_swap_iff, Prod.swap_swap]
      exact hDataZ w hw)
    (fun z hz => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨(hh w hw).2, (hh w hw).1⟩)
    (by rw [Finset.card_image_of_injective _ Prod.swap_injective]; exact hcard)
  refine ⟨ExponentVector.image Prod.swap, Finset.card_image_le.trans hExistsE, fun z hz hNormLe6 => ?_⟩
  have h1 := hImg z.swap (by rw [TwoEmbeddingInterpolation.C.mem_zeroLocus_swap_iff, Prod.swap_swap]; exact hz)
    (fun h => hNormLe6 (Finset.mem_image.mpr ⟨z.swap, h, Prod.swap_swap z⟩))
  rw [TwoEmbeddingInterpolation.C.yDegree_swap, TwoEmbeddingInterpolation.C.xDegree_swap] at h1
  simpa using h1

end TwoEmbeddingInterpolation
