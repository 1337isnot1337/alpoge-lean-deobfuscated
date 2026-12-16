/- Reading edition
Expands determinants of integer combinations of rational vectors and applies the rational
product formula to study the lattice they generate.
-/

import P.Vojta.R.RationalMinorBoundsAndColoredPairs
import P.ExplicitBounds.R.RationalProductFormulaProof

section

noncomputable section
open Matrix

namespace ArithBounds.CountingFieldsBounds2
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.ArithmeticRigidity
namespace RationalLatticeMinorEstimate

variable {s : ℕ} {Φ : Type} [Fintype Φ]

theorem abs_value_some_eq_padic_norm (q : Nat.Primes) (r : ℚ) : RationalHeights.ratPlaceAbs (some q) r = (padicNorm (q : ℕ) r :
    ℝ) := rfl

theorem int_vector_mem_basis_closure (z : Fin s → ℤ) :
    (fun a => (z a : ℚ)) ∈ AddSubgroup.closure (Set.range (Pi.basisFun ℚ (Fin s))) := by
  have h : (fun a => (z a : ℚ)) = ∑ a, z a • Pi.basisFun ℚ (Fin s) a := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h]
  exact AddSubgroup.sum_mem _ fun a _ => AddSubgroup.zsmul_mem _
      (AddSubgroup.subset_closure (Set.mem_range_self a)) _

theorem finite_support_and_product_formula {x : ℚ} (hx : x ≠ 0) :
    (Function.support fun q : Nat.Primes => Real.log (RationalHeights.ratPlaceAbs (some q) x)).Finite ∧
      ∑ᶠ q : Nat.Primes, Real.log (RationalHeights.ratPlaceAbs (some q) x) = - Real.log |(x : ℝ)| := by
  obtain ⟨hfin, hsum, -⟩ := RationalHeights.RationalPlaces.rational_places_facts_holds.2.2 x hx
  have hf : (Function.support
      fun q : Nat.Primes => Real.log (RationalHeights.ratPlaceAbs (some q) x)).Finite :=
    Set.Finite.preimage (Option.some_injective _).injOn hfin
  refine ⟨hf, ?_⟩
  rw [finsum_option (f := fun w => Real.log (RationalHeights.ratPlaceAbs w x)) hf] at hsum
  have h0 : RationalHeights.ratPlaceAbs none x = |(x : ℝ)| := rfl
  rw [h0] at hsum
  linarith

theorem det_int_combinations_eq_sum_minors [DecidableEq Φ] (ν : Φ → Fin s → ℚ) (P : Fin s → Φ → ℤ) :
    (Matrix.of fun a k => ∑ φ, (P k φ : ℚ) * ν φ a).det =
      ∑ I : Fin s → Φ, (∏ k, (P k (I k) : ℚ)) * selectedColumnDet ν I := by
  rw [← Matrix.det_transpose]
  have h : (Matrix.of fun a k => ∑ φ, (P k φ : ℚ) * ν φ a)ᵀ = fun k => ∑ φ, (P k φ : ℚ) • ν φ := by
    ext k a
    simp [Finset.sum_apply]
  rw [h]
  change (Matrix.detRowAlternating : (Fin s → ℚ) [⋀^Fin s]→ₗ[ℚ] ℚ).toMultilinearMap
    (fun k => ∑ φ, (P k φ : ℚ) • ν φ) = _
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  congr 1
  unfold selectedColumnDet
  rw [← Matrix.det_transpose]
  rfl

end ArithBounds.CountingFieldsBounds2.RationalLatticeMinorEstimate

namespace ArithBounds.CountingFieldsBounds2
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.ArithmeticRigidity
open ArithBounds.CountingFieldsBounds2.RationalLatticeMinorEstimate

theorem rational_lattice_minor_estimate : RationalLatticeMinorEstimate := by
  classical
  intro s Φ _ ν V h1 h2
  set M : Submodule ℤ (Fin s → ℚ) := Submodule.span ℤ (Set.range ν) with hM
  have hν : ∀ φ, ν φ ∈ M := fun φ => Submodule.subset_span ⟨φ, rfl⟩
  have hLattice : M.IsLattice ℚ := by
    refine ⟨Submodule.fg_span (Set.finite_range ν), eq_top_iff.2 fun x _ => ?_⟩
    rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun a _ => ?_
    have h : Pi.single a (x a) = x a • (Pi.single a (1 : ℚ) : Fin s → ℚ) := by
      ext i
      by_cases hi : i = a
      · subst hi; simp
      · simp [hi]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (h1 a))
  let basisZ := Module.Free.chooseBasis ℤ M
  let bQ := basisZ.extendOfIsLattice ℚ
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ M) = s := by
    have h := Module.finrank_eq_card_basis bQ
    simpa using h.symm
  let e := Fintype.equivFinOfCardEq hcard
  let b : Fin s → Fin s → ℚ := fun k => (basisZ (e.symm k) : Fin s → ℚ)
  have hb : ∀ k, b k ∈ M := fun k => (basisZ (e.symm k)).2
  have hBasisExpansion : ∀ m (hm : m ∈ M) a', ∑ k,
      ((basisZ.repr ⟨m, hm⟩ (e.symm k) : ℤ) : ℚ) * b k a' = m a' := by
    intro m hm a'
    have h := congrArg (fun y : M => (y : Fin s → ℚ) a') (basisZ.sum_repr ⟨m, hm⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, zsmul_eq_mul] at h
    rw [← h]
    exact Equiv.sum_comp e.symm (fun i => ((basisZ.repr ⟨m, hm⟩ i : ℤ) : ℚ) * (basisZ i : Fin s → ℚ) a')
  let c : Fin s → Fin s → ℤ := fun a k => basisZ.repr ⟨Pi.single a 1, h1 a⟩ (e.symm k)
  let r : Φ → Fin s → ℤ := fun φ k => basisZ.repr ⟨ν φ, hν φ⟩ (e.symm k)
  choose P hP using fun k => (Submodule.mem_span_range_iff_exists_fun ℤ).1 (hb k)
  let basisMatrix : Matrix (Fin s) (Fin s) ℚ := Matrix.of fun a k => b k a
  let coeffMatrix : Matrix (Fin s) (Fin s) ℚ := Matrix.of fun a k => (c a k : ℚ)
  have hMulTransposeEqOne : coeffMatrix * basisMatrixᵀ = 1 := by
    ext a a'
    have h := hBasisExpansion _ (h1 a) a'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, basisMatrix, coeffMatrix, c,
        Matrix.one_apply]
    rw [h, Pi.single_apply]
    by_cases ha : a = a'
    · subst ha; simp
    · simp [ha, Ne.symm ha]
  have hBc : basisMatrixᵀ * coeffMatrix = 1 := mul_eq_one_comm.1 hMulTransposeEqOne
  have hentry : ∀ k j, ∑ a, b k a * (c a j : ℚ) = if k = j then 1 else 0 := by
    intro k j
    have h := congrFun (congrFun hBc k) j
    simpa [Matrix.mul_apply, Matrix.one_apply, basisMatrix, coeffMatrix] using h
  have hDetMulEqOne : coeffMatrix.det * basisMatrix.det = 1 := by
    have h := congrArg Matrix.det hMulTransposeEqOne
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  set x := basisMatrix.det with hx
  have hx0 : x ≠ 0 := fun h => by rw [h, mul_zero] at hDetMulEqOne; exact zero_ne_one hDetMulEqOne
  have hgen : ∀ j φ, (fun a => (c a j : ℚ)) ⬝ᵥ ν φ = r φ j := by
    intro j φ
    have hNuExpansion : ∀ a, ∑ k, (r φ k : ℚ) * b k a = ν φ a := hBasisExpansion _ (hν φ)
    calc (fun a => (c a j : ℚ)) ⬝ᵥ ν φ = ∑ a, (c a j : ℚ) * ∑ k, (r φ k : ℚ) * b k a := by
          simp only [dotProduct, hNuExpansion]
      _ = ∑ k, (r φ k : ℚ) * ∑ a, b k a * (c a j : ℚ) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring
      _ = r φ j := by simp [hentry]
  have hli : LinearIndependent ℚ fun j => coeffMatrixᵀ j :=
    Matrix.linearIndependent_rows_of_det_ne_zero
        (by rw [Matrix.det_transpose]; exact left_ne_zero_of_mul_eq_one hDetMulEqOne)
  let b₁ := Module.Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have hb₁ : ∀ j, b₁ j = fun a => (c a j : ℚ) := fun j => by
    simp only [b₁, Module.Basis.coe_mk]
    rfl
  let L₁ := AddSubgroup.closure (Set.range b₁)
  let L₂ := AddSubgroup.closure (Set.range (Pi.basisFun ℚ (Fin s)))
  have hL₁ : ∀ y ∈ L₁, ∀ φ, ∃ t : ℤ, y ⬝ᵥ ν φ = t := by
    intro y hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      intro φ
      exact ⟨r φ j, by rw [hb₁, hgen]⟩
    | zero => exact fun φ => ⟨0, by simp⟩
    | add y z _ _ hy hz =>
      intro φ
      obtain ⟨t, ht⟩ := hy φ
      obtain ⟨u, hu⟩ := hz φ
      exact ⟨t + u, by rw [add_dotProduct, ht, hu]; push_cast; ring⟩
    | neg y _ hy =>
      intro φ
      obtain ⟨t, ht⟩ := hy φ
      exact ⟨-t, by rw [neg_dotProduct, ht]; push_cast; ring⟩
  have H : L₁ ≤ L₂ := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    rw [hb₁]
    exact int_vector_mem_basis_closure fun a => c a j
  have hidx := AddSubgroup.relIndex_eq_abs_det L₁ L₂ H b₁ (Pi.basisFun ℚ (Fin s)) rfl rfl
  have hdb : (Pi.basisFun ℚ (Fin s)).det b₁ = coeffMatrix.det := by
    rw [Pi.basisFun_det_apply, ← Matrix.det_transpose coeffMatrix]
    congr 1
    ext j a
    simp [hb₁, coeffMatrix]
  rw [hdb, eq_inv_of_mul_eq_one_left hDetMulEqOne] at hidx
  have hR : ((L₁.relIndex L₂ : ℕ) : ℝ) = |(x : ℝ)|⁻¹ := by
    have h := congrArg (fun t : ℚ => (t : ℝ)) hidx
    push_cast at h
    rw [h, abs_inv]
  have hRelIndexNeZero : L₁.relIndex L₂ ≠ 0 := by
    intro h
    rw [h] at hR
    simp at hR
    exact hx0 (abs_eq_zero.1 (by exact_mod_cast hR.symm))
  let ι₂ : (Fin s → ℤ) → L₂ := fun y => ⟨fun a => (y a : ℚ), int_vector_mem_basis_closure y⟩
  let Q := L₂ ⧸ L₁.addSubgroupOf L₂
  have : Finite Q := Nat.finite_of_card_ne_zero hRelIndexNeZero
  refine ⟨Nat.card Q, fun y => Finite.equivFin Q (QuotientAddGroup.mk (ι₂ y)), ?_, ?_⟩
  · show ((L₁.relIndex L₂ : ℕ) : ℝ) ≤ Real.exp V
    rw [← Real.log_le_iff_le_exp (Nat.cast_pos.2 (Nat.pos_of_ne_zero hRelIndexNeZero)), hR, Real.log_inv,
      ← (finite_support_and_product_formula hx0).2]
    have hSumExpansion : x = ∑ I : Fin s → Φ, (∏ k, (P k (I k) : ℚ)) * selectedColumnDet ν I := by
      rw [hx, ← det_int_combinations_eq_sum_minors ν P]
      congr 1
      ext a k
      show b k a = _
      rw [← hP k]
      simp [Finset.sum_apply]
    let S := Finset.univ.filter fun I : Fin s → Φ => selectedColumnDet ν I ≠ 0
    have hS : S.Nonempty := by
      by_contra hNonzero
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hNonzero
      apply hx0
      rw [hSumExpansion]
      exact Finset.sum_eq_zero fun I _ => by rw [not_not.1 (hNonzero (Finset.mem_univ I)), mul_zero]
    choose map_u_eq_swapped_level hFilterMem hFilter2 using fun q : Nat.Primes => S.exists_max_image
        (fun I => padicNorm (q : ℕ) (selectedColumnDet ν I)) hS
    have hNeZero5 : ∀ q, selectedColumnDet ν (map_u_eq_swapped_level q) ≠ 0 := fun q => (Finset.mem_filter.1 (hFilterMem q)).2
    have hPrimeLogLe : ∀ q : Nat.Primes,
        Real.log (RationalHeights.ratPlaceAbs (some q) x) ≤ Real.log (RationalHeights.ratPlaceAbs (some q) (selectedColumnDet ν
            (map_u_eq_swapped_level q))) := by
      intro q
      have := Fact.mk q.2
      rw [abs_value_some_eq_padic_norm, abs_value_some_eq_padic_norm]
      have hle : padicNorm (q : ℕ) x ≤ padicNorm (q : ℕ) (selectedColumnDet ν (map_u_eq_swapped_level q)) := by
        rw [hSumExpansion]
        refine padicNorm.sum_le' (fun I _ => ?_) (padicNorm.nonneg _)
        rw [padicNorm.mul]
        have ha : padicNorm (q : ℕ) (∏ k, (P k (I k) : ℚ)) ≤ 1 := by
          rw [← Int.cast_prod]
          exact padicNorm.of_int _
        have hb' : padicNorm (q : ℕ) (selectedColumnDet ν I) ≤ padicNorm (q : ℕ) (selectedColumnDet ν (map_u_eq_swapped_level q)) := by
          by_cases hI : selectedColumnDet ν I = 0
          · rw [hI, padicNorm.zero]
            exact padicNorm.nonneg _
          · exact hFilter2 q I (Finset.mem_filter.2 ⟨Finset.mem_univ _, hI⟩)
        calc _ ≤ 1 * padicNorm (q : ℕ) (selectedColumnDet ν (map_u_eq_swapped_level q)) :=
              mul_le_mul ha hb' (padicNorm.nonneg _) zero_le_one
          _ = _ := one_mul _
      have hpos : 0 < padicNorm (q : ℕ) x :=
        lt_of_le_of_ne (padicNorm.nonneg _) fun h => hx0
            (padicNorm.zero_of_padicNorm_eq_zero h.symm)
      exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)
    have hPrimeLogSupport : (Function.support fun q : Nat.Primes => Real.log
        (RationalHeights.ratPlaceAbs (some q) (selectedColumnDet ν (map_u_eq_swapped_level q)))).Finite := by
      refine (S.finite_toSet.biUnion fun I hI
          => (finite_support_and_product_formula (Finset.mem_filter.1 hI).2).1).subset ?_
      intro q hq
      exact Set.mem_iUnion₂.2 ⟨map_u_eq_swapped_level q, hFilterMem q, hq⟩
    calc _ ≤ ∑ᶠ q : Nat.Primes, Real.log (RationalHeights.ratPlaceAbs (some q) (selectedColumnDet ν (map_u_eq_swapped_level q))) :=
          finsum_le_finsum (finite_support_and_product_formula hx0).1 hPrimeLogSupport hPrimeLogLe
      _ ≤ V := h2 map_u_eq_swapped_level hNeZero5
  · intro y y' hIndexEq φ
    have hq := (Finite.equivFin Q).injective hIndexEq
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hq
    obtain ⟨t, ht⟩ := hL₁ _ hq φ
    have key : ((-(ι₂ y) + ι₂ y' : L₂) : Fin s → ℚ) = -fun a => ((y a - y' a : ℤ) : ℚ) := by
      ext a
      simp [ι₂]
      ring
    rw [key, neg_dotProduct] at ht
    exact ⟨-t, by rw [← neg_neg ((fun a => ((y a - y' a : ℤ) : ℚ)) ⬝ᵥ ν φ), ht]; push_cast; ring⟩

end ArithBounds.CountingFieldsBounds2
