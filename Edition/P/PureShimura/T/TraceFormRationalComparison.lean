/- Reading edition
Proves that the trace form of a faithful matrix representation of a Killing Lie algebra
equals the Killing form twisted by an endomorphism with positive rational determinant,
using sl2 weights and base change.
-/

import Mathlib
import P.PureShimura.L.LieTheoreticInputStatements

set_option autoImplicit false

namespace PureShimura2.BinaryPolynomial2
open LieModule LieAlgebra Module LieAlgebra.IsKilling
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra


theorem sl2_eigenvalue_isInt {K L M : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M]
    {h e f : L} (t : IsSl2Triple h e f) {μ : K} {v : M} (hWitness : v ≠ 0) (hμ : ⁅h, v⁆ = μ • v) :
    ∃ z : ℤ, μ = z := by
  set φ : ℕ → M := fun k => (toEnd K L M e ^ k) v with hφ
  have hLiePhi : ∀ k : ℕ, ⁅h, φ k⁆ = (μ + 2 * k) • φ k := by
    intro k
    induction k with
    | zero => simpa [hφ] using hμ
    | succ k ih =>
      have e1 : φ (k + 1) = ⁅e, φ k⁆ := by
        simp only [hφ, pow_succ', Module.End.mul_apply, LieModule.toEnd_apply_apply]
      rw [e1, leibniz_lie h e, t.lie_h_e_smul K, ih, smul_lie, lie_smul, ← add_smul]
      congr 1; push_cast; ring
  have hfin : ∃ k, φ k = 0 := by
    by_contra! contra
    have hs : (Set.range fun (n : ℕ) ↦ μ + 2 * (n : K)).Infinite := by
      rw [Set.infinite_range_iff (fun n m hnm ↦ by simpa using hnm)]; infer_instance
    exact hs ((toEnd K L M h).eigenvectors_linearIndependent
      {μ + 2 * (n : K) | n : ℕ}
      (fun ⟨s, hs⟩ ↦ φ (Classical.choose hs))
      (fun ⟨r, hr⟩ ↦ by simp [hLiePhi, Classical.choose_spec hr, contra,
        Module.End.hasEigenvector_iff])).finite
  obtain ⟨n, hn₁, hn₂⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun k => φ k = 0)
    (by simpa [hφ] using hWitness) hfin
  have P : t.HasPrimitiveVectorWith (φ n) (μ + 2 * n) :=
    { ne_zero := hn₁
      lie_h := hLiePhi n
      lie_e := by
        have e1 : φ (n + 1) = ⁅e, φ n⁆ := by
          simp only [hφ, pow_succ', Module.End.mul_apply, LieModule.toEnd_apply_apply]
        rw [← e1]; exact hn₂ }
  obtain ⟨N, hN⟩ := P.exists_nat
  exact ⟨(N : ℤ) - 2 * n, by push_cast; linear_combination hN⟩

theorem traceForm_sl2_pos_nat {K L M : Type} [Field K] [IsAlgClosed K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] [AddCommGroup M] [Module K M] [LieRingModule L M]
    [LieModule K L M] [FiniteDimensional K M] (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
    {h e f : L} (t : IsSl2Triple h e f) (hH : h ∈ H) (he : toEnd K L M e ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ traceForm K L M h h = N := by
  have : LieRing.IsNilpotent H := LieSubalgebra.IsCartanSubalgebra.nilpotent
  set h' : H := ⟨h, hH⟩ with hh'
  have hint : ∀ χ : Weight K H M, ∃ n : ℕ, χ h' * χ h' = n := by
    intro χ
    obtain ⟨v, hvNeZero, hWitness⟩ := exists_forall_lie_eq_smul K H M χ
    have hv' : ⁅h, v⁆ = χ h' • v := hWitness h'
    obtain ⟨z, hz⟩ := sl2_eigenvalue_isInt t hvNeZero hv'
    refine ⟨z.natAbs ^ 2, ?_⟩
    have hNatAbsSqCast : ((z.natAbs ^ 2 : ℕ) : ℤ) = z * z := by
      push_cast; rw [sq_abs, sq]
    rw [hz, ← Int.cast_mul, ← hNatAbsSqCast, Int.cast_natCast]
  choose n hn using hint
  have hTraceEq8 : traceForm K L M h h = traceForm K H M h' h' := rfl
  have hsum : traceForm K L M h h = ((∑ χ : Weight K H M, finrank K (genWeightSpace M χ) * n χ : ℕ) : K) := by
    rw [hTraceEq8, traceForm_eq_sum_finrank_nsmul_mul]
    push_cast
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [nsmul_eq_mul, hn χ]
  refine ⟨_, ?_, hsum⟩
  by_contra hN
  have hWeightedSumZero : (∑ χ : Weight K H M, finrank K (genWeightSpace M χ) * n χ) = 0 := by omega
  have hz : ∀ χ : Weight K H M, χ h' = 0 := by
    intro χ
    have h1 := (Finset.sum_eq_zero_iff.mp hWeightedSumZero) χ (Finset.mem_univ _)
    have : Nontrivial (genWeightSpace M χ) :=
      (LieSubmodule.nontrivial_iff_ne_bot K H M).mpr χ.genWeightSpace_ne_bot
    have hpos : 0 < finrank K (genWeightSpace M χ) := Module.finrank_pos
    have hMultiplicityZero : n χ = 0 := by
      rcases Nat.mul_eq_zero.mp h1 with h2 | h2
      · omega
      · exact h2
    have := hn χ
    rw [hMultiplicityZero, Nat.cast_zero, mul_self_eq_zero] at this
    exact this
  have hX : IsNilpotent (toEnd K L M h) := by
    refine Module.End.isNilpotent_iff_of_finite.mpr fun m ↦ ?_
    have hm : m ∈ ⨆ χ : LieModule.Weight K H M, genWeightSpace M χ := by
      simp [iSup_genWeightSpace_eq_top' K H M]
    induction hm using LieSubmodule.iSup_induction' with
    | zero => exact ⟨0, map_zero _⟩
    | mem χ₂ m₂ hm₂ =>
      obtain ⟨k, hk⟩ := (mem_genWeightSpace M (χ₂ : H → K) m₂).mp hm₂ h'
      refine ⟨k, ?_⟩
      rw [hz χ₂, zero_smul, sub_zero] at hk
      exact hk
    | add m₁ m₂ hm₁ hm₂ hmFirstSpec hG2Spec =>
      obtain ⟨n₁, hn₁⟩ := hmFirstSpec
      obtain ⟨n₂, hn₂⟩ := hG2Spec
      refine ⟨max n₁ n₂, ?_⟩
      rw [map_add, Module.End.pow_map_zero_of_le le_sup_left hn₁,
        Module.End.pow_map_zero_of_le le_sup_right hn₂, add_zero]
  obtain ⟨k, hk⟩ := LieAlgebra.ad_nilpotent_of_nilpotent (R := K) hX
  have hLieToEnd : ⁅toEnd K L M h, toEnd K L M e⁆ = (2 : K) • toEnd K L M e := by
    rw [← LieHom.map_lie, t.lie_h_e_smul K, map_smul]
  have hAdPowToEnd : ∀ j : ℕ, (LieAlgebra.ad K (Module.End K M) (toEnd K L M h) ^ j) (toEnd K L M e)
      = (2 : K) ^ j • toEnd K L M e := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, LieAlgebra.ad_apply, hLieToEnd, smul_smul,
        pow_succ]
  have := hAdPowToEnd k
  rw [hk, LinearMap.zero_apply, eq_comm, smul_eq_zero] at this
  rcases this with h2 | h2
  · exact (pow_ne_zero k (two_ne_zero : (2 : K) ≠ 0)) h2
  · exact he h2

theorem exists_rat_det_traceForm_comparison {K 𝔤 M : Type} [Field K] [IsAlgClosed K] [CharZero K] [LieRing 𝔤]
    [LieAlgebra K 𝔤] [FiniteDimensional K 𝔤] [LieAlgebra.IsKilling K 𝔤] [AddCommGroup M]
    [Module K M] [LieRingModule 𝔤 M] [LieModule K 𝔤 M] [FiniteDimensional K M]
    (hM : ∀ x : 𝔤, toEnd K 𝔤 M x = 0 → x = 0) (s : Module.End K 𝔤)
    (hs : ∀ x y, traceForm K 𝔤 M x y = killingForm K 𝔤 (s x) y) :
    ∃ q : ℚ, 0 < q ∧ LinearMap.det s = q := by
  have hnd := LieAlgebra.IsKilling.killingForm_nondegenerate K 𝔤
  have hc : ∀ x y : 𝔤, s ⁅x, y⁆ = ⁅s x, y⁆ := by
    intro x y
    have : ∀ z, killingForm K 𝔤 (s ⁅x, y⁆ - ⁅s x, y⁆) z = 0 := by
      intro z
      rw [map_sub, LinearMap.sub_apply, ← hs, traceForm_apply_lie_apply, hs,
        traceForm_apply_lie_apply K 𝔤 𝔤 (s x) y z, sub_self]
    exact sub_eq_zero.mp (hnd.1 _ this)
  have hc' : ∀ x y : 𝔤, s ⁅x, y⁆ = ⁅x, s y⁆ := by
    intro x y
    rw [← lie_skew x y, map_neg, hc, lie_skew]
  have hadj : ∀ x : 𝔤, toEnd K 𝔤 𝔤 x = 0 → x = 0 := by
    intro x hx
    refine hnd.1 _ fun z => ?_
    rw [traceForm_apply_apply, hx, LinearMap.zero_comp, map_zero]
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨x0, hx0⟩ := LieAlgebra.exists_isCartanSubalgebra_engel K 𝔤
  set H := LieSubalgebra.engel K x0 with hHDef
  have hPositiveRationalWitness : ∀ α : Weight K H 𝔤, α.IsNonZero → ∃ c : ℚ, 0 < c ∧
      (∀ w ∈ rootSpace H α, s w = (c : K) • w) ∧ s (coroot α : 𝔤) = (c : K) • (coroot α : 𝔤) := by
    intro α hα
    obtain ⟨h, e, f, t, he, hf⟩ := exists_isSl2Triple_of_weight_isNonZero hα
    have hEqCoroot : h = coroot α := t.h_eq_coroot hα he hf
    have hSEMemRootSpace : s e ∈ rootSpace H α := by
      rw [mem_genWeightSpace]
      intro x
      refine ⟨1, ?_⟩
      simp only [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        LieModule.toEnd_apply_apply]
      rw [LieSubalgebra.coe_bracket_of_module, ← hc', ← LieSubalgebra.coe_bracket_of_module,
        lie_eq_smul_of_mem_rootSpace he x, map_smul, sub_self]
    have he0 : e ≠ 0 := t.e_ne_zero
    have hfr := finrank_rootSpace_eq_one α hα
    have hRootENeZero : (⟨e, he⟩ : rootSpace H α) ≠ 0 := by
      intro h0; exact he0 (congrArg Subtype.val h0)
    have hRootSpaceSpannedByE := (finrank_eq_one_iff_of_nonzero' (⟨e, he⟩ : rootSpace H α) hRootENeZero).mp hfr
    obtain ⟨c, hc1⟩ := hRootSpaceSpannedByE ⟨s e, hSEMemRootSpace⟩
    have hSEEqSmul : s e = c • e := by
      have := congrArg Subtype.val hc1; simpa using this.symm
    have hEigen7 : ∀ w ∈ rootSpace H α, s w = c • w := by
      intro w hw
      obtain ⟨d, hd⟩ := hRootSpaceSpannedByE ⟨w, hw⟩
      have hw' : w = d • e := by
        have := congrArg Subtype.val hd; simpa using this.symm
      rw [hw', map_smul, hSEEqSmul, smul_comm]
    have hShEqSmul : s h = c • h := by rw [← t.lie_e_f, hc, hSEEqSmul, smul_lie]
    have hH : h ∈ H := by rw [hEqCoroot]; exact (coroot α).2
    obtain ⟨adjointIndex, hN1, hAdjointIndexSpec⟩ := traceForm_sl2_pos_nat (M := 𝔤) H t hH (fun h0 => he0 (hadj e h0))
    obtain ⟨N2, hN2, hModuleIndexSpec⟩ := traceForm_sl2_pos_nat (M := M) H t hH (fun h0 => he0 (hM e h0))
    have key : c * (adjointIndex : K) = N2 := by
      rw [← hAdjointIndexSpec, ← hModuleIndexSpec, hs, hShEqSmul, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hAdjointIndexCastNeZero : (adjointIndex : K) ≠ 0 := Nat.cast_ne_zero.mpr hN1.ne'
    have hCEqRatCast : c = (((N2 : ℚ) / adjointIndex : ℚ) : K) := by
      rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, eq_div_iff hAdjointIndexCastNeZero, key]
    refine ⟨(N2 : ℚ) / adjointIndex, by positivity, ?_, ?_⟩
    · intro w hw; rw [← hCEqRatCast]; exact hEigen7 w hw
    · rw [← hCEqRatCast, ← hEqCoroot]; exact hShEqSmul
  set P : Set 𝔤 := {v | ∃ q : ℚ, 0 < q ∧ s v = (q : K) • v} with hP
  have hTopLeSpanP : ⊤ ≤ Submodule.span K P := by
    have htop := LieSubmodule.iSup_toSubmodule_eq_top.mpr (iSup_genWeightSpace_eq_top' K H 𝔤)
    rw [← htop, iSup_le_iff]
    intro χ w hw
    by_cases hχ : χ.IsZero
    · have hChiEqZero : (χ : H → K) = 0 := hχ
      have hw0 : w ∈ rootSpace H (0 : H → K) := by rw [← hChiEqZero]; exact hw
      rw [rootSpace_zero_eq K 𝔤 H] at hw0
      have hwH : w ∈ H := hw0
      have hmem : (⟨w, hwH⟩ : H) ∈ Submodule.span K (Set.range (rootSystem H).coroot) := by
        rw [RootPairing.IsRootSystem.span_coroot_eq_top]; trivial
      have hCorootSpan : ∀ y : H, y ∈ Submodule.span K (Set.range (rootSystem H).coroot) →
          (y : 𝔤) ∈ Submodule.span K P := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨α, rfl⟩ := hx
          have hα : α.1.IsNonZero := (Finset.mem_filter.mp α.2).2
          obtain ⟨c, hc0, -, hCorootEq⟩ := hPositiveRationalWitness α.1 hα
          exact Submodule.subset_span ⟨c, hc0, by rw [rootSystem_coroot_apply]; exact hCorootEq⟩
        | zero => simp
        | add x y _ _ hx hy => simpa using Submodule.add_mem _ hx hy
        | smul a x _ hx => simpa using Submodule.smul_mem _ a hx
      exact hCorootSpan _ hmem
    · obtain ⟨c, hc0, hEigen7, -⟩ := hPositiveRationalWitness χ hχ
      exact Submodule.subset_span ⟨c, hc0, hEigen7 w hw⟩
  obtain ⟨b, hBSubsetP, hBLinearIndependent, hPSubsetSpanB⟩ := exists_linearIndependent K P
  let B : Basis b K 𝔤 := Basis.mk hPSubsetSpanB (by rw [Subtype.range_coe, hBLinearIndependent]; exact hTopLeSpanP)
  have : Finite b := Module.Finite.finite_basis B
  classical
  have := Fintype.ofFinite b
  choose q hPos36 hqs using fun i : b => hBSubsetP i.2
  refine ⟨∏ i, q i, Finset.prod_pos fun i _ => hPos36 i, ?_⟩
  rw [← LinearMap.det_toMatrix B]
  have hdiag : LinearMap.toMatrix B B s = Matrix.diagonal fun i => (q i : K) := by
    ext i j
    rw [LinearMap.toMatrix_apply, show s (B j) = (q j : K) • B j by
      rw [Basis.mk_apply]; exact hqs j, map_smul, B.repr_self]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hdiag, Matrix.det_diagonal, Rat.cast_prod]

open TensorProduct

theorem isKilling_baseChange (F K L : Type) [Field F] [Field K] [Algebra F K] [LieRing L]
    [LieAlgebra F L] [FiniteDimensional F L] [LieAlgebra.IsKilling F L] :
    LieAlgebra.IsKilling K (K ⊗[F] L) := by
  have hB : (killingForm F L).Nondegenerate := LieAlgebra.IsKilling.killingForm_nondegenerate F L
  have hB' : ((killingForm F L).baseChange K).Nondegenerate := by
    classical
    let b := Module.finBasis F L
    let b' := Algebra.TensorProduct.basis K b
    rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b']
    rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b] at hB
    have hM : LinearMap.BilinForm.toMatrix b' ((killingForm F L).baseChange K) =
        (algebraMap F K).mapMatrix (LinearMap.BilinForm.toMatrix b (killingForm F L)) := by
      ext i j
      simp [LinearMap.BilinForm.toMatrix_apply, b', Algebra.TensorProduct.basis_apply,
        LinearMap.BilinForm.baseChange_tmul, Algebra.algebraMap_eq_smul_one]
    rw [hM, ← RingHom.map_det]
    exact (map_ne_zero (algebraMap F K)).mpr hB
  have e : killingForm K (K ⊗[F] L) = (killingForm F L).baseChange K :=
    LieModule.traceForm_baseChange (R := F) (A := K) (L := L) (M := L)
  refine ⟨?_⟩
  rw [eq_bot_iff]
  intro x hx
  rw [LieIdeal.mem_killingCompl] at hx
  rw [LieSubmodule.mem_bot]
  rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot, ← e] at hB'
  have hx' : x ∈ LinearMap.ker (killingForm K (K ⊗[F] L)) := by
    rw [LinearMap.mem_ker]; refine LinearMap.ext fun y => ?_
    have h1 := hx y (LieSubmodule.mem_top y)
    rw [LinearMap.zero_apply]
    exact (LieModule.traceForm_comm (R := K) (L := K ⊗[F] L) (M := K ⊗[F] L) x y).trans h1
  rw [hB'] at hx'
  exact (Submodule.mem_bot K).mp hx'

noncomputable def baseChangeMatrixRep {F K L : Type} [Field F] [Field K] [Algebra F K] [LieRing L]
    [LieAlgebra F L] (m : ℕ) (ρ : L →ₗ⁅F⁆ SquareMatrix m F) : K ⊗[F] L →ₗ[K] SquareMatrix m K :=
  LinearMap.liftBaseChange K
    (((Algebra.ofId F K).mapMatrix : SquareMatrix m F →ₐ[F] SquareMatrix m K).toLinearMap ∘ₗ (ρ : L →ₗ[F] SquareMatrix m F))

theorem baseChangeMatrixRep_tmul {F K L : Type} [Field F] [Field K] [Algebra F K] [LieRing L]
    [LieAlgebra F L] (m : ℕ) (ρ : L →ₗ⁅F⁆ SquareMatrix m F) (a : K) (x : L) :
    baseChangeMatrixRep m ρ (a ⊗ₜ x) = a • (ρ x).map (algebraMap F K) := by
  simp [baseChangeMatrixRep] <;> rfl

noncomputable def baseChangeMatrixLieHom {F K L : Type} [Field F] [Field K] [Algebra F K] [LieRing L]
    [LieAlgebra F L] (m : ℕ) (ρ : L →ₗ⁅F⁆ SquareMatrix m F) : K ⊗[F] L →ₗ⁅K⁆ SquareMatrix m K :=
  { baseChangeMatrixRep m ρ with
    map_lie' := by
      intro x y
      simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom]
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a u =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | tmul c v =>
          rw [LieAlgebra.ExtendScalars.bracket_tmul, baseChangeMatrixRep_tmul, baseChangeMatrixRep_tmul, baseChangeMatrixRep_tmul,
            LieHom.map_lie, Ring.lie_def, Ring.lie_def, Matrix.map_sub _ (map_sub (algebraMap F K)),
            Matrix.map_mul, Matrix.map_mul, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm c a,
            smul_sub]
        | add y₁ y₂ h₁ h₂ => rw [lie_add, map_add, map_add, lie_add, h₁, h₂]
      | add x₁ x₂ h₁ h₂ => rw [add_lie, map_add, map_add, add_lie, h₁, h₂] }

theorem baseChangeMatrixLieHom_apply {F K L : Type} [Field F] [Field K] [Algebra F K] [LieRing L]
    [LieAlgebra F L] (m : ℕ) (ρ : L →ₗ⁅F⁆ SquareMatrix m F) (z : K ⊗[F] L) :
    baseChangeMatrixLieHom m ρ z = baseChangeMatrixRep m ρ z := rfl

theorem baseChangeMatrixRep_eq_matrixEquivTensor {F K L : Type} [Field F] [Field K] [Algebra F K] [LieRing L]
    [LieAlgebra F L] (m : ℕ) (ρ : L →ₗ⁅F⁆ SquareMatrix m F) (z : K ⊗[F] L) :
    baseChangeMatrixRep m ρ z = (matrixEquivTensor (Fin m) F K).symm
      (LinearMap.lTensor K (ρ : L →ₗ[F] SquareMatrix m F) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => rw [baseChangeMatrixRep_tmul, LinearMap.lTensor_tmul, matrixEquivTensor_apply_symm]; rfl
  | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]

theorem baseChangeMatrixRep_injective {F K L : Type} [Field F] [Field K] [Algebra F K] [LieRing L]
    [LieAlgebra F L] (m : ℕ) (ρ : L →ₗ⁅F⁆ SquareMatrix m F) (hρ : Function.Injective ρ) :
    Function.Injective (baseChangeMatrixRep (K := K) m ρ) := by
  intro z₁ z₂ h
  rw [baseChangeMatrixRep_eq_matrixEquivTensor, baseChangeMatrixRep_eq_matrixEquivTensor] at h
  exact Module.Flat.lTensor_preserves_injective_linearMap _ hρ
    ((matrixEquivTensor (Fin m) F K).symm.injective h)

theorem traceForm_rational_comparison : ChainPropagationBound := by
  unfold ChainPropagationBound ForallCharZeroLie
  intro F _ _ 𝔤 _ _ _ hK m ρ hρ
  let B₁ : LinearMap.BilinForm F 𝔤 := LinearMap.mk₂ F (fun x y => (ρ x * ρ y).trace)
    (fun x₁ x₂ y => by simp [add_mul, Matrix.trace_add])
    (fun c x y => by simp [Matrix.trace_smul])
    (fun x y₁ y₂ => by simp [mul_add, Matrix.trace_add])
    (fun c x y => by simp [Matrix.trace_smul])
  let s := B₁.symmCompOfNondegenerate (killingForm F 𝔤)
    (LieAlgebra.IsKilling.killingForm_nondegenerate F 𝔤)
  have hsF : ∀ x y, (ρ x * ρ y).trace = killingForm F 𝔤 (s x) y := by
    intro x y
    rw [LinearMap.BilinForm.comp_symmCompOfNondegenerate_apply]; rfl
  refine ⟨s, ?_⟩
  let K := AlgebraicClosure F
  have assemble_lifted_polynomial_estimate : LieAlgebra.IsKilling K (K ⊗[F] 𝔤) := isKilling_baseChange F K 𝔤
  let rhoMap := baseChangeMatrixLieHom (K := K) m ρ
  have hMapInjective : Function.Injective rhoMap := baseChangeMatrixRep_injective (K := K) m ρ hρ
  let φ : K ⊗[F] 𝔤 →ₗ⁅K⁆ Module.End K (Fin m → K) :=
    (Matrix.toLinAlgEquiv' : SquareMatrix m K ≃ₐ[K] Module.End K (Fin m → K)).toAlgHom.toLieHom.comp rhoMap
  letI : LieRingModule (K ⊗[F] 𝔤) (Fin m → K) := LieRingModule.compLieHom _ φ
  letI : LieModule K (K ⊗[F] 𝔤) (Fin m → K) := LieModule.compLieHom _ φ
  have hT : ∀ x, toEnd K (K ⊗[F] 𝔤) (Fin m → K) x = Matrix.toLin' (rhoMap x) := fun x => rfl
  have hToEndEqZero : ∀ x, toEnd K (K ⊗[F] 𝔤) (Fin m → K) x = 0 → x = 0 := by
    intro x hx
    rw [hT] at hx
    have h0 : rhoMap x = 0 := Matrix.toLin'.injective (by rw [hx, map_zero])
    exact hMapInjective (by rw [h0, map_zero])
  have hKillingFormBaseChange : killingForm K (K ⊗[F] 𝔤) = (killingForm F 𝔤).baseChange K :=
    LieModule.traceForm_baseChange (R := F) (A := K) (L := 𝔤) (M := 𝔤)
  have hTraceEq8 : ∀ x y, traceForm K (K ⊗[F] 𝔤) (Fin m → K) x y = (rhoMap x * rhoMap y).trace := by
    intro x y
    rw [traceForm_apply_apply, hT, hT, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq]
  have htm : ∀ (a : K) (u : 𝔤), rhoMap (a ⊗ₜ u) = a • (ρ u).map (algebraMap F K) :=
    fun a u => baseChangeMatrixRep_tmul (K := K) m ρ a u
  have hs : ∀ x y, traceForm K (K ⊗[F] 𝔤) (Fin m → K) x y =
      killingForm K (K ⊗[F] 𝔤) (s.baseChange K x) y := by
    intro x y
    rw [hTraceEq8, hKillingFormBaseChange]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x₁ x₂ h₁ h₂ =>
      rw [map_add, add_mul, Matrix.trace_add, h₁, h₂, map_add, map_add, LinearMap.add_apply]
    | tmul a u =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y₁ y₂ h₁ h₂ => rw [map_add, mul_add, Matrix.trace_add, h₁, h₂, map_add]
      | tmul b v =>
        rw [htm, htm, LinearMap.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul, ← hsF,
          smul_mul_smul_comm, ← Matrix.map_mul, Matrix.trace_smul, ← AddMonoidHom.map_trace,
          smul_eq_mul, Algebra.smul_def, mul_comm]
  obtain ⟨q, hq, hQSpec⟩ := exists_rat_det_traceForm_comparison hToEndEqZero (s.baseChange K) hs
  refine ⟨q, hq, ?_, hsF⟩
  apply (algebraMap F K).injective
  rw [← LinearMap.det_baseChange, hQSpec, map_ratCast]

end PureShimura2.BinaryPolynomial2
