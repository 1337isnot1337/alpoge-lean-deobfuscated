/- Reading edition
Establishes block matrix multiplication on cons vectors and complex spanning by subfield
projections to prove an algebraically bounded block-diagonalization result.
-/

import P.PureShimura.D.DifferentialRingAndWronskianSpecs

set_option autoImplicit false
noncomputable section
namespace PureShimura2.heightSubmodule.encodedChartWitness
open Matrix PureShimura2.H
open PureShimura2.FunctionalTranscendence.WronskianJacobian (matrixBlock)

theorem matrixBlock_mulVec_cons {N : ℕ} (T : SquareMatrix N ℂ) (s : ℂ) (v : Fin N → ℂ) : matrixBlock 1 0 T *ᵥ Fin.cons s v = Fin.cons s (T *ᵥ v) := by
  funext i
  cases i using Fin.cases <;> simp [matrixBlock, mulVec, dotProduct, Fin.sum_univ_succ]

theorem mem_span_field_projections {F ι : Type} [Field F] [Algebra F ℂ] [Fintype ι] (u : ι → ℂ) :
    u ∈ Submodule.span ℂ (Set.range fun (l : ℂ →ₗ[F] F) i => algebraMap F ℂ (l (u i))) := by
  classical
  have B := Module.Basis.ofVectorSpace F ℂ
  refine Set.mem_of_eq_of_mem (funext fun i => ?_) (Submodule.sum_mem _ fun k (_ : k ∈ Finset.univ.biUnion fun i =>
    (B.repr (u i)).support) => Submodule.smul_mem _ (B k) (Submodule.subset_span ⟨B.coord k, rfl⟩))
  rw [Finset.sum_apply]
  refine (B.linearCombination_repr (u i)).symm.trans ((Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
    (fun i => (B.repr (u i)).support) (Finset.mem_univ i)) (fun k a => a • B k) fun _ _ => zero_smul _ _).trans
      (Finset.sum_congr rfl fun k _ => (Algebra.smul_def _ _).trans (mul_comm _ _)))

theorem norm_charpoly_root_le : SimultaneousDiagonalization := fun N J W T hTArg h0 hW e top h1 => by
  obtain ⟨J, rfl⟩ : ∃ J' : SquareMatrix (N + 1) (algebraicClosure ℚ ℂ), J'.map (algebraMap _ ℂ) = J :=
    ⟨fun i j => ⟨_, mem_algebraicClosure_iff.2 (hTArg i j)⟩, rfl⟩
  have hInj := mulVec_injective_of_det_ne_zero hW
  have sp : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val :
      {v : Fin N → ℂ // ∃ μ, flagWeightsSatisfy μ ∧ T *ᵥ v = μ • v ∧ ∀ i, flagWeightsSatisfy ((W *ᵥ Fin.cons 0 v) i)} → _)) := by
    refine top.ge.trans (iSup_le fun μ v hEigenvector => ?_)
    replace hEigenvector : T *ᵥ v = μ • v := Module.End.mem_eigenspace_iff.1 hEigenvector
    by_cases z : v = 0
    · exact z ▸ zero_mem _
    have m1 : μ ≠ 1 := fun c => z (eq_zero_of_mulVec_eq_zero h1 (by rw [sub_mulVec, hEigenvector, c, one_smul, one_mulVec, sub_self]))
    have k : J.map (algebraMap _ ℂ) *ᵥ W *ᵥ Fin.cons 0 v = μ • W *ᵥ Fin.cons 0 v := by
      rw [mulVec_mulVec, e, ← mulVec_mulVec, matrixBlock_mulVec_cons, hEigenvector, ← mulVec_smul]
      exact congrArg _ (funext (Fin.cases (mul_zero μ).symm fun _ => rfl))
    have al : flagWeightsSatisfy μ := IsAlgebraic.restrictScalars ℚ (IsIntegral.isAlgebraic (R := algebraicClosure ℚ ℂ) ⟨_, J.charpoly_monic, by
      rw [← Polynomial.eval_map, ← charpoly_map, eval_charpoly]
      by_contra c
      have := eq_zero_of_mulVec_eq_zero hW (eq_zero_of_mulVec_eq_zero c (by
        rw [sub_mulVec, k, scalar_apply, diagonal_const_mulVec, sub_self]))
      exact z (funext fun i => congrFun this i.succ)⟩)
    let π := LinearMap.funLeft ℂ ℂ (Fin.succ (n := N)) ∘ₗ W⁻¹.mulVecLin
    have hπ : ∀ s x, π (W *ᵥ Fin.cons s x) = x := fun s x => by
      show (W⁻¹ *ᵥ W *ᵥ Fin.cons s x) ∘ Fin.succ = x
      rw [mulVec_mulVec, nonsing_inv_mul _ hW.isUnit, one_mulVec]; rfl
    rw [← hπ 0 v]
    refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (mem_span_field_projections (F := algebraicClosure ℚ ℂ) _))
    rintro _ ⟨l, rfl⟩
    generalize W *ᵥ Fin.cons 0 v = u at k
    have k' : (J.map (algebraMap _ ℂ) *ᵥ fun i => algebraMap _ ℂ (l (u i))) = μ • fun i => algebraMap _ ℂ (l (u i)) :=
      funext fun i => by
        have := congrArg (fun x => algebraMap _ ℂ (l x)) (show ∑ j, J i j • u j =
          (⟨μ, mem_algebraicClosure_iff.2 al⟩ : algebraicClosure ℚ ℂ) • u i from congrFun k i)
        simp only [map_sum, _root_.map_smul, smul_eq_mul, map_mul] at this
        exact this
    obtain ⟨x, hx⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det W).2 hW.isUnit) fun i => algebraMap _ ℂ (l (u i))
    rw [← Fin.cons_self_tail x] at hx
    rw [← hx, mulVec_mulVec, e, ← mulVec_mulVec, matrixBlock_mulVec_cons, ← mulVec_smul] at k'
    rw [show x 0 = 0 from by_contra fun c => m1 (mul_left_eq_self₀.1 (congrFun (hInj k') 0).symm |>.resolve_right c)] at hx
    refine Submodule.subset_span ⟨⟨Fin.tail x, μ, al, funext fun i => congrFun (hInj k') i.succ, fun i => ?_⟩,
      (hπ 0 _).symm.trans (congrArg π hx)⟩
    rw [hx]
    exact mem_algebraicClosure_iff.1 (l (u i)).2
  obtain ⟨κ, a, -, s, li⟩ := exists_linearIndependent' ℂ (Subtype.val :
    {v : Fin N → ℂ // ∃ μ, flagWeightsSatisfy μ ∧ T *ᵥ v = μ • v ∧ ∀ i, flagWeightsSatisfy ((W *ᵥ Fin.cons 0 v) i)} → _)
  have ε := ((Module.Basis.mk li (sp.trans s.ge)).indexEquiv (Pi.basisFun ℂ (Fin N))).symm
  choose Λ l1 routing_lower_bound routing_index_count_le_two_pow_T using fun k => (a (ε k)).2
  refine ⟨of fun i k => (a (ε k)).1 i, Λ, ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1
    (li.comp ε ε.injective))).ne_zero, Matrix.ext fun i k => ?_, l1, fun i j => ?_⟩
  · rw [mul_diagonal, mul_comm _ (Λ k)]
    exact congrFun (routing_lower_bound k) i
  · cases j using Fin.cases with
    | zero => simpa [mul_apply, Fin.sum_univ_succ, matrixBlock] using h0 i
    | succ k => simpa [mul_apply, Fin.sum_univ_succ, matrixBlock, mulVec, dotProduct] using routing_index_count_le_two_pow_T k i

end PureShimura2.heightSubmodule.encodedChartWitness
