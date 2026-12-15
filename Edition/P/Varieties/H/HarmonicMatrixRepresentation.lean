/- Reading edition
Combines spectral projector facts, Kähler identities, the harmonic characterization and
orthogonal solvability to obtain a matrix representation of harmonic forms with respect to
a chosen frame.
-/

import P.Varieties.H.HodgePackageHarmonicTheory
import P.Varieties.C.CompletionOperatorMatrixCalculus

open Filter Topology UniformSpace
open scoped InnerProductSpace
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel
namespace ProjectiveVarieties2.OperatorModel

theorem harmonic_matrix_rep_of_spectral_facts : SpectralProjectorFacts → KaehlerIdentities → HarmonicCharacterization → OrthogonalSolvability → HarmonicMatrixRep := by
  intro hPrelim coeff_combination_eq_matrix_mul str hDensity S _ _ P hP r b ⟨hb, sp⟩
  obtain ⟨haAux, e, e', -, -, -, hMulHeightLe, -, -, -, -, -, -, -, -, ad, -⟩ := coeff_combination_eq_matrix_mul S P hP.1
  obtain ⟨s1, s2⟩ := str S P hP
  have hDense := hDensity S P hP
  have hAdjoint : IsAdjointPair2 P.d P.d' := fun u v => by
    rw [e', LinearMap.add_apply, inner_add_right, ← haAux.adjoints u v, ← haAux.adj u v, ← inner_add_left]
    exact congrArg (⟪·, v⟫_ℂ) (LinearMap.congr_fun e u)
  have hSpanMem : ∀ y ∈ P.lefschetzSubalgebra, ∀ i, y.completion (b i) ∈ Submodule.span ℂ (Set.range b) := fun y m i =>
    sp.ge (s2 y m _ (sp.le (Submodule.subset_span ⟨i, rfl⟩)))
  have mu := fun y (m : y ∈ P.lefschetzSubalgebra) => (ad y m).elim fun y' h => filtrationModule.mul hb (y := y) (y' := y') h.2.symm (hSpanMem y m) (hSpanMem y' h.1) (selfOpMatrix b) fun _ => rfl
  have m1 : selfOpMatrix b 1 = 1 := Matrix.ext fun i j => (congrArg (⟪b i, ·⟫_ℂ) (filtrationModule.completion_one_apply (b j))).trans (orthonormal_iff_ite.1 hb i j)
  have hNMem : P.N ∈ P.lefschetzSubalgebra := Algebra.subset_adjoin (Or.inl rfl)
  have hLMem : P.L ∈ P.lefschetzSubalgebra := Algebra.subset_adjoin (Or.inr (Or.inl rfl))
  have hLambdaMem : P.Λ ∈ P.lefschetzSubalgebra := Algebra.subset_adjoin (Or.inr (Or.inr rfl))
  have hLimit := (filtrationModule.map_aeval_of_mul_hom (selfOpMatrix b) m1 (T := P.T) fun x => ((mu _ (add_mem hNMem (P.lefschetzSubalgebra.smul_mem (sub_mem hLMem hLambdaMem) _))).1 x).2).2
  have wt : ∀ X c, IsAdEigenvector P.h X c → IsAdEigenvector (selfOpMatrix b P.h) (selfOpMatrix b X) c := fun X c h => by
    unfold IsAdEigenvector at h ⊢
    rw [← ((mu _ hMulHeightLe).1 X).1, ← ((mu _ hMulHeightLe).1 X).2, ← map_sub, h, map_smul]
  have st : ∀ k ∈ Submodule.span ℂ (Set.range b), ∃ s : ℕ → S, Tendsto (fun j => (s j : Completion S)) atTop (𝓝 k) ∧
      (Tendsto (fun j => P.delPart (s j)) atTop (𝓝 0) ∧ Tendsto (fun j => P.dMinusAdjoint (s j)) atTop (𝓝 0)) ∧
        Tendsto (fun j => P.halfDifferentialMinusCommutator (s j)) atTop (𝓝 0) ∧ Tendsto (fun j => P.dPlusAdjoint (s j)) atTop (𝓝 0) := fun k m => by
    obtain ⟨s, h1, h2⟩ := (s1 k).1.1 (sp.le m)
    exact ⟨s, h1, ⟨h2 _ (by simp), h2 _ (by simp)⟩, h2 _ (by simp), h2 _ (by simp)⟩
  have hOrthApprox : ∀ X ∈ [(P.d, P.d'), (P.delPart, P.dMinusAdjoint), (P.halfDifferentialMinusCommutator, P.dPlusAdjoint)], ∀ a ∈ (Submodule.span ℂ (Set.range b))ᗮ, HodgePackage.IsOrthogonalToRange X.2 a →
      ∃ s : ℕ → S, Tendsto (fun j => ((X.1 (s j) : S) : Completion S)) atTop (𝓝 a) := fun X m a haOrth p => by
    obtain ⟨u, -, s, -, h⟩ := hDense a (sp ▸ haOrth) X m p
    exact ⟨s, h⟩
  refine ⟨?_, m1, mu, fun x x' h => Matrix.ext fun i j => (filtrationModule.completion_adjoint_inner h (b i) (b j)).symm.trans (inner_conj_symm _ _).symm, ?_, ?_,
    ⟨?_, wt _ _ hP.1.sl.hL, wt _ _ hP.1.sl.hΛ, ?_⟩, fun u => ?_, fun x β => filtrationModule.bound hb _ _ (filtrationModule.norm_completion_apply_le x) β, ?_, fun s z t => ⟨filtrationModule.inner_range_eq_zero_of_adjoint hAdjoint ?_, filtrationModule.inner_range_eq_zero_of_adjoint hAdjoint.symm z⟩⟩
  · rw [← sp, finrank_span_eq_card hb.linearIndependent, Fintype.card_fin]
  · exact (hLimit _).symm.trans ((congrArg (selfOpMatrix b) hP.1.hasSl2Weights_sumNumberOp).trans (map_zero _))
  · exact (map_sum (selfOpMatrix b) _ _).trans (Finset.sum_congr rfl fun k _ => (map_smul _ _ _).trans (congrArg _ (hLimit _)))
  · rw [← ((mu _ hLMem).1 _).1, ← ((mu _ hLMem).1 _).2, ← map_sub, hP.1.sl.hBracket2]
  · obtain ⟨n, hn⟩ := hP.1.sl.nil
    exact ⟨n, by rw [← (filtrationModule.map_aeval_of_mul_hom (selfOpMatrix b) m1 fun x => ((mu _ hLambdaMem).1 x).2).1, hn, map_zero]⟩
  · rw [← sp]
    exact ⟨(filtrationModule.size hb u).1, (filtrationModule.size hb u).2, filtrationModule.inner_eq_zero_iff_mem_orthogonal u⟩
  · refine List.forall_mem_cons.2 ⟨filtrationModule.inner_completion_eq_matrix_mulVec hb hAdjoint (fun k m => (st k m).imp fun s h => ⟨h.1, ?_, ?_⟩) (hOrthApprox (P.d, P.d') (.head _)), List.forall_mem_cons.2
      ⟨filtrationModule.inner_completion_eq_matrix_mulVec hb haAux.adjoints (fun k m => (st k m).imp fun s h => ⟨h.1, h.2.1⟩) (hOrthApprox (P.delPart, P.dMinusAdjoint) (.tail _ (.head _))), List.forall_mem_singleton.2
        (filtrationModule.inner_completion_eq_matrix_mulVec hb haAux.adj (fun k m => (st k m).imp fun s h => ⟨h.1, h.2.2⟩) (hOrthApprox (P.halfDifferentialMinusCommutator, P.dPlusAdjoint) (.tail _ (.tail _ (.head _)))))⟩⟩
    · have := h.2.1.1.add h.2.2.1
      rw [add_zero] at this
      exact this.congr fun j => (LinearMap.congr_fun e _).symm
    · have := h.2.1.2.add h.2.2.2
      rw [add_zero] at this
      exact this.congr fun j => (LinearMap.congr_fun e' _).symm
  · have : P.σ s = (-1 : ℂ) ^ 0 • s := ((hPrelim _ P.n P.T).2.2.2 S filtrationModule.toEndAlgHom 0 s (Nat.zero_le _) (t.trans (by simp [sl2Weight]))).2
    show -(P.σ (P.d (P.σ s))) = 0
    rw [this, map_smul, z, smul_zero, map_zero, neg_zero]

end ProjectiveVarieties2.OperatorModel
