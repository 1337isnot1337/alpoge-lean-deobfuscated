/- Reading edition
Computes the norm of a combination over an appended orthogonal frame as a maximum of
coefficient valuations, then uses it to split a subspace orthogonally against a kernel.
-/

import P.Arithmetic.A.AdelicGeometryStatementsOverScaledPoints

namespace ArithmeticCore.ValuedFunctionFields

open scoped NNReal

namespace IdealSheaf2

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {r s : ℕ}

theorem norm_append_frame {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {e : Fin r → V} {e' : Fin s → V}
    (h : IsOrthonormal2 b ν (Fin.append e e')) (c : Fin r → Ω) (d : Fin s → Ω) :
    ν (∑ i, c i • e i + ∑ j, d j • e' j) =
      (Finset.univ.sup fun i => b (c i)) ⊔ Finset.univ.sup fun j => b (d j) := by
  have hsum : ∑ i, Fin.append c d i • Fin.append e e' i = ∑ i, c i • e i + ∑ j, d j • e' j := by
    simp [Fin.sum_univ_add]
  rw [← hsum, h (Fin.append c d)]
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    induction i using Fin.addCases with
    | left i =>
      simpa using le_sup_of_le_left (Finset.le_sup (f := fun i => b (c i)) (Finset.mem_univ i))
    | right j =>
      simpa using le_sup_of_le_right (Finset.le_sup (f := fun j => b (d j)) (Finset.mem_univ j))
  · refine sup_le (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun j _ => ?_)
    · simpa using Finset.le_sup (f := fun k => b (Fin.append c d k)) (Finset.mem_univ (Fin.castAdd s i))
    · simpa using Finset.le_sup (f := fun k => b (Fin.append c d k)) (Finset.mem_univ (Fin.natAdd r j))

end IdealSheaf2

open IdealSheaf2 in
theorem orthogonal_complement_split : BasisExtensionToQuotient := by
  intro hS Ω V V' _ _ _ _ _ b ν f W hW
  obtain ⟨r, s, e, e', hSpanE, hSpanAppend, hFamilySpec⟩ := hS Ω V b ν W (W ⊓ LinearMap.ker f) hW inf_le_left
  have hEMemInfKer : ∀ i, e i ∈ W ⊓ LinearMap.ker f := fun i => hSpanE ▸ Submodule.subset_span ⟨i, rfl⟩
  have hTailMemW : ∀ j, e' j ∈ W := fun j => hSpanAppend ▸ Submodule.subset_span ⟨Fin.natAdd r j, by simp⟩
  have hSpanImagesEqMap : Submodule.span Ω (Set.range fun j => f (e' j)) = W.map f := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨e' j, hTailMemW j, rfl⟩
    · rw [Submodule.map_le_iff_le_comap, ← hSpanAppend, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      induction i using Fin.addCases with
      | left i =>
        have h0 : f (e i) = 0 := LinearMap.mem_ker.1 (Submodule.mem_inf.1 (hEMemInfKer i)).2
        simp [h0]
      | right j =>
        simpa using Submodule.subset_span (R := Ω) (s := Set.range fun j => f (e' j)) ⟨j, rfl⟩
  have hLinearCombination : ∀ a : Fin s → Ω, ∑ j, a j • e' j ∈ W ∧ f (∑ j, a j • e' j) = ∑ j, a j • f (e' j) ∧
      ν (∑ j, a j • e' j) = quotientNorm2 ν f W (∑ j, a j • f (e' j)) ∧
      ν (∑ j, a j • e' j) = Finset.univ.sup fun j => b (a j) := by
    intro a
    have hSumMem4 : ∑ j, a j • e' j ∈ W := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hTailMemW j)
    have hMapSumSmul : f (∑ j, a j • e' j) = ∑ j, a j • f (e' j) := by simp
    have hnorm : ν (∑ j, a j • e' j) = Finset.univ.sup fun j => b (a j) := by
      simpa using norm_append_frame hFamilySpec (fun _ => 0) a
    refine ⟨hSumMem4, hMapSumSmul, ?_, hnorm⟩
    symm
    refine IsLeast.csInf_eq ⟨⟨_, hSumMem4, hMapSumSmul, rfl⟩, ?_⟩
    rintro _ ⟨v, hVMemW, hfv, rfl⟩
    have hmem : v - ∑ j, a j • e' j ∈ W ⊓ LinearMap.ker f :=
      ⟨Submodule.sub_mem _ hVMemW hSumMem4, by simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hfv, hMapSumSmul, sub_self]⟩
    rw [← hSpanE] at hmem
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hmem
    have hVDecomposition : v = ∑ i, c i • e i + ∑ j, a j • e' j := by rw [hc, sub_add_cancel]
    rw [hVDecomposition, norm_append_frame hFamilySpec, hnorm]
    exact le_sup_right
  refine ⟨⟨s, fun j => f (e' j), hSpanImagesEqMap, fun a => ?_⟩, fun y hy => ?_⟩
  · obtain ⟨-, -, h1, h2⟩ := hLinearCombination a
    rw [← h1, h2]
  · rw [← hSpanImagesEqMap] at hy
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hy
    obtain ⟨hW', hf, h1, -⟩ := hLinearCombination a
    exact ⟨_, hW', hf, h1⟩

end ArithmeticCore.ValuedFunctionFields
