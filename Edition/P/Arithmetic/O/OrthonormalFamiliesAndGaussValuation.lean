/- Reading edition
Studies families whose combinations have valuation equal to the supremum of coefficient
valuations, computes the Gauss valuation of a polynomial, and builds such families from
scaled powers of an element.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

section Lat

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}

private theorem orthonormal_of_append_left {r s : ℕ} {e : Fin r → V} {e' : Fin s → V}
    (h : IsOrthonormal2 b ν (Fin.append e e')) : IsOrthonormal2 b ν e := by
  intro a
  have h1 := h (Fin.append a 0)
  have hs : ∑ i, Fin.append a (0 : Fin s → Ω) i • Fin.append e e' i = ∑ i, a i • e i := by
    simp [Fin.sum_univ_add]
  rw [hs] at h1
  rw [h1]
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using Finset.le_sup (f := fun k => b (a k)) (Finset.mem_univ j)
    · simp
  · apply Finset.sup_le
    intro j _
    have := Finset.le_sup (f := fun k => b (Fin.append a (0 : Fin s → Ω) k))
      (Finset.mem_univ (Fin.castAdd s j))
    simpa using this

theorem unitSubobject_of_le_span_orthonormal (hN : LocalNormProperties Ω V V b) {n : ℕ} {f : Fin n → V} (hf : IsOrthonormal2 b ν f)
    {W : Submodule Ω V} (hW : W ≤ Submodule.span Ω (Set.range f)) : HasOrthogonalBasis b ν W := by
  obtain ⟨r, s, e, e', he, -, hValuationRel2⟩ := hN.sub ν _ W ⟨n, f, rfl, hf⟩ hW
  exact ⟨r, e, he, orthonormal_of_append_left hValuationRel2⟩

end Lat

theorem gaussValuation_sum_monomials {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {b : Valuation Ω ℝ≥0}
    (hP : GaussNormAxioms L b) {N : ℕ} (c : Fin N → Ω) :
    gaussNorm2 b (∑ n : Fin N, C (c n) * X ^ (n : ℕ)) = Finset.univ.sup fun n => b (c n) := by
  have hCoeffSum : ∀ k, (∑ n : Fin N, C (c n) * X ^ (n : ℕ)).coeff k =
      ∑ n : Fin N, if k = (n : ℕ) then c n else 0 := by
    intro k
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
  apply le_antisymm
  · obtain ⟨k, hk⟩ := hP.exists_gauss_norm_eq_weighted_coeff (∑ n : Fin N, C (c n) * X ^ (n : ℕ))
    rw [hk, hCoeffSum]
    by_cases hkLtN : k < N
    · rw [Finset.sum_eq_single ⟨k, hkLtN⟩]
      · simpa using Finset.le_sup (f := fun n => b (c n)) (Finset.mem_univ ⟨k, hkLtN⟩)
      · intro n _ hn
        rw [ite_eq_right_iff]
        intro h; exact absurd (Fin.ext h.symm) hn
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · simp
      · intro n _
        rw [ite_eq_right_iff]
        intro h; exact absurd (h ▸ n.2) hkLtN
  · apply Finset.sup_le
    intro n _
    have := hP.coeff (∑ n : Fin N, C (c n) * X ^ (n : ℕ)) n
    rw [hCoeffSum, Finset.sum_eq_single n] at this
    · simpa using this
    · intro m _ hm
      rw [ite_eq_right_iff]
      intro h; exact absurd (Fin.ext h).symm hm
    · intro h; exact absurd (Finset.mem_univ _) h

theorem orthonormal_pow_div_mul_basis {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
    {b : Valuation Ω ℝ≥0} (hP : GaussNormAxioms L b) {z : F} {ι : Type} [Fintype ι] {v : ι → Valuation F ℝ≥0}
    {i₀ : ι} (hGauss2 : ∀ p, v i₀ (aeval z p) = gaussNorm2 b p) {r : ℕ} {e : Fin r → F}
    (hValuationRel2 : IsOrthonormal2 ((v i₀).comap (algebraMap Ω⟮z⟯ F)) (supValuation3 v) e) {q : Polynomial Ω} (hq : gaussNorm2 b q = 1) (N : ℕ) :
    IsOrthonormal2 b (supValuation3 v) fun t : Fin (N * r) =>
      z ^ ((finProdFinEquiv.symm t).1 : ℕ) / aeval z q * e (finProdFinEquiv.symm t).2 := by
  intro c
  set Q := aeval z q
  set g := AdjoinSimple.gen Ω z
  have hQ : v i₀ Q = 1 := by rw [hGauss2, hq]
  set P : Fin r → Polynomial Ω := fun j => ∑ n : Fin N, C (c (finProdFinEquiv (n, j))) * X ^ (n : ℕ)
  set A : Fin r → Ω⟮z⟯ := fun j => aeval g (P j) / aeval g q
  have hA : ∀ j, (A j : F) = aeval z (P j) / Q := by
    intro j
    have hc : ∀ p : Polynomial Ω, ((aeval g p : Ω⟮z⟯) : F) = aeval z p := by
      intro p
      have h1 := Polynomial.aeval_algHom_apply (Ω⟮z⟯).val g p
      simp only [IntermediateField.coe_val, g, AdjoinSimple.coe_gen] at h1
      exact h1.symm
    simp only [A, Q, IntermediateField.coe_div, hc]
  have hsum : ∑ t, c t • (z ^ ((finProdFinEquiv.symm t).1 : ℕ) / Q * e (finProdFinEquiv.symm t).2) =
      ∑ j, A j • e j := by
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, hA j]
    simp only [P, map_sum, map_mul, aeval_C, aeval_X_pow, Finset.sum_div, Finset.sum_mul, Algebra.smul_def]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [hsum, hValuationRel2]
  have hw : ∀ j, (v i₀).comap (algebraMap Ω⟮z⟯ F) (A j) = Finset.univ.sup fun n : Fin N =>
      b (c (finProdFinEquiv (n, j))) := by
    intro j
    rw [Valuation.comap_apply, IntermediateField.algebraMap_apply, hA j, map_div₀, hQ, div_one, hGauss2]
    exact gaussValuation_sum_monomials hP _
  simp only [hw]
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    apply Finset.sup_le
    intro n _
    exact Finset.le_sup (f := fun t => b (c t)) (Finset.mem_univ _)
  · apply Finset.sup_le
    intro t _
    obtain ⟨⟨n, j⟩, rfl⟩ := finProdFinEquiv.surjective t
    refine le_trans ?_ (Finset.le_sup (f := fun j => Finset.univ.sup fun n : Fin N =>
      b (c (finProdFinEquiv (n, j)))) (Finset.mem_univ j))
    exact Finset.le_sup (f := fun n : Fin N => b (c (finProdFinEquiv (n, j)))) (Finset.mem_univ n)

theorem orthonormal_basis_assembly : FiniteSubspaceOrthonormalStep := by
  intro hLemma hPL hStep exists_near_point L Ω F _ _ _ _ _ b hb z ι _ _ v hfin hRangeIff W hW
  have hP : GaussNormAxioms L b := hPL L Ω b hb
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have hG : IsGaussValuation2 b (v i₀) z := (hRangeIff _).2 ⟨i₀, rfl⟩
  obtain ⟨hGauss2, -, hden⟩ := hStep L Ω F b hb (v i₀) z hG
  obtain ⟨r, e, heLeft, hValuationRel2⟩ := exists_near_point L Ω F b hb z ι v i₀ hfin hRangeIff
  set B := Module.finBasis Ω W
  set m := finrank Ω W
  have hmem : ∀ k, ∃ a : Fin r → Ω⟮z⟯, (B k : F) = ∑ j, a j • e j := by
    intro k
    have : (B k : F) ∈ Submodule.span Ω⟮z⟯ (Set.range e) := by rw [heLeft]; trivial
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω⟮z⟯).mp this
    exact ⟨a, ha.symm⟩
  choose a ha using hmem
  obtain ⟨p, q, hq, hpq⟩ := hden (Fin m × Fin r) fun pairIdx13 => a pairIdx13.1 pairIdx13.2
  set Q := aeval z q
  have hQ : Q ≠ 0 := by
    intro h0
    have := hGauss2 q
    rw [show aeval z q = Q from rfl, h0, map_zero, hq] at this
    exact zero_ne_one this
  set N := (Finset.univ.sup fun pairIdx13 : Fin m × Fin r => (p pairIdx13).natDegree) + 1
  set f : Fin (N * r) → F := fun t =>
    z ^ ((finProdFinEquiv.symm t).1 : ℕ) / aeval z q * e (finProdFinEquiv.symm t).2
  have hf : IsOrthonormal2 b (supValuation3 v) f := orthonormal_pow_div_mul_basis hP hGauss2 hValuationRel2 hq N
  refine unitSubobject_of_le_span_orthonormal (hLemma.norm Ω F F b) hf ?_
  have hB : ∀ k, (B k : F) ∈ Submodule.span Ω (Set.range f) := by
    intro k
    rw [ha k]
    refine Submodule.sum_mem _ fun j _ => ?_
    have hkj := (hpq (k, j)).2
    have hcoe : ((a k j : Ω⟮z⟯) : F) = aeval z (p (k, j)) / Q := by
      rw [eq_div_iff hQ]; exact hkj
    have hpDegLt : (p (k, j)).natDegree < N :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun pairIdx13 : Fin m × Fin r => (p pairIdx13).natDegree) (Finset.mem_univ (k, j)))
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, hcoe, aeval_eq_sum_range' hpDegLt,
      Finset.sum_range, Finset.sum_div, Finset.sum_mul]
    refine Submodule.sum_mem _ fun n _ => ?_
    have hfApply : f (finProdFinEquiv (n, j)) = z ^ (n : ℕ) / Q * e j := by
      simp only [f, Equiv.symm_apply_apply]
      rfl
    have : (p (k, j)).coeff n • z ^ (n : ℕ) / Q * e j = (p (k, j)).coeff n • f (finProdFinEquiv (n, j)) := by
      rw [hfApply, Algebra.smul_def, Algebra.smul_def]; ring
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  intro x hx
  have hx' : x = ∑ k, (B.repr ⟨x, hx⟩ k) • (B k : F) := by
    have h1 := congrArg Subtype.val (B.sum_repr ⟨x, hx⟩)
    rw [Submodule.coe_sum] at h1
    simp only [Submodule.coe_smul] at h1
    exact h1.symm
  rw [hx']
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hB k)

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
