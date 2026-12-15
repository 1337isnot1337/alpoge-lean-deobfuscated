/- Reading edition
Combines a plane model with the bounded coefficient valuation ring at a finite place to
show the scaled constant coefficient of an integral form has absolute value at most one.
-/

import P.GeometricBounds.G.GenusDiskHeightProofSkeleton

noncomputable section

open NumberField
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Approximation3
open Genus2 Genus2.LaurentFiltrations

theorem nonarch_bound_from_model : NonarchBoundFromModel := by
  intro hIterRegular hValuationLe F E _ _ _ _ g m A v w ι μ η hg hm hData hv hdisc hLabelBound hint
  obtain ⟨Ψ, J, y, z, hPsiHom, hchain, hSpec, hNondeg⟩ := hIterRegular F E g A w.1 ι μ hg hData hdisc
  obtain ⟨B, O, hB, hBSubset, hnorm, hDerivative, hlogLt⟩ := hValuationLe E w
  obtain ⟨-, -, -, -, hyAux, hzAux, hint'⟩ := hNondeg
  have hyMem : y ∈ B := (hB y).2 ⟨1, hyAux⟩
  have hzMem : z ∈ B := (hB z).2 ⟨1, hzAux⟩
  have hAdjoinYLe : Algebra.adjoin E {y} ≤ B := Algebra.adjoin_le (by simpa using hyMem)
  have hAdjoinYZLe : Algebra.adjoin E {y, z} ≤ B := Algebra.adjoin_le (by
    intro x hx
    rcases hx with rfl | rfl
    · exact hyMem
    · exact hzMem)
  have hIotaMem : ∀ a : A, ι a ∈ B := by
    intro a
    obtain ⟨hi, c, hc, hc0, hca⟩ := hint' (ι a) (Algebra.subset_adjoin ⟨a, rfl⟩)
    refine hnorm (ι a) ?_ ⟨c, hAdjoinYLe hc, hc0, hAdjoinYZLe hca⟩
    exact IsIntegral.map_of_comp_eq (Subalgebra.inclusion hAdjoinYLe).toRingHom (RingHom.id _) rfl hi
  have hPsiConst : ∀ a : F, Ψ (algebraMap F F⸨X⸩ a) = HahnSeries.C (algebraMap F E a) := by
    intro a
    have h1 := hPsiHom ⟨algebraMap F F⸨X⸩ a, A.algebraMap_mem a⟩
    have h2 : (⟨algebraMap F F⸨X⸩ a, A.algebraMap_mem a⟩ : A) = algebraMap F A a := rfl
    rw [h2, AlgHom.commutes] at h1
    refine h1.trans ?_
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
  have hCoeffC : ∀ (e : E) (n : ℤ), (HahnSeries.C e : E⸨X⸩).coeff n = if n = 0 then e else 0 := by
    intro e n
    rw [HahnSeries.C_apply, HahnSeries.coeff_single]
    split_ifs <;> rfl
  have hComapIff : ∀ a, algebraMap F F⸨X⸩ a ∈ O.comap Ψ ↔ v a ≤ 1 := by
    intro a
    rw [ValuationSubring.mem_comap, hPsiConst, ← hv a]
    have hCB : (HahnSeries.C (algebraMap F E a) : E⸨X⸩) ∈ B := by
      refine (hB _).2 ⟨w (algebraMap F E a), fun n => ?_⟩
      simp only [Set.mem_ofPred_eq, hCoeffC]
      split_ifs
      · exact le_rfl
      · simp
    rw [hBSubset _ hCB]
    constructor
    · intro h
      simpa [hCoeffC] using h 0
    · intro h n
      simp only [Set.mem_ofPred_eq, hCoeffC]
      split_ifs
      · exact h
      · simp
  obtain ⟨u, hu, hle⟩ := hint (O.comap Ψ) hComapIff
  have hClosureMem : ∀ f ∈ Subfield.closure (A : Set F⸨X⸩), Ψ f ∈ Subfield.closure (B : Set E⸨X⸩) := by
    intro f hf
    have hsub : Subfield.closure (A : Set F⸨X⸩) ≤ (Subfield.closure (B : Set E⸨X⸩)).comap Ψ := by
      rw [Subfield.closure_le]
      intro a ha
      show Ψ a ∈ Subfield.closure (B : Set E⸨X⸩)
      rw [show a = ((⟨a, ha⟩ : A) : F⸨X⸩) from rfl, hPsiHom]
      exact Subfield.subset_closure (hIotaMem _)
    exact hsub hf
  set q := LaurentSeries.derivative F u / u with hq
  have hqJMem : Ψ q * J ∈ O := by
    have h := hlogLt (Ψ u) (hClosureMem u hu)
    rw [hchain] at h
    convert h using 1
    rw [hq, map_div₀]
    ring
  have hSpanMem : ∀ x ∈ Submodule.span A (Set.range fun a : Fin m → A => ∏ i, LaurentSeries.derivative F (a i).1),
      Ψ x * J ^ m ∈ B := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [map_prod, ← Fin.prod_const, ← Finset.prod_mul_distrib]
      refine Subalgebra.prod_mem B fun i _ => ?_
      rw [← hchain, hPsiHom]
      exact hDerivative _ (hIotaMem _)
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, add_mul]
      exact B.add_mem hx hy
    | smul a x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul, mul_assoc, hPsiHom]
      exact B.mul_mem (hIotaMem a) hx
  have hProdMemB : Ψ η * J ^ m ∈ B := hSpanMem η hLabelBound.2
  have hEtaMemO : Ψ η * J ^ m ∈ O := by
    by_cases hqZero6 : q = 0
    · have h0 : (O.comap Ψ).valuation η = 0 := by
        apply le_antisymm _ zero_le
        simpa [hqZero6, zero_pow hm.ne'] using hle
      rw [Valuation.zero_iff] at h0
      simp [h0]
    · have hValPowNeZero : (O.comap Ψ).valuation q ^ m ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hqZero6)
      have hDivMem : η / q ^ m ∈ O.comap Ψ := by
        rw [← ValuationSubring.valuation_le_one_iff, map_div₀, map_pow]
        exact (div_le_one₀ (zero_lt_iff.2 hValPowNeZero)).2 hle
      rw [ValuationSubring.mem_comap] at hDivMem
      have hPsiNeZero : Ψ q ≠ 0 := (map_ne_zero Ψ).2 hqZero6
      have heq : Ψ η * J ^ m = Ψ (η / q ^ m) * (Ψ q * J) ^ m := by
        rw [map_div₀, map_pow, mul_pow]
        field_simp
      rw [heq]
      exact mul_mem hDivMem (pow_mem hqJMem m)
  have hW := (hBSubset _ hProdMemB).1 hEtaMemO 0
  rw [(hSpec m η hLabelBound.1).2] at hW
  exact hW

end ArithmeticCore.MilnorWood2.Approximation3
