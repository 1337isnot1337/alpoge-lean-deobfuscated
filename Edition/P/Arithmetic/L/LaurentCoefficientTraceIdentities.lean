/- Reading edition
Defines coefficient functionals from a Laurent series embedding and expresses traces of
operators killing high powers of a uniformizer as sums of Laurent coefficients, including
a commutation identity for compositions.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap
import P.Arithmetic.L.LaurentEmbeddingCoefficientCalculus

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

namespace LaurentTruncation.LaurentTrace

open LaurentTruncation.LaurentEmbedding

variable {k F : Type} [Field k] [Field F] [Algebra k F] (P : Place5 k F)

private theorem smul_mem_local_ring {c : k} {x : F} (hx : x ∈ P.R) : c • x ∈ P.R := by
  rw [Algebra.smul_def]
  exact mul_mem (P.algebraMapMem c) hx

private noncomputable def laurentCoeffFunctional (φ : F →ₐ[k] LaurentSeries k) (i : ℤ) : F →ₗ[k] k where
  toFun x := (φ x).coeff i
  map_add' x y := by rw [map_add, HahnSeries.coeff_add]
  map_smul' c x := by rw [coeff_smul2, RingHom.id_apply, smul_eq_mul]

private theorem apply_eq_sum_coeff_smul_of_vanish (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    (Ψ : F →ₗ[k] F) (M : ℕ) (hPsiVanish : ∀ r ∈ P.R, Ψ (z ^ M * r) = 0) {w : F} (hw : w ∈ P.R) :
    Ψ w = ∑ j ∈ Finset.range M, (φ w).coeff j • Ψ (z ^ j) := by
  obtain ⟨r, hr, he⟩ := exists_taylor_remainder P φ hz hR hw M
  conv_lhs => rw [he]
  rw [map_add, hPsiVanish r hr, add_zero, map_sum]
  simp only [map_smul]

theorem trace_eq_sum_laurent_coeff (hT : PotentTraceRestriction) (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    (Ψ : F →ₗ[k] F) (M : ℕ) (hPsiMem21 : ∀ v, Ψ v ∈ P.R) (hPsiVanish : ∀ r ∈ P.R, Ψ (z ^ M * r) = 0) :
    IsFinitePotent Ψ ∧ potentTrace Ψ = ∑ i ∈ Finset.range M, (φ (Ψ (z ^ i))).coeff i := by
  let v : Fin M → F := fun i => Ψ (z ^ (i : ℕ))
  let W : Submodule k F := Submodule.span k (Set.range v)
  have hWSubR : ∀ w ∈ W, w ∈ P.R := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hPsiMem21 _
    | zero => exact P.R.zero_mem
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul c x _ hx => exact smul_mem_local_ring P hx
  have hPsiMaps : ∀ w ∈ P.R, Ψ w ∈ W := by
    intro w hw
    rw [apply_eq_sum_coeff_smul_of_vanish P φ hz hR Ψ M hPsiVanish hw, Finset.sum_range]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hinv : ∀ w ∈ W, Ψ w ∈ W := fun w hw => hPsiMaps w (hWSubR w hw)
  have hfin : FiniteDimensional k W := FiniteDimensional.span_of_finite k (Set.finite_range v)
  have hPsiSqMem : ∀ u, (Ψ ^ 2) u ∈ W := by
    intro u
    rw [pow_two, Module.End.mul_apply]
    exact hPsiMaps _ (hPsiMem21 u)
  obtain ⟨hfp, hFixPart⟩ := hT k F Ψ W 2 hinv hfin hPsiSqMem
  refine ⟨hfp, ?_⟩
  rw [hFixPart]
  let ρ : W →ₗ[k] (Fin M → k) := LinearMap.pi fun i => (laurentCoeffFunctional φ (i : ℕ)).comp W.subtype
  let τ : (Fin M → k) →ₗ[k] W :=
    Fintype.linearCombination k (fun i : Fin M => (⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ : W))
  have hfac : Ψ.restrict hinv = τ ∘ₗ ρ := by
    ext w
    simp only [LinearMap.coe_restrict_apply, LinearMap.comp_apply, τ, ρ,
      Fintype.linearCombination_apply, Submodule.coe_sum, Submodule.coe_smul, LinearMap.pi_apply,
      Submodule.coe_subtype]
    rw [apply_eq_sum_coeff_smul_of_vanish P φ hz hR Ψ M hPsiVanish (hWSubR w w.2), Finset.sum_range]
    rfl
  rw [hfac, LinearMap.trace_comp_comm', LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin M)),
    Matrix.trace, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
  simp only [LinearMap.comp_apply, τ, ρ, Fintype.linearCombination_apply_single,
    LinearMap.pi_apply, Submodule.coe_subtype, one_smul]
  rfl

theorem laurent_coeff_sum_comm (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    (X Y : F →ₗ[k] F) (c M : ℕ) (hcM : c ≤ M)
    (hX : ∀ j : ℕ, X (z ^ j) ∈ P.R) (hY : ∀ j : ℕ, Y (z ^ j) ∈ P.R)
    (hYVanish : ∀ r ∈ P.R, Y (z ^ c * r) = 0)
    (hLowCoeff2 : ∀ r ∈ P.R, ∀ i : ℕ, i < c → (φ (X (z ^ M * r))).coeff i = 0) :
    ∑ i ∈ Finset.range M, (φ (X (Y (z ^ i)))).coeff i =
      ∑ i ∈ Finset.range M, (φ (Y (X (z ^ i)))).coeff i := by
  have hZPowMem : ∀ m : ℕ, z ^ m ∈ P.R := fun m =>
    (hR _).2 fun i hi => by rw [coeff_pow_uniformizer φ hz, ite_eq_right_iff.2 fun h => by omega]
  have hright : ∀ i : ℕ, (φ (Y (X (z ^ i)))).coeff i =
      ∑ j ∈ Finset.range c, (φ (X (z ^ i))).coeff j * (φ (Y (z ^ j))).coeff i := by
    intro i
    obtain ⟨r, hr, he⟩ := exists_taylor_remainder P φ hz hR (hX i) c
    conv_lhs => rw [he]
    rw [map_add, hYVanish r hr, add_zero, map_sum, map_sum, HahnSeries.coeff_sum]
    simp only [map_smul, coeff_smul2]
  have hleft : ∀ i : ℕ, i < c → (φ (X (Y (z ^ i)))).coeff i =
      ∑ j ∈ Finset.range M, (φ (Y (z ^ i))).coeff j * (φ (X (z ^ j))).coeff i := by
    intro i hi
    obtain ⟨r, hr, he⟩ := exists_taylor_remainder P φ hz hR (hY i) M
    conv_lhs => rw [he]
    rw [map_add, map_add, HahnSeries.coeff_add, hLowCoeff2 r hr i hi, add_zero, map_sum, map_sum,
      HahnSeries.coeff_sum]
    simp only [map_smul, coeff_smul2]
  have hCoeffZero : ∀ i ∈ Finset.Ico c M, (φ (X (Y (z ^ i)))).coeff i = 0 := by
    intro i hi
    have hci : c ≤ i := (Finset.mem_Ico.1 hi).1
    have : z ^ i = z ^ c * z ^ (i - c) := by rw [← pow_add, Nat.add_sub_cancel' hci]
    rw [this, hYVanish _ (hZPowMem _), map_zero, map_zero, HahnSeries.coeff_zero]
  rw [← Finset.sum_range_add_sum_Ico _ hcM, Finset.sum_eq_zero hCoeffZero, add_zero,
    Finset.sum_congr rfl fun i hi => hleft i (Finset.mem_range.1 hi),
    Finset.sum_congr rfl fun i _ => hright i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

end LaurentTruncation.LaurentTrace

end ArithmeticCore.ValuedFunctionFields
