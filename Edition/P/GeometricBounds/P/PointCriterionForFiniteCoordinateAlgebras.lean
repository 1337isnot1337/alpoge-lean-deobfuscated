/- Reading edition
Develops a point criterion for a Noetherian algebra finite over its two-coordinate
subalgebra when every proper ideal lies in a point kernel.
-/

import Mathlib

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.ComplexBranchEstimates.SmoothPointCriterion.FiniteCoordinatePoints

open MvPolynomial

variable {L A : Type} [Field L] [CommRing A] [Algebra L A]

theorem finite_coordinate_point_criterion [IsNoetherianRing A] (y z : A)
    (hfin : Module.Finite (aeval (R := L) ![y, z]).range A)
    (hNullstellensatz7 : ∀ J : Ideal A, J ≠ ⊤ → ∃ χ : A →ₐ[L] L, J ≤ RingHom.ker χ) (χ : A →ₐ[L] L)
    (hU : (∀ χ' : A →ₐ[L] L, χ' y = χ y → χ' z = χ z → χ' = χ) ∧
      RingHom.ker χ ≤ Ideal.span {y - algebraMap L A (χ y)} ⊔ RingHom.ker χ ^ 2) :
    ∃ s ∈ (aeval (R := L) ![y, z]).range, χ s ≠ 0 ∧
      ∃ u ∈ (aeval (R := L) ![y, z]).range, s * (z - algebraMap L A (χ z)) = (y - algebraMap L A (χ y)) * u := by
  set B := (aeval (R := L) ![y, z]).range with hB
  set π := y - algebraMap L A (χ y) with hπ
  set m := RingHom.ker χ with hm
  have hyB : y ∈ B := ⟨X 0, by simp⟩
  have hzMemB : z ∈ B := ⟨X 1, by simp⟩
  have hPiMemB : π ∈ B := B.sub_mem hyB (B.algebraMap_mem _)
  have hwB : z - algebraMap L A (χ z) ∈ B := B.sub_mem hzMemB (B.algebraMap_mem _)
  set n : Ideal B := RingHom.ker (χ.comp B.val) with hn
  have hPiMemN : (⟨π, hPiMemB⟩ : B) ∈ n := by simp [hn, RingHom.mem_ker, hπ]
  have hwn : (⟨_, hwB⟩ : B) ∈ n := by simp [hn, RingHom.mem_ker]
  obtain ⟨r, hr1, hrm⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := m)
    (N := Ideal.span {π}) (N' := m) (P := m) (IsNoetherian.noetherian m) le_rfl (by
      rw [Ideal.smul_eq_mul, ← pow_two]; exact hU.2)
  have hChiREqOne : χ r = 1 := by
    have := hr1; rw [hm, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at this; exact this
  have hSupEqTop : Ideal.span {r} ⊔ Ideal.map (algebraMap B A) n = ⊤ := by
    by_contra hNonzero
    obtain ⟨χ', hχ'⟩ := hNullstellensatz7 _ hNonzero
    have h1 : χ' r = 0 := hχ' (Ideal.mem_sup_left (Ideal.mem_span_singleton_self r))
    have hChiKillsN : ∀ b ∈ n, χ' b = 0 := fun b hb => hχ' (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hb))
    have hy' : χ' y = χ y := by
      have := hChiKillsN _ hPiMemN; simp only [hπ, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at this
      exact sub_eq_zero.mp this
    have hz' : χ' z = χ z := by
      have := hChiKillsN _ hwn; simp only [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at this
      exact sub_eq_zero.mp this
    rw [hU.1 χ' hy' hz'] at h1
    rw [hChiREqOne] at h1; exact one_ne_zero h1
  obtain ⟨a, ha, ν, hν, hSumEqOne⟩ := Submodule.mem_sup.mp (hSupEqTop ▸ Submodule.mem_top : (1 : A) ∈ _)
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  have hPiMemMap : π ∈ Ideal.map (algebraMap B A) n := Ideal.mem_map_of_mem (algebraMap B A) hPiMemN
  have hmn : ∀ x ∈ m, x ∈ Ideal.map (algebraMap B A) n := by
    intro x hx
    have hrx : r * x ∈ Ideal.span {π} := hrm (Submodule.smul_mem_pointwise_smul x r m hx)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hrx
    have hx' : x = t * (c * π) + ν * x := by
      calc x = (t * r + ν) * x := by rw [hSumEqOne, one_mul]
        _ = t * (r * x) + ν * x := by ring
        _ = _ := by rw [hc]
    rw [hx']
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hPiMemMap)) (Ideal.mul_mem_right _ _ hν)
  have htop : (⊤ : Submodule B A) ≤ Submodule.span B {1} ⊔ n • ⊤ := by
    intro x _
    rw [Ideal.smul_top_eq_map]
    have hxm : x - algebraMap L A (χ x) ∈ m := by simp [hm, RingHom.mem_ker]
    have h1 : algebraMap L A (χ x) ∈ Submodule.span B {(1 : A)} := by
      rw [Submodule.mem_span_singleton]
      exact ⟨algebraMap L B (χ x), by simp [Algebra.smul_def]⟩
    have h2 : x - algebraMap L A (χ x) ∈ (Ideal.map (algebraMap B A) n).restrictScalars B := hmn _ hxm
    have := Submodule.add_mem_sup h1 h2
    simpa using this
  obtain ⟨σ, hσ1, hσ⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := n)
    (N := Submodule.span B {(1 : A)}) (N' := ⊤) (P := ⊤) hfin.fg_top le_rfl htop
  have hChiSigma : χ (σ : A) = 1 := by
    have := hσ1; rw [hn, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at this; exact this
  have hSigmaMulMemB : ∀ x : A, (σ : A) * x ∈ B := by
    intro x
    have := hσ (Submodule.smul_mem_pointwise_smul x σ ⊤ Submodule.mem_top)
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp this
    have e : (σ : A) * x = b := by
      have h1 : σ • x = (σ : A) * x := Subalgebra.smul_def σ x
      have h2 : b • (1 : A) = (b : A) := by rw [Subalgebra.smul_def]; simp
      rw [← h1, ← hb, h2]
    rw [e]; exact b.2
  have hSubChiMemM : z - algebraMap L A (χ z) ∈ m := by simp [hm, RingHom.mem_ker]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hrm (Submodule.smul_mem_pointwise_smul _ r m hSubChiMemM))
  refine ⟨(σ : A) * ((σ : A) * r), B.mul_mem σ.2 (hSigmaMulMemB r), ?_, (σ : A) * ((σ : A) * c), B.mul_mem σ.2 (hSigmaMulMemB c), ?_⟩
  · simp [hChiSigma, hChiREqOne]
  · rw [smul_eq_mul] at hc
    calc (σ : A) * ((σ : A) * r) * (z - algebraMap L A (χ z)) = (σ : A) * (σ : A) * (r * (z - algebraMap L A (χ z))) := by ring
      _ = _ := by rw [← hc]; ring

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.ComplexBranchEstimates.SmoothPointCriterion.FiniteCoordinatePoints
