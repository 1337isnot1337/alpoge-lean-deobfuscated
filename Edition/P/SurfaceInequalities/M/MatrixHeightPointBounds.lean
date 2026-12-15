/- Reading edition
Defines the height of a coordinate vector as the maximum valuation of its entries, shows
it vanishes exactly at zero, and that the standard basis witnesses a unit subobject.
-/

import P.SurfaceInequalities.L.LocalDropStatementInterfaces
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.BoundedEvaluationRepresentation

open Module ValuedFunctionFields
open scoped NNReal Classical

variable {Ω : Type} [Field Ω] {r : ℕ}

def supNorm (b : Valuation Ω ℝ≥0) (v : Fin r → Ω) : ℝ≥0 := Finset.univ.sup fun k => b (v k)

theorem matrixHeight_zero (b : Valuation Ω ℝ≥0) : supNorm b (0 : Fin r → Ω) = 0 := by
  simp [supNorm]

theorem eq_zero_of_matrixHeight_eq_zero (b : Valuation Ω ℝ≥0) {v : Fin r → Ω} (h : supNorm b v = 0) : v = 0 := by
  funext k
  have hk : b (v k) ≤ supNorm b v := Finset.le_sup (f := fun k => b (v k)) (Finset.mem_univ k)
  rw [h, nonpos_iff_eq_zero] at hk
  simpa using hk

theorem unit_subobject_top (b : Valuation Ω ℝ≥0) : HasOrthogonalBasis b (supNorm b) (⊤ : Submodule Ω (Fin r → Ω)) := by
  refine ⟨r, fun k => Pi.single k 1, ?_, ?_⟩
  · rw [← (Pi.basisFun Ω (Fin r)).span_eq]
    congr 2
    funext k
    simp
  · intro a
    have e : (∑ i, a i • (Pi.single i (1 : Ω) : Fin r → Ω)) = a := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [e]
    rfl

theorem exists_bounded_coefficients_of_le_sup_norm (b : Valuation Ω ℝ≥0) (hN : LocalNormProperties Ω (Fin r → Ω) (Fin r → Ω) b) {W : Type}
    [AddCommGroup W] [Module Ω W] (ev : W →ₗ[Ω] Fin r → Ω) (ψ : W →ₗ[Ω] Ω)
    (hψ : ∀ w, b (ψ w) ≤ supNorm b (ev w)) :
    ∃ c : Fin r → Ω, (∀ k, b (c k) ≤ 1) ∧ ∀ w, ψ w = ∑ k, c k * ev w k := by
  obtain ⟨r₁, s₁, e, e', hSubDecomp, hSpan, hSubBound⟩ := hN.sub (supNorm b) ⊤ (LinearMap.range ev) (unit_subobject_top b) le_top
  set f := Fin.append e e' with hf
  have hli : LinearIndependent Ω f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := hSubBound g
    rw [hg, matrixHeight_zero] at h0
    have hi : b (g i) ≤ Finset.univ.sup fun i => b (g i) := Finset.le_sup (f := fun i => b (g i)) (Finset.mem_univ i)
    rw [← h0, nonpos_iff_eq_zero] at hi
    simpa using hi
  let B : Basis (Fin (r₁ + s₁)) Ω (Fin r → Ω) := Basis.mk hli (by rw [hSpan])
  have hB : ∀ i, B i = f i := fun i => Basis.mk_apply hli _ i
  have hpre : ∀ j, ∃ w, ev w = e j := by
    intro j
    have : e j ∈ LinearMap.range ev := by
      rw [← hSubDecomp]
      exact Submodule.subset_span (Set.mem_range_self j)
    exact this
  choose pre hpre using hpre
  have hunit : ∀ j, supNorm b (e j) = 1 := by
    intro j
    have h := hSubBound (Pi.single (Fin.castAdd s₁ j) 1)
    have hs : (∑ i, (Pi.single (Fin.castAdd s₁ j) (1 : Ω) : Fin (r₁ + s₁) → Ω) i • f i) = e j := by
      rw [Finset.sum_eq_single (Fin.castAdd s₁ j)]
      · simp [hf]
      · intro i _ hi
        simp [hi]
      · simp
    rw [hs] at h
    rw [h]
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      by_cases hi : i = Fin.castAdd s₁ j
      · subst hi
        simp
      · simp [hi]
    · have := Finset.le_sup (f := fun i => b ((Pi.single (Fin.castAdd s₁ j) (1 : Ω) : Fin (r₁ + s₁) → Ω) i))
        (Finset.mem_univ (Fin.castAdd s₁ j))
      simpa using this
  let lam : Fin (r₁ + s₁) → Ω := Fin.append (fun j => ψ (pre j)) 0
  have hLamLe : ∀ i, b (lam i) ≤ 1 := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [lam, Fin.append_left]
      have := hψ (pre j)
      rwa [hpre j, hunit j] at this
    · simp [lam]
  let Λ : (Fin r → Ω) →ₗ[Ω] Ω := B.constr Ω lam
  have hLambdaF : ∀ i, Λ (f i) = lam i := by
    intro i
    rw [← hB i]
    exact B.constr_basis Ω lam i
  have hΛ : ∀ v, b (Λ v) ≤ supNorm b v := by
    intro v
    have hVSpan : v ∈ Submodule.span Ω (Set.range f) := by rw [hSpan]; trivial
    obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hVSpan
    rw [hSubBound g, map_sum]
    refine Valuation.map_sum_le b fun i _ => ?_
    rw [map_smul, hLambdaF, smul_eq_mul, Valuation.map_mul]
    calc b (g i) * b (lam i) ≤ b (g i) * 1 := mul_le_mul' le_rfl (hLamLe i)
      _ = b (g i) := mul_one _
      _ ≤ Finset.univ.sup fun i => b (g i) := Finset.le_sup (f := fun i => b (g i)) (Finset.mem_univ i)
  have hLambdaEv : ∀ w, Λ (ev w) = ψ w := by
    intro w
    have hw : ev w ∈ Submodule.span Ω (Set.range e) := by rw [hSubDecomp]; exact LinearMap.mem_range_self ev w
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hw
    have hEvZero : ev (w - ∑ j, a j • pre j) = 0 := by
      rw [map_sub, map_sum]
      simp only [map_smul, hpre]
      rw [ha, sub_self]
    have h0 := hψ (w - ∑ j, a j • pre j)
    rw [hEvZero, matrixHeight_zero, nonpos_iff_eq_zero, Valuation.zero_iff, map_sub, sub_eq_zero] at h0
    rw [h0, ← ha, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul]
    congr 1
    have := hLambdaF (Fin.castAdd s₁ j)
    simpa [hf, lam] using this
  refine ⟨fun k => Λ (Pi.single k 1), fun k => ?_, fun w => ?_⟩
  · refine (hΛ _).trans (Finset.sup_le fun j _ => ?_)
    by_cases hj : j = k
    · subst hj
      simp
    · simp [hj]
  · rw [← hLambdaEv w]
    conv_lhs => rw [show ev w = ∑ k, ev w k • (Pi.single k (1 : Ω) : Fin r → Ω) by
      funext j; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.BoundedEvaluationRepresentation
