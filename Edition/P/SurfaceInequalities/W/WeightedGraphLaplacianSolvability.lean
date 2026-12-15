/- Reading edition
Studies the weighted edge Laplacian on a transitive branch graph, showing its kernel
consists of constant functions and its range equals the sum-zero functions, so every
balanced equation is solvable.
-/

import P.SurfaceInequalities.V.ValuationAndCurveModelConsequences
import P.SurfaceInequalities.P.ProjectiveLineToolkitInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

namespace laplacian_solvable_of_sum_zero

variable {L : Type} [Field L] (S : NodalConfiguration L) (w : S.ComponentPlace → ℚ)

theorem opposite_mem_branches {β : S.ComponentPlace} (h : β ∈ S.nodeSupport2) : S.other4 β ∈ S.nodeSupport2 := by
  simp only [NodalConfiguration.nodeSupport2, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h ⊢
  rw [S.mapEq]
  exact fun e => h e.symm

def weightedLaplacian : (S.ι → ℚ) →ₗ[ℚ] (S.ι → ℚ) where
  toFun h i := ∑ β ∈ S.nodeSupport2 with β.1 = i, w β * (h β.1 - h (S.other4 β).1)
  map_add' h g := by
    funext i
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun β _ => by ring
  map_smul' c h := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by ring

def sumLinearMap : (S.ι → ℚ) →ₗ[ℚ] ℚ where
  toFun e := ∑ i, e i
  map_add' e f := by simp [Finset.sum_add_distrib]
  map_smul' c e := by simp [Finset.mul_sum]

theorem constraintMap_apply (h : S.ι → ℚ) (i : S.ι) :
    weightedLaplacian S w h i = ∑ β ∈ S.nodeSupport2 with β.1 = i, w β * (h β.1 - h (S.other4 β).1) := rfl

theorem range_weighted_laplacian_le_ker_sum (hw : ∀ β ∈ S.nodeSupport2, 0 < w β ∧ w (S.other4 β) = w β) :
    LinearMap.range (weightedLaplacian S w) ≤ LinearMap.ker (sumLinearMap S) := by
  rintro _ ⟨h, rfl⟩
  show ∑ i, weightedLaplacian S w h i = 0
  simp only [constraintMap_apply]
  rw [Finset.sum_fiberwise S.nodeSupport2 (fun β => β.1) (fun β => w β * (h β.1 - h (S.other4 β).1))]
  have hs : ∑ β ∈ S.nodeSupport2, w β * h (S.other4 β).1 = ∑ β ∈ S.nodeSupport2, w β * h β.1 :=
    Finset.sum_nbij' S.other4 S.other4 (fun β hβ => opposite_mem_branches S hβ) (fun β hβ => opposite_mem_branches S hβ)
      (fun β _ => S.mapEq β) (fun β _ => S.mapEq β)
      (fun β hβ => by rw [(hw β hβ).2])
  simp only [mul_sub, Finset.sum_sub_distrib, hs, sub_self]

theorem eq_of_mem_ker_of_transitive (hc : S.IsConnected2) (hw : ∀ β ∈ S.nodeSupport2, 0 < w β ∧ w (S.other4 β) = w β)
    {h : S.ι → ℚ} (hh : weightedLaplacian S w h = 0) (i j : S.ι) : h i = h j := by
  have := S.pos
  obtain ⟨m, hm⟩ := Finite.exists_max h
  have key : {i | h i = h m} = Set.univ := by
    refine hc _ ⟨m, rfl⟩ fun β hβ => ?_
    simp only [Set.mem_ofPred_eq] at hβ ⊢
    by_cases hn : β ∈ S.nodeSupport2
    · have h0 := congrFun hh β.1
      rw [constraintMap_apply, Pi.zero_apply] at h0
      have hnn : ∀ b ∈ S.nodeSupport2.filter (fun b => b.1 = β.1),
          0 ≤ w b * (h b.1 - h (S.other4 b).1) := by
        intro b hb
        rw [Finset.mem_filter] at hb
        refine mul_nonneg (hw b hb.1).1.le ?_
        rw [hb.2, hβ]
        linarith [hm (S.other4 b).1]
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 β (Finset.mem_filter.2 ⟨hn, rfl⟩)
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 (hw β hn).1.ne'
      · linarith
    · have ho : S.other4 β = β := by
        by_contra hNonzero
        exact hn (by simp [NodalConfiguration.nodeSupport2, hNonzero])
      rw [ho]
      exact hβ
  have hi : i ∈ {i | h i = h m} := key ▸ Set.mem_univ i
  have hj : j ∈ {i | h i = h m} := key ▸ Set.mem_univ j
  exact hi.trans hj.symm

theorem finrank_ker_le_one (hc : S.IsConnected2) (hw : ∀ β ∈ S.nodeSupport2, 0 < w β ∧ w (S.other4 β) = w β) :
    Module.finrank ℚ (LinearMap.ker (weightedLaplacian S w)) ≤ 1 := by
  obtain ⟨i0⟩ := S.pos
  have hNonzero : (fun _ : S.ι => (1 : ℚ)) ≠ 0 := fun e => one_ne_zero (congrFun e i0)
  have hle : LinearMap.ker (weightedLaplacian S w) ≤ Submodule.span ℚ {fun _ : S.ι => (1 : ℚ)} := by
    intro h hh
    rw [Submodule.mem_span_singleton]
    refine ⟨h i0, funext fun j => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    exact eq_of_mem_ker_of_transitive S w hc hw (LinearMap.mem_ker.1 hh) i0 j
  exact (Submodule.finrank_mono hle).trans (finrank_span_singleton hNonzero).le

theorem range_weighted_laplacian_eq_ker_sum (hc : S.IsConnected2) (hw : ∀ β ∈ S.nodeSupport2, 0 < w β ∧ w (S.other4 β) = w β) :
    LinearMap.range (weightedLaplacian S w) = LinearMap.ker (sumLinearMap S) := by
  obtain ⟨i0⟩ := S.pos
  apply Submodule.eq_of_le_of_finrank_le (range_weighted_laplacian_le_ker_sum S w hw)
  have h1 := LinearMap.finrank_range_add_finrank_ker (weightedLaplacian S w)
  have h2 := LinearMap.finrank_range_add_finrank_ker (sumLinearMap S)
  have h3 : LinearMap.range (sumLinearMap S) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun c => ⟨Pi.single i0 c, ?_⟩
    show ∑ i, Pi.single i0 c i = c
    simp
  rw [h3, finrank_top, Module.finrank_self] at h2
  have h4 := finrank_ker_le_one S w hc hw
  omega

end laplacian_solvable_of_sum_zero

theorem laplacian_solvable_of_sum_zero : FlowSolvabilityStatement := by
  intro L _ S w e hc hw he
  have hm : e ∈ LinearMap.ker (laplacian_solvable_of_sum_zero.sumLinearMap S) := he
  rw [← laplacian_solvable_of_sum_zero.range_weighted_laplacian_eq_ker_sum S w hc hw] at hm
  obtain ⟨h, hh⟩ := hm
  exact ⟨h, fun i => congrFun hh i⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness
