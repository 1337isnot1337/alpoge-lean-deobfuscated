/- Reading edition
Shows that the span norm of a finite set lying in every local lattice yields a restriction
datum and exposed generators, then assembles these inputs into a downstream lattice
statement.
-/

import P.SurfaceInequalities.P.ProductSetCongruenceSlots
import P.SurfaceInequalities.V.VolumeAndDivisorBasicLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section

variable {L Ω K Y : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] [AddCommGroup Y] [Module Ω Y]
  {t : Ω} {Λ : ValuationSubring K → Set Y}

theorem IsLatticeFamily.sum2 (h : IsLatticeFamily Ω Λ) {V : ValuationSubring K} {b : Valuation Ω ℝ≥0} (hV : IsLocallyApproximable b V) {S : Finset Y}
    {c : Y → Ω} (hc : ∀ s ∈ S, b (c s) ≤ 1) (hS : ∀ s ∈ S, s ∈ Λ V) : ∑ s ∈ S, c s • s ∈ Λ V :=
  Finset.sum_induction _ (· ∈ Λ V) (fun a b ha hb => (h V).2.1 a ha b hb) (h V).1 fun s hs =>
    (h V).2.2 _ (hV _ (hc s hs)) _ (hS s hs)

theorem span_restriction_and_exposed (hG : CoefficientNormProperties) (ht : FunctionFieldBase L t) (h : IsLatticeFamily Ω Λ) (S : Finset Y)
    (hS : ∀ V, Over L Ω V → ∀ s ∈ S, s ∈ Λ V) :
    NormBallContained Λ (fun b : NormalizedPlace L t => spanGauge b.1 (S : Set Y)) (.span Ω (S : Set Y)) ∧
      IsUnitBounded (fun b : NormalizedPlace L t => spanGauge b.1 (S : Set Y)) (.span Ω (S : Set Y)) S := by
  obtain ⟨g1, g2⟩ := hG L Ω t ht Y S
  refine ⟨⟨g1, fun b V hV φ hφ hn => ?_⟩, fun s hs => ⟨Submodule.subset_span hs, fun b => ?_⟩⟩
  · obtain ⟨c, hc, rfl⟩ := (g2 b φ hφ 1).mp hn
    exact h.sum2 hV hc (hS V hV.over)
  · refine (g2 b s (Submodule.subset_span hs) 1).mpr ⟨fun z => if z = s then 1 else 0, fun z _ => ?_, ?_⟩
    · by_cases h : z = s <;> simp [h]
    · simp [ite_smul, Finset.mem_coe.mp hs]

theorem span_norm_le_weightedEdgeTensor (hG : CoefficientNormProperties) (ht : FunctionFieldBase L t) (S : Finset Y) (f : Y →ₗ[Ω] Y) {ν : NormalizedPlace L t → Y → ℝ≥0}
    {U : Submodule Ω Y} (hU : HasGaloisOrthonormalBasis ν U) (hS : ∀ s ∈ S, f s ∈ U ∧ ∀ b, ν b (f s) ≤ 1) :
    ∀ φ ∈ Submodule.span Ω (S : Set Y), f φ ∈ U ∧ ∀ b, ν b (f φ) ≤ spanGauge b.1 (S : Set Y) φ := fun φ hφ => by
  refine ⟨(Submodule.span_le (p := U.comap f)).mpr (fun s hs => (hS s hs).1) hφ, fun b => ?_⟩
  obtain ⟨c, hc, e⟩ := ((hG L Ω t ht Y S).2 b φ hφ _).mp le_rfl
  generalize spanGauge b.1 (S : Set Y) φ = r at hc
  rw [e, map_sum]
  refine sum_le_of_forall_le3 (hU.1 b) _ fun s hs => ?_
  rw [map_smul, norm_smul4 (hU.1 b) _ (hS s hs).1]
  exact ⟨U.smul_mem _ (hS s hs).1, (mul_le_of_le_one_right' ((hS s hs).2 b)).trans (hc s hs)⟩

theorem algebraMap_le_one (b : NormalizedPlace L t) (c : L) : b.1 (algebraMap L Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (b.2.1 c hc).le

end

theorem lattice_restriction_assembly : VolumeLowerBoundReduction := by
  intro ⟨hC, hA⟩ hG hArithmetic hLocal hExistence hFixedDegree L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy J _ ⟨j₀⟩ S₀ S hW
  have := hx.closed
  obtain ⟨E, l, hL⟩ := hLocal L Ω K t x ht hx B hB F y hy
  have hD := hExistence L Ω K t x ht hx B hB F y hy E l hL
  have hSProp : ∀ j, HasNonzero2 (S j) := fun j => (hW j).2.1
  have n0 := (hW j₀).1
  obtain ⟨C, hCBound⟩ := hFixedDegree L Ω K t x ht hx B hB F y hy J S₀ S hW
  refine ⟨max C (scaledIntersection Ω y B (finsetDivisor K S₀) (finsetDivisor K S₀) / 2 -
    avgLogCovolume (fun b : NormalizedPlace L t => spanGauge b.1 (S₀ : Set F)) (.span Ω (S₀ : Set F))), fun α => ?_⟩
  induction α using finsupp_induction_add_single with
  | h0 =>
    intro ν U hI hH
    have hP := slotIndex_of_congruence hArithmetic hL hW j₀ 0
    have e0 : level2 K S₀ S 0 = finsetDivisor K S₀ := by simp [level2, mono]
    have e1 : productSet2 S₀ S 0 = S₀ := by simp [productSet2]
    rw [e0] at hP hI ⊢
    rw [e1] at hH
    obtain ⟨d1, d2⟩ := hD _ hP
    rw [(hL.cl _ n0).1, ← (hW j₀).2.2.1] at d1 d2
    have k := span_norm_le_weightedEdgeTensor hG ht S₀ LinearMap.id hI.1 hH
    have hSpanEq : U = Submodule.span Ω (S₀ : Set F) := le_antisymm (d2 ν U hI).1 fun φ h => (k φ h).1
    have hCardBound22 := volume_le_image_of_injective hA ht (ν' := ν) LinearMap.id (hG L Ω t ht F S₀).1 (by rw [Submodule.map_id, ← hSpanEq]; exact hI.1)
      (fun b v hvMem => (k v hvMem).2 b) fun _ _ h => h
    rw [Submodule.map_id] at hCardBound22
    refine ⟨hSpanEq ▸ d1, ?_⟩
    simp only [Finsupp.zero_apply, Nat.cast_zero, Finset.sum_const_zero, zero_add, mul_one]
    rw [hSpanEq]
    linarith [le_max_right C (scaledIntersection Ω y B (finsetDivisor K S₀) (finsetDivisor K S₀) / 2 -
      avgLogCovolume (fun b : NormalizedPlace L t => spanGauge b.1 (S₀ : Set F)) (.span Ω (S₀ : Set F)))]
  | h α j ih =>
    intro ν U hI hH
    obtain ⟨c, a, ha, h⟩ := hCBound j
    obtain ⟨g1, g2⟩ := span_restriction_and_exposed hG ht (valuationLevelSet_closed (level2 K S₀ S α)) (productSet2 S₀ S α) fun V hV s hs =>
      mem_joinedRays_of_mem_prods n0 hSProp α hV hs
    obtain ⟨hOneLeI, hIhBound⟩ := ih _ _ g1 g2
    obtain ⟨adjointPairs, hCardBound22⟩ := h α _ rfl _ ν _ U g1 hOneLeI hI (span_norm_le_weightedEdgeTensor hG ht _ (LinearMap.mulLeft Ω a) hI.1 fun s hs => by
      have q : ∀ r : S j, algebraMap L Ω (c r) • (s * r) ∈ U ∧ ∀ b, ν b (algebraMap L Ω (c r) • (s * r)) ≤ 1 := fun r => by
        obtain ⟨hMulFirst, hMulSecond⟩ := hH (s * r) (by rw [prods_add_single]; exact Finset.mul_mem_mul hs r.2)
        exact ⟨U.smul_mem _ hMulFirst, fun b => by
          rw [norm_smul4 (hI.1.1 b) _ hMulFirst]; exact mul_le_one' (algebraMap_le_one b _) (hMulSecond b)⟩
      have e : LinearMap.mulLeft Ω a s = ∑ r : S j, algebraMap L Ω (c r) • (s * r) := by
        rw [LinearMap.mulLeft_apply, ha, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ => by rw [Algebra.smul_def]; ring
      rw [e]
      exact ⟨sum_mem fun r _ => (q r).1, fun b => sum_le_of_forall_le3 (hI.1.1 b) _ fun r _ => ⟨(q r).1, (q r).2 b⟩⟩) hH
    refine ⟨adjointPairs, ?_⟩
    have e : ∑ i, ((α + Finsupp.single j 1 : J →₀ ℕ) i : ℝ) = ∑ i, (α i : ℝ) + 1 := by
      simp [Finset.sum_add_distrib, Finsupp.single_apply]
    rw [e]
    linarith [le_max_left C (scaledIntersection Ω y B (finsetDivisor K S₀) (finsetDivisor K S₀) / 2 -
      avgLogCovolume (fun b : NormalizedPlace L t => spanGauge b.1 (S₀ : Set F)) (.span Ω (S₀ : Set F)))]

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
