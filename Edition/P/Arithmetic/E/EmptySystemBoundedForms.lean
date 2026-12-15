/- Reading edition
Proves transitivity of model refinement, defines localized subalgebras, transfers centres
and bigness along refinements and monotone measures, and concludes that the empty weighted
system has bounded forms.
-/

import P.Arithmetic.L.LocalRingsOfAffineCharts
import P.Arithmetic.P.PluriformProofDependencyGraph

noncomputable section

namespace ArithmeticCore.PluriformRegularity

open ArithmeticCore.V.SchemeSetting2

namespace empty_system_forms_bounded

open scoped ENNReal

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem mem_local_ring_of_mem_chart2 (X : ImportedModel L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.chart2 b)) {y : K}
    (hy : y ∈ X.chart2 b) : y ∈ X.localRing2 b q :=
  ⟨1, Ideal.one_notMem q.asIdeal, by simpa using hy⟩

theorem tower_matches_trans {X Y Z : ImportedModel L K} (h1 : RefinesCharts X Y) (h2 : RefinesCharts Y Z) : RefinesCharts X Z := by
  intro b
  obtain ⟨chartIndex, hb1⟩ := h1 b
  obtain ⟨baseIdx, hChartSub⟩ := h2 chartIndex
  exact ⟨baseIdx, hChartSub.trans hb1⟩

def localizedSubalgebra (A : Subalgebra L K) (Q : Ideal A) [hQ : Q.IsPrime] : Subalgebra L K where
  carrier := {y | ∃ s : A, s ∉ Q ∧ (s : K) * y ∈ A}
  mul_mem' := by
    rintro y z ⟨s, hs, hsy⟩ ⟨t, ht, htEq3⟩
    refine ⟨s * t, fun h => (hQ.mem_or_mem h).elim hs ht, ?_⟩
    have := A.mul_mem hsy htEq3
    convert this using 1
    push_cast
    ring
  add_mem' := by
    rintro y z ⟨s, hs, hsy⟩ ⟨t, ht, htEq3⟩
    refine ⟨s * t, fun h => (hQ.mem_or_mem h).elim hs ht, ?_⟩
    have := A.add_mem (A.mul_mem t.2 hsy) (A.mul_mem s.2 htEq3)
    convert this using 1
    push_cast
    ring
  algebraMap_mem' r := ⟨1, Ideal.one_notMem Q, by simp⟩
  one_mem' := ⟨1, Ideal.one_notMem Q, by simp⟩
  zero_mem' := ⟨1, Ideal.one_notMem Q, by simp⟩

def toCoordPolynomial (A : Subalgebra L K) (O : ValuationSubring K) (hA : ∀ a ∈ A, a ∈ O) : A →+* O where
  toFun a := ⟨a, hA a a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem valuation_eq_one_of_mem_and_inv_mem2 (O : ValuationSubring K) {z : K} (hzNe17 : z ≠ 0) (hz : z ∈ O)
    (hz' : z⁻¹ ∈ O) :
    O.valuation z = 1 := by
  have hu : IsUnit (⟨z, hz⟩ : O) :=
    isUnit_iff_exists_inv.2 ⟨⟨z⁻¹, hz'⟩, Subtype.ext (by simp [mul_inv_cancel₀ hzNe17])⟩
  exact (O.valuation_eq_one_iff _).1 hu

theorem model_center_of_refinement (hC : ExistsClosedPointLocalRingSubset) (X X' : ImportedModel L K) (hRefines4 : RefinesCharts X' X) (O : ValuationSubring K)
    (hO : IsModelCenter X O) : IsModelCenter X' O := by
  obtain ⟨hOSpec, b, q, hChartEq⟩ := hO
  have hmem : ∀ y, y ∈ O ↔ y ∈ X.localRing2 b q := fun y => by
    rw [← SetLike.mem_coe, hChartEq]
  have hChartSubsetO : ∀ y ∈ X.chart2 b, y ∈ O := fun y hy => (hmem y).2 (mem_local_ring_of_mem_chart2 X b q hy)
  have hL : ∀ a : L, algebraMap L K a ∈ O := fun a => hChartSubsetO _ (Subalgebra.algebraMap_mem _ a)
  obtain ⟨b', q', -, hq'⟩ := hC L K X' O hL
  have hA : ∀ y ∈ X'.chart2 b', y ∈ O := fun y hy => hq' (mem_local_ring_of_mem_chart2 X' b' q' hy)
  obtain ⟨baseIdx, hChartSub⟩ := hRefines4 b'
  let P : PrimeSpectrum (X'.chart2 b') :=
    ⟨Ideal.comap (toCoordPolynomial _ O hA) (IsLocalRing.maximalIdeal O), inferInstance⟩
  have hP : ∀ a : X'.chart2 b', a ∈ P.asIdeal ↔ O.valuation (a : K) < 1 := fun a =>
    O.valuation_lt_one_iff (toCoordPolynomial _ O hA a)
  have hValOneOfNotMem : ∀ a : X'.chart2 b', a ∉ P.asIdeal → O.valuation (a : K) = 1 := fun a ha =>
    le_antisymm (O.valuation_le_one (toCoordPolynomial _ O hA a)) (not_lt.1 fun h => ha ((hP a).2 h))
  let S := localizedSubalgebra (X'.chart2 b') P.asIdeal
  have hSA : ∀ y ∈ X'.chart2 b', y ∈ S := fun y hy =>
    ⟨1, Ideal.one_notMem _, by simpa using hy⟩
  have hInvMemS : ∀ y ∈ S, O.valuation y = 1 → y⁻¹ ∈ S := by
    rintro y ⟨t, ht, hRepEq⟩ hy
    refine ⟨⟨_, hRepEq⟩, fun h => ?_, ?_⟩
    · have h1 := (hP _).1 h
      simp only [map_mul, hValOneOfNotMem t ht, hy, one_mul, lt_self_iff_false] at h1
    · have hy0 : y ≠ 0 := fun h0 => by simp [h0] at hy
      simp [mul_assoc, mul_inv_cancel₀ hy0]
  have hx0 : ∀ i, X.x i ≠ 0 := X.x_ne
  have hChartLeS : X.chart2 b ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    have hi : X.x i / X.x baseIdx ∈ X'.chart2 b' := hChartSub (Algebra.subset_adjoin ⟨i, rfl⟩)
    have hRatioMemChart : X.x b / X.x baseIdx ∈ X'.chart2 b' := hChartSub (Algebra.subset_adjoin ⟨b, rfl⟩)
    have hRatioValOne : O.valuation (X.x b / X.x baseIdx) = 1 := by
      refine valuation_eq_one_of_mem_and_inv_mem2 O (div_ne_zero (hx0 b) (hx0 baseIdx)) (hA _ hRatioMemChart) ?_
      rw [inv_div]
      exact hChartSubsetO _ (Algebra.subset_adjoin ⟨baseIdx, rfl⟩)
    have key : X.x i / X.x b = X.x i / X.x baseIdx * (X.x b / X.x baseIdx)⁻¹ := by
      rw [inv_div, div_mul_div_comm, mul_comm (X.x baseIdx) (X.x b), mul_div_mul_right _ _ (hx0 baseIdx)]
    show X.x i / X.x b ∈ S
    rw [key]
    exact S.mul_mem (hSA _ hi) (hInvMemS _ (hSA _ hRatioMemChart) hRatioValOne)
  refine ⟨hOSpec, b', P, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨s, hs, hsy⟩ := (hmem y).1 hy
    have hs0 : (s : K) ≠ 0 := fun h => hs (by
      have : s = 0 := Subtype.ext h
      rw [this]
      exact q.asIdeal.zero_mem)
    have hInvSMem : (s : K)⁻¹ ∈ O := (hmem _).2
      ⟨s, hs, by rw [mul_inv_cancel₀ hs0]; exact (X.chart2 b).one_mem⟩
    have hValOne29 : O.valuation (s : K) = 1 := valuation_eq_one_of_mem_and_inv_mem2 O hs0 (hChartSubsetO _ s.2) hInvSMem
    have : y = (s * y) * (s : K)⁻¹ := by field_simp
    rw [this]
    exact S.mul_mem (hChartLeS hsy) (hInvMemS _ (hChartLeS s.2) hValOne29)
  · rintro ⟨s, hs, hsy⟩
    have hValOne29 := hValOneOfNotMem s hs
    have hs0 : (s : K) ≠ 0 := fun h => by simp [h] at hValOne29
    have : y = ((s : K) * y) * (s : K)⁻¹ := by field_simp
    change y ∈ O
    rw [this]
    refine O.mul_mem _ _ (hA _ hsy) (O.mem_of_valuation_le_one _ ?_)
    rw [map_inv₀, hValOne29, inv_one]

theorem is_big_mono {E : Type} [Field E] [Algebra L E] (Y : ImportedModel L E)
    {μ μ' : ValuationSubring E → ℝ≥0∞} (h : ∀ D, μ' D ≤ μ D) {p : ℕ}
    (hB : HasIndependentRegularPluriForms Y μ' p) :
    HasIndependentRegularPluriForms Y μ p := by
  obtain ⟨m, ω, hind, hω⟩ := hB
  refine ⟨m, ω, hind, fun i D hD => ?_⟩
  obtain ⟨u, a, hu, ha, hreg⟩ := hω i D hD
  refine ⟨u, a, hu, le_trans ?_ ha, hreg⟩
  gcongr
  exact h D

theorem one_le_divisor_multiplicity (X : ImportedModel L K) (Δ : WeightedEquationSystem X) (O : ValuationSubring K) :
    1 ≤ orbifoldWeight Δ O := by
  unfold orbifoldWeight
  exact le_sup_left

theorem ramified_weight_mono (X X' : ImportedModel L K) (E : IntermediateField L K)
    (μ μ' : ValuationSubring K → ℝ≥0∞) (hμ : ∀ O, μ' O ≤ μ O)
    (hX : ∀ O, IsModelCenter X O → IsModelCenter X' O) (D : ValuationSubring E) :
    ramifiedWeight X' μ' E D ≤ ramifiedWeight X μ E D := by
  unfold ramifiedWeight
  refine le_iInf fun O => le_iInf fun e => le_iInf fun h => ?_
  refine iInf_le_of_le O <| iInf_le_of_le e <| iInf_le_of_le ⟨hX O h.1, h.2⟩ ?_
  gcongr
  exact hμ O

theorem exists_greatest_of_total_preorder {n : ℕ} (r : Fin (n + 1) → Fin (n + 1) → Prop) (hrefl : ∀ i, r i i)
    (hTotal3 : ∀ i j, r i j ∨ r j i) (hTrans3 : ∀ i j k, r i j → r j k → r i k) :
    ∃ c, ∀ i, r i c := by
  classical
  obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ
    (fun c => (Finset.univ.filter fun i => r i c).card) Finset.univ_nonempty
  refine ⟨c, fun i => ?_⟩
  by_contra h
  have hci := (hTotal3 i c).resolve_left h
  have hsub : (Finset.univ.filter fun j => r j c) ⊆ Finset.univ.filter fun j => r j i := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hTrans3 _ _ _ hj hci
  have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2
    ⟨i, by simp [hrefl], by simpa using h⟩)
  exact absurd (hc i (Finset.mem_univ _)) (not_le.2 hlt)

end empty_system_forms_bounded

open empty_system_forms_bounded in
theorem empty_system_forms_bounded : EmptySystemBoundedStep := by
  intro hS hC hR L K _ _ _ _ X E hE
  classical
  obtain ⟨hYPow, p, hp, hTraceHeightBound, hYSpec⟩ := hE
  refine ⟨hYPow, p, hp, hTraceHeightBound, fun Y hY => ?_⟩
  obtain ⟨Y', hYBase, hY'⟩ := hR L K X (Finset.univ.image
    fun indexPair : Fin (Y.M + 1) × Fin (Y.M + 1) => (Y.x indexPair.1 : K) / (Y.x indexPair.2 : K))
  obtain ⟨X', hXBase, hXSpec9⟩ := hS L K Y'
  have hx : ∀ i, (Y.x i : K) ≠ 0 := fun i h => Y.x_ne i (by simpa using h)
  have hChartRelation : ModelDominates X' Y := by
    intro b q
    obtain ⟨b', hb'⟩ := hXSpec9 b
    obtain ⟨c, hc⟩ := exists_greatest_of_total_preorder (fun i j => (Y.x i : K) / (Y.x j : K) ∈ Y'.chart2 b')
      (fun i => by rw [div_self (hx i)]; exact (Y'.chart2 b').one_mem)
      (fun i j => by
        have := hY' b' _ (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩)
        rwa [inv_div] at this)
      (fun i j k hij hjk => by
        have := (Y'.chart2 b').mul_mem hij hjk
        rwa [div_mul_div_comm, mul_comm (Y.x i : K), mul_div_mul_left _ _ (hx j)] at this)
    exact ⟨c, fun i => mem_local_ring_of_mem_chart2 X' b q (hb' (by push_cast; exact hc i))⟩
  have hX : ∀ O, IsModelCenter X O → IsModelCenter X' O := fun O hO =>
    model_center_of_refinement hC X X' (tower_matches_trans hXSpec9 hYBase) O hO
  exact is_big_mono Y (fun D => ramified_weight_mono X X' E _ _ (fun O => one_le_divisor_multiplicity X _ O) hX D)
    (hYSpec X' Y hXBase hY hChartRelation)

end ArithmeticCore.PluriformRegularity
