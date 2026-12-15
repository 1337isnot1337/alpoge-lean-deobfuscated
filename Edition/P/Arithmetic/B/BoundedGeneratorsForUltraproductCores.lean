/- Reading edition
Constructs two function field generators with extension and pole degrees bounded by twice
the genus plus two, then uses them in the ultraproduct core construction.
-/

import P.Arithmetic.C.CurveHeightHypothesisChain
import P.Arithmetic.P.PointValuesUnitsAndUltraproducts

noncomputable section
namespace ArithmeticCore.Pipeline.CurveHeightHypotheses
open coordinateData.V Module IntermediateField Filter
open SmoothCurveData SmoothCurveData.WeightedCopyFamily Localization5

namespace BoundedGenerators

section
variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [hasGraphSizeBound K L]

theorem exists_transcendental_finrank_succ (h : LargeDegreeDimensionAndApproximation) (n : ℕ) (hn : 2 * genus2 K L ≤ n) :
    ∃ x : L, Transcendental K x ∧ finrank K⟮x⟯ L = n + 1 := by
  classical
  obtain ⟨t, ht, -⟩ := hasGraphSizeBound.ex (k := K) (F := L)
  obtain ⟨P, -⟩ := exists_place_valuation_sub_constant_lt_one ht 0
  have a := (h K L).1 (Finsupp.single P (n : ℤ)) (by rw [Finsupp.degree_single]; omega)
  have b := (h K L).1 (Finsupp.single P (n + 1 : ℤ)) (by rw [Finsupp.degree_single]; omega)
  rw [Finsupp.degree_single] at a b
  have le : combinedStageValue (Finsupp.single P (n : ℤ)) ≤ combinedStageValue (Finsupp.single P (n + 1 : ℤ)) :=
    divisor_space_mono (Finsupp.single_le_single.2 (by omega))
  obtain ⟨x, x1, hxNotMem9⟩ := SetLike.exists_of_lt (le.lt_of_ne fun e => by
    rw [divisorSpaceDimension, ← e, ← divisorSpaceDimension] at b
    omega)
  have x0 : x ≠ 0 := fun e => hxNotMem9 (e ▸ zero_mem _)
  rw [mem_riemann_roch_iff_neg_le_order x0] at x1 hxNotMem9
  have off : ∀ Q ≠ P, 0 ≤ Q.ord2 x := fun Q q => by simpa [Finsupp.single_eq_of_ne q] using x1 Q
  have o : P.ord2 x = -(n + 1) := by
    have := x1 P
    rw [Finsupp.single_eq_same] at this
    by_contra c
    refine hxNotMem9 fun Q => ?_
    rcases eq_or_ne Q P with rfl | q
    · rw [Finsupp.single_eq_same]; omega
    · simpa [Finsupp.single_eq_of_ne q] using off Q q
  have tr : Transcendental K x := transcendental_iff_not_constant.2 fun ⟨c, e⟩ => by
    rw [← e, P.order_algebraMap] at o
    omega
  have e : (principalDivisorOfFunction K x)⁻ = Finsupp.single P (n + 1 : ℤ) := Finsupp.ext fun Q => by
    change (principalDivisorOfFunction K x Q)⁻ = _
    rw [principal_divisor_apply]
    rcases eq_or_ne Q P with rfl | q
    · rw [Finsupp.single_eq_same, o, negPart_neg, posPart_eq_self.2 (by omega)]
    · rw [Finsupp.single_eq_of_ne q, negPart_eq_zero.2 (off Q q)]
  have := degree_pole_divisor_eq_finrank tr
  rw [e, Finsupp.degree_single] at this
  exact ⟨x, tr, by omega⟩

theorem exists_generating_elements (h : LargeDegreeDimensionAndApproximation) : ∃ x y : L, Transcendental K x ∧ finrank K⟮x⟯ L ≤ 2 * genus2 K L + 2 ∧
    (principalDivisorOfFunction K y)⁻.degree ≤ (2 * genus2 K L + 2 : ℕ) ∧ K⟮x, y⟯ = ⊤ := by
  obtain ⟨x, x1, hxNotMem9⟩ := exists_transcendental_finrank_succ (K := K) (L := L) h _ le_rfl
  obtain ⟨y, hyCondition, y2⟩ := exists_transcendental_finrank_succ (K := K) (L := L) h _ (Nat.le_succ _)
  refine ⟨x, y, x1, by omega, by rw [degree_pole_divisor_eq_finrank hyCondition, y2], finrank_eq_one_iff_eq_top.1 ?_⟩
  have a := finrank_dvd_of_le_left (adjoin.mono K {x} {x, y} (by simp))
  have b := finrank_dvd_of_le_left (adjoin.mono K {y} {x, y} (by simp))
  rw [hxNotMem9] at a
  rw [y2] at b
  exact Nat.dvd_one.1 ((Nat.dvd_add_right a).1 b)

end

theorem has_graph_size_bound_of_finite_extension {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {x : Ω} (tr : Transcendental K x)
    (F : IntermediateField K⟮x⟯ Ω) [FiniteDimensional K⟮x⟯ F] : hasGraphSizeBound K (F.restrictScalars K) := by
  let L : IntermediateField K Ω := F.restrictScalars K
  let t : L := ⟨x, F.algebraMap_mem (AdjoinSimple.gen K x)⟩
  have tt : Transcendental K t := (transcendental_algebraMap_iff (algebraMap L Ω).injective).1 tr
  have e0 : K⟮t⟯.map L.val = K⟮x⟯ := by rw [adjoin_map]; simp [t]
  exact ⟨t, tt, Module.Finite.of_equiv_equiv (A₁ := K⟮x⟯) (B₁ := F)
    ((K⟮t⟯.equivMap L.val).trans (equivOfEq e0)).symm.toRingEquiv (RingEquiv.refl _) (by
      ext a
      obtain ⟨a, rfl⟩ := ((K⟮t⟯.equivMap L.val).trans (equivOfEq e0)).surjective a
      exact congrArg (fun z : K⟮t⟯ => ((z : L) : Ω)) (AlgEquiv.symm_apply_apply _ a))⟩

end BoundedGenerators

open BoundedGenerators in
theorem main_induction (h : WithPeriodRepresentation) : CurveHeightHypotheses.Core := by
  classical
  intro 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hl hψ _ _ _ _ g hg
  choose x y x1 hxNotMem9 hyCondition top using fun k => exists_generating_elements (K := E k) (L := L k) h.hCombination4
  simp only [hg] at hxNotMem9 hyCondition
  have tr := (copy_family_assembly.transcendence2 𝒰 E L K Ω e ℓ he hl hψ x x1).1
  have alg : ∀ (n : ℕ) (w : ∀ k, L k), (∀ᶠ k in 𝒰, (principalDivisorOfFunction (E k) (w k))⁻.degree ≤ n) → IsAlgebraic K⟮ℓ x⟯ (ℓ w) := by
    intro n w hw
    by_cases ev : ∀ᶠ k in 𝒰, w k ∈ Set.range (algebraMap (E k) (L k))
    · have : ∀ k, ∃ a, w k ∈ Set.range (algebraMap (E k) (L k)) → algebraMap (E k) (L k) a = w k := fun k => by
        by_cases c : w k ∈ Set.range (algebraMap (E k) (L k))
        · exact c.imp fun _ a _ => a
        · exact ⟨0, fun c' => (c c').elim⟩
      choose a ha using this
      rw [← (PointValuesAndUnits.ultraproduct_eq_iff_eventually_eq hl).2 (ev.mono ha), ← hψ]
      exact (isAlgebraic_algebraMap _).tower_top _
    rw [← Ultrafilter.eventually_not] at ev
    let N := max n (2 * g + 2)
    have : ∀ k, ∃ G : MvPolynomial (Fin 2) (E k), (G ≠ 0 ∧ G.totalDegree ≤ 2 * N) ∧ ((∀ j,
        Transcendental (E k) (![x, w] j k) ∧ FiniteDimensional (E k)⟮![x, w] j k⟯ (L k) ∧
        finrank (E k)⟮![x, w] j k⟯ (L k) ≤ N) → MvPolynomial.aeval (fun j => ![x, w] j k) G = 0) := fun k => by
      by_cases c : ∀ j, Transcendental (E k) (![x, w] j k) ∧ FiniteDimensional (E k)⟮![x, w] j k⟯ (L k) ∧
        finrank (E k)⟮![x, w] j k⟯ (L k) ≤ N
      · obtain ⟨G, a1, a2, a3⟩ := copy_family_assembly.minimalVectorConjugates _ _ _ _ c
        exact ⟨G, ⟨a1, a2⟩, fun _ => a3⟩
      · exact ⟨1, ⟨one_ne_zero, by simp⟩, fun c' => (c c').elim⟩
    choose G g1 g2 using this
    obtain ⟨G', a1, -, -, hGSpec⟩ := copy_family_assembly.growthTransfer 𝒰 E L K Ω e ℓ he hl hψ _ G g1
    refine ((copy_family_assembly.vectorProperties K Ω 0 (fun i => ℓ (![x, w] i)) G').2 0 tr).1 a1 ((hGSpec _).trans ((hl.2 _).2 ?_)) 1
    filter_upwards [ev, hw] with k a b
    have t := transcendental_iff_not_constant.2 a
    rw [degree_pole_divisor_eq_finrank t, Nat.cast_le] at b
    exact g2 k (Fin.forall_fin_two.2 ⟨⟨x1 k, finite_dimensional_over_parameter (x1 k), (hxNotMem9 k).trans (le_max_right _ _)⟩, t, finite_dimensional_over_parameter t,
      b.trans (le_max_left _ _)⟩)
  have ay := alg _ y (.of_forall hyCondition)
  let F : IntermediateField K⟮ℓ x⟯ Ω := K⟮ℓ x⟯⟮ℓ y⟯
  have fin : FiniteDimensional K⟮ℓ x⟯ F := adjoin.finiteDimensional ay.isIntegral
  have hx : ℓ x ∈ F.restrictScalars K := F.algebraMap_mem (AdjoinSimple.gen K (ℓ x))
  have cl : ∀ z, IsAlgebraic K⟮ℓ x⟯ z → z ∈ F.restrictScalars K := fun z hz => by
    refine (sup_le (adjoin_simple_le_iff.2 hx) (adjoin_le_iff.2 (Set.range_subset_iff.2 ?_)) : _ ≤ F.restrictScalars K)
      (copy_family_assembly.tupleEstimate 𝒰 E L K Ω e ℓ he hl hψ x (2 * g + 2) 2 ![x, y]
        (fun k => ⟨x1 k, finite_dimensional_over_parameter (x1 k), hxNotMem9 k, top_le_iff.1 ((top k).ge.trans (adjoin.mono _ _ _ ?_))⟩)
        (Fin.forall_fin_two.2 ⟨isAlgebraic_algebraMap (AdjoinSimple.gen K (ℓ x)), ay⟩) z hz)
    · exact Fin.forall_fin_two.2 ⟨hx, mem_adjoin_simple_self K⟮ℓ x⟯ (ℓ y)⟩
    · exact Set.pair_subset ⟨0, rfl⟩ ⟨1, rfl⟩
  exact ⟨F.restrictScalars K, has_graph_size_bound_of_finite_extension tr F, fun z hz => cl z ((show IsAlgebraic F z from hz).restrictScalars _),
    fun n w hw => cl _ (alg n w hw)⟩

end ArithmeticCore.Pipeline.CurveHeightHypotheses
