/- Reading edition
Shows that a finite subset of a characteristic zero field misses some small natural
number, chooses an admissible frame with bounded shifts and nonzero coefficients,
selects moment indices with nonzero determinant, and assembles the frame existence
statement. The local name `ramificationIndex` holds a support card bound and
shares its spelling with a field name, so it stays unchanged.
-/

import P.Vojta.F.FiniteMomentVanishingCriterion
import P.SurfaceInequalities.L.LinearConditionsAtAvoidedTriples
import P.SurfaceInequalities.S.SecondInputFromPowerRelation
import P.SurfaceInequalities.G.GermUniquenessOfGenericRoots
import P.SurfaceInequalities.P.PowerRelationConsequence

noncomputable section

namespace ArithmeticCore.Vojta

open Module ValuedFunctionFields IntermediateField Coordinates4 BogomolovMiyaokaYauTheory BogomolovMiyaokaYauTheory.CyclicGraphData BogomolovMiyaokaYauTheory.HasBoundedFibers
open scoped Classical

namespace existsAdmissibleFrame

theorem exists_natCast_not_mem_le_card {k : Type} [Field k] [CharZero k] (T : Finset k) : ∃ l ≤ T.card, ((l : ℕ) : k) ∉ T := by
  obtain ⟨c, h1, h2⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := T)
    (t := (Finset.range (T.card + 1)).image Nat.cast) (by rw [Finset.card_image_of_injective _ Nat.cast_injective]; simp)
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp h1
  exact ⟨l, Nat.lt_succ_iff.mp (Finset.mem_range.mp hl), h2⟩

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K]

theorem choose (cl : FunctionFieldInputs) (hFrameDifferentOrder : GluingAndGenusBound.FrameDifferentOrder) (pd : DegreeAxioms2 k K) (fd : FrameDifferentialAxioms k K) {u : K} {n : ℕ}
    (hj : ∀ c, u ≠ algebraMap k K c) (hn : functionDegree k u ≤ n) : ∃ (l l' : ℕ) (X : Frame k K) (s : ℕ) (b : Fin s → k),
      l ≤ 2 * genus2 k K + 4 * n ∧ l' ≤ 2 * genus2 k K + 4 * n ∧ s ≤ 2 * genus2 k K + 4 * n + 2 ∧ functionDegree k X.x ≤ n ∧
      X.x = l' + (u - l)⁻¹ ∧ GoodReductionData X b ∧ IsSmallOrPlaceValue 2 X b ∧ ∀ i, b i ≠ 0 := by
  have := IsCurveFunctionField.charZero3 (k := k) K
  have ramificationIndex (X : Frame k K) (h : functionDegree k X.x ≤ n) : X.K.support.card ≤ 2 * genus2 k K + 4 * n := by
    have := fd.ramificationIndex X
    rw [show {P | X.K P ≠ 0} = ↑X.K.support by ext; simp, Set.ncard_coe_finset] at this
    omega
  obtain ⟨D₀, h₀⟩ := cl.valMul2 k K _ hj
  let Z : Frame k K := ⟨u, D₀, h₀⟩
  obtain ⟨l, hlBound, hl⟩ := exists_natCast_not_mem_le_card (Z.K.support.image fun y => y.val u)
  have h1 : u - l ≠ 0 := sub_ne_zero.mpr (by simpa using hj l)
  obtain ⟨D, hD⟩ := cl.valMul2 k K (u - l)⁻¹ fun c hc => hj (l + c⁻¹) (by simp [← hc])
  let Y : Frame k K := ⟨_, D, hD⟩
  have hInvLe : functionDegree k (u - l)⁻¹ ≤ n := (pd.inv _).trans_le (le_trans (by simpa using pole_degree_sub_const_le pd u l) hn)
  obtain ⟨l', bl', hl'⟩ := exists_natCast_not_mem_le_card (Y.K.support.image fun y => -y.val (u - l)⁻¹)
  let X : Frame k K := ⟨l' + (u - l)⁻¹, D, by rw [map_add, hD, D.map_natCast, zero_add]⟩
  have dX : functionDegree k X.x ≤ n := (pd.add _ _).trans (by
    have := pd.const l'
    rw [map_natCast] at this
    omega)
  let B : Finset k := {1, 2} ∪ (X.K.support.filter fun y => y.OrderAtLeast3 0 X.x).image fun y => y.val X.x
  have hB (c) : c ∈ B ↔ c = 1 ∨ c = 2 ∨ ∃ y : Place5 k K, y.OrderAtLeast3 0 X.x ∧ X.K y ≠ 0 ∧ y.val X.x = c := by
    simp only [B, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter,
      Finsupp.mem_support_iff, or_assoc, and_assoc, and_left_comm]
  refine ⟨l, l', X, B.card, fun i => B.equivFin.symm i, hlBound.trans (Finset.card_image_le.trans (ramificationIndex Z hn)),
    bl'.trans (Finset.card_image_le.trans (ramificationIndex Y hInvLe)), ?_, dX, rfl,
    ⟨Subtype.val_injective.comp B.equivFin.symm.injective,
    ?_, fun y h h' => ⟨B.equivFin ⟨_, (hB _).mpr (.inr (.inr ⟨y, h, h', rfl⟩))⟩, by simp⟩, fun y => ?_⟩,
    fun i => ?_, fun i h => ?_⟩
  · exact (Finset.card_union_le _ _).trans ((add_le_add Finset.card_le_two (Finset.card_image_le.trans
      ((Finset.card_filter_le _ _).trans (ramificationIndex X dX)))).trans_eq (add_comm _ _))
  · exact (Finset.card_pair (by norm_num : (1 : k) ≠ 2)).ge.trans (Finset.card_le_card Finset.subset_union_left)
  · refine cl.dualSpan k K y _ _ _ (y.bounded_mono232 (m := 0) (by omega) (by simpa using y.ordGe_zero_algebraMap cl.valZero l')) (.inr ?_)
    rw [y.valuation_order_inv cl.existence3 h1]
    by_contra h
    have h2 := (hFrameDifferentOrder k K Z y).2.2 1 (-l) one_ne_zero
    rw [one_smul, map_neg, map_natCast, ← sub_eq_add_neg] at h2
    change y.order3 (u - l) ≠ 0 → Z.K y = y.order3 (u - l) - 1 at h2
    exact hl (Finset.mem_image.mpr ⟨y, Finsupp.mem_support_iff.mpr (by omega),
      (HasWitness.eqOfLe cl (.inr (by rw [map_natCast]; omega))).2⟩)
  · rcases (hB _).mp (B.equivFin.symm i).2 with h | h | h
    exacts [.inl ⟨1, one_le_two, by simpa using h⟩, .inl ⟨2, le_rfl, by simpa using h⟩, .inr h]
  · rcases (hB _).mp (B.equivFin.symm i).2 with h' | h' | ⟨y, hOrderAtLeast, y2, hValEq⟩
    · exact one_ne_zero (h'.symm.trans h)
    · exact two_ne_zero (h'.symm.trans h)
    · have := (HasWitness.sub2 cl ⟨hOrderAtLeast, hValEq.trans h⟩ (.const cl (l' : k))).2
      exact hl' (Finset.mem_image.mpr ⟨y, Finsupp.mem_support_iff.mpr y2, by simpa [X, neg_eq_iff_eq_neg] using this⟩)

theorem exists_profile_moment_det_ne_zero (hMomentFunctional : MomentFunctionalExists) {X : Frame k K} {s : ℕ} {b : Fin s → k} (hb : GoodReductionData X b) {z : Fin 2 → K} {w r N : ℕ}
    {f : Fin r → K} (hf : IsSectionBasis X w f) (hVanishing : ∀ φ ∈ X.R w 0,
      (∀ J : ℕ × ℕ × ℕ, J ≤ (N, N, N) → (J.1 : k) ∉ Set.range b → weightedFiberMoment X z J φ = 0) → φ = 0) :
    ∃ J : Fin r → ℕ × ℕ × ℕ, (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : k) ∉ Set.range b) ∧
      (Matrix.of fun i j => weightedFiberMoment X z (J j) (f i)).det ≠ 0 := by
  have lin (J : ℕ × ℕ × ℕ) (hIndexJ : (J.1 : k) ∉ Set.range b) (a : Fin r → k) :
      weightedFiberMoment X z J (∑ i, a i • f i) = ∑ i, a i * weightedFiberMoment X z J (f i) := by
    obtain ⟨μ, hμ⟩ := hMomentFunctional k K X s b hb z J w hIndexJ
    rw [← hμ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (IsSectionBasis.mem_of_inputs hf i)), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hμ _ (IsSectionBasis.mem_of_inputs hf i), smul_eq_mul]
  let C : Set (Fin r → k) :=
    {c | ∃ J : ℕ × ℕ × ℕ, (J ≤ (N, N, N) ∧ (J.1 : k) ∉ Set.range b) ∧ c = fun i => weightedFiberMoment X z J (f i)}
  have top : Submodule.span k C = ⊤ := by
    by_contra h
    obtain ⟨l, hlNeZero, hl⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
    have h1 := Fintype.linearIndependent_iff.mp hf.1 (fun i => l fun j => if i = j then 1 else 0)
      (hVanishing _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (IsSectionBasis.mem_of_inputs hf i))
        fun J hN hIndexJ => by
          have := hl (Submodule.subset_span ⟨J, ⟨hN, hIndexJ⟩, rfl⟩)
          rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at this
          rw [lin J hIndexJ]
          exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans this)
    exact hlNeZero (LinearMap.ext fun x => by rw [LinearMap.pi_apply_eq_sum_univ]; simp [h1])
  have ex := Submodule.exists_fun_fin_finrank_span_eq k C
  rw [show finrank k (Submodule.span k C) = r by rw [top]; simp] at ex
  obtain ⟨g, g1, -, g2⟩ := ex
  choose J hIndexJ hg using g1
  refine ⟨J, hIndexJ, ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp ?_)).ne_zero⟩
  convert g2 using 1
  exact funext fun j => (hg j).symm

end existsAdmissibleFrame

theorem frame_existence_statement_holds : frameExistenceStatement := by
  intro o hoFact _ _
  have cl := o.point_bound_inputs.saturated_of_lift_base
  have re := consequence_of_power_relation cl o.val.exists_order_set_card_eq_finrank
  have hMomentFunctional := second_input_of_power_relation cl o.val.exists_order_set_card_eq_finrank re
  have hTerm := linear_conditions_avoided_triples o.term.augmentedJacobian4 hMomentFunctional (germ_uniqueness_generic_roots cl o.val o.val.growth6 re)
  refine ⟨fun p => (2 * p.2.1 + p.2.2 + 1) * (2 * p.1 ^ 2 + 2 * p.1) +
    (2 * p.2.1 + p.2.2 + 1) * ((2 * p.1 ^ 2 + 4 * p.1 + 2) * p.1) +
    (p.1 * (p.1 + p.1 * (2 * p.1 * p.1)) + p.1 * (p.1 + p.1 * (2 * p.1 * p.1))) +
    (2 * p.1 ^ 2 + 4 * p.1 + 2 + 2 * p.1), by fun_prop, ?_⟩
  intro K _ _ _ z G g n n₀ n₁ N ⟨hz, hGProp, hGDeg, G2⟩ hg h2 h₀ h₁ hN
  dsimp only at hN
  have pd := hoFact.functionDegree Qbar K
  have fd := hoFact.form Qbar K
  obtain ⟨hn, hnBound, j, hj⟩ := hoFact.coeff_bounds2 Qbar K z G n hz hGProp G2 hGDeg
  obtain ⟨l, l', X, s, b, hlBound, bl', bs, dX, hx, hb, hex, hExt⟩ := existsAdmissibleFrame.choose cl o.point_bound_inputs.compat11 pd fd hj (hn j)
  replace bs : s ≤ 2 * n ^ 2 + 4 * n + 2 := by omega
  have key (w : ℕ) : ∃ e : Fin (dim g w) → K, w ∈ auxiliaryWeights n₀ n₁ → IsSectionBasis X w e ∧ ∃ J : Fin (dim g w) → ℕ × ℕ × ℕ,
      (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : Qbar) ∉ Set.range b) ∧
        ∀ i j, weightedFiberMoment X z (J j) (e i) = if i = j then 1 else 0 := by
    by_cases hw : w ∈ auxiliaryWeights n₀ n₁
    swap
    · exact ⟨0, fun h => absurd h hw⟩
    obtain ⟨hwBound, hwDist⟩ := mem_weights_bounds h₀ h₁ hw
    obtain ⟨f, hf⟩ := (exists_section_bases_of_genus_ge_two o.extendByZero8 X hg h2).2 w hwBound
    obtain ⟨J, h3, h4⟩ := existsAdmissibleFrame.exists_profile_moment_det_ne_zero (N := N) hMomentFunctional hb hf fun φ hφ =>
      existsAdmissibleFrame.eq_zero_of_bounded_profile_moments_vanish pd cl o.val re hb hz hn dX hφ (fd.form X w φ hφ) (le_trans (by gcongr) hN)
    obtain ⟨⟨e, h5, hMomentIdentity⟩, -⟩ := (hTerm Qbar K X s b hb z w _ f hf).2 J (fun j => (h3 j).2) h4
    exact ⟨e, fun _ => ⟨h5, J, h3, hMomentIdentity⟩⟩
  choose e he using key
  have rk : indexWeight X ≤ n := (pd.rank _ (frame_coordinate_ne_algebraMap X)).1.symm.trans_le dX
  have hDegBound : s * (2 * n₀ + n₁ + 1) * indexWeight X ≤ (2 * n₀ + n₁ + 1) * ((2 * n ^ 2 + 4 * n + 2) * n) := by
    rw [mul_comm s, mul_assoc]
    gcongr
  exact ⟨X, s, b, e, fun i => (hex i).imp_left fun ⟨m, h, h'⟩ => ⟨m, by omega, h'⟩, ⟨h2, h₀, h₁⟩, hg,
    ⟨j, l, l', by omega, by omega, hx⟩, hb, hExt, ⟨by unfold IsEvaluationBound; omega, le_rfl⟩, he⟩

end ArithmeticCore.Vojta
