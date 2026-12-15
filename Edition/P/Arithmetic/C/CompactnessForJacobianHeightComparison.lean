/- Reading edition
Combines valuation cover compactness, specialization lifts and local Jacobian data to
bound specialized coefficient heights using finitely many logarithmic Jacobians and
auxiliary heights.
-/

import P.Arithmetic.F.FinitenessOverFinitelyGeneratedFields
import P.Arithmetic.F.FinitePlaceLogCorrectionSupport
import P.Arithmetic.D.DerivationClosureOfGeneratedFields
import P.Arithmetic.S.SpecializationBoundsWithBaseCoefficients
import P.Arithmetic.G.GlobalHeightFromPlacewiseEstimates
import P.Arithmetic.V.ValuationCertificatesForJacobianBounds

noncomputable section

open MvPolynomial ArithmeticCore.V ArithmeticCore.V.SchemeSetting2 NumberField Module ArithmeticCore.ImportedLogarithmicSpecialAck.FinitePlaceCertificateBound

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.JacobianHeightComparison

def certificateConstants {k K : Type} {p M c s : ℕ} : ValuationCase k K p M c s → Finset k
  | .const a => {a}
  | _ => ∅

theorem mem_and_val_le_one_of_mem_valuation {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) (O : ValuationSubring K)
    (w : AbsoluteValue F ℝ) (hO : ∀ a ∈ z.A, (a ∈ O ↔ w (z.val a) ≤ 1) ∧ (O.valuation a < 1 ↔ w (z.val a) < 1))
    {a : K} (hd : a ∈ z.A ∨ (a⁻¹ ∈ z.A ∧ z.val a⁻¹ = 0)) (ha : a ∈ O) : a ∈ z.A ∧ w (z.val a) ≤ 1 := by
  rcases hd with h | ⟨h, h0⟩
  · exact ⟨h, (hO a h).1.1 ha⟩
  rcases eq_or_ne a 0 with rfl | ha0
  · have hValZero : z.val 0 = 0 := by rw [val_eq_map_of_mem z (zero_mem _)]; exact map_zero z.φ
    exact ⟨zero_mem _, by rw [hValZero, map_zero]; exact zero_le_one⟩
  exfalso
  have h1 : O.valuation a⁻¹ < 1 := (hO _ h).2.2 (by rw [h0, map_zero]; exact one_pos)
  have h2 : O.valuation a ≤ 1 := (O.valuation_le_one_iff a).2 ha
  have h3 : O.valuation a * O.valuation a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha0, map_one]
  have h4 : O.valuation a * O.valuation a⁻¹ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left zero_le h2) h1
  exact absurd h3 h4.ne

theorem mem_and_val_lt_one_of_valuation_lt {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) (O : ValuationSubring K)
    (w : AbsoluteValue F ℝ) (hO : ∀ a ∈ z.A, (a ∈ O ↔ w (z.val a) ≤ 1) ∧ (O.valuation a < 1 ↔ w (z.val a) < 1))
    {a : K} (hd : a ∈ z.A ∨ (a⁻¹ ∈ z.A ∧ z.val a⁻¹ = 0)) (ha : O.valuation a < 1) : a ∈ z.A ∧ w (z.val a) < 1 := by
  have h := (mem_and_val_le_one_of_mem_valuation z O w hO hd ((O.valuation_le_one_iff a).1 ha.le)).1
  exact ⟨h, (hO a h).2.1 ha⟩

theorem one_le_prod_max_one {F ι : Type} [Field F] (w : AbsoluteValue F ℝ) (S : Finset ι) (g : ι → F) :
    1 ≤ ∏ a ∈ S, max 1 (w (g a)) :=
  Finset.prod_induction _ (fun x => 1 ≤ x) (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
    fun _ _ => le_max_left _ _

theorem prod_max_one_mono {F ι : Type} [Field F] (w : AbsoluteValue F ℝ) {S₁ S₂ : Finset ι} (g : ι → F)
    (h : S₁ ⊆ S₂) : ∏ a ∈ S₁, max 1 (w (g a)) ≤ ∏ a ∈ S₂, max 1 (w (g a)) := by
  classical
  rw [← Finset.prod_sdiff h]
  exact le_mul_of_one_le_left (zero_le_one.trans (one_le_prod_max_one w S₁ g)) (one_le_prod_max_one w _ g)

end ArithmeticCore.ImportedLogarithmicSpecialAck.JacobianHeightComparison

namespace ArithmeticCore.ImportedLogarithmicSpecialAck

open JacobianHeightComparison

theorem jacobian_comparison_of_compactness : SpecializedJacobianComparisonStep := by
  intro compactness hLocalData hConstruct k K _ _ _ _ Y Δ p m τ f hFiberSum
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨-, halg, D, hD, hRRestrict⟩ := hConstruct k K Y Δ p m τ f hFiberSum
  set E : IntermediateField k K := IntermediateField.adjoin k (Set.range τ ∪ Set.range f)
  have hClosedCond := exists_valuation_case_of_restriction Δ D (E : Set K) m f hRRestrict
  obtain ⟨s, hs⟩ := compactness K (ModelValuationCase Δ (p := p)) (checkedIntegralTests Δ D E m f) (checkedStrictTests Δ D E) fun O =>
    let ⟨c, _, hA, hB⟩ := hClosedCond O
    ⟨c, hA, hB⟩
  obtain ⟨u₀, -, hU0Mem, hU0Spec, -⟩ := hRRestrict ⊤ fun _ => trivial
  have hvalid : ∀ (O : ValuationSubring K) c, (∀ b ∈ checkedStrictTests Δ D E c, O.valuation b < 1) → IsStandard Δ D E c := by
    intro O c hB
    by_contra hWitness
    have := hB 1 (by simp [checkedStrictTests, hWitness])
    simp at this
  set U : Finset (Fin p → K) :=
    insert u₀ ((s.filter (IsStandard Δ D E)).biUnion fun c => (eventual_base_mem Δ c).toFinset) with hUDef2
  have hU : ∀ u ∈ U, logJacobian4 D u ≠ 0 ∧ ∀ i, u i ∈ E := by
    intro u hu
    rw [hUDef2, Finset.mem_insert, Finset.mem_biUnion] at hu
    rcases hu with rfl | ⟨c, hc, hu⟩
    · exact ⟨hU0Spec, hU0Mem⟩
    · exact jacobian_ne_zero_and_frame_mem Δ D E (Finset.mem_filter.1 hc).2 (Option.mem_toFinset.1 hu)
  have hStdMemU : ∀ c ∈ s, ∀ u, IsStandard Δ D E c → eventual_base_mem Δ c = some u → u ∈ U := fun c hc u hWitness hu =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨c, Finset.mem_filter.2 ⟨hc, hWitness⟩, Option.mem_toFinset.2 hu⟩)
  set e := U.equivFin
  set upperUnit : Fin U.card → Fin p → K := fun β => (e.symm β).1 with hRowsDef
  have hDetNeZero : ∀ β, logJacobian4 D (upperUnit β) ≠ 0 := fun β => (hU _ (e.symm β).2).1
  have hUnitMem3 : ∀ β i, upperUnit β i ∈ E := fun β => (hU _ (e.symm β).2).2
  have hUnitNeZero : ∀ β i, upperUnit β i ≠ 0 := by
    intro β i h0
    apply hDetNeZero β
    refine Matrix.det_eq_zero_of_column_eq_zero i fun a => ?_
    simp [h0]
  have hDetMemE : ∀ β, logJacobian4 D (upperUnit β) ∈ E := fun β => log_jacobian_mem_adjoin τ f D hD halg (upperUnit β) (hUnitMem3 β)
  have hdom : ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) →
      ∃ β, f i / logJacobian4 D (upperUnit β) ^ m ∈ O := by
    intro i O hk
    obtain ⟨c, hc, hA, hB⟩ := hs O
    have hWitness := hvalid O c hB
    have hsome := frame_isSome_of_strict_tests Δ D (E : Set K) hk hWitness hB
    have hu : eventual_base_mem Δ c = some ((eventual_base_mem Δ c).get hsome) := (Option.some_get hsome).symm
    refine ⟨e ⟨_, hStdMemU c hc _ hWitness hu⟩, ?_⟩
    simp only [hRowsDef, Equiv.symm_apply_apply]
    exact frame_integrality_of_certificate Δ D (E : Set K) m f hWitness hu hA hB i
  choose Sc degrees2 exponents3 hDegreeBound27 hSpec19 using fun i => specialization_bound_with_coeffs (k := k) (fun β => logJacobian4 D (upperUnit β) ^ m) (f i)
    (fun β => pow_ne_zero _ (hDetNeZero β)) (hdom i)
  set constSet : Finset k := (s.filter (IsStandard Δ D E)).biUnion certificateConstants
  have hconst : ∀ a ∈ constSet, ∃ c ∈ s, IsStandard Δ D E c ∧ c = .const a := by
    intro a ha
    obtain ⟨c, hc, ha⟩ := Finset.mem_biUnion.1 ha
    cases c with
    | const b =>
      simp only [certificateConstants, Finset.mem_singleton] at ha
      subst ha
      exact ⟨_, (Finset.mem_filter.1 hc).1, (Finset.mem_filter.1 hc).2, rfl⟩
    | _ => simp [certificateConstants] at ha
  have hParamNe : ∀ a ∈ constSet, a ≠ 0 := by
    intro a ha
    obtain ⟨c, -, hWitness, rfl⟩ := hconst a ha
    exact hWitness
  set S : Finset k := constSet ∪ constSet.image (·⁻¹) ∪ Finset.univ.biUnion Sc
  have hScSub : ∀ i, Sc i ⊆ S := fun i a ha =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ha⟩)
  have hConstMemS : ∀ a ∈ constSet, a ∈ S := fun a ha => Finset.mem_union_left _ (Finset.mem_union_left _ ha)
  have hConstInvMemS : ∀ a ∈ constSet, a⁻¹ ∈ S := fun a ha =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))
  set G₀ : Finset K := Finset.univ.image f ∪ Finset.univ.image (fun i => (f i)⁻¹) ∪
    Finset.univ.biUnion (fun β => {logJacobian4 D (upperUnit β), (logJacobian4 D (upperUnit β))⁻¹} ∪ Finset.univ.image (upperUnit β) ∪
      Finset.univ.image (fun i => (upperUnit β i)⁻¹)) ∪ S.image (algebraMap k K) with hDef11
  set G : Finset K := s.biUnion fun c => checkedIntegralTests Δ D E m f c ∪ checkedStrictTests Δ D E c
  set prodB : ℕ := ∏ i, degrees2 i
  have hOneLe21 : (1 : ℝ) ≤ prodB := by
    have : 1 ≤ prodB := Finset.prod_induction _ (fun x => 1 ≤ x) (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb)
      le_rfl fun i _ => hDegreeBound27 i
    exact_mod_cast this
  have hLeProd : ∀ i, (degrees2 i : ℝ) ≤ prodB := by
    intro i
    have : degrees2 i ∣ prodB := Finset.dvd_prod_of_mem degrees2 (Finset.mem_univ i)
    exact_mod_cast Nat.le_of_dvd (by have := hOneLe21; exact_mod_cast (zero_lt_one.trans_le this)) this
  set sumB : ℕ := ∑ i, exponents3 i
  have hLeSum : ∀ i, exponents3 i ≤ sumB := fun i => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hLogNonneg : 0 ≤ Real.log prodB := Real.log_nonneg hOneLe21
  refine ⟨D, U.card, upperUnit, G, G₀, S, Real.log prodB + sumB + m, hD, fun β => ⟨hDetNeZero β, fun i => ?_⟩, ?_, ?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨β, Finset.mem_univ _,
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩))
  · intro a ha
    simp only [hDef11, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨β, ((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩⟩) | ⟨a, -, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
    · exact inv_mem (IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩))
    · exact hDetMemE β
    · exact inv_mem (hDetMemE β)
    · exact hUnitMem3 β i
    · exact inv_mem (hUnitMem3 β i)
    · exact IntermediateField.algebraMap_mem _ a
  intro F _ _ z T hTSpec hG₀ hAux
  have hfMemA : ∀ i, f i ∈ z.A := fun i => hG₀ _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem f (Finset.mem_univ i)))))
  have mf' : ∀ i, (f i)⁻¹ ∈ z.A := fun i => hG₀ _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun i => (f i)⁻¹) (Finset.mem_univ i)))))
  have hSlotMem : ∀ β, ∀ a ∈ ({logJacobian4 D (upperUnit β), (logJacobian4 D (upperUnit β))⁻¹} ∪ Finset.univ.image (upperUnit β) ∪
      Finset.univ.image (fun i => (upperUnit β i)⁻¹) : Finset K), a ∈ z.A := fun β a ha =>
    hG₀ _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨β, Finset.mem_univ _, ha⟩)))
  have hDetMemA : ∀ β, logJacobian4 D (upperUnit β) ∈ z.A := fun β => hSlotMem β _ (by simp)
  have hDetInvMemA : ∀ β, (logJacobian4 D (upperUnit β))⁻¹ ∈ z.A := fun β => hSlotMem β _ (by simp)
  have mu : ∀ β i, upperUnit β i ∈ z.A := fun β i => hSlotMem β _ (by simp)
  have mu' : ∀ β i, (upperUnit β i)⁻¹ ∈ z.A := fun β i => hSlotMem β _ (by simp)
  have hConstMapMemA : ∀ a ∈ S, algebraMap k K a ∈ z.A := fun a ha =>
    hG₀ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))
  have mG : ∀ c ∈ s, ∀ a ∈ checkedIntegralTests Δ D E m f c ∪ checkedStrictTests Δ D E c, a ∈ G := fun c hc a ha =>
    Finset.mem_biUnion.2 ⟨c, hc, ha⟩
  have hf0NeZero : f 0 ≠ 0 := by
    intro h0
    apply hFiberSum.2.1.1
    simp [power2, h0]
  set J : Fin U.card → F := fun β => z.val (logJacobian4 D (upperUnit β)) with hJDef2
  set unitVals : Fin U.card → Fin p → F := fun β i => z.val (upperUnit β i) with hJacobianDef
  have hJNeZero : ∀ β, J β ≠ 0 := fun β => val_ne_zero_of_inv_mem z (hDetMemA β) (hDetInvMemA β) (hDetNeZero β)
  have hUne : ∀ β i, unitVals β i ≠ 0 := fun β i => val_ne_zero_of_inv_mem z (mu β i) (mu' β i) (hUnitNeZero β i)
  have hValF0NeZero : z.val (f 0) ≠ 0 := val_ne_zero_of_inv_mem z (hfMemA 0) (mf' 0) hf0NeZero
  have : Nonempty (Fin U.card) := ⟨⟨0, Finset.card_pos.2 ⟨u₀, Finset.mem_insert_self _ _⟩⟩⟩
  choose aI haI using fun v : InfinitePlace F => Finite.exists_max fun β => v (J β)
  choose placeIndex4 hbmax using fun w : FinitePlace F => Finite.exists_max fun β => w (J β)
  have hna : ∀ w : FinitePlace F, IsNonarchimedean (w.1 : F → ℝ) := fun w x y => w.add_le x y
  choose localChoice hLocalSpec20 using fun w : FinitePlace F => hLocalData K F z w.1 (hna w)
  choose standardRep hRepFilter hLocalMem2 hRepMem2 using fun w => hs (localChoice w)
  have hStdChoice : ∀ w, IsStandard Δ D E (standardRep w) := fun w => hvalid _ _ (hRepMem2 w)
  set good : FinitePlace F → Prop :=
    fun w => (∀ c ∈ T, w c ≤ 1) ∧ ∀ a ∈ constSet, w (z.val (algebraMap k K a)) = 1
  have hsome : ∀ w, good w → (eventual_base_mem Δ (standardRep w)).isSome := by
    intro w hw
    by_contra hn
    obtain ⟨a, ha⟩ := exists_const_of_frame_none Δ (Option.not_isSome_iff_eq_none.1 hn)
    have hWitness := hStdChoice w
    have hmem : a ∈ constSet := Finset.mem_biUnion.2 ⟨standardRep w, Finset.mem_filter.2 ⟨hRepFilter w, hWitness⟩, by
      rw [ha]; simp [certificateConstants]⟩
    rw [ha] at hWitness
    have hB : algebraMap k K a ∈ checkedStrictTests Δ D E (standardRep w) := by
      rw [ha]; simp [checkedStrictTests, hWitness, strictTests]
    have h1 := (hLocalSpec20 w _ (hConstMapMemA a (hConstMemS a hmem))).2.1 (hRepMem2 w _ hB)
    exact absurd (hw.2 a hmem) h1.ne
  set slotChoice : FinitePlace F → Fin U.card := fun w => if hg : good w then
    e ⟨(eventual_base_mem Δ (standardRep w)).get (hsome w hg), hStdMemU _ (hRepFilter w) _ (hStdChoice w) (Option.some_get _).symm⟩ else placeIndex4 w
    with hSelectDef
  set localHeight : FinitePlace F → ℝ := fun w => Real.log (w (J (slotChoice w))) -
    if ∃ i, w (unitVals (slotChoice w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 with hEDef3
  have hSupportFinite : localHeight.support.Finite := by
    convert finite_support_log_correction J unitVals hJNeZero hUne slotChoice
  have hBadPlaceBound : ∀ w : FinitePlace F, ¬ good w → Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
      ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) + ∑ c ∈ T, Real.posLog (w c) := by
    intro w hw
    have hS0 : 0 ≤ ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) :=
      Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
    have hSizeNonneg2 : 0 ≤ ∑ c ∈ T, Real.posLog (w c) := Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
    by_cases hT : ∀ c ∈ T, w c ≤ 1
    · have : ∃ a ∈ constSet, w (z.val (algebraMap k K a)) ≠ 1 := by
        by_contra h
        push Not at h
        exact hw ⟨hT, h⟩
      obtain ⟨a, ha, hValNe⟩ := this
      rcases hValNe.lt_or_gt with hlt | hgt
      · have hA := hConstMapMemA a (hConstMemS a ha)
        have hA' : (algebraMap k K a)⁻¹ ∈ z.A := by rw [← map_inv₀]; exact hConstMapMemA _ (hConstInvMemS a ha)
        have hValConstNeZero : z.val (algebraMap k K a) ≠ 0 :=
          val_ne_zero_of_inv_mem z hA hA' ((map_ne_zero (algebraMap k K)).2 (hParamNe a ha))
        have hOneLtInv : 1 < w (z.val (algebraMap k K a⁻¹)) := by
          rw [map_inv₀, val_inv_of_mem z hA hA', map_inv₀]
          exact one_lt_inv₀ (FinitePlace.pos_iff.2 hValConstNeZero) |>.2 hlt
        have h1 := log_abs_norm_le_pos_log_of_one_lt2 w hOneLtInv
        have h2 := Finset.single_le_sum (f := fun a => Real.posLog (w (z.val (algebraMap k K a))))
          (fun _ _ => Real.posLog_nonneg) (hConstInvMemS a ha)
        linarith
      · have h1 := log_abs_norm_le_pos_log_of_one_lt2 w hgt
        have h2 := Finset.single_le_sum (f := fun a => Real.posLog (w (z.val (algebraMap k K a))))
          (fun _ _ => Real.posLog_nonneg) (hConstMemS a ha)
        linarith
    · push Not at hT
      obtain ⟨c, hc, hgt⟩ := hT
      have h1 := log_abs_norm_le_pos_log_of_one_lt2 w hgt
      have h2 := Finset.single_le_sum (f := fun c => Real.posLog (w c)) (fun _ _ => Real.posLog_nonneg) hc
      linarith
  have hfin : ∀ w : FinitePlace F, Real.log (⨆ i, w (z.val (f i))) ≤ m * localHeight w +
      (sumB + m) * ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) + m * ∑ c ∈ T, Real.posLog (w c) := by
    intro w
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hS0 : 0 ≤ ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) :=
      Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
    have hSizeNonneg2 : 0 ≤ ∑ c ∈ T, Real.posLog (w c) := Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
    have hCoeffNonneg : (0 : ℝ) ≤ sumB + m := by positivity
    by_cases hg : good w
    · set u := (eventual_base_mem Δ (standardRep w)).get (hsome w hg) with hUDef7
      have hu : eventual_base_mem Δ (standardRep w) = some u := (Option.some_get _).symm
      have hUpperEq2 : upperUnit (slotChoice w) = u := by simp [hSelectDef, hg, hRowsDef, hUDef7]
      have hA : ∀ a ∈ checkedIntegralTests Δ D E m f (standardRep w), a ∈ z.A ∧ w (z.val a) ≤ 1 := fun a ha =>
        mem_and_val_le_one_of_mem_valuation z (localChoice w) w.1 (hLocalSpec20 w) (hTSpec a (mG _ (hRepFilter w) a (Finset.mem_union_left _ ha))) (hLocalMem2 w a ha)
      have hB : ∀ b ∈ checkedStrictTests Δ D E (standardRep w), b ∈ z.A ∧ w (z.val b) < 1 := fun b hb =>
        mem_and_val_lt_one_of_valuation_lt z (localChoice w) w.1 (hLocalSpec20 w) (hTSpec b (mG _ (hRepFilter w) b (Finset.mem_union_right _ hb))) (hRepMem2 w b hb)
      have key := finite_place_bound_of_valuation_case Δ D (E : Set K) m f z w (standardRep w) u (hStdChoice w) hu hA hB hfMemA hValF0NeZero (hUpperEq2 ▸ hDetMemA (slotChoice w))
        (hUpperEq2 ▸ hDetInvMemA (slotChoice w)) (fun i => hUpperEq2 ▸ ⟨mu (slotChoice w) i, mu' (slotChoice w) i⟩) (hAux w hg.1)
      have hT : localHeight w = Real.log (w (z.val (logJacobian4 D u))) -
          if ∃ i, w (z.val (u i)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
        simp only [hEDef3, hJDef2, hJacobianDef, hUpperEq2]
      rw [hT]
      nlinarith
    · have hUpperEq2 : slotChoice w = placeIndex4 w := by simp [hSelectDef, hg]
      set P := ∏ a ∈ S, max 1 (w (z.val (algebraMap k K a)))
      have hP1 : 1 ≤ P := one_le_prod_max_one w.1 S _
      have hValPos13 : 0 < w (J (placeIndex4 w)) := FinitePlace.pos_iff.2 (hJNeZero _)
      have hb : ∀ i, 1 * w (z.val (f i)) ≤ P ^ sumB * w (J (placeIndex4 w)) ^ m := by
        intro i
        have h := (hSpec19 i F z (hfMemA i) (mf' i) (fun β => pow_mem (hDetMemA β) m) (fun a ha => hConstMapMemA a (hScSub i ha)) w.1).2
          (hna w)
        have hsup : (⨆ β, w.1 (z.val (logJacobian4 D (upperUnit β) ^ m))) ≤ w (J (placeIndex4 w)) ^ m := by
          refine ciSup_le fun β => ?_
          rw [val_pow_of_mem4 z (hDetMemA β), map_pow]
          exact pow_le_pow_left₀ (apply_nonneg _ _) (hbmax w β) m
        have hPi : (∏ a ∈ Sc i, max 1 (w.1 (z.val (algebraMap k K a)))) ^ exponents3 i ≤ P ^ sumB :=
          (pow_le_pow_left₀ (zero_le_one.trans (one_le_prod_max_one w.1 _ _)) (prod_max_one_mono w.1 _ (hScSub i))
            _).trans (pow_le_pow_right₀ hP1 (hLeSum i))
        rw [one_mul]
        refine h.trans (mul_le_mul hPi hsup (Real.iSup_nonneg fun _ => apply_nonneg _ _) (by positivity))
      have key := log_sup_le_of_mul_le_mul_pow w.1 (fun i => z.val (f i)) hValF0NeZero one_pos (by positivity) hValPos13 m hb
      have hLogP : Real.log P = ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) :=
        log_prod_max_one_eq_sum_posLog w.1 S fun a => z.val (algebraMap k K a)
      rw [Real.log_one, sub_zero, Real.log_pow, hLogP] at key
      have hT : Real.log (w (J (placeIndex4 w))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ localHeight w := by
        have h0 : 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
          (Real.log_pos (one_lt_abs_norm_maximal_ideal3 w)).le
        simp only [hEDef3, hUpperEq2]
        split_ifs <;> linarith
      have hN := hBadPlaceBound w hg
      have e1 := mul_le_mul_of_nonneg_left hT hm0
      have e2 := mul_le_mul_of_nonneg_left hN hm0
      have hLogSupLe : Real.log (⨆ i, w (z.val (f i))) ≤
          sumB * ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) + m * Real.log (w (J (placeIndex4 w))) := key
      rw [mul_sub] at e1
      rw [mul_add] at e2
      have hMulNonneg := mul_nonneg hm0 hS0
      rw [add_mul]
      linarith
  have hinf : ∀ v : InfinitePlace F, Real.log (⨆ i, v (z.val (f i))) ≤ Real.log prodB +
      sumB * ∑ a ∈ S, Real.posLog (v (z.val (algebraMap k K a))) + m * Real.log (v (J (aI v))) := by
    intro v
    set P := ∏ a ∈ S, max 1 (v.1 (z.val (algebraMap k K a)))
    have hP1 : 1 ≤ P := one_le_prod_max_one v.1 S _
    have hValPos13 : 0 < v (J (aI v)) := v.pos_iff.2 (hJNeZero _)
    have hb : ∀ i, 1 * v.1 (z.val (f i)) ≤ (prodB * P ^ sumB) * v (J (aI v)) ^ m := by
      intro i
      have h := (hSpec19 i F z (hfMemA i) (mf' i) (fun β => pow_mem (hDetMemA β) m) (fun a ha => hConstMapMemA a (hScSub i ha)) v.1).1
      have hsup : (⨆ β, v.1 (z.val (logJacobian4 D (upperUnit β) ^ m))) ≤ v (J (aI v)) ^ m := by
        refine ciSup_le fun β => ?_
        rw [val_pow_of_mem4 z (hDetMemA β), map_pow]
        exact pow_le_pow_left₀ (apply_nonneg _ _) (haI v β) m
      have hPi : (∏ a ∈ Sc i, max 1 (v.1 (z.val (algebraMap k K a)))) ^ exponents3 i ≤ P ^ sumB :=
        (pow_le_pow_left₀ (zero_le_one.trans (one_le_prod_max_one v.1 _ _)) (prod_max_one_mono v.1 _ (hScSub i))
          _).trans (pow_le_pow_right₀ hP1 (hLeSum i))
      rw [one_mul]
      refine h.trans (mul_le_mul (mul_le_mul (hLeProd i) hPi (by positivity) (by positivity)) hsup
        (Real.iSup_nonneg fun _ => apply_nonneg _ _) (by positivity))
    have key := log_sup_le_of_mul_le_mul_pow v.1 (fun i => z.val (f i)) hValF0NeZero one_pos (by positivity) hValPos13 m hb
    have hLogP : Real.log P = ∑ a ∈ S, Real.posLog (v (z.val (algebraMap k K a))) :=
      log_prod_max_one_eq_sum_posLog v.1 S fun a => z.val (algebraMap k K a)
    rw [Real.log_one, sub_zero, Real.log_mul (by positivity) (by positivity), Real.log_pow, hLogP] at key
    exact key
  have hProductFormula := log_height_le_of_placewise_bounds (fun i => z.val (f i)) hValF0NeZero (fun v => Real.log (v (J (aI v)))) localHeight hSupportFinite S
    (fun a => z.val (algebraMap k K a)) T (Real.log prodB) sumB m hLogNonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) hinf hfin
  refine ⟨aI, slotChoice, hProductFormula.trans_eq ?_⟩
  simp only [placeLogSum, hEDef3, hJDef2, hJacobianDef]

end ArithmeticCore.ImportedLogarithmicSpecialAck
