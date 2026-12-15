/- Reading edition
Expands multiplicative log functions on factored elements, transfers sums over points
above a branch to residue sums, and uses common coordinates to prove symmetry of branch
symbols.
-/

import P.SurfaceInequalities.M.MultiplicativeLogFunctions

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Inter

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace LocalCompatibility

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : NodalConfiguration L}

theorem laurentExpansion {g : F → ℝ} (h : IsMultiplicativeLog g) {e : Ω} {z u : F} (k : ℤ) (m : Ω →₀ ℤ) (he : e ≠ 0) (hz : z ≠ 0)
    (hm : ∀ ξ ∈ m.support, z - algebraMap Ω F ξ ≠ 0) (hu : u ≠ 0) :
    g (e • (z ^ k * m.prod (fun ξ j => (z - algebraMap Ω F ξ) ^ j) * u)) =
      g (algebraMap Ω F e) + k * g z + ∑ ξ ∈ m.support, m ξ * g (z - algebraMap Ω F ξ) + g u := by
  have h1 : ∀ ξ ∈ m.support, (z - algebraMap Ω F ξ) ^ m ξ ≠ 0 := fun ξ hξ => zpow_ne_zero _ (hm ξ hξ)
  have h2 : m.prod (fun ξ j => (z - algebraMap Ω F ξ) ^ j) ≠ 0 := Finset.prod_ne_zero_iff.2 h1
  have h3 := mul_ne_zero (zpow_ne_zero k hz) h2
  rw [Algebra.smul_def, h _ _ ((map_ne_zero _).2 he) (mul_ne_zero h3 hu), h _ _ h3 hu, h _ _ (zpow_ne_zero k hz) h2,
    h.zpow2 hz, Finsupp.prod, h.prod13 _ _ h1, Finset.sum_congr rfl fun ξ hξ => h.zpow2 (hm ξ hξ) (m ξ)]
  ring

theorem transfer {R : Type} [CommRing R] (M : GaussianRayAgreement Ω F S) (β : S.ComponentPlace) (m : Ω →₀ ℤ) (o : Place5 Ω F → ℤ)
    (g : Place5 Ω F → R) (g' : Ω → R) (hm : ∀ ξ ∈ m.support, ∃! x, M.Over x β ∧ x.val (M.par β) = ξ)
    (ho : ∀ x, M.Over x β → o x = m (x.val (M.par β)))
    (hg : ∀ x, M.Over x β → o x ≠ 0 → g x = g' (x.val (M.par β))) :
    ∑ᶠ (x) (_ : M.Over x β), (o x : R) * g x = ∑ ξ ∈ m.support, (m ξ : R) * g' ξ := by
  choose pt hPtSpec3 huniq using hm
  rw [finsum_cond_eq_sum_of_cond_iff (fun x => (o x : R) * g x) (p := fun x => M.Over x β)
    (t := m.support.attach.image fun ξ => pt ξ.1 ξ.2), Finset.sum_image,
    ← Finset.sum_attach m.support]
  · refine Finset.sum_congr rfl fun ξ _ => ?_
    obtain ⟨h1, h2⟩ := hPtSpec3 ξ.1 ξ.2
    have h3 := ho _ h1
    rw [h2] at h3
    rw [hg _ h1 (h3 ▸ Finsupp.mem_support_iff.1 ξ.2), h2, h3]
  · intro ξ _ xiPrime4 _ h
    exact Subtype.ext ((hPtSpec3 ξ.1 ξ.2).2.symm.trans ((congrArg (fun x => Place5.val x (M.par β)) h).trans
      (hPtSpec3 xiPrime4.1 xiPrime4.2).2))
  · intro x hx
    constructor
    · intro h
      have h0 : x.val (M.par β) ∈ m.support := by
        rw [Finsupp.mem_support_iff, ← ho x h]
        rintro h0
        simp [h0] at hx
      exact Finset.mem_image.2 ⟨⟨_, h0⟩, Finset.mem_attach _ _, (huniq _ h0 x ⟨h, rfl⟩).symm⟩
    · intro h
      obtain ⟨ξ, -, rfl⟩ := Finset.mem_image.1 h
      exact (hPtSpec3 ξ.1 ξ.2).1

variable [IsCurveFunctionField Ω F] {t : Ω}

theorem auxiliary_conclusions (k : GaloisBasis) (ht : FunctionFieldBase L t) (X : Frame Ω F) {b : NormalizedPlace L t} {M : GaussianRayAgreement Ω F S} (hM : IsPreModel b.1 M)
    (β : S.ComponentPlace) {f : F} (hf : f ≠ 0) : ∃ (ε : ℝ) (j : ℤ) (m : Ω →₀ ℤ), (β ∉ S.nodeSupport2 → j = 0) ∧
      (∀ ξ ∈ m.support, ∃! x, M.Over x β ∧ x.val (M.par β) = ξ) ∧
      (∀ x, M.Over x β → x.order3 f = m (x.val (M.par β))) ∧ size2 (M.v β.1 f) = ε ∧
      (M.normalizedReductionOrder Ω β f : ℝ) = j + ∑ ξ ∈ m.support, (m ξ : ℝ) ∧
      (β ∈ S.nodeSupport2 → size2 (M.v (S.other4 β).1 f) = ε + j * M.branchLength β + ∑ ξ ∈ m.support, m ξ * size2 (b.1 ξ) ∧
        (M.normalizedReductionOrder Ω (S.other4 β) f : ℝ) = -j) ∧
      ∀ x, M.Over x β → x.order3 f = 0 → size2 (b.1 (x.val f)) =
        ε + j * size2 (b.1 (x.val (M.par β))) + ∑ ξ ∈ m.support, m ξ * size2 (b.1 (x.val (M.par β) - ξ)) := by
  have hC := k.saturated_of_lift_base
  have hV := k.underlying_model_of_model ht hM
  obtain ⟨e, j, m, u, he, hj, hm, hu, rfl, ho⟩ := k.loc.factor L Ω F t ht X b S M hM β f hf
  obtain ⟨-, c2, hCoord, -⟩ := k.loc.coord L Ω F t ht X b S M hM β
  obtain ⟨d1, d2, -⟩ := k.loc.clear L Ω F t ht X b S M hM β
  have hz : M.par β ≠ 0 := fun h => by simp [h] at hCoord
  have hξ : ∀ ξ ∈ m.support, M.par β - algebraMap Ω F ξ ≠ 0 := fun ξ hξ h => by
    have := (d1 ξ (hm ξ hξ)).1
    simp [h] at this
  have hu1 := hu.2 β (by simp)
  have hRealMap : IsMultiplicativeLog fun a => (M.normalizedReductionOrder Ω β a : ℝ) := fun a a' ha ha' => by simp [hV.addMul β a a' ha ha']
  have s1 : ∀ a, M.v β.1 a = 1 → M.normalizedReductionOrder Ω β a = β.2.order3 (M.red β.1 a) := fun a ha => by
    simpa using hV.reduceUnit β a 1 (by simpa using ha)
  have e1 := laurentExpansion hRealMap j m he hz hξ hu.ne_zero8
  simp only [hV.constZero β e he, s1 _ hCoord, (hM.par β).2.1, s1 _ hu1.1,
    β.2.order_eq_zero_of_close_one hC hu1.2] at e1
  rw [Finset.sum_congr rfl (g := fun ξ => (m ξ : ℝ)) fun ξ hξ => by
    rw [s1 _ (d1 ξ (hm ξ hξ)).1, (d1 ξ (hm ξ hξ)).2.1, (hM.par β).2.1]; simp] at e1
  refine ⟨size2 (b.1 e), j, m, hj, fun ξ hξ => c2 ξ (hm ξ hξ), ho, ?_, by simpa using e1, fun hβ => ⟨?_, ?_⟩, ?_⟩
  · have := laurentExpansion (is_multiplicative_log_valuation (M.v β.1)) j m he hz hξ hu.ne_zero8
    rw [Finset.sum_eq_zero fun ξ hξ => by rw [(d1 ξ (hm ξ hξ)).1, neg_log_one, mul_zero]] at this
    simpa [hM.ext, hCoord, hu1.1, neg_log_one] using this
  · have := laurentExpansion (is_multiplicative_log_valuation (M.v (S.other4 β).1)) j m he hz hξ hu.ne_zero8
    rw [Finset.sum_congr rfl (g := fun ξ => (m ξ : ℝ) * size2 (b.1 ξ)) fun ξ hξ => by
      rw [(d1 ξ (hm ξ hξ)).2.2 hβ]] at this
    simpa [hM.ext, hu.partner_valuation_eq_one, neg_log_one, GaussianRayAgreement.branchLength] using this
  · have h1 := k.finsum_over_eq_certificateBoxes ht hM β hf
    have h2 := transfer (R := ℤ) M β m _ (fun _ => 1) (fun _ => 1) (fun ξ hξ => c2 ξ (hm ξ hξ)) ho fun _ _ _ => rfl
    simp only [Int.cast_id, mul_one] at h2
    rw [h2, if_pos hβ] at h1
    have h3 := congrArg (Int.cast : ℤ → ℝ) h1
    push_cast at h3 e1
    linarith
  · intro x hx h0
    have hp : x.OrderAtLeast3 0 (M.par β) := (hM.par β).1.1 x hx
    rw [← lead_of_order_zero b.1 h0, laurentExpansion (lead_is_multiplicative hC b.1 x) j m he hz hξ hu.ne_zero8,
      lead_of_order_zero b.1 (hC.valZero Ω F x e he), x.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul,
      lead_of_order_zero b.1 (hu.1 x hx).1, ValuationNearOne.apply_eq_one_of_close_one b.1 (hu.1 x hx).2, neg_log_one, add_zero]
    congr 1
    · congr 1
      by_cases hβ : β ∈ S.nodeSupport2
      · rw [lead_of_order_zero b.1 (d2 hβ x hx)]
      · simp [hj hβ]
    · refine Finset.sum_congr rfl fun ξ h => ?_
      have hValSub : x.val (M.par β - algebraMap Ω F ξ) = x.val (M.par β) - ξ := by
        rw [x.val_sub18 hC hp (x.ordGe_zero_algebraMap hC.valZero ξ), x.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul]
      have hValSubNeZero : x.val (M.par β) - ξ ≠ 0 := fun h' => Finsupp.mem_support_iff.1 h (by
        rw [← sub_eq_zero.1 h', ← ho x hx, h0])
      rw [lead_of_order_zero b.1 ((x.val_ne_zero_iff2 hC (hξ ξ h)
        (x.bounded_sub8 hC.existence3 hC.dualSpan hp (x.ordGe_zero_algebraMap hC.valZero ξ))).1 (hValSub ▸ hValSubNeZero)), hValSub]

end LocalCompatibility

theorem orbit_index_step_holds : OrbitIndexStep := by
  intro k L Ω F _ _ _ _ _ _ t ht X b S M hM β f f' hf hf' hd
  obtain ⟨ε, j, m, a1, a2, a3, hIterTwoPow, hIterAckFive, hIterAckSix, a7⟩ := LocalCompatibility.auxiliary_conclusions k ht X hM β hf
  obtain ⟨ε', j', m', hScaledLe, hTagCapacity, hIndexCardLe, hCostLe, hSizeLe, hFirstBound, hSecondBound⟩ := LocalCompatibility.auxiliary_conclusions k ht X hM β hf'
  have hs : ∑ ξ ∈ m.support, (m ξ : ℝ) * ∑ xiPrime4 ∈ m'.support, m' xiPrime4 * size2 (b.1 (ξ - xiPrime4)) =
      ∑ xiPrime4 ∈ m'.support, (m' xiPrime4 : ℝ) * ∑ ξ ∈ m.support, m ξ * size2 (b.1 (xiPrime4 - ξ)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xiPrime4 _ => Finset.sum_congr rfl fun ξ _ => ?_
    rw [b.1.map_sub_swap]
    ring
  unfold localIntersectionCorrection
  rw [LocalCompatibility.transfer M β m _ _ (fun ξ => ε' + j' * size2 (b.1 ξ) + ∑ xiPrime4 ∈ m'.support, m' xiPrime4 * size2 (b.1 (ξ - xiPrime4))) a2 a3
      fun x hx h => hSecondBound x hx ((hd x hx).resolve_left h),
    LocalCompatibility.transfer M β m' _ _ (fun ξ => ε + j * size2 (b.1 ξ) + ∑ xiPrime4 ∈ m.support, m xiPrime4 * size2 (b.1 (ξ - xiPrime4))) hTagCapacity hIndexCardLe
      fun x hx h => a7 x hx ((hd x hx).resolve_right h), hIterTwoPow, hCostLe, hIterAckFive, hSizeLe]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_left_comm _ (j : ℝ), mul_left_comm _ (j' : ℝ),
    ← Finset.mul_sum, hs]
  by_cases hβ : β ∈ S.nodeSupport2
  · rw [if_pos hβ, if_pos hβ, (hIterAckSix hβ).1, (hIterAckSix hβ).2, (hFirstBound hβ).1, (hFirstBound hβ).2]
    ring
  · rw [if_neg hβ, if_neg hβ, a1 hβ, hScaledLe hβ]
    push_cast
    ring

end ArithmeticCore.BogomolovMiyaokaYauTheory.Inter
