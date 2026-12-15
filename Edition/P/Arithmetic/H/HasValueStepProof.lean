/- Reading edition
Shows that bounded combinations of powers of the two paired parameters factor as each
parameter times an element of the subring. This feeds the proof of the value step for
reduction models.
-/

import P.Arithmetic.L.LocalModelSkeletonStatements
import P.Arithmetic.R.ResidueOrdersAndOrderSums

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.LocalData

open Module
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] {S : NodalConfiguration L}

theorem sum_pow_eq_par_mul_add (hC : FunctionFieldInputs) {b : Valuation Ω ℝ≥0} {M : GaussianRayAgreement Ω F S} (hM : IsPreModel b M) (β : S.ComponentPlace) (n : ℕ)
    {c c' : ℕ → Ω} (h : ∀ k, b (c k) ≤ 1 ∧ b (c' k) ≤ 1) (A : Subring F) (h1 : M.par β ∈ A)
    (h2 : M.par (S.other4 β) ∈ A) (h3 : ∀ e, b e ≤ 1 → algebraMap Ω F e ∈ A) : ∃ p ∈ A, ∃ q ∈ A,
      ∑ k ∈ Finset.range n, (c k • M.par β ^ (k + 1) + c' k • M.par (S.other4 β) ^ (k + 1)) =
        M.par β * p + M.par (S.other4 β) * q :=
  ⟨_, A.sum_mem fun k _ => A.mul_mem (h3 _ (h k).1) (A.pow_mem h1 k), _,
    A.sum_mem fun k _ => A.mul_mem (h3 _ (h k).2) (A.pow_mem h2 k), by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Algebra.smul_def]
    ring⟩

theorem local_branch_result_of_ground : HasValueStep := by
  intro G hCAux hCAuxAlt L Ω F _ _ _ _ _ _ t hB X b S M hM β
  have hC := G.saturated_of_lift_base
  have hV := hM.toIsReductionModel
  obtain ⟨hCFirst, hCSecond, x1, hx1Spec⟩ := hCAux L Ω F t hB X b S M hM β
  obtain ⟨yParam, -, y1, y2⟩ := hCAux L Ω F t hB X b S M hM (S.other4 β)
  refine ⟨?_, fun a ha => ?_⟩
  · by_cases hβ : β ∈ S.nodeSupport2
    · obtain ⟨c, -, h1, h2⟩ := NormalizedPlace.exists_ne_zero_valuation_between hB b
        ((negLog_pos_iff ((map_ne_zero (M.v (S.other4 β).1)).mpr fun h => by simp [h] at x1)).mp (hx1Spec hβ).1)
      exact (hCSecond c ⟨h2, fun _ => h1⟩).exists.imp fun _ h => h.1
    · exact (hCSecond 0 ⟨by simp, fun h => (hβ h).elim⟩).exists.imp fun _ h => h.1
  let T : F → L → Prop := fun f l => (M.v β.1 f ≤ 1 ∧ β.2.OrderAtLeast3 0 (M.red β.1 f) ∧ β.2.val (M.red β.1 f) = l) ∧
    ∀ x, M.Over x β → x.OrderAtLeast3 0 f ∧ b.1 (x.val f - algebraMap L Ω l) < 1
  have add : ∀ {f g l r}, T f l → T g r → T (f + g) (l + r) := by
    rintro f g _ _ ⟨⟨h1, h2, rfl⟩, h3⟩ ⟨⟨h4, h5, rfl⟩, hgPoints⟩
    refine ⟨⟨hV.val_add_le_one2 h1 h4, ?_⟩, fun x hx => ⟨hC.dualSpan _ _ _ _ _ _ (h3 x hx).1 (hgPoints x hx).1, ?_⟩⟩
    · rw [hV.mulLe _ _ _ h1 h4]
      exact ⟨hC.dualSpan _ _ _ _ _ _ h2 h5, β.2.val_add16 hC.existence3 hC.dualSpan hC.valZero hC.valMul h2 h5⟩
    · rw [x.val_add16 hC.existence3 hC.dualSpan hC.valZero hC.valMul (h3 x hx).1 (hgPoints x hx).1, map_add, add_sub_add_comm]
      exact b.1.map_add_lt (h3 x hx).2 (hgPoints x hx).2
  have mul : ∀ {f g l r}, T f l → T g r → T (f * g) (l * r) := by
    rintro f g l r ⟨⟨h1, h2, e1⟩, h3⟩ ⟨⟨h4, h5, e2⟩, hgPoints⟩
    refine ⟨⟨hV.val_mul_le_one2 h1 h4, ?_⟩, fun x hx => ⟨x.bounded_mul67 hC.existence3 (h3 x hx).1 (hgPoints x hx).1, ?_⟩⟩
    · rw [hV.addLe _ _ _ h1 h4, ← e1, ← e2]
      exact ⟨β.2.bounded_mul67 hC.existence3 h2 h5, β.2.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul h2 h5⟩
    · have g1 := b.1.map_add_le (hgPoints x hx).2.le (b.valuation_algebra_map_le_one12 r)
      rw [sub_add_cancel] at g1
      rw [x.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul (h3 x hx).1 (hgPoints x hx).1, map_mul,
        show x.val f * x.val g - algebraMap L Ω l * algebraMap L Ω r =
          (x.val f - algebraMap L Ω l) * x.val g + (x.val g - algebraMap L Ω r) * algebraMap L Ω l by ring]
      exact b.1.map_add_lt (map_mul b.1 _ _ ▸ mul_lt_one_of_lt_of_le (h3 x hx).2 g1)
        (map_mul b.1 _ _ ▸ mul_lt_one_of_lt_of_le (hgPoints x hx).2 (b.valuation_algebra_map_le_one12 l))
  have mk : ∀ f (l : L), M.v β.1 f ≤ 1 → β.2.OrderAtLeast3 1 (M.red β.1 f - algebraMap L _ l) →
      (∀ x, M.Over x β → x.OrderAtLeast3 0 f ∧ b.1 (x.val f - algebraMap L Ω l) < 1) → T f l := fun f l h1 h2 h3 =>
    ⟨⟨h1, by simpa using hC.dualSpan _ _ _ 0 _ _ (β.2.bounded_mono232 zero_le_one h2) (β.2.ordGe_zero_algebraMap hC.valZero l),
      β.2.val_eq_measure hC.existence3 hC.dualSpan hC.valZero hC.valMul h2⟩, h3⟩
  have hSmallLift : ∀ e, b.1 e ≤ 1 → ∃ l, T (algebraMap Ω F e) l := fun e he => by
    obtain ⟨l, hl⟩ := (G.degreeSub.mean L Ω t hB).residue b e he
    exact ⟨l, mk _ l ((hV.ext _ e).le.trans he) (.inl (sub_eq_zero.mpr (hV.reduce_algebraMap_of_close (b.valuation_algebra_map_le_one12 l) hl)))
      fun x _ => ⟨x.ordGe_zero_algebraMap hC.valZero e, by rwa [x.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul]⟩⟩
  let A : Subring F :=
    { carrier := {f | ∃ l, T f l}
      mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, mul h h'⟩
      add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, add h h'⟩
      one_mem' := by simpa using hSmallLift 1 (by simp)
      zero_mem' := by simpa using hSmallLift 0 (by simp)
      neg_mem' := fun ⟨_, h⟩ => by
        obtain ⟨_, h'⟩ := hSmallLift (-1) (by simp)
        exact ⟨_, by simpa using mul h' h⟩ }
  have hx : M.par β ∈ A := ⟨0, mk _ 0 x1.le (.inr (by simp [(hM.par β).2.1])) fun x hx =>
    ⟨(hM.par β).1.1 x hx, by simpa using (hCFirst x hx).1.1⟩⟩
  have hy : M.par (S.other4 β) ∈ A := by
    by_cases hβ : β ∈ S.nodeSupport2
    swap
    · rwa [S.not_mem_branches_iff.mp hβ]
    have h := (negLog_pos_iff ((map_ne_zero (M.v (S.other4 (S.other4 β)).1)).mpr fun h => by simp [h] at y1)).mp
      (y2 (S.swap_mem_branches_iff.mpr hβ)).1
    rw [S.mapEq] at h
    exact ⟨0, mk _ 0 h.le (.inl (by simpa using (hV.regularMem _ _ h.le).mpr h)) fun x hx =>
      ⟨(hM.par _).1.1 x (M.over_swap_iff.mpr hx), by simpa using (yParam x (M.over_swap_iff.mpr hx)).1.1⟩⟩
  obtain ⟨n, e, c, c', u, he, hc, hu, rfl⟩ := hCAuxAlt L Ω F t hB X b S M hM β a ha
  obtain ⟨p, hp, q, hq, h⟩ := sum_pow_eq_par_mul_add hC hM β n hc A hx hy hSmallLift
  obtain ⟨_, ⟨-, h1, rfl⟩, h2⟩ := A.mul_mem (A.add_mem (hSmallLift e he) (A.add_mem (A.mul_mem hx hp) (A.mul_mem hy hq)))
    ⟨1, mk u 1 hu.mem_coordinateRing.2.1 (by simpa using (hu.2 β (.inl rfl)).2) fun x hx =>
      ⟨hu.mem_coordinateRing.1 x hx, by simpa using (hu.1 x hx).2⟩⟩
  rw [h, ← Algebra.algebraMap_eq_smul_one]
  exact ⟨h1, fun x hx => (h2 x hx).2⟩

end ArithmeticCore.ValuedFunctionFields.LocalData
