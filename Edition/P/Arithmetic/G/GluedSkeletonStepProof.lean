/- Reading edition
Proves the glued skeleton step from the closure hypothesis. The node inclusion from each
component's places into the disjoint union of places is injective.
-/

import P.Arithmetic.L.LocalModelSkeletonStatements
import P.Arithmetic.G.GaussPointAndNodeFiberLemmas
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.LocalData

open Module
open scoped NNReal Classical

theorem glued_skeleton_holds : GluedSkeletonStep := by
  intro hC L _ S
  have inj : ∀ i, Function.Injective fun P : Place5 L (S.K i) => (⟨i, P⟩ : S.ComponentPlace) := fun i _ _ h =>
    eq_of_heq (Sigma.mk.inj h).2
  have hIndicatorEq : ∀ i P, S.indicatorDivisor i P = if ⟨i, P⟩ ∈ S.nodeSupport2 then 1 else 0 := fun i P =>
    Divisor2.assemble_apply _ ((S.nodeSupport2.preimage _ (inj i).injOn).finite_toSet.subset fun Q h => by simpa using h) P
  have ge : ∀ β, S.gen β ≠ 0 ∧ β.2.order3 (S.gen β) = (S.X β.1).K β.2 + S.indicatorDivisor β.1 β.2 := fun β => by
    have p1 := β.2.order_uniformizer hC.valNeZero
    have p0 := β.2.uniformizer_ne_zero4 hC.valNeZero
    obtain ⟨d0, d1⟩ := (S.X β.1).canonical_order_eq_neg_order_deriv hC.valZero hC.valMul2 hC.valInv hC.valSub2 β.2 p1
    rw [NodalConfiguration.gen, hIndicatorEq, d1]
    split_ifs
    · exact ⟨div_ne_zero p0 d0, by rw [β.2.order_div9 hC.existence3 p0 d0, p1]; ring⟩
    · exact ⟨div_ne_zero one_ne_zero d0, by rw [β.2.order_div9 hC.existence3 one_ne_zero d0, β.2.order_one13 hC.existence3]; ring⟩
  refine ⟨fun i => ?_, hIndicatorEq, ge, fun n E q hE => ?_⟩
  · rw [NodalConfiguration.d, Divisor2.degree_add3, hC.degreeAdd, Divisor2.indexWeight, Finsupp.sum_of_support_subset _
      (s := S.nodeSupport2.preimage _ (inj i).injOn) (fun P h => by simpa [hIndicatorEq] using h) _ fun _ _ => rfl,
      Finset.sum_congr rfl fun P h => (hIndicatorEq i P).trans (if_pos (Finset.mem_preimage.mp h)), Finset.sum_const,
      Finset.card_preimage, nsmul_one, NodalConfiguration.val]
    congr 3
    exact Finset.filter_congr fun β _ => ⟨fun ⟨_, h⟩ => h ▸ rfl, fun h => h ▸ ⟨β.2, rfl⟩⟩
  have reg : ∀ {q : ∀ i, S.K i}, (∀ i, q i ∈ (S.X i).R n (n • S.indicatorDivisor i + E i)) → ∀ β ∈ S.nodeSupport2,
      β.2.OrderAtLeast3 0 (q β.1 * S.gen β ^ n) := fun h β hβ => by
    have := β.2.bounded_mul67 hC.existence3 ((hC.spaceMono _ _ _ _).mp (h β.1) β.2) (.inr (le_refl (β.2.order3 (S.gen β ^ n))))
    rw [β.2.order_zpow2 hC.existence3 (ge β).1, (ge β).2] at this
    simpa [hE β hβ, mul_add] using this
  let U : Submodule L (∀ i, S.K i) :=
    { carrier := {q | (∀ i, q i ∈ (S.X i).R n (n • S.indicatorDivisor i + E i)) ∧ ∀ β ∈ S.nodeSupport2,
        β.2.val (q β.1 * S.gen β ^ n) = (-1) ^ n * (S.other4 β).2.val (q (S.other4 β).1 * S.gen (S.other4 β) ^ n)}
      add_mem' := fun h h' => ⟨fun i => add_mem (h.1 i) (h'.1 i), fun β hβ => by
        have va := fun γ hγ => Place5.val_add16 _ hC.existence3 hC.dualSpan hC.valZero hC.valMul (reg h.1 γ hγ) (reg h'.1 γ hγ)
        rw [Pi.add_apply, Pi.add_apply, add_mul, add_mul, va β hβ, va _ (S.swap_mem_branches_iff.mpr hβ), h.2 β hβ,
          h'.2 β hβ, mul_add]⟩
      zero_mem' := ⟨fun i => zero_mem _, fun β _ => by
        have z := fun γ : S.ComponentPlace => (γ.2.val_eq_zero_iff hC (.inl rfl)).mpr (.inl rfl)
        simp [z]⟩
      smul_mem' := fun c _ h => ⟨fun i => Submodule.smul_mem _ c (h.1 i), fun β hβ => by
        rw [Pi.smul_apply, Pi.smul_apply, smul_mul_assoc, smul_mul_assoc, Place5.val_smul2 _ hC c (reg h.1 β hβ),
          Place5.val_smul2 _ hC c (reg h.1 _ (S.swap_mem_branches_iff.mpr hβ)), h.2 β hβ, mul_left_comm]⟩ }
  exact SetLike.ext_iff.mp (Submodule.span_eq U) q

end ArithmeticCore.ValuedFunctionFields.LocalData
