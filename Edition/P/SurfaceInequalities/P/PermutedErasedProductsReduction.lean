/- Reading edition
Shows that a product over all indices except one is unchanged when reindexed by a
permutation, and uses it together with an auxiliary root bound to prove a reduction
statement.
-/

import P.SurfaceInequalities.F.FrameReductionStatements

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module ValuedFunctionFields NumberField Coordinates4 Polynomial Val
open scoped NNReal Classical

namespace PairingRationalReduction

theorem prod_erase_perm_eq {s : ℕ} (e : Fin s ≃ Fin s) (h : Fin s → Qbar) (i : Fin s) :
    ∏ j ∈ Finset.univ.erase i, h (e j) = ∏ j ∈ Finset.univ.erase (e i), h j := by
  have hm : (Finset.univ.erase i).map e.toEmbedding = Finset.univ.erase (e i) := by
    rw [Finset.map_erase, Finset.map_univ_equiv]; rfl
  rw [← hm, Finset.prod_map]; rfl

end PairingRationalReduction

theorem reduction_from_root_bound : PairingRationalReduction := by
  intro hp V hRT F K _ _ _ _ _ _ n C X s N b u hP hu η hη hEtaProp
  have hRTApp := hRT F K n C X s N b hP
  have hResult : C.IsDefinedOver F (η * exists_conjugating X b) := fun γ h => by rw [map_mul, hEtaProp γ h, hRTApp.1 γ h]
  have hIs : TracePolyRepresents X (η * exists_conjugating X b) := (V.traceForm Qbar K X s b hP.branch η hη).1
  apply (hp.plain F).2.2.1
  intro γ
  choose τ hτ using hP.points.stability_of_bounds γ
  have hinj : Function.Injective τ := fun i j h => hP.points.inj (γ.injective (by rw [hτ, hτ, h]))
  let e : Fin s ≃ Fin s := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj)
  have hFixed := hRTApp.2 _ hResult hIs γ
  have hEvalComm : ∀ c, γ ((translateWitt X (η * exists_conjugating X b)).eval c) = (translateWitt X (η * exists_conjugating X b)).eval (γ c) := fun c => by
    conv_rhs => rw [← hFixed]
    rw [Polynomial.eval_map]
    exact (Polynomial.eval₂_hom (γ : Qbar →+* Qbar) c).symm
  have hu' : ∀ i, γ (u i) = u (τ i) := fun i => hu γ i (τ i) (hτ i)
  unfold pair2
  rw [map_sum]
  simp only [map_div₀, map_mul, map_prod, map_sub, hEvalComm, hτ, hu']
  refine Fintype.sum_bijective τ (Finite.injective_iff_bijective.1 hinj) _ _ (fun i => ?_)
  congr 1
  exact PairingRationalReduction.prod_erase_perm_eq e (fun j => b (τ i) - b j) i

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
