/- Reading edition
Shows that compatibility between group automorphisms and edge labelings is reflexive,
invertible, and composable, so it forms a groupoid, and that compatible automorphisms
preserve equality of retractions.
-/

import P.GeometricBounds.M.MonodromyImplicationAssembly

namespace ArithmeticCore.MilnorWood2.Monodromy
open Equiv

variable {d : ℕ} {V : Type} [DecidableEq V]

private lemma retract_split_at [Fintype V] (hw : wordActionLaws) (ε : Fin (d + 2) → Sym2 V) (v : V)
    (g h : Order.InvolutionGroup (d + 2)) : exists_conjugating ε v h = exists_conjugating ε v g * exists_conjugating ε (walkEndpoint ε v g) (g⁻¹ * h) := by
  have := ((hw d V ε v).2.2.2.2 g).1 (g⁻¹ * h)
  rw [mul_inv_cancel_left] at this
  exact this.2

private lemma affineCompatible_retract_eq_iff [Fintype V] (hw : wordActionLaws) {ε ε' : Fin (d + 2) → Sym2 V}
    {φ : MulAut (Order.InvolutionGroup (d + 2))} (hφ : IsLabelingIsomorphism φ ε ε') (v : V) (g h : Order.InvolutionGroup (d + 2)) :
    exists_conjugating ε' v (φ g) = exists_conjugating ε' v (φ h) ↔ exists_conjugating ε v g = exists_conjugating ε v h := by
  have key := (hφ.2 (walkEndpoint ε v g) (g⁻¹ * h)).2.1
  rw [retract_split_at hw ε' v (φ g) (φ h), retract_split_at hw ε v g h, (hφ.2 v g).1,
    ← map_inv, ← map_mul]
  simpa using key

private lemma isLabelingIso_one (ε : Fin d → Sym2 V) : IsLabelingIsomorphism 1 ε ε := by
  refine ⟨rfl, fun v g => ⟨rfl, Iff.rfl, fun h => rfl⟩⟩

private lemma affineCompatible_inv {ε ε' : Fin d → Sym2 V} {φ : MulAut (Order.InvolutionGroup d)}
    (hφ : IsLabelingIsomorphism φ ε ε') : IsLabelingIsomorphism φ⁻¹ ε' ε := by
  refine ⟨?_, fun v g => ?_⟩
  · conv_lhs => rw [← hφ.1]
    exact φ.symm_apply_apply _
  · have e := hφ.2 v (φ⁻¹ g)
    have hg : φ (φ⁻¹ g) = g := φ.apply_symm_apply g
    rw [hg] at e
    refine ⟨e.1.symm, e.2.1.symm, fun h => ?_⟩
    have e' := e.2.2 (φ⁻¹ h)
    rw [show φ (φ⁻¹ h) = h from φ.apply_symm_apply h] at e'
    exact e'.symm

private lemma affineCompatible_comp {ε ε' ε'' : Fin d → Sym2 V} {φ ψ : MulAut (Order.InvolutionGroup d)}
    (hφ : IsLabelingIsomorphism φ ε ε') (hψ : IsLabelingIsomorphism ψ ε' ε'') : IsLabelingIsomorphism (ψ * φ) ε ε'' := by
  refine ⟨?_, fun v g => ?_⟩
  · change ψ (φ _) = _
    rw [hφ.1, hψ.1]
  · change walkEndpoint ε'' v (ψ (φ g)) = _ ∧ (exists_conjugating ε'' v (ψ (φ g)) = 1 ↔ _) ∧
      ∀ h, Order.weightDefect Order.reducedWordWeight (exists_conjugating ε'' v (ψ (φ g))) (exists_conjugating ε'' v (ψ (φ h))) = _
    refine ⟨((hψ.2 v (φ g)).1).trans (hφ.2 v g).1,
      ((hψ.2 v (φ g)).2.1).trans (hφ.2 v g).2.1, fun h => ?_⟩
    exact ((hψ.2 v (φ g)).2.2 (φ h)).trans ((hφ.2 v g).2.2 h)

private lemma sym2_eq_of_reflect_eq {e e' : Sym2 V} (he : ¬e.IsDiag) (h : edgeSwap e' = edgeSwap e) : e' = e := by
  induction e with | h p q => ?_
  induction e' with | h x y => ?_
  have hpq : p ≠ q := fun c => he (Sym2.mk_isDiag_iff.mpr c)
  change swap x y = swap p q at h
  have hxy : x ≠ y := by
    rintro rfl
    rw [swap_self] at h
    apply hpq
    simpa using congrArg (fun σ : Perm V => σ p) h
  have hx : swap p q x ≠ x := by
    rw [← h, swap_apply_left]
    exact hxy.symm
  have hy : swap p q y ≠ y := by
    rw [← h, swap_apply_right]
    exact hxy
  rw [swap_apply_ne_self_iff] at hx hy
  rcases hx.2 with rfl | rfl <;> rcases hy.2 with rfl | rfl
  · exact absurd rfl hxy
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hxy

theorem affineCompatible_groupoid : GroupoidLawsFromWalk := by
  intro hw d V _ _ ε
  refine ⟨isLabelingIso_one ε, fun φ ε' hφ => ⟨affineCompatible_inv hφ, fun ψ ε'' hψ => affineCompatible_comp hφ hψ,
    fun v g => ⟨fun h => affineCompatible_retract_eq_iff hw hφ v g h, ?_⟩⟩, fun ε' hd hf => ?_⟩
  · refine forall_congr' fun n => not_congr ?_
    have hc : φ (Order.subsetWord .univ ^ n) = Order.subsetWord .univ ^ n := by rw [map_zpow, hφ.1]
    have e := affineCompatible_retract_eq_iff hw hφ v g (Order.subsetWord .univ ^ n)
    rwa [hc] at e
  · funext i
    exact sym2_eq_of_reflect_eq (hd i) (hf i)

end ArithmeticCore.MilnorWood2.Monodromy
