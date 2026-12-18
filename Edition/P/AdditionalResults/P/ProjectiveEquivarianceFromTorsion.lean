/- Reading edition
Extends projective compatibility between a group automorphism and a field automorphism
from finite-order elements to all elements under the stated coordinate hypotheses.
-/

import P.Heights.T.ThetaUniformizationAndHeightStatements
import P.Heights.P.PolynomialClosureAndProjectiveGraphs
set_option autoImplicit false

open CanonicalHeights2.P.ProjectiveGraphClosure MvPolynomial in
theorem CanonicalHeights2.P.projective_equivariance_of_torsion : CanonicalHeights2.ClosureAndGaloisTransferFromTorsion := by
  intro G I I' _ _ _ y z s ρ ne inj reg slotDegree
  have p1 : ∀ {J : Type} (c : CanonicalHeights2.Q) (x : J → CanonicalHeights2.Q), c ≠ 0 → CanonicalHeights2.NonzeroScalarProportional (c • x) x := fun c x c0 => ⟨c, c0, rfl⟩
  have g : ScaledGraphFiberProportional y z := fun b c η c0 hEtaNonzero m => by
    obtain ⟨a, ⟨d, d0, e⟩, c', -, e'⟩ := (reg _ (smul_ne_zero c0 (ne b).1) η hEtaNonzero).1 fun P o => m P (by
      rintro _ ⟨a, d, d', d0, hdTwoNe, rfl⟩
      exact (reg _ (smul_ne_zero d0 (ne a).1) _ (smul_ne_zero hdTwoNe (ne a).2)).2 ⟨a, p1 d _ d0, p1 d' _ hdTwoNe⟩ P o)
    obtain rfl := inj b a ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero c0) d0, by rw [mul_smul, ← e, inv_smul_smul₀ c0]⟩
    exact ⟨c', e'⟩
  have s0 : ∀ a, s ∘ z a ≠ 0 := fun a o => (ne a).2 (funext fun i => (map_eq_zero s).1 (congrFun o i))
  have two : ∀ S, CanonicalHeights2.valClosure y S ⊆ CanonicalHeights2.valClosure (fun a => CanonicalHeights2.toTensor2 (z (ρ a)) (s ∘ z a)) S := fun S b m =>
    (vanishing_on_tensor_of_mem_closure (b := b) (g.comp_of_proportional ρ slotDegree) (g.slotDegree s) (fun a => (ne _).2) s0 (transport2.slotDegree (mem_scaling_closure_of_homogeneous_vanishing m) s (by
      rintro _ ⟨a, o, c, c0, rfl⟩
      exact ⟨a, o, s c, (map_ne_zero s).2 c0, funext fun i => map_mul s _ _⟩))).2
  refine ⟨fun S => ⟨fun b m => (vanishing_on_tensor_of_mem_closure g g (fun a => (ne a).2) (fun a => (ne a).2) (mem_scaling_closure_of_homogeneous_vanishing m)).1, two S⟩, fun h b => ?_⟩
  have m : b ∈ CanonicalHeights2.valClosure y {a | IsOfFinAddOrder a} := fun e p o => by
    obtain ⟨P, hP⟩ := right_base_of_compatible_forms (σ := I ⊕ I') p fun i => X (.inl i)
    simp only [eval_X] at hP
    refine (hP (Sum.elim (y b) (z b))).symm.trans ((reg _ (ne b).1 _ (ne b).2).2
      ⟨b, ⟨1, one_ne_zero, (one_smul _ _).symm⟩, 1, one_ne_zero, (one_smul _ _).symm⟩ P fun a n c c' n0 q => ?_)
    exact (hP _).trans ((homogeneous_dot_smul p c (y a)).trans (mul_eq_zero_of_right _ (o a (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, Nat.pos_of_ne_zero n0, q⟩))))
  exact exists_smul_of_minors_eq_zero (ne _).2 (s0 b) (ratio_scalar_descends (u := fun a => z (ρ a)) (w := fun a => s ∘ z a) (two _ m 1) h)
