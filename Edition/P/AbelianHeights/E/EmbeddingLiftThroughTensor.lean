/- Reading edition
Proves that embeddings into ℂ extend from a number field model to the function field,
using injectivity of a tensor product lift and generation by algebraic elements.
-/

module
public import P.AbelianHeights.C.CountingPrerequisiteStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
open _root_.ArithmeticCore.AbelianHeights2.Dual TensorProduct

namespace EmbeddingLift

theorem lift_injective2 {K Q E F : Type} [Field K] [Field Q] [Field E] [Field F] [Algebra K Q] [Algebra K E]
    [Algebra Q F] [Algebra K F] [IsScalarTower K Q F] (ψ : E →ₐ[K] F)
    (hind : ∀ (n : ℕ) (x : Fin n → E), LinearIndependent K x → LinearIndependent Q (ψ ∘ x)) :
    Function.Injective (Algebra.TensorProduct.lift (Algebra.ofId Q F) ψ fun _ _ => Commute.all _ _) := by
  set m := Algebra.TensorProduct.lift (Algebra.ofId Q F) ψ fun _ _ => Commute.all _ _
  let basisE := Module.Free.chooseBasis K E
  let B := Algebra.TensorProduct.basis Q basisE
  have hB : ∀ i, m (B i) = ψ (basisE i) := fun i => by
    simp [m, B, Algebra.TensorProduct.basis_apply]
  have hli : LinearIndependent Q fun i => ψ (basisE i) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have h := hind s.card (fun k => basisE (s.equivFin.symm k))
      (basisE.linearIndependent.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective))
    rw [Fintype.linearIndependent_iff] at h
    have h2 := h (fun k => g (s.equivFin.symm k)) ((Equiv.sum_comp s.equivFin.symm
      (fun j : s => g j • ψ (basisE j))).trans ((Finset.sum_coe_sort s (fun j => g j • ψ (basisE j))).trans hg))
    simpa using h2 (s.equivFin ⟨i, hi⟩)
  rw [injective_iff_map_eq_zero]
  intro z hz
  have h := Finsupp.apply_linearCombination Q m.toLinearMap B (B.repr z)
  rw [B.linearCombination_repr, AlgHom.toLinearMap_apply, hz] at h
  have hc : (⇑m.toLinearMap ∘ ⇑B) = fun i => ψ (basisE i) := funext hB
  rw [hc] at h
  have h0 : B.repr z = 0 := hli (h.symm.trans (map_zero _).symm)
  simpa using h0

theorem adjoin_eq_top_of_algebraic_closure_eq_top {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F} (hs : ∀ y ∈ s, IsAlgebraic E y)
    (htop : Subfield.closure (Set.range (algebraMap E F) ∪ s) = ⊤) : Algebra.adjoin E s = ⊤ := by
  rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic hs]
  have : IntermediateField.adjoin E s = ⊤ := IntermediateField.toSubfield_injective (by
    rw [IntermediateField.adjoin_toSubfield, htop, IntermediateField.top_toSubfield])
  rw [this, IntermediateField.top_toSubalgebra]

end EmbeddingLift

open EmbeddingLift in
public theorem embedding_extension_holds : CountingPrerequisites → EmbeddingExtension := by
  intro _ _ K E F _ _ _ _ _ _ a ψ ⟨hcomm, hind, htop⟩ χ hχ
  let _ : Algebra K AlgebraicNumbers3 := a.toAlgebra
  let _ : Algebra K F := ((algebraMap AlgebraicNumbers3 F).comp a).toAlgebra
  let _ : Algebra K ℂ := ((algebraMap AlgebraicNumbers3 ℂ).comp a).toAlgebra
  have : IsScalarTower K AlgebraicNumbers3 F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K AlgebraicNumbers3 ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have e1 : (algebraMap K E).toAlgebra = ‹Algebra K E› := Algebra.algebra_ext _ _ fun _ => rfl
  have e2 : (algebraMap AlgebraicNumbers3 F).toAlgebra = ‹Algebra AlgebraicNumbers3 F› := Algebra.algebra_ext _ _ fun _ => rfl
  let psiAlg : E →ₐ[K] F := { ψ with commutes' := fun k => RingHom.congr_fun hcomm k }
  let chiAlg : E →ₐ[K] ℂ := { χ with commutes' := fun k => RingHom.congr_fun hχ k }
  let m := Algebra.TensorProduct.lift (Algebra.ofId AlgebraicNumbers3 F) psiAlg fun _ _ => Commute.all _ _
  let n := Algebra.TensorProduct.lift (Algebra.ofId AlgebraicNumbers3 ℂ) chiAlg fun _ _ => Commute.all _ _
  have hm1 : ∀ y, m (1 ⊗ₜ y) = ψ y := fun y => by simp [m, psiAlg]
  have hsurj : Function.Surjective m := by
    let _ : Algebra E F := ψ.toAlgebra
    have halg : ∀ y ∈ Set.range (algebraMap AlgebraicNumbers3 F), IsAlgebraic E y := by
      rintro _ ⟨c, rfl⟩
      obtain ⟨p, hp0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c
      refine ⟨p.map ((algebraMap K E).comp (algebraMap ℚ K)), Polynomial.map_ne_zero hp0, ?_⟩
      have hq : (algebraMap E F).comp ((algebraMap K E).comp (algebraMap ℚ K)) =
          (algebraMap AlgebraicNumbers3 F).comp (algebraMap ℚ AlgebraicNumbers3) := RingHom.ext_rat _ _
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hq, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hp,
        map_zero]
    have hadj := adjoin_eq_top_of_algebraic_closure_eq_top halg (by rwa [Set.union_comm] at htop)
    let R : Subalgebra E F :=
      { m.range.toSubring with algebraMap_mem' := fun y => ⟨1 ⊗ₜ y, hm1 y⟩ }
    have hle : Algebra.adjoin E (Set.range (algebraMap AlgebraicNumbers3 F)) ≤ R := Algebra.adjoin_le (by
      rintro _ ⟨c, rfl⟩
      exact ⟨c ⊗ₜ 1, by simp [m]⟩)
    intro y
    exact hle (hadj ▸ Algebra.mem_top : y ∈ Algebra.adjoin E (Set.range (algebraMap AlgebraicNumbers3 F)))
  let e := AlgEquiv.ofBijective m ⟨lift_injective2 psiAlg fun n x hx => by
    have h := hind n x (by rw [e1]; exact hx)
    rwa [e2] at h, hsurj⟩
  refine ⟨n.comp (e.symm : F →ₐ[AlgebraicNumbers3] AlgebraicNumbers3 ⊗[K] E), ?_, fun y => ?_⟩
  · ext y
    have : e.symm (ψ y) = 1 ⊗ₜ y := e.symm_apply_eq.mpr (hm1 y).symm
    simp [this, n, chiAlg]
  · show n (e.symm y) ∈ _
    induction e.symm y using TensorProduct.inductionOn with
    | tmul c x =>
      simp only [n, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply]
      exact mul_mem (IntermediateField.algebraMap_mem _ c) (IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩)
    | add z z' hz hz' => simpa using add_mem hz hz'

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
