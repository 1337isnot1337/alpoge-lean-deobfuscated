/- Reading edition
Proves that unit subobject norms invariant under compatible Galois symmetry and cofinitely
given by Gauss valuations form admissible lattice norm data.
-/

import P.SurfaceInequalities.V.ValuationAndCurveModelConsequences
import P.SurfaceInequalities.P.ProjectiveLineToolkitInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

theorem lattice_norm_of_symmetry : AffineCriticalReduction := by
  intro k hkProp L Ω F _ _ _ _ _ _ t hB C N ν W hSubobject hCoord hG
  have hM := k.hMoment3 hB
  obtain ⟨b₀⟩ := k.nonempty_scaled_point hB
  obtain ⟨r, e, hSpan, hBasis⟩ := hSubobject b₀
  have hli : LinearIndependent Ω e := hBasis.linear_independent2
  have heMem : ∀ i, e i ∈ W := fun i => hSpan ▸ Submodule.subset_span ⟨i, rfl⟩
  choose extField2 hFixes8 using fun i => C.cont (e i)
  have := C.N.2
  have := N.2
  have : ∀ i, FiniteDimensional L⟮t⟯ (extField2 i).1 := fun i => (extField2 i).2
  let N' : FiniteIntermediateField L t := ⟨C.N.1 ⊔ N.1 ⊔ ⨆ i, (extField2 i).1, inferInstance⟩
  refine ⟨hSubobject, N', r, e, hSpan, ?_, ?_⟩
  · intro γ b b' hbb a
    have hfix : ∀ c ∈ N'.1, γ c = c := fun c hc => γ.commutes ⟨c, hc⟩
    let γ' : Ω ≃ₐ[C.N.1] Ω := AlgEquiv.ofRingEquiv (f := (γ : Ω ≃+* Ω))
      (fun c => hfix _ ((le_sup_left.trans le_sup_left : C.N.1 ≤ N'.1) c.2))
    have hγ' : ∀ c, γ' c = γ c := fun _ => rfl
    have hFixN : ∀ c ∈ N.1, γ' c = c := fun c hc =>
      (hγ' c).trans (hfix c ((le_sup_right.trans le_sup_left : N.1 ≤ N'.1) hc))
    have hLabelSym : b.IsPullbackBy γ' b' := fun c => by rw [hγ']; exact hbb c
    have hFix : ∀ i, C.ρ γ' (e i) = e i := fun i => hFixes8 i γ' fun c hc => (hγ' c).trans
      (hfix c (((le_iSup (fun j => (extField2 j).1) i).trans le_sup_right : (extField2 i).1 ≤ N'.1) hc))
    have hρ : C.ρ γ' (∑ i, a i • e i) = ∑ i, γ (a i) • e i := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_mul, C.hFixed66, hFix, hγ', Algebra.smul_def]
    have hmem : ∀ a' : Fin r → Ω, ∑ i, a' i • e i ∈ W := fun a' =>
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (heMem i)
    have h := hCoord γ' b b' hFixN hLabelSym _ (hmem a) (hρ ▸ hmem _)
    rw [h, hρ]
  · have hx : ∀ c, C.X.x ≠ algebraMap Ω F c := by
      intro c h
      have h1 := C.X.hD
      rw [h, Derivation.map_algebraMap] at h1
      exact zero_ne_one h1
    obtain ⟨a, ha, hab⟩ := hM.both _ _ hG (hkProp L Ω F t hB C.X.x r e hx hli)
    refine ⟨a, ha, fun b hb => ?_⟩
    obtain ⟨⟨w, hw, hwMem⟩, hw'⟩ := hab b hb
    intro a'
    rw [hwMem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (heMem i))]
    exact hw' w hw a'

end ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness
