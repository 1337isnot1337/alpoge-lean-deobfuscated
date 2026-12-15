/- Reading edition
Packages field automorphisms as semilinear isomorphisms of the function field and studies
how they move places, assembling a statement about weighted copy families from this
action.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] {t : Ω}

private def galoisSemilinearIso (C : WeightedCopyFamily L F t) (γ : Ω ≃ₐ[C.N.1] Ω) : SemilinearFieldIso Ω F F where
  σ := C.ρ γ
  τ := γ.toRingEquiv
  comm c := C.hFixed66 γ c

private theorem galois_action_on_place (hC : FunctionFieldInputs) (hD : FrameDifferentOrder) (C : WeightedCopyFamily L F t)
    (γ : Ω ≃ₐ[C.N.1] Ω) (y : Place5 Ω F) (hy : y.OrderAtLeast3 0 C.X.x) (hK : C.X.K y ≠ 0) :
    let y' := y.mapPlace (galoisSemilinearIso C γ)
    y'.OrderAtLeast3 0 C.X.x ∧ C.X.K y' ≠ 0 ∧ y'.val C.X.x = γ (y.val C.X.x) := by
  intro y'
  have hT := hC.inertiaBase Ω F F (galoisSemilinearIso C γ) y
  have hσ : ∀ f, (galoisSemilinearIso C γ).σ f = C.ρ γ f := fun _ => rfl
  have hτ : ∀ c, (galoisSemilinearIso C γ).τ c = γ c := fun _ => rfl
  have hfix := C.fix γ
  obtain ⟨hx, -, hDy⟩ := hD Ω F C.X y
  obtain ⟨-, -, hDyAlt⟩ := hD Ω F C.X y'
  have hx0 : C.X.x ≠ 0 := by simpa using hx 0
  refine ⟨?_, ?_, ?_⟩
  · right
    have h1 := (hT C.X.x).1
    rw [hσ, hfix] at h1
    rw [show y' = y.mapPlace (galoisSemilinearIso C γ) from rfl, h1]
    exact (y.upperTail_iff_of_ne_zero hx0).1 hy
  · set v := y.val C.X.x
    have he : y.OrderAtLeast3 1 (C.X.x - algebraMap Ω F v) := y.sub_val_upperTail hC.valMul hy
    have hXSubNeZero : C.X.x - algebraMap Ω F v ≠ 0 := sub_ne_zero.mpr (hx v)
    have hOneLeJoint : 1 ≤ y.order3 (C.X.x - algebraMap Ω F v) := (y.upperTail_iff_of_ne_zero hXSubNeZero).1 he
    have hXSubEq : ∀ c : Ω, C.X.x - algebraMap Ω F c = (1 : Ω) • C.X.x + algebraMap Ω F (-c) := by
      intro c; rw [one_smul, map_neg, sub_eq_add_neg]
    have h0 : y.order3 ((1 : Ω) • C.X.x + algebraMap Ω F (-v)) ≠ 0 := by
      rw [← hXSubEq]; omega
    have hRhoEq : C.ρ γ ((1 : Ω) • C.X.x + algebraMap Ω F (-v)) =
        (1 : Ω) • C.X.x + algebraMap Ω F (-γ v) := by
      simp only [one_smul]
      rw [map_add, hfix, C.hFixed66, map_neg]
    have h2 := (hT ((1 : Ω) • C.X.x + algebraMap Ω F (-v))).1
    rw [hσ, hRhoEq] at h2
    have h3 : y'.order3 ((1 : Ω) • C.X.x + algebraMap Ω F (-γ v)) ≠ 0 := by
      rw [show y' = y.mapPlace (galoisSemilinearIso C γ) from rfl, h2]; exact h0
    rw [hDyAlt 1 (-γ v) one_ne_zero h3, show y' = y.mapPlace (galoisSemilinearIso C γ) from rfl, h2,
      ← hDy 1 (-v) one_ne_zero h0]
    exact hK
  · have h1 := (hT C.X.x).2
    rw [hσ, hfix, hτ] at h1
    exact h1

theorem galois_copy_statement_holds : StableBranchSetStep := by
  intro hC hD L Ω F _ _ _ _ _ _ t _ C
  let B₀ : Finset Ω := ((C.X.K).support.filter fun y => y.OrderAtLeast3 0 C.X.x).image fun y => y.val C.X.x
  refine ⟨insert 0 (insert 1 B₀), ⟨(0, 1), by simp [Finset.mem_offDiag]⟩, ?_, ?_⟩
  · intro y hy hK
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
    exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hK, hy⟩, rfl⟩
  · intro γ a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · simp
    rcases Finset.mem_insert.mp ha with rfl | ha
    · simp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hySupp, hy0⟩ := Finset.mem_filter.mp hy
    obtain ⟨hGammaSpec, hK', hv'⟩ := galois_action_on_place hC hD C γ y hy0 (Finsupp.mem_support_iff.mp hySupp)
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
    rw [← hv']
    exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hK', hGammaSpec⟩, rfl⟩

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
