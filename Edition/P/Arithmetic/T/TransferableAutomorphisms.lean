/- Reading edition
Defines the subgroup of field automorphisms that lift to the function field and uses it to
show fixed elements lie in the rigid constants, yielding the valuation domination step.
-/

import P.Arithmetic.S.ScalarExtensionModuliFramework

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.curve2

namespace TransferableAutomorphisms

section Group

variable {Ω : Type} (F : Type) [Field Ω] [Field F] [Algebra Ω F] (K : Type) [Field K] [Algebra K Ω]

def transferableSubgroup : Subgroup (Ω ≃ₐ[K] Ω) where
  carrier := {τ | LiftsToFunctionField F τ}
  one_mem' := ⟨RingEquiv.refl F, fun _ => rfl⟩
  mul_mem' := by
    rintro τ₁ τ₂ ⟨j₁, h₁⟩ ⟨j₂, h₂⟩
    exact ⟨j₂.trans j₁, fun c => by simp [h₁, h₂]⟩
  inv_mem' := by
    rintro τ ⟨j, h⟩
    refine ⟨j.symm, fun c => j.injective ?_⟩
    rw [RingEquiv.apply_symm_apply, h]
    simp

end Group

theorem exists_preimage_of_agree_on_base {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra ℂ Ω] [IsAlgClosed Ω]
    (M : IntermediateField ℂ Ω) [Algebra.IsAlgebraic M Ω] (i e : Ω →+* Ω')
    (hAgree17 : ∀ m ∈ M, i m = e m) (z : Ω) : ∃ r, e z = i r := by
  set P := (minpoly M z).map (algebraMap M Ω) with hP
  have hP0 : P ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral z))
  have hcomp : i.comp (algebraMap M Ω) = e.comp (algebraMap M Ω) := by
    ext m
    exact hAgree17 m m.2
  have hz : (P.map i).eval (e z) = 0 := by
    rw [hP, Polynomial.map_map, hcomp, ← Polynomial.map_map, Polynomial.eval_map,
      Polynomial.eval₂_at_apply, Polynomial.eval_map_algebraMap, minpoly.aeval, map_zero]
  rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))] at hz
  simp [Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff,
    hP0, sub_eq_zero] at hz
  obtain ⟨a, -, ha⟩ := hz
  exact ⟨a, ha⟩

theorem mem_moduli_field_of_fixed {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]
    [Algebra.IsAlgebraic (fieldOfModuli Ω F) Ω] (hC : ConjugateLiftExists) (hg : 2 ≤ genus2 Ω F) (x : Ω)
    (hx : ∀ τ ∈ transferableSubgroup F (fieldOfModuli Ω F), τ x = x) : x ∈ fieldOfModuli Ω F := by
  have : IsAlgClosed Ω := IsCurveFunctionField.isAlgClosed2 F
  intro Ω' F' _ _ _ _ _ i e j j' hi he
  have hAgreeTuple : ∀ m ∈ fieldOfModuli Ω F, i.toRingHom m = e.toRingHom m :=
    fun m hm => hm Ω' F' i e j j' hi he
  choose ρ hρ using exists_preimage_of_agree_on_base (fieldOfModuli Ω F) i.toRingHom e.toRingHom hAgreeTuple
  choose ρ' hComp39 using exists_preimage_of_agree_on_base (fieldOfModuli Ω F) e.toRingHom i.toRingHom fun m hm => (hAgreeTuple m hm).symm
  have hiInj : Function.Injective i := i.toRingHom.injective
  have heInj : Function.Injective e := e.toRingHom.injective
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hρ hComp39
  let r : Ω ≃ₐ[fieldOfModuli Ω F] Ω :=
    { toFun := ρ
      invFun := ρ'
      left_inv := fun z => heInj (by rw [← hComp39, hρ])
      right_inv := fun z => hiInj (by rw [← hρ, hComp39])
      map_mul' := fun a b => hiInj (by rw [← hρ, map_mul, map_mul, hρ, hρ])
      map_add' := fun a b => hiInj (by rw [← hρ, map_add, map_add, hρ, hρ])
      commutes' := fun m => hiInj (by rw [← hρ]; exact (hAgreeTuple m m.2).symm) }
  have hCompEq : i.toRingHom.comp r.toRingEquiv.toRingHom = e.toRingHom := by
    ext z
    exact (hρ z).symm
  have hr : r ∈ transferableSubgroup F (fieldOfModuli Ω F) :=
    hC Ω F Ω' F' i.toRingHom j hi hg r.toRingEquiv j' (hCompEq ▸ he)
  rw [hρ x]
  exact congrArg i (hx r hr).symm

end TransferableAutomorphisms

open TransferableAutomorphisms in
theorem valuation_domination_step_holds : ValuationDominationStep := by
  intro hC hD g Ω F _ _ _ _ hG hg σ hσ
  have := hG.saturated_of_lift_base
  have : IsAlgClosed Ω := hG.saturated_of_lift_base.isAlgClosed2
  have := hG.alg
  have : IsAlgClosure (fieldOfModuli Ω F) Ω := ⟨inferInstance, hG.alg⟩
  have : CharZero (fieldOfModuli Ω F) := charZero_of_injective_algebraMap (algebraMap ℂ _).injective
  have : IsGalois (fieldOfModuli Ω F) Ω := {}
  have hg' : 2 ≤ genus2 Ω F := hG.genus_eq ▸ hg
  obtain ⟨s, hs⟩ := hD Ω F 0
  let K : IntermediateField (fieldOfModuli Ω F) Ω := IntermediateField.adjoin (fieldOfModuli Ω F) (s : Set Ω)
  have : FiniteDimensional (fieldOfModuli Ω F) K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hFixLe : K.fixingSubgroup ≤ transferableSubgroup F (fieldOfModuli Ω F) := by
    intro τ hτ
    obtain ⟨j, hj, -⟩ := hs τ.toRingEquiv fun c hc =>
      (mem_fixingSubgroup_iff _).1 hτ c (IntermediateField.subset_adjoin _ _ hc)
    exact ⟨j, hj⟩
  have hopen :=
    Subgroup.isOpen_mono hFixLe K.fixingSubgroup_isOpen
  let H : ClosedSubgroup (Ω ≃ₐ[fieldOfModuli Ω F] Ω) :=
    ⟨transferableSubgroup F (fieldOfModuli Ω F), Subgroup.isClosed_of_isOpen _ hopen⟩
  have hfix : IntermediateField.fixedField H.1 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [IntermediateField.mem_bot]
    exact ⟨⟨x, mem_moduli_field_of_fixed hC hg' x fun τ hτ => hx ⟨τ, hτ⟩⟩, rfl⟩
  have htop : transferableSubgroup (Ω := Ω) F (fieldOfModuli Ω F) = ⊤ := by
    have := InfiniteGalois.fixingSubgroup_fixedField H
    rw [hfix, IntermediateField.fixingSubgroup_bot] at this
    exact this.symm
  let σ' : Ω ≃ₐ[fieldOfModuli Ω F] Ω := AlgEquiv.ofRingEquiv (f := σ) fun m => hσ m m.2
  have hσ' : σ' ∈ transferableSubgroup (Ω := Ω) F (fieldOfModuli Ω F) := htop ▸ Subgroup.mem_top σ'
  exact hσ'

end ArithmeticCore.ValuedFunctionFields.curve2
