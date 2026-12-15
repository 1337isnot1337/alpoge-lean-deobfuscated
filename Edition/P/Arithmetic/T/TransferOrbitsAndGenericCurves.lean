/- Reading edition
Studies automorphisms of the base field that lift to the function field, shows they form a
monoid, proves their orbits are finite, and concludes that invariant elements are
algebraic over the moduli field.
-/

import P.Arithmetic.S.ScalarExtensionModuliFramework

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.curve2

namespace GenericCurveExistence

open Polynomial

variable {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F]

theorem canTransfer_mul {σ τ : Ω ≃ₐ[ℂ] Ω} (hσ : LiftsToFunctionField F σ) (hτ : LiftsToFunctionField F τ) : LiftsToFunctionField F ⇑(σ * τ) := by
  obtain ⟨a, ha⟩ := hσ
  obtain ⟨b, hb⟩ := hτ
  exact ⟨b.trans a, fun c => by simp [ha, hb]⟩

theorem canTransfer_one : LiftsToFunctionField F ⇑(1 : Ω ≃ₐ[ℂ] Ω) := ⟨RingEquiv.refl F, fun c => by simp⟩

variable (F) in
def transferOrbit (x : Ω) : Set Ω := {y | ∃ σ : Ω ≃ₐ[ℂ] Ω, LiftsToFunctionField F σ ∧ σ x = y}

theorem transferOrbit_finite [IsCurveFunctionField Ω F] (hU : InfiniteRecurrence) (hO : RigidConstantsEmbeddingUnique) (hg : 2 ≤ genus2 Ω F)
    (hd : Algebra.trdeg ℂ Ω = (3 * genus2 Ω F - 3 : ℕ)) (hf : ∀ d : Derivation ℤ Ω Ω, VanishesOnComplex d → Flat F d → d = 0)
    (x : Ω) : (transferOrbit F x).Finite := by
  by_contra hinf
  let f := Set.Infinite.natEmbedding _ hinf
  have hσ : ∀ n, ∃ σ : Ω ≃ₐ[ℂ] Ω, LiftsToFunctionField F σ ∧ σ x = f n := fun n => (f n).2
  choose σ hl hx using hσ
  obtain ⟨Ω', F', _, _, _, _, _, i, e, j, j', hi, he, H⟩ := hU Ω F hg σ hl
  have hr : Set.range i = Set.range e := hO Ω F hg hd hf Ω' F' i e j j' hi he
  obtain ⟨μ, hμ⟩ : e x ∈ Set.range i := hr ▸ Set.mem_range_self x
  refine H x μ hμ.symm (Set.Subsingleton.finite fun m hm n hn => f.injective (Subtype.ext ?_))
  rw [← hx m, ← hx n]
  exact hm.trans hn.symm

theorem mem_moduliField_of_fixed [IsCurveFunctionField Ω F] (hC : ConjugateLiftExists) (hO : RigidConstantsEmbeddingUnique) (hg : 2 ≤ genus2 Ω F)
    (hd : Algebra.trdeg ℂ Ω = (3 * genus2 Ω F - 3 : ℕ)) (hf : ∀ d : Derivation ℤ Ω Ω, VanishesOnComplex d → Flat F d → d = 0)
    (c : Ω) (hc : ∀ σ : Ω ≃ₐ[ℂ] Ω, LiftsToFunctionField F σ → σ c = c) : c ∈ fieldOfModuli Ω F := by
  intro Ω' F' _ _ _ _ _ i e j j' hi he
  have hr : Set.range i = Set.range e := hO Ω F hg hd hf Ω' F' i e j j' hi he
  have hRangeEq : e.range = i.range := SetLike.coe_injective (by simpa [AlgHom.coe_range] using hr.symm)
  let σ : Ω ≃ₐ[ℂ] Ω := (AlgEquiv.ofInjectiveField e).trans
    ((Subalgebra.equivOfEq _ _ hRangeEq).trans (AlgEquiv.ofInjectiveField i).symm)
  have key : ∀ y, i (σ y) = e y := by
    intro y
    have h1 : ∀ z : i.range, i ((AlgEquiv.ofInjectiveField i).symm z) = z := fun z => by
      conv_rhs => rw [← (AlgEquiv.ofInjectiveField i).apply_symm_apply z]
      rfl
    exact h1 _
  have hEmbed : IsFunctionFieldBaseChange (i.toRingHom.comp σ.toRingEquiv.toRingHom) j' := by
    have : i.toRingHom.comp σ.toRingEquiv.toRingHom = e.toRingHom := RingHom.ext key
    rw [this]
    exact he
  have hl : LiftsToFunctionField F σ := hC Ω F Ω' F' i.toRingHom j hi hg σ.toRingEquiv j' hEmbed
  rw [← key c, hc σ hl]

theorem isAlgebraic_of_finite_orbit2 (M : IntermediateField ℂ Ω) (x : Ω) (hfin : (transferOrbit F x).Finite)
    (hM : ∀ c, (∀ σ : Ω ≃ₐ[ℂ] Ω, LiftsToFunctionField F σ → σ c = c) → c ∈ M) : IsAlgebraic M x := by
  classical
  set s := hfin.toFinset with hs
  have hp : ∀ σ : Ω ≃ₐ[ℂ] Ω, LiftsToFunctionField F σ →
      (∏ y ∈ s, (X - C y)).map (σ : Ω →+* Ω) = ∏ y ∈ s, (X - C y) := by
    intro σ hσ
    have hImageEq : s.image σ = s := by
      refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_
      · simp only [Finset.mem_image, hs, Set.Finite.mem_toFinset] at hz ⊢
        obtain ⟨y, ⟨τ, hτ, rfl⟩, rfl⟩ := hz
        exact ⟨σ * τ, canTransfer_mul hσ hτ, rfl⟩
      · rw [Finset.card_image_of_injective _ σ.injective]
    simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, RingHom.coe_coe]
    conv_rhs => rw [← hImageEq]
    rw [Finset.prod_image fun a _ b _ h => σ.injective h]
  have hcoeff : ∀ n, (∏ y ∈ s, (X - C y)).coeff n ∈ M := fun n => hM _ fun σ hσ => by
    simpa [coeff_map] using congrArg (coeff · n) (hp σ hσ)
  obtain ⟨q, hq⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts (f := algebraMap M Ω) _).2 fun n => ⟨⟨_, hcoeff n⟩, rfl⟩)
  have hProdMonic : (∏ y ∈ s, (X - C y)).Monic := monic_prod_of_monic _ _ fun y _ => monic_X_sub_C y
  have hxs : x ∈ s := by
    rw [hs, Set.Finite.mem_toFinset]
    exact ⟨1, canTransfer_one, rfl⟩
  refine ⟨q, fun h0 => hProdMonic.ne_zero ?_, ?_⟩
  · rw [← hq, h0, Polynomial.map_zero]
  · rw [aeval_def, eval₂_eq_eval_map, hq, eval_prod]
    exact Finset.prod_eq_zero hxs (by simp)

end GenericCurveExistence

open GenericCurveExistence in
theorem generic_curves_exist_holds : GenericCurvesStep := by
  intro hC hExists hO hU g hg
  obtain ⟨Ω, F, _, _, _, _, _, hgen, hdim, hRest⟩ := hExists g hg
  have hg2 : 2 ≤ genus2 Ω F := hgen ▸ hg
  have hd : Algebra.trdeg ℂ Ω = (3 * genus2 Ω F - 3 : ℕ) := by rw [hgen]; exact hdim
  refine ⟨Ω, F, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨inferInstance, hgen, hdim, ⟨fun x => ?_⟩⟩⟩
  exact isAlgebraic_of_finite_orbit2 _ x (transferOrbit_finite hU hO hg2 hd hRest x)
    fun c hc => mem_moduliField_of_fixed hC hO hg2 hd hRest c hc

end ArithmeticCore.ValuedFunctionFields.curve2
