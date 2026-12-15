/- Reading edition
Uses uniqueness of lifts to turn liftable base automorphisms over a subfield into a group
homomorphism into automorphisms of the function field, shows finite orbits, and finds a
fixed nonconstant function.
-/

import P.Arithmetic.S.ScalarExtensionModuliFramework

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.curve2.AutomorphismLift

open IntermediateField Polynomial

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem lift_unique_of_trivial_aut (hA : ∀ j : F ≃ₐ[Ω] F, j = 1) {σ : Ω → Ω} {j j' : F ≃+* F}
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c))
    (hj' : ∀ c, j' (algebraMap Ω F c) = algebraMap Ω F (σ c)) : j = j' := by
  have h := hA (AlgEquiv.ofRingEquiv (f := j.trans j'.symm) fun c => by
    rw [RingEquiv.trans_apply, hj, RingEquiv.symm_apply_eq, hj'])
  ext f
  have hf := DFunLike.congr_fun h f
  simp only [AlgEquiv.ofRingEquiv_apply, RingEquiv.trans_apply, AlgEquiv.one_apply] at hf
  exact (RingEquiv.symm_apply_eq _).mp hf

variable (F) {L : Type} [Field L] [Algebra L Ω] {t : Ω} (N : FiniteIntermediateField L t)

def chosenLift (hL : ∀ γ : Ω ≃ₐ[N.1] Ω, LiftsToFunctionField F γ) (γ : Ω ≃ₐ[N.1] Ω) : F ≃+* F := (hL γ).choose

theorem lift_algebraMap3 (hL : ∀ γ : Ω ≃ₐ[N.1] Ω, LiftsToFunctionField F γ) (γ : Ω ≃ₐ[N.1] Ω) (c : Ω) :
    chosenLift F N hL γ (algebraMap Ω F c) = algebraMap Ω F (γ c) :=
  (hL γ).choose_spec c

def liftHom8 (hA : ∀ j : F ≃ₐ[Ω] F, j = 1) (hL : ∀ γ : Ω ≃ₐ[N.1] Ω, LiftsToFunctionField F γ) :
    (Ω ≃ₐ[N.1] Ω) →* (F ≃+* F) where
  toFun := chosenLift F N hL
  map_one' := lift_unique_of_trivial_aut hA (lift_algebraMap3 F N hL 1) fun c => rfl
  map_mul' γ δ := lift_unique_of_trivial_aut hA (lift_algebraMap3 F N hL (γ * δ)) fun c => by
    show chosenLift F N hL γ (chosenLift F N hL δ _) = _
    rw [lift_algebraMap3, lift_algebraMap3]
    rfl

variable {F N}
variable (hA : ∀ j : F ≃ₐ[Ω] F, j = 1) (hL : ∀ γ : Ω ≃ₐ[N.1] Ω, LiftsToFunctionField F γ)

theorem liftHom_comp_apply (γ δ : Ω ≃ₐ[N.1] Ω) (y : F) :
    liftHom8 F N hA hL γ (liftHom8 F N hA hL δ y) = liftHom8 F N hA hL (γ * δ) y := by
  rw [map_mul]
  rfl

theorem liftHom_inv_apply (γ : Ω ≃ₐ[N.1] Ω) (y : F) :
    liftHom8 F N hA hL γ⁻¹ (liftHom8 F N hA hL γ y) = y := by
  rw [liftHom_comp_apply, inv_mul_cancel, map_one]
  rfl

theorem exists_level_fixing_element [IsCurveFunctionField Ω F] (hB : FunctionFieldBase L t) (hD : FiniteSupportForElementLifts) (f : F) :
    ∃ N' : FiniteIntermediateField L t, ∀ γ : Ω ≃ₐ[N.1] Ω, (∀ a ∈ N'.1, γ a = a) → liftHom8 F N hA hL γ f = f := by
  obtain ⟨s, hs⟩ := hD Ω F f
  have := hB.alg
  refine ⟨⟨adjoin L⟮t⟯ (s : Set Ω), finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral⟩, fun γ hγ => ?_⟩
  obtain ⟨j, hj, hGammaAtJ⟩ := hs γ.toRingEquiv fun c hc => hγ c (subset_adjoin _ _ hc)
  have he : liftHom8 F N hA hL γ = j := lift_unique_of_trivial_aut hA (σ := γ) (lift_algebraMap3 F N hL γ) fun c => hj c
  rw [he, hGammaAtJ]

def restrictToIntermediateField2 (N' : FiniteIntermediateField L t) (γ : Ω ≃ₐ[N.1] Ω) : N'.1 →ₐ[L⟮t⟯] Ω :=
  ((γ.restrictScalars L⟮t⟯ : Ω ≃ₐ[L⟮t⟯] Ω) : Ω →ₐ[L⟮t⟯] Ω).comp N'.1.val

theorem finite_lift_orbit [IsCurveFunctionField Ω F] (hB : FunctionFieldBase L t) (hD : FiniteSupportForElementLifts) (x : F) :
    (Set.range fun γ : Ω ≃ₐ[N.1] Ω => liftHom8 F N hA hL γ x).Finite := by
  obtain ⟨N', hN'⟩ := exists_level_fixing_element hA hL hB hD x
  have := N'.2
  have key : ∀ γ δ, restrictToIntermediateField2 N' γ = restrictToIntermediateField2 N' δ →
      liftHom8 F N hA hL γ x = liftHom8 F N hA hL δ x := by
    intro γ δ h
    have h1 : ∀ a ∈ N'.1, (δ⁻¹ * γ) a = a := by
      intro a ha
      have hGammaDeltaEq : γ a = δ a := DFunLike.congr_fun h ⟨a, ha⟩
      show δ.symm (γ a) = a
      rw [hGammaDeltaEq, AlgEquiv.symm_apply_apply]
    have e : γ = δ * (δ⁻¹ * γ) := (mul_inv_cancel_left δ γ).symm
    rw [e, ← liftHom_comp_apply, hN' _ h1]
  let φ : (N'.1 →ₐ[L⟮t⟯] Ω) → F := fun ψ =>
    liftHom8 F N hA hL (Classical.epsilon fun γ => restrictToIntermediateField2 N' γ = ψ) x
  refine (Set.finite_range φ).subset ?_
  rintro _ ⟨γ, rfl⟩
  exact ⟨restrictToIntermediateField2 N' γ, key _ _ (Classical.epsilon_spec (p := fun δ => restrictToIntermediateField2 N' δ = restrictToIntermediateField2 N' γ) ⟨γ, rfl⟩)⟩

theorem exists_fixed_nonconstant [IsCurveFunctionField Ω F] (hB : FunctionFieldBase L t) (hD : FiniteSupportForElementLifts) :
    ∃ y : F, (∀ c : Ω, y ≠ algebraMap Ω F c) ∧ ∀ γ, liftHom8 F N hA hL γ y = y := by
  obtain ⟨x, hx, -⟩ := IsCurveFunctionField.exists_transcendental5 (k := Ω) (F := F)
  set O := (finite_lift_orbit hA hL hB hD x).toFinset with hO
  have hmem : ∀ y, y ∈ O ↔ ∃ γ, liftHom8 F N hA hL γ x = y := fun y => by
    rw [hO, Set.Finite.mem_toFinset, Set.mem_range]
  set P : F[X] := ∏ y ∈ O, (X - C y) with hP
  have hPMonic : P.Monic := monic_prod_of_monic _ _ fun y _ => monic_X_sub_C y
  have hEvalXZero : P.eval x = 0 := by
    rw [hP, eval_prod]
    refine Finset.prod_eq_zero ((hmem x).2 ⟨1, by rw [map_one]; rfl⟩) ?_
    rw [eval_sub, eval_X, eval_C, sub_self]
  have hfix : ∀ γ n, liftHom8 F N hA hL γ (P.coeff n) = P.coeff n := by
    intro γ n
    have hMapPEq : P.map (liftHom8 F N hA hL γ).toRingHom = P := by
      rw [hP, Polynomial.map_prod]
      simp only [Polynomial.map_sub, map_X, map_C, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      refine Finset.prod_nbij' (liftHom8 F N hA hL γ) (liftHom8 F N hA hL γ⁻¹) ?_ ?_ ?_ ?_ ?_
      · intro y hy
        obtain ⟨δ, rfl⟩ := (hmem y).1 hy
        exact (hmem _).2 ⟨γ * δ, (liftHom_comp_apply hA hL γ δ x).symm⟩
      · intro y hy
        obtain ⟨δ, rfl⟩ := (hmem y).1 hy
        exact (hmem _).2 ⟨γ⁻¹ * δ, (liftHom_comp_apply hA hL γ⁻¹ δ x).symm⟩
      · intro y _
        exact liftHom_inv_apply hA hL γ y
      · intro y _
        have hi := liftHom_inv_apply hA hL γ⁻¹ y
        rwa [inv_inv] at hi
      · intro y _
        rfl
    have hc := congrArg (fun p : F[X] => p.coeff n) hMapPEq
    rw [coeff_map] at hc
    exact hc
  by_cases hc : ∀ n, P.coeff n ∈ Set.range (algebraMap Ω F)
  · exfalso
    obtain ⟨Q, hQ, -, hQMonic⟩ :=
      lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts (f := algebraMap Ω F) P).2 hc) hPMonic
    apply hx
    refine ⟨Q, hQMonic.ne_zero, ?_⟩
    rw [aeval_def, eval₂_eq_eval_map, hQ, hEvalXZero]
  · simp only [not_forall] at hc
    obtain ⟨n, hn⟩ := hc
    exact ⟨P.coeff n, fun c h => hn ⟨c, h.symm⟩, fun γ => hfix γ n⟩

end AutomorphismLift

open AutomorphismLift in
theorem conclusion_of_fixed_element : AutomorphismActionReduction := by
  intro hInput hD L Ω F _ _ _ _ _ _ t hB N hA hL
  obtain ⟨y, hy, hfix⟩ := exists_fixed_nonconstant hA hL hB hD
  obtain ⟨D, hD1⟩ := hInput.valMul2 Ω F y hy
  exact ⟨⟨N, ⟨y, D, hD1⟩, liftHom8 F N hA hL, lift_algebraMap3 F N hL, hfix, exists_level_fixing_element hA hL hB hD⟩, rfl⟩

end ArithmeticCore.ValuedFunctionFields.curve2
