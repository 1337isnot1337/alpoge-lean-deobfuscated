/- Reading edition
Transports automorphisms of Q̄ over F to the pushout field K via the tensor product,
checking action on generators, and uses this group action to prove frame descent.
-/

import P.SurfaceInequalities.S.SchemeLogChartInputs

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 SmoothCurveData KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

section DifferentialSpan

variable {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀]
  [Algebra F Qbar] [Algebra K₀ K] [Algebra Qbar K] [Algebra F K] [IsScalarTower F K₀ K]
  [IsScalarTower F Qbar K]

lemma isGalois_algebraicClosure2 [NumberField F] : IsGalois F Qbar := by
  have : Algebra.IsAlgebraic F Qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  have : IsAlgClosure F Qbar := ⟨inferInstance, this⟩
  exact {}

def pushoutGaloisAction [Algebra.IsPushout F K₀ Qbar K] (γ : Qbar ≃ₐ[F] Qbar) : K ≃ₐ[F] K :=
  ((Algebra.IsPushout.equiv F K₀ Qbar K).symm.restrictScalars F).trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl (R := F) (A₁ := K₀)) γ).trans
      ((Algebra.IsPushout.equiv F K₀ Qbar K).restrictScalars F))

lemma pushoutGaloisAction_tmul [Algebra.IsPushout F K₀ Qbar K] (γ : Qbar ≃ₐ[F] Qbar)
    (t : K₀ ⊗[F] Qbar) :
    pushoutGaloisAction (K₀ := K₀) γ (Algebra.IsPushout.equiv F K₀ Qbar K t) =
      Algebra.IsPushout.equiv F K₀ Qbar K
        (Algebra.TensorProduct.congr (AlgEquiv.refl (R := F) (A₁ := K₀)) γ t) := by
  simp [pushoutGaloisAction]

lemma pushoutGaloisAction_algebraMap_mul [Algebra.IsPushout F K₀ Qbar K] (γ : Qbar ≃ₐ[F] Qbar) (a : K₀)
    (c : Qbar) :
    pushoutGaloisAction (K₀ := K₀) γ (algebraMap K₀ K a * algebraMap Qbar K c) =
      algebraMap K₀ K a * algebraMap Qbar K (γ c) := by
  rw [← Algebra.IsPushout.equiv_tmul F K₀ Qbar K a c, pushoutGaloisAction_tmul,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
    Algebra.IsPushout.equiv_tmul]
  rfl

lemma pushoutGaloisAction_closure [Algebra.IsPushout F K₀ Qbar K] (γ : Qbar ≃ₐ[F] Qbar) (c : Qbar) :
    pushoutGaloisAction (K₀ := K₀) γ (algebraMap Qbar K c) = algebraMap Qbar K (γ c) := by
  have h := pushoutGaloisAction_algebraMap_mul (K₀ := K₀) (K := K) γ 1 c
  simpa only [map_one, one_mul] using h

lemma pushoutGaloisAction_base [Algebra.IsPushout F K₀ Qbar K] (γ : Qbar ≃ₐ[F] Qbar) (a : K₀) :
    pushoutGaloisAction (K₀ := K₀) γ (algebraMap K₀ K a) = algebraMap K₀ K a := by
  have h := pushoutGaloisAction_algebraMap_mul (K₀ := K₀) (K := K) γ a 1
  simpa only [map_one, mul_one] using h

lemma algHom_eq_of_agree_on_generators [Algebra.IsPushout F K₀ Qbar K] (f g : K →ₐ[F] K)
    (h₁ : ∀ c, f (algebraMap Qbar K c) = g (algebraMap Qbar K c))
    (h₂ : ∀ a, f (algebraMap K₀ K a) = g (algebraMap K₀ K a)) (x : K) : f x = g x := by
  have : f = g := Algebra.IsPushout.algHom_ext (R := F) (S := K₀) (R' := Qbar)
    (S' := K) (h₁ := AlgHom.ext h₁) (h₂ := AlgHom.ext h₂)
  rw [this]

def pushoutGaloisHom [Algebra.IsPushout F K₀ Qbar K] : (Qbar ≃ₐ[F] Qbar) →* (K ≃+* K) where
  toFun γ := (pushoutGaloisAction (K₀ := K₀) γ).toRingEquiv
  map_one' := by
    ext x
    change pushoutGaloisAction (K₀ := K₀) 1 x = x
    exact algHom_eq_of_agree_on_generators (K₀ := K₀) (pushoutGaloisAction (K₀ := K₀) 1).toAlgHom (AlgHom.id F K)
      (fun c => by rw [AlgEquiv.toAlgHom_apply, pushoutGaloisAction_closure]; rfl)
      (fun a => by rw [AlgEquiv.toAlgHom_apply, pushoutGaloisAction_base]; rfl) x
  map_mul' γ δ := by
    ext x
    change pushoutGaloisAction (K₀ := K₀) (γ * δ) x =
      pushoutGaloisAction (K₀ := K₀) γ (pushoutGaloisAction (K₀ := K₀) δ x)
    exact algHom_eq_of_agree_on_generators (K₀ := K₀) (pushoutGaloisAction (K₀ := K₀) (γ * δ)).toAlgHom
      ((pushoutGaloisAction (K₀ := K₀) γ).toAlgHom.comp (pushoutGaloisAction (K₀ := K₀) δ).toAlgHom)
      (fun c => by
        rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply,
          AlgEquiv.toAlgHom_apply, pushoutGaloisAction_closure, pushoutGaloisAction_closure, pushoutGaloisAction_closure]
        rfl)
      (fun a => by
        rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply,
          AlgEquiv.toAlgHom_apply, pushoutGaloisAction_base, pushoutGaloisAction_base, pushoutGaloisAction_base]) x

end DifferentialSpan

theorem frame_descent_reduction_proof : FrameDescentReduction := by
  intro scheme_inputs_hold F K₀ _ _ _ _ hF K _ _ _ _ _ _ _ _ X d hadj hx hD
  have hGalois : IsGalois F Qbar := isGalois_algebraicClosure2
  have halg : Algebra.IsAlgebraic F Qbar := inferInstance
  have hpo : Algebra.IsPushout F K₀ Qbar K := (scheme_inputs_hold.familyData F K₀ Qbar K hF halg hadj).1
  have hbc : IsBaseChange Qbar (IsScalarTower.toAlgHom F K₀ K).toLinearMap := hpo.symm.out
  refine ⟨⟨pushoutGaloisHom (K₀ := K₀), fun γ c => pushoutGaloisAction_closure γ c,
    fun γ a => pushoutGaloisAction_base γ a⟩, ?_, ?_⟩
  · intro φ hφ
    let b := Module.Basis.ofVectorSpace F K₀
    let B := hbc.basis b
    have hB : ∀ i, B i = algebraMap K₀ K (b i) := fun i => by
      simp [B, IsBaseChange.basis_apply]
    have hfix : ∀ (γ : Qbar ≃ₐ[F] Qbar) i, γ (B.repr φ i) = B.repr φ i := by
      intro γ i
      have h1 : pushoutGaloisAction (K₀ := K₀) γ φ = φ :=
        hφ (pushoutGaloisHom (K₀ := K₀) γ) (fun a => pushoutGaloisAction_base γ a)
      set c := B.repr φ with hc
      have hsum : φ = Finsupp.linearCombination Qbar B c := (B.linearCombination_repr φ).symm
      have h2 : pushoutGaloisAction (K₀ := K₀) γ φ =
          Finsupp.linearCombination Qbar B (c.mapRange γ (map_zero γ)) := by
        conv_lhs => rw [hsum]
        rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
          Finsupp.sum_mapRange_index (by simp), Finsupp.sum, Finsupp.sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hB, Algebra.smul_def, Algebra.smul_def, mul_comm, mul_comm (algebraMap Qbar K _)]
        exact pushoutGaloisAction_algebraMap_mul γ (b j) (c j)
      have h3 := congrArg (fun y => B.repr y i) (h2.symm.trans h1)
      simpa [Module.Basis.repr_linearCombination] using h3
    have hmem : φ ∈ (IsScalarTower.toAlgHom F K₀ K).range := by
      rw [← B.linearCombination_repr φ, Finsupp.linearCombination_apply]
      refine Subalgebra.sum_mem _ fun i _ => ?_
      obtain ⟨f, hf⟩ :=
        (InfiniteGalois.mem_range_algebraMap_iff_fixed (B.repr φ i)).2 (fun γ => hfix γ i)
      have hBRange : B i ∈ (IsScalarTower.toAlgHom F K₀ K).range := by
        rw [hB]; exact AlgHom.mem_range_self (IsScalarTower.toAlgHom F K₀ K) (b i)
      beta_reduce
      rw [← hf, algebraMap_smul]
      exact Subalgebra.smul_mem _ hBRange f
    obtain ⟨y, hy⟩ := hmem
    exact ⟨y, by simpa using hy⟩
  · intro N e he
    have hs : LinearIndepOn F id (Set.range e) := he.linearIndepOn_id
    let b := Module.Basis.extend hs
    let B := hbc.basis b
    let g : Fin N → hs.extend (Set.subset_univ _) :=
      fun i => ⟨e i, hs.subset_extend _ ⟨i, rfl⟩⟩
    have hg : Function.Injective g := fun i j h => he.injective (congrArg Subtype.val h)
    have := B.linearIndependent.comp g hg
    convert this using 1
    funext i
    simp [B, g, IsBaseChange.basis_apply, b, Module.Basis.coe_extend]

end ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme
