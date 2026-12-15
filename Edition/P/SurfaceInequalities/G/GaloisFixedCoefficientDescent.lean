/- Reading edition
Shows that algebraic numbers fixed by every automorphism over F come from F. Derives
coefficient descent for fixed vectors with independent fixed bases and shows the Galois
action commutes with the frame derivation.
-/

import P.SurfaceInequalities.F.FrameReductionStatements

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module ValuedFunctionFields NumberField Coordinates4 Polynomial Val
open scoped NNReal Classical

namespace galois_action_facts_holds

variable {F K : Type} [Field F] [Algebra F Qbar] [Field K] [Algebra Qbar K] {n : ℕ}

theorem mem_base_of_galois_fixed2 [NumberField F] (a : Qbar) (h : ∀ γ : Qbar ≃ₐ[F] Qbar, γ a = a) :
    IsInBaseField F a := by
  have : IsScalarTower ℚ F Qbar := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : Algebra.IsAlgebraic F Qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  have : IsAlgClosure F Qbar := ⟨inferInstance, inferInstance⟩
  have : IsGalois F Qbar := IsAlgClosure.isGalois F Qbar
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed a).2 h)
  exact ⟨c, hc⟩

theorem action_sum_smul_of_fixed (C : GaloisEquivariantPlaneModel F K n) (γ : Qbar ≃ₐ[F] Qbar) {ι : Type} [Fintype ι] (e : ι → K)
    (a : ι → Qbar) (he : ∀ i, C.IsDefinedOver F (e i)) :
    C.ρ γ (∑ i, a i • e i) = ∑ i, γ (a i) • e i := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, map_mul, C.hFixed66, he i γ (fun c => γ.commutes c), ← Algebra.smul_def]

theorem coeff [NumberField F] (C : GaloisEquivariantPlaneModel F K n) {ι : Type} [Fintype ι] (e : ι → K)
    (a : ι → Qbar) (hl : LinearIndependent Qbar e) (he : ∀ i, C.IsDefinedOver F (e i))
    (hs : C.IsDefinedOver F (∑ i, a i • e i)) (i : ι) : IsInBaseField F (a i) := by
  apply mem_base_of_galois_fixed2
  intro γ
  have h1 := hs γ (fun c => γ.commutes c)
  rw [action_sum_smul_of_fixed C γ e a he] at h1
  have h2 : ∑ j, (γ (a j) - a j) • e j = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h1, sub_self]
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hl _ h2 i)

theorem eq_zero_of_sum_smul_eq_zero_of_fixed [NumberField F] (C : GaloisEquivariantPlaneModel F K n) {r : ℕ} (a : Fin r → Qbar) (ψ : Fin r → K)
    (ha : LinearIndependent F a) (hψ : ∀ i, C.IsDefinedOver F (ψ i)) (hs : ∑ i, a i • ψ i = 0)
    (i : Fin r) : ψ i = 0 := by
  obtain ⟨κ, f, hf, hSpanEq, hli⟩ := exists_linearIndependent' Qbar ψ
  have : Finite κ := Finite.of_injective f hf
  have : Fintype κ := Fintype.ofFinite κ
  have hCombo : ∀ i, ∃ c : κ → Qbar, ∑ j, c j • (ψ ∘ f) j = ψ i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun Qbar).1 (hSpanEq ▸ Submodule.subset_span ⟨i, rfl⟩)
  choose c hc using hCombo
  have hCoeffProp : ∀ i j, IsInBaseField F (c i j) := fun i j =>
    coeff C (ψ ∘ f) (c i) hli (fun j => hψ _) (by rw [hc i]; exact hψ i) j
  choose d hd using hCoeffProp
  have h3 : ∑ j, (∑ i, a i * c i j) • (ψ ∘ f) j = 0 := by
    calc ∑ j, (∑ i, a i * c i j) • (ψ ∘ f) j
          = ∑ i, a i • ∑ j, c i j • (ψ ∘ f) j := by
          simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]
          exact Finset.sum_comm
      _ = ∑ i, a i • ψ i := Finset.sum_congr rfl fun i _ => by rw [hc i]
      _ = 0 := hs
  have h4 : ∀ j, ∑ i, d i j • a i = 0 := fun j => by
    have := Fintype.linearIndependent_iff.1 hli _ h3 j
    simp only [Algebra.smul_def]
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (congrArg (· * a i) (hd i j)).trans (mul_comm _ _)
  have h5 : ∀ j, c i j = 0 := fun j => by
    rw [← hd i j, Fintype.linearIndependent_iff.1 ha _ (h4 j) i]
    simp
  rw [← hc i]
  simp [h5]

theorem rho_commutes_with_derivation [IsCurveFunctionField Qbar K] (hc : FunctionFieldInputs) (C : GaloisEquivariantPlaneModel F K n) (X : Frame Qbar K)
    (hx : C.IsDefinedOver F X.x) (γ : Qbar ≃ₐ[F] Qbar) (φ : K) :
    C.ρ γ (X.D φ) = X.D (C.ρ γ φ) := by
  set σ := C.ρ γ with hσ
  have hSigmaAlgMap : ∀ c : Qbar, σ.symm (algebraMap Qbar K (γ c)) = algebraMap Qbar K c := fun c => by
    rw [RingEquiv.symm_apply_eq, hσ, C.hFixed66]
  let L : K →ₗ[Qbar] K :=
    { toFun := fun u => σ.symm (X.D (σ u))
      map_add' := fun u v => by simp only [map_add]
      map_smul' := fun c u => by
        simp only [Algebra.smul_def, RingHom.id_apply]
        rw [map_mul, hσ, C.hFixed66, ← hσ, Derivation.leibniz, X.D.map_algebraMap, smul_zero,
          add_zero, smul_eq_mul, map_mul, hSigmaAlgMap] }
  let D' : Derivation Qbar K K := Derivation.mk' L fun u v => by
    show σ.symm (X.D (σ (u * v))) = u • σ.symm (X.D (σ v)) + v • σ.symm (X.D (σ u))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply, smul_eq_mul, smul_eq_mul]
  have hDX : D' X.x = 1 := by
    show σ.symm (X.D (σ X.x)) = 1
    rw [hσ, hx γ (fun c => γ.commutes c), X.hD, map_one]
  have hD := hc.valInv Qbar K X.D D' X.x X.hD
  rw [hDX, one_smul] at hD
  have h1 : σ.symm (X.D (σ φ)) = X.D φ := by
    show D' φ = X.D φ
    rw [hD]
  rw [← h1, RingEquiv.apply_symm_apply]

end galois_action_facts_holds

theorem galois_action_facts_holds : RationalityFactsReduction := by
  intro hc _ F K _ _ _ _ _ _ n C
  exact ⟨fun X hx γ φ => galois_action_facts_holds.rho_commutes_with_derivation hc C X hx γ φ,
    fun r e a hl he hs i => galois_action_facts_holds.coeff C e a hl he hs i,
    fun r a ψ ha hψ hs i => galois_action_facts_holds.eq_zero_of_sum_smul_eq_zero_of_fixed C a ψ ha hψ hs i⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
