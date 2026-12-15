/- Reading edition
Shows a surjective linear map plus complementary coordinates gives a linear isomorphism,
and uses the inverse function theorem to parametrize the zero set of F holomorphically.
-/

import P.Arithmetic.R.ReductionStepInterfaces

noncomputable section

namespace ArithmeticCore.imports

open ArithmeticCore.PluriformRegularity

namespace implicit_coordinate_parametrization

variable {N r n : ℕ}

theorem bijective_prod_of_surjective_and_lifts (A : (Fin N → ℂ) →L[ℂ] (Fin r → ℂ)) (B : (Fin N → ℂ) →L[ℂ] (Fin n → ℂ))
    (hrn : r + n = N) (hA : Function.Surjective A)
    (hWitness : ∀ i, ∃ v, A v = 0 ∧ B v = Pi.single i 1) : Function.Bijective (A.prod B) := by
  choose v hWitness using hWitness
  have hs : Function.Surjective (A.prod B) := by
    rintro ⟨a, b⟩
    obtain ⟨x, hx⟩ := hA a
    refine ⟨x + ∑ i, (b i - B x i) • v i, ?_⟩
    have h1 : A (x + ∑ i, (b i - B x i) • v i) = a := by simp [map_sum, (hWitness _).1, hx]
    have h2 : B (x + ∑ i, (b i - B x i) • v i) = b := by
      ext j
      simp [map_sum, (hWitness _).2, Finset.sum_apply, Pi.single_apply]
    simp [h1, h2]
  refine ⟨?_, hs⟩
  have hr : Module.finrank ℂ (Fin N → ℂ) = Module.finrank ℂ ((Fin r → ℂ) × (Fin n → ℂ)) := by
    simp [Module.finrank_prod, hrn]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr
    (f := ((A.prod B : (Fin N → ℂ) →L[ℂ] _) : (Fin N → ℂ) →ₗ[ℂ] _))).mpr hs

theorem exists_equiv_prod_of_surjective_and_lifts (A : (Fin N → ℂ) →L[ℂ] (Fin r → ℂ)) (B : (Fin N → ℂ) →L[ℂ] (Fin n → ℂ))
    (hrn : r + n = N) (hA : Function.Surjective A)
    (hWitness : ∀ i, ∃ v, A v = 0 ∧ B v = Pi.single i 1) :
    ∃ E : (Fin N → ℂ) ≃L[ℂ] ((Fin r → ℂ) × (Fin n → ℂ)),
      (E : (Fin N → ℂ) →L[ℂ] _) = A.prod B := by
  refine ⟨(LinearEquiv.ofBijective ((A.prod B : (Fin N → ℂ) →L[ℂ] _) : (Fin N → ℂ) →ₗ[ℂ] _)
    (bijective_prod_of_surjective_and_lifts A B hrn hA hWitness)).toContinuousLinearEquiv, ?_⟩
  ext x : 1
  rfl

end implicit_coordinate_parametrization

theorem implicit_coordinate_parametrization : implicitCoordinateParametrization := by
  intro N r n F ζ y₀ W₀ hrn hRankLe hy₀ hF hζ hsurj hWitness
  obtain ⟨Φ, hPhiDef⟩ : ∃ Φ : (Fin N → ℂ) → (Fin r → ℂ) × (Fin n → ℂ), Φ = fun y => (F y, ζ y) :=
    ⟨_, rfl⟩
  have hPhiApply3 : ∀ y, Φ y = (F y, ζ y) := fun y => by rw [hPhiDef]
  have hPhiDiff : ContDiffOn ℂ 1 Φ W₀ := hPhiDef ▸ hF.prodMk hζ
  have hPhiContDiffAt : ∀ y ∈ W₀, ContDiffAt ℂ 1 Φ y := fun y hy => hPhiDiff.contDiffAt (hRankLe.mem_nhds hy)
  have hFderivEq : ∀ y ∈ W₀, fderiv ℂ Φ y = (fderiv ℂ F y).prod (fderiv ℂ ζ y) := fun y hy => by
    rw [hPhiDef]
    exact DifferentiableAt.fderiv_prodMk
      ((hF.contDiffAt (hRankLe.mem_nhds hy)).differentiableAt one_ne_zero)
      ((hζ.contDiffAt (hRankLe.mem_nhds hy)).differentiableAt one_ne_zero)
  obtain ⟨Φ', hPhiEquiv⟩ : ∃ Φ' : (Fin N → ℂ) ≃L[ℂ] ((Fin r → ℂ) × (Fin n → ℂ)),
      (Φ' : (Fin N → ℂ) →L[ℂ] _) = fderiv ℂ Φ y₀ := by
    rw [hFderivEq y₀ hy₀]
    exact implicit_coordinate_parametrization.exists_equiv_prod_of_surjective_and_lifts _ _ hrn hsurj hWitness
  have hHasDeriv : HasFDerivAt Φ (Φ' : (Fin N → ℂ) →L[ℂ] _) y₀ := by
    rw [hPhiEquiv]
    exact ((hPhiContDiffAt y₀ hy₀).differentiableAt one_ne_zero).hasFDerivAt
  set e := (hPhiContDiffAt y₀ hy₀).toOpenPartialHomeomorph Φ hHasDeriv one_ne_zero with heDef2
  have he : (e : (Fin N → ℂ) → _) = Φ := ContDiffAt.toOpenPartialHomeomorph_coe _ _ _
  set W := e.source ∩ (W₀ ∩ fderiv ℂ Φ ⁻¹'
    Set.range (ContinuousLinearEquiv.toContinuousLinearMap
      (M₁ := Fin N → ℂ) (M₂ := (Fin r → ℂ) × (Fin n → ℂ)) (σ₁₂ := RingHom.id ℂ))) with hWDef2
  have hWOpen : IsOpen W := e.open_source.inter
    ((hPhiDiff.continuousOn_fderiv_of_isOpen hRankLe le_rfl).isOpen_inter_preimage hRankLe
      ContinuousLinearEquiv.isOpen)
  set U := (fun w : Fin n → ℂ => ((0 : Fin r → ℂ), w)) ⁻¹' (e.target ∩ e.symm ⁻¹' W)
    with hUDef3
  have hUo : IsOpen U :=
    (e.isOpen_inter_preimage_symm hWOpen).preimage (continuous_const.prodMk continuous_id)
  have hfd : ∀ w ∈ U, ∃ E : (Fin N → ℂ) ≃L[ℂ] ((Fin r → ℂ) × (Fin n → ℂ)),
      (E : (Fin N → ℂ) →L[ℂ] _) = fderiv ℂ Φ (e.symm (0, w)) ∧
      HasFDerivAt e (E : (Fin N → ℂ) →L[ℂ] _) (e.symm (0, w)) := by
    intro w hw
    obtain ⟨E, hE⟩ := hw.2.2.2
    refine ⟨E, hE, ?_⟩
    rw [he, hE]
    exact ((hPhiContDiffAt _ hw.2.2.1).differentiableAt one_ne_zero).hasFDerivAt
  refine ⟨U, W, fun w => e.symm (0, w), hUo, hWOpen,
    ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _, hy₀, Φ', hPhiEquiv⟩,
    fun y hy => hy.2.1, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨E, -, hE⟩ := hfd w hw
    have hc : ContDiffAt ℂ 1 e (e.symm (0, w)) := by rw [he]; exact hPhiContDiffAt _ hw.2.2.1
    exact ((e.contDiffAt_symm hw.1 hE hc).comp w
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  · intro y hy hFZero
    have heEq : e y = (0, ζ y) := by rw [he, hPhiApply3, hFZero]
    refine ⟨ζ y, ?_, ?_⟩
    · show (0, ζ y) ∈ e.target ∧ e.symm (0, ζ y) ∈ W
      rw [← heEq, e.left_inv hy.1]
      exact ⟨e.map_source hy.1, hy⟩
    · show e.symm (0, ζ y) = y
      rw [← heEq, e.left_inv hy.1]
  · intro w hw
    have h1 := e.right_inv hw.1
    rw [he, hPhiApply3] at h1
    obtain ⟨hFirst, hSndEq2⟩ := Prod.mk.inj h1
    refine ⟨hw.2, hFirst, hSndEq2, ?_⟩
    intro u v huMem hvMem
    obtain ⟨E, hESpec13, hE⟩ := hfd w hw
    have hψ : HasFDerivAt (fun w : Fin n → ℂ => e.symm (0, w))
        ((E.symm : ((Fin r → ℂ) × (Fin n → ℂ)) →L[ℂ] (Fin N → ℂ)).comp
          ((0 : (Fin n → ℂ) →L[ℂ] (Fin r → ℂ)).prod (ContinuousLinearMap.id ℂ _))) w :=
      (e.hasFDerivAt_symm hw.1 hE).comp w ((hasFDerivAt_const 0 w).prodMk (hasFDerivAt_id w))
    rw [hψ.fderiv]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
      zero_apply, ContinuousLinearMap.coe_id', id_eq,
      ContinuousLinearEquiv.coe_coe]
    rw [ContinuousLinearEquiv.symm_apply_eq]
    have hCoe : E v = (E : (Fin N → ℂ) →L[ℂ] _) v := rfl
    rw [hCoe, hESpec13, hFderivEq _ hw.2.2.1, ContinuousLinearMap.prod_apply, huMem, hvMem]

end ArithmeticCore.imports
