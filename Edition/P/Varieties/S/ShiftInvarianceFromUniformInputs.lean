/- Reading edition
Shows that the shift invariance property follows from uniform bound inputs, using linear
independence of a family to ensure its leading term is nonzero before propagating the
structure.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.S.SpecializationOfFieldGenerators

set_option autoImplicit false
noncomputable section
open Set

namespace ProjectiveVarieties2

theorem shift_invariant_of_inputs : DirectionsIncluded → UniformBoundInputs → SimultaneousExtensionExists := by
  intro _ u E R _ _ _ _ r ψ hg hb
  classical
  obtain ⟨hr, hli, htop⟩ := hb
  have h0 : ψ ⟨0, hr⟩ ≠ 0 := hli.ne_zero _
  have hx : IntermediateField.adjoin E (range fun v => ψ v / ψ ⟨0, hr⟩) = ⊤ := by
    rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
    rintro _ ⟨v, v', rfl⟩
    rw [← div_div_div_cancel_right₀ h0]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨v, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨v', rfl⟩)
  have hfg : UniformBounds2.FinitelyGeneratedExtension E R := by
    show (⊤ : IntermediateField E R).FG
    rw [← hx]
    exact IntermediateField.fg_adjoin_of_finite (finite_range _)
  obtain ⟨b, hf, hRoot, H⟩ := SpecializationOfFieldGenerators.exists_finite_basis_lifting_homs ψ ⟨0, hr⟩ h0 hx
  have _ : Fintype b := hf.fintype
  refine ⟨Fintype.card b, fun L Ω I _ _ _ _ ι i j g hc hι hInj hz => ?_⟩
  obtain ⟨ε⟩ := Function.Embedding.nonempty_of_card_le hc
  have hd : (Matrix.of fun k l : b => i (ι (ε l) k)).det ≠ 0 := by
    obtain ⟨L₀, _, _, ι₀, h₀⟩ := u.pow.1 E R hfg b
    obtain ⟨-, -, -, -, h5, -, h7⟩ := u.pow.2 E R hfg hg L₀ b ι₀ h₀
    obtain ⟨α, hα⟩ := h7 L I ι ε hι
    have h1 := SpecializationOfFieldGenerators.det_ne_zero_of_linearIndependent_monomials (fun k l : b => ι₀ l k) (h5 b _ hRoot)
    have h2 := (map_ne_zero (i.comp (α : L₀ →+* L))).2 h1
    rw [RingHom.map_det] at h2
    have h3 : (i.comp (α : L₀ →+* L)).mapMatrix (Matrix.of fun k l : b => ι₀ l k) =
        Matrix.of fun k l : b => i (ι (ε l) k) := by
      ext k l
      exact congrArg i (hα l k)
    rwa [h3] at h2
  obtain ⟨R', _, _, i', hi', hiComp⟩ : ∃ (R' : Type) (_ : Field R') (_ : Algebra Ω R') (i' : R →+* R'),
      IsTrdegPreservingExtension (i.comp (algebraMap E L)) i' ∧ LinearIndependent Ω (i' ∘ ψ) := by
    let _ : Algebra E Ω := (i.comp (algebraMap E L)).toAlgebra
    obtain ⟨R', _, _, _, _, i', hF⟩ := u.toTensor2.2 E R hfg Ω
    exact ⟨R', inferInstance, inferInstance, (i' : R →+* R'),
      ⟨fun c => (i'.commutes c).trans (IsScalarTower.algebraMap_apply E Ω R' c), hF.1, hF.2⟩,
      (u.toTensor2.1 E Ω R' R i' hfg hg hF).2.1 _ ψ hli⟩
  obtain ⟨j', h1, h2⟩ := H Ω R' (i.comp (algebraMap E L)) (j.comp (algebraMap E L))
    (fun z => i.comp (ι (ε z) : R →+* L)) (fun z => j.comp (ι (ε z) : R →+* L)) g i'
    (fun z c => congrArg i ((ι (ε z)).commutes c)) (fun z c => congrArg j ((ι (ε z)).commutes c)) hInj
    (fun z => hz (ε z)) hd hi'.1 hi'.2.1 hi'.2.2 hiComp
  exact ⟨R', inferInstance, inferInstance, i', j', hi', h1, h2, hi'.2.2⟩

end ProjectiveVarieties2
