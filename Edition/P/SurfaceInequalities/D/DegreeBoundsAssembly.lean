/- Reading edition
Transfers field embeddings along definability inclusions and assembles plane
presentations, base models, global volume and translation statements into nonemptiness and
lower boundedness of degree bounds.
-/

import P.SurfaceInequalities.V.VolumeArgumentStepInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 TangentFrame Polynomial
open SmoothCurveData (embeddingMass IsBaseChange2 IsBoundedPlanePresentation coefficientHeightSum3)
open scoped Classical

namespace degree_bounds_step_holds

variable {F E : Type} [Field F] [Field E] [Algebra F Qbar] [Algebra E Qbar]

def pull (h : IsInBaseField F ≤ IsInBaseField E) (a : F) : E := Classical.choose (h (up a) ⟨a, rfl⟩)

lemma algebra_map_pull (h : IsInBaseField F ≤ IsInBaseField E) (a : F) :
    algebraMap E Qbar (pull h a) = algebraMap F Qbar a :=
  Classical.choose_spec (h (up a) ⟨a, rfl⟩)

def inclusionHom3 (h : IsInBaseField F ≤ IsInBaseField E) : F →+* E where
  toFun := pull h
  map_one' := (algebraMap E Qbar).injective (by rw [algebra_map_pull, map_one, map_one])
  map_mul' a b := (algebraMap E Qbar).injective <| by
    rw [algebra_map_pull, map_mul, map_mul, algebra_map_pull, algebra_map_pull]
  map_zero' := (algebraMap E Qbar).injective (by rw [algebra_map_pull, map_zero, map_zero])
  map_add' a b := (algebraMap E Qbar).injective <| by
    rw [algebra_map_pull, map_add, map_add, algebra_map_pull, algebra_map_pull]

lemma up_fieldEmbedding_eq (h : IsInBaseField F ≤ IsInBaseField E) (a : F) : algebraMap E Qbar (inclusionHom3 h a) = algebraMap F Qbar a :=
  algebra_map_pull h a

end degree_bounds_step_holds

theorem degree_bounds_step_holds : DegreeBoundsStep := by
  intro hCMul hCAux hPL hSetAux hModelBound hUp hTRpow hDetermined hBase hFiber F _ _ C m hg hm
  obtain ⟨n, z, G, hG⟩ := hDetermined F C
  obtain ⟨K, _, _, _, _, j, P, hBaseProp, -, -, -, hBaseBound⟩ := hBase F C n z G hG
  obtain ⟨X, s, N₀, b, hModel⟩ := hModelBound F K n P
  obtain ⟨B, hB⟩ := hUp F K n P X s N₀ m b hModel hm
  have key : ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] [Algebra E Qbar]
      (C' : SmoothCurveData E) (p : C'.X ⟶ C.X), (∀ a : F, up (algebraMap F E a) = up a) →
      IsBaseChange2 p →
      ∃ j' : C'.field →+* K, (∀ y, P.IsDefinedOver E y ↔ y ∈ Set.range j') ∧
        VolumeBoundedBy E (Set.range j') X m (finrank ℚ E * B) ∧
        ∀ h, DeterminantHeightBound C' m h ↔ VolumeBoundedBy E (Set.range j') X m h := by
    intro E _ _ _ _ C' p hcomp hp
    obtain ⟨j', hL', hR'⟩ := hFiber F K C j hBaseProp n P hBaseBound E C' p hcomp hp
    have hFE : ∀ y, P.IsDefinedOver F y → y ∈ Set.range j' := fun y hy =>
      (hR' y).1 (fun γ _ => hy γ (fun a => γ.commutes a))
    exact ⟨j', hR', hB E C' j' hL' hFE, fun h => hTRpow E K C' j' hL' X m h (hFE _ hModel.rat) hm⟩
  refine ⟨⟨finrank ℚ F * B, fun E _ _ _ C' p hp => ?_⟩, ?_⟩
  · have : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
    have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
    let ι : E →ₐ[F] Qbar := IsAlgClosed.lift
    let _ : Algebra E Qbar := ι.toRingHom.toAlgebra
    obtain ⟨j', -, hvol, hiff⟩ := key E C' p (fun a => ι.commutes a) hp
    have hd : (finrank F E : ℝ) * (finrank ℚ F * B) = finrank ℚ E * B := by
      rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
    rw [hd]
    exact (hiff _).2 hvol
  · obtain ⟨r, f, hfLinIndep, hSpan20⟩ : ∃ (r : ℕ) (f : Fin r → K), LinearIndependent Qbar f ∧
        Submodule.span Qbar (Set.range f) = X.R m 0 := by
      have : FiniteDimensional Qbar (X.R m 0) := hCMul.finiteDim Qbar K _
      let bs := Module.finBasis Qbar (X.R m 0)
      refine ⟨_, fun i => (bs i : K), bs.linearIndependent.map' _ (Submodule.ker_subtype _), ?_⟩
      have : Set.range (fun i => (bs i : K)) = (X.R m 0).subtype '' Set.range bs := by
        rw [← Set.range_comp]; rfl
      rw [this, Submodule.span_image, bs.span_eq, Submodule.map_top, Submodule.range_subtype]
    obtain ⟨A, hA⟩ := hSetAux N₀ (m * N₀ ^ 2 + N₀) m r 1 one_pos le_rfl hm
    obtain ⟨Z, hZProp⟩ := hA F K n P X s b f hModel hfLinIndep hSpan20
    obtain ⟨E, _, _, _, hFE, hEProp⟩ := (hPL.plain F).2.1 Z
    obtain ⟨T, -⟩ := hPL.ext E
    obtain ⟨γ, γ', hGammaEq6, -⟩ := hZProp E hFE hEProp T
    let _ : Algebra F E := (degree_bounds_step_holds.inclusionHom3 hFE).toAlgebra
    have : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
    have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
    obtain ⟨⟨C', p, hp⟩, -⟩ := hCAux F E C
    obtain ⟨j', hR', -, hiff⟩ := key E C' p (fun a => degree_bounds_step_holds.up_fieldEmbedding_eq hFE a) hp
    have hRangeEq : {y | P.IsDefinedOver E y} = Set.range j' := Set.ext hR'
    rw [hRangeEq] at hGammaEq6
    obtain ⟨V, hV⟩ : ∃ V : ℝ, ∀ h ∈ uniformCurveBounds C m, V ≤ (finrank F E : ℝ) * h :=
      ⟨_, fun h hh => (hiff _).1 (hh E C' p hp) r f γ γ' hGammaEq6⟩
    have hpos : (0 : ℝ) < finrank F E := Nat.cast_pos.2 Module.finrank_pos
    refine ⟨V / finrank F E, fun h hh => ?_⟩
    rw [div_le_iff₀ hpos, mul_comm]
    exact hV h hh

end ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty
