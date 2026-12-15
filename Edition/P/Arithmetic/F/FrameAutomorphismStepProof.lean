/- Reading edition
Proves the frame automorphism step by showing a frame's derivation commutes with a field
automorphism, comparing the derivation with its conjugate through the automorphism.
-/

import P.Arithmetic.G.GluingAndOrthonormalityStatements
import P.Arithmetic.G.GaussPointAndNodeFiberLemmas
import P.Arithmetic.R.ResidueReductionCalculus

namespace ArithmeticCore.ValuedFunctionFields.Statements3

open Module Conjugation
open scoped Classical NNReal

theorem frame_automorphism_step_holds : FrameAutomorphismStep := by
  intro cl Ω F _ _ _ _ X j hx
  have hD : ∀ f, X.D (j.σ f) = j.σ (X.D f) := fun f => by
    let δ : Derivation Ω F F := Derivation.mk'
      { toFun := fun f => j.σ.symm (X.D (j.σ f))
        map_add' := by simp
        map_smul' := fun a f => j.σ.injective (by simp [Algebra.smul_def, j.comm]) } (by simp)
    have := congrArg (fun D : Derivation Ω F F => D f) (cl.valInv Ω F X.D δ _ X.hD)
    exact j.σ.symm_apply_eq.1 (by simpa [δ, hx, X.hD] using this)
  refine ⟨hD, fun n q hq => (mem_graded_piece_iff_order_bounds cl).2 fun P => ?_, fun n b b' hb q => congrArg sSup (Set.ext fun s => ⟨?_, ?_⟩)⟩
  · obtain ⟨P, rfl⟩ := (Place5.transport_bijective j).2 P
    have o := fun f => (cl.inertiaBase Ω F F j P f).1
    have hValNeZero := P.order_uniformizer cl.valNeZero
    rw [cl.valSub2 Ω F X _ _ ((o _).trans hValNeZero), hD, o, ← cl.valSub2 Ω F X _ _ hValNeZero]
    exact ((mem_graded_piece_iff_order_bounds cl).1 hq P).imp (fun h => by rw [h, map_zero]) fun h => by rwa [o]
  · rintro ⟨w, z, hw, rfl⟩
    refine ⟨w.comap j.σ.symm.toRingHom, j.σ z, fun c => ?_, by simp [hD]⟩
    obtain ⟨c, rfl⟩ := j.τ.surjective c
    simpa [← j.comm, hb] using hw c
  · rintro ⟨w, z, hw, rfl⟩
    obtain ⟨z, rfl⟩ := j.σ.surjective z
    refine ⟨w.comap j.σ.toRingHom, z, fun c => ?_, by simp [hD]⟩
    simpa [j.comm, hb, Valuation.comap_apply] using hw (j.τ c)

end ArithmeticCore.ValuedFunctionFields.Statements3
