/- Reading edition
Shows semilinear automorphisms fixing the frame coordinate commute with its derivation and
preserve the canonical divisor, so the space of canonical sections is stable under them.
-/

import P.Arithmetic.U.UniversalSeparatingVector
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Slope3.UniversalDegree

open ArithmeticCore.ValuedFunctionFields

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F]

theorem derivation_commutes_with_equiv (hO : derivationUnique) (X : Frame Ω F) (j : F ≃+* F) (σ : Ω ≃+* Ω)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) (hx : j X.x = X.x) (f : F) :
    X.D (j f) = j (X.D f) := by
  have hs : ∀ c, j.symm (algebraMap Ω F c) = algebraMap Ω F (σ.symm c) := fun c => by
    rw [RingEquiv.symm_apply_eq, hj, RingEquiv.apply_symm_apply]
  let D' : Derivation Ω F F :=
    { toFun := fun f => j (X.D (j.symm f))
      map_add' := fun a b => by simp only [map_add]
      map_smul' := fun c a => by
        change j (X.D (j.symm (c • a))) = c • j (X.D (j.symm a))
        rw [Algebra.smul_def, map_mul, hs, ← Algebra.smul_def, X.D.map_smul, Algebra.smul_def,
          map_mul, hj, RingEquiv.apply_symm_apply, ← Algebra.smul_def]
      map_one_eq_zero' := by
        change j (X.D (j.symm 1)) = 0
        rw [map_one, X.D.map_one_eq_zero, map_zero]
      leibniz' := fun a b => by
        change j (X.D (j.symm (a * b))) = a • j (X.D (j.symm b)) + b • j (X.D (j.symm a))
        simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, RingEquiv.apply_symm_apply] }
  have hDx : D' X.x = 1 := by
    change j (X.D (j.symm X.x)) = 1
    rw [j.symm_apply_eq.2 hx.symm, X.hD, map_one]
  have h := congrArg (fun E : Derivation Ω F F => E (j f)) (hO Ω F X.D D' X.x X.hD)
  simp only [hDx, one_smul] at h
  change j (X.D (j.symm (j f))) = X.D (j f) at h
  rw [RingEquiv.symm_apply_apply] at h
  exact h.symm

theorem canonical_divisor_map_eq (cl : FunctionFieldInputs) (X : Frame Ω F) (j : F ≃+* F) (σ : Ω ≃+* Ω)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) (hx : j X.x = X.x) (P : Place5 Ω F) :
    X.K (P.mapPlace ⟨j, σ, hj⟩) = X.K P := by
  have hp := P.order_uniformizer cl.valNeZero
  have hz : (P.mapPlace ⟨j, σ, hj⟩).order3 (j P.uniformizer5) = 1 :=
    ((cl.inertiaBase Ω F F ⟨j, σ, hj⟩ P P.uniformizer5).1).trans hp
  rw [(X.canonical_order_eq_neg_order_deriv cl.valZero cl.valMul2 cl.valInv cl.valSub2 _ hz).2,
    (X.canonical_order_eq_neg_order_deriv cl.valZero cl.valMul2 cl.valInv cl.valSub2 P hp).2,
    derivation_commutes_with_equiv cl.valInv X j σ hj hx, (cl.inertiaBase Ω F F ⟨j, σ, hj⟩ P _).1]

theorem canonical_sections_auto_stable [Algebra ℂ Ω] (cl : FunctionFieldInputs) (X : Frame Ω F) (hx : X.x ∈ semilinearFixedField Ω F) :
    BoundedTensorSublattice (riemannRochSpace2 Ω X.K) := by
  intro j σ hj q hq
  have hs : ∀ c, j.symm (algebraMap Ω F c) = algebraMap Ω F (σ.symm c) := fun c => by
    rw [RingEquiv.symm_apply_eq, hj, AlgEquiv.apply_symm_apply]
  have hxs : j.symm X.x = X.x := j.symm_apply_eq.2 (hx j σ hj).symm
  rw [cl.spaceMono] at hq ⊢
  intro Q
  let φ : SemilinearFieldIso Ω F F := ⟨j.symm, σ.symm.toRingEquiv, hs⟩
  have hK := canonical_divisor_map_eq cl X j.symm σ.symm.toRingEquiv hs hxs Q
  have hDerivMap := (cl.inertiaBase Ω F F φ Q (j q)).1
  change (Q.mapPlace φ).order3 (j.symm (j q)) = Q.order3 (j q) at hDerivMap
  rw [RingEquiv.symm_apply_apply] at hDerivMap
  rcases hq (Q.mapPlace φ) with h | h
  · left
    rw [h, map_zero]
  · right
    change -(X.K (Q.mapPlace φ)) ≤ (Q.mapPlace φ).order3 q at h
    rw [hK, hDerivMap] at h
    exact h

end ArithmeticCore.ValuedFunctionFields.Slope3.UniversalDegree
