/- Reading edition
Constructs derivations with prescribed values on a transcendence basis in characteristic
zero and establishes dual frames and nonvanishing Jacobians for finitely generated fields.
-/

import P.AdditionalResults.F.FrameAndValuationBoundStatements
import P.AdditionalResults.L.LogJacobianValuationComparison
set_option autoImplicit false

namespace DerivationHeights.Frame2
open MvPolynomial

theorem exists_derivation_of_trans_basis {k ι Φ : Type} [Field k] [CharZero k] [Field Φ] [Algebra k Φ] {t : ι → Φ} (hb : IsTranscendenceBasis k t) (x : ι → Φ) :
    ∃ D : Derivation k Φ Φ, ∀ i, D (t i) = x i := by
  let f : MvPolynomial ι k →ₐ[k] Φ := aeval t
  let g : MvPolynomial ι k →ₐ[k] TrivSqZeroExt Φ Φ := aeval fun s => .inl (t s) + .inr (x s)
  have hfg : (TrivSqZeroExt.fstHom k Φ Φ).comp g = f := MvPolynomial.algHom_ext fun s => by simp [f, g]
  let _ : Algebra (MvPolynomial ι k) Φ := f.toRingHom.toAlgebra
  let _ : Algebra (MvPolynomial ι k) (TrivSqZeroExt Φ Φ) := g.toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial ι k) Φ := (faithfulSMul_iff_algebraMap_injective _ _).2 hb.1
  have : Algebra.IsAlgebraic (MvPolynomial ι k) Φ :=
    (Algebra.isAlgebraic_ringHom_iff_of_comp_eq hb.1.aevalEquiv (RingEquiv.refl Φ)
      (RingHom.ext fun p => hb.1.algebraMap_aevalEquiv p)).1 hb.isAlgebraic
  let _ := FractionRing.liftAlgebra (MvPolynomial ι k) Φ
  have : Algebra.IsAlgebraic (FractionRing (MvPolynomial ι k)) Φ :=
    (IsFractionRing.comap_isAlgebraic_iff (A := MvPolynomial ι k)).1 inferInstance
  have := Algebra.FormallyEtale.of_isSeparable (FractionRing (MvPolynomial ι k)) Φ
  have := Algebra.FormallySmooth.comp (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) Φ
  obtain ⟨φ, h1⟩ : ∃ φ : Φ →ₐ[MvPolynomial ι k] TrivSqZeroExt Φ Φ, ∀ x, (φ x).fst = x :=
    ⟨_, Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id _ Φ)
      ⟨(TrivSqZeroExt.fstHom k Φ Φ).toRingHom, AlgHom.congr_fun hfg⟩ (fun x => ⟨.inl x, rfl⟩)
      ⟨2, TrivSqZeroExt.kerIdeal_sq Φ Φ⟩⟩
  have h2 : ∀ p, φ (f p) = g p := φ.commutes
  refine ⟨Derivation.mk' ⟨⟨fun x => (φ x).snd, fun a b => by simp⟩, fun c x => ?_⟩ fun a b => by simp [h1, mul_comm],
    fun i => ?_⟩
  · have := h2 (algebraMap k _ c)
    rw [f.commutes, g.commutes] at this
    simp [Algebra.smul_def, this, TrivSqZeroExt.algebraMap_eq_inl']
  · change (φ (t i)).snd = x i
    simpa [f, g] using congrArg TrivSqZeroExt.snd (h2 (X i))

theorem frameExistence_holds : FrameExistence4 := by
  intro L σ _ _ _ _ z fg tb
  have al := tb.isAlgebraic_field
  refine ⟨?_, fun z' D h => LogJacobianComparison.det_derivation_ne_zero_of_isAlgebraic h.dual al⟩
  choose D hD using fun a : σ => exists_derivation_of_trans_basis tb fun b => if a = b then 1 else 0
  exact ⟨D, hD, tb.1, LogJacobianComparison.finiteDimensional_of_fg_isAlgebraic fg _ al, inferInstance⟩

end DerivationHeights.Frame2
