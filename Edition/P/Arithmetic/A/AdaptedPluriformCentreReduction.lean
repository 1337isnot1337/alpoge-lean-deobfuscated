/- Reading edition
Rewrites tensor powers of scaled differential wedges by absorbing scalar powers into
coefficients and combines local and valuation centre hypotheses.
-/

import P.Arithmetic.R.ReductionStepInterfaces

noncomputable section

namespace ArithmeticCore.imports

open ArithmeticCore.PluriformRegularity

theorem tensor_power_smul_wedge {L K : Type} [Field L] [Field K] [Algebra L K] {p : ℕ} (m : ℕ)
    (a f : K) (τ : Fin p → K) :
    scaledTensorPower m (a • V.SchemeSetting2.wedgeD2 L p τ) f = scaledWedgePower L m τ (f * a ^ m) := by
  have h := (PiTensorProduct.tprod K :
    MultilinearMap K (fun _ : Fin m => ⋀[K]^p Ω[K⁄L]) _).map_smul_univ
    (fun _ => a) (fun _ => V.SchemeSetting2.wedgeD2 L p τ)
  beta_reduce at h
  simp only [scaledTensorPower, scaledWedgePower]
  rw [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_smul]

theorem adapted_power_centre_reduction : divisorCriterionStep := by
  intro centre hCentre weighted_form_criterion integral_log_tensor_expansion centreInput L K _ _ _ _ X Δ n hΔ
  have : CharZero L := (algebraMap L ℂ).charZero
  rw [(weighted_form_criterion L K X Δ n hΔ).1]
  apply not_congr
  constructor
  · rintro ⟨p, m, τ, f, hp, hind, hProp18⟩
    exact ⟨p, m, V.SchemeSetting2.wedgeD2 L p τ, f, hp, hind, hProp18⟩
  · rintro ⟨p, m, ω, f, hp, hind, hProp18⟩
    have hValuationMem : ∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) →
        isLogPluriForm O (scaledTensorPower m ω (f i)) := by
      intro i O hO
      obtain ⟨b, q, hq, hsub⟩ := centre L K X O hO
      obtain ⟨z, ι, hzMem33, hT⟩ := hProp18 i b q hq
      exact (centreInput L K p m O _).2 X Δ hO
        (hCentre L K X Δ n p m b q z ι _ O hΔ.2.2.1 hzMem33 hT hsub)
    obtain ⟨a, ha⟩ := integral_log_tensor_expansion L K p m ω f ⟨X⟩ hind hValuationMem
    have key : ∀ i, scaledTensorPower m ω (f i) = scaledWedgePower L m (fun j : Fin p => f j.succ / f 0) (f i * a ^ m) :=
      fun i => by rw [ha]; exact tensor_power_smul_wedge m a (f i) _
    have hFunEq : (fun i => scaledWedgePower L m (fun j : Fin p => f j.succ / f 0) (f i * a ^ m)) =
        fun i => scaledTensorPower m ω (f i) := funext fun i => (key i).symm
    refine ⟨p, m, fun j : Fin p => f j.succ / f 0, fun i => f i * a ^ m, hp, ?_, ?_⟩
    · rw [hFunEq]
      exact hind
    · intro i b q hq
      obtain ⟨z, ι, hzMem33, hT⟩ := hProp18 i b q hq
      exact ⟨z, ι, hzMem33, key i ▸ hT⟩

end ArithmeticCore.imports
