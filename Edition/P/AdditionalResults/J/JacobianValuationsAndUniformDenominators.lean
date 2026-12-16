/- Reading edition
Establishes a Jacobian valuation inequality and uses trace bounds to obtain a common
nonzero denominator for the recursive submodules.
-/

import P.AdditionalResults.T.TraceBoundsAndIteratedOperators
import P.AdditionalResults.J.JacobianValuationControl
import P.AdditionalResults.V.ValuationLogDerivativeBounds
set_option autoImplicit false

namespace DerivationHeights.Frame2
open Submodule
theorem teichScale (k : Type) [Field k] [CharZero k] : J.TM k := fun L _ K _ _ _ _ _ _ v θ o h c hc => by
  have := charZero_of_injective_algebraMap (algebraMap k L).injective
  have e : ∀ c, Val.logDerivativeFamily (fun _ : Unit => θ) c ∈ (1 : Submodule v.valuationSubring L).comap (LinearMap.proj (φ := fun _ : Unit => L) ()) ↔
      v (θ c / c) ≤ 1 := fun c => Submodule.mem_one.trans ⟨fun ⟨y, e⟩ => (congrArg v e).ge.trans y.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩
  exact (e c).1 (Val.pairModel_property (fun m => show v _ ≤ 1 by simpa only [map_inv₀ (algebraMap k L), map_natCast] using o (m : k)⁻¹)
    (fun a => (e _).2 (h a)) hc)
theorem logDerivativeBound_holds : LogDerivativeBound2 := fun _ _ _ _ _ _ O _ z _ _ f d =>
  have := f.fin
  (J.jacobian_val_bound_of_transcendence (teichScale ℚ) O.valuation f.dual f.ind (fun c => (O.valuation_le_one_iff _).2 (d.1 c)) d.2.1 d.2.2 z).imp_right
    fun h m => h fun j => (O.valuation_le_one_iff _).2 (m j)
variable {ν : IsPlaneNorm} {k Ω Y R : Type} [Field k] [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] [Algebra k Ω]
  [Algebra k Y] [Algebra k R] {S : FrameSetup2 ν Ω Y R} [CharZero k]
theorem FrameSetup2.withinBounds.active_keys_bound_large_of_nullstellensatz (h : S.withinBounds k) {i n a : ℕ} {g : R} (l : ν.κ + 1 ≤ a) (m : g ∈ S.V ^ i * S.E n a) : hTauInv Y g ∈ S.P ^ (i + a) := by
  obtain ⟨_, _, _⟩ := h.tow
  have := h.slotDegree
  obtain ⟨⟨D₁, f1⟩, ⟨D₀, hD0Spec⟩, D, f, hCompat, e⟩ := h.fr
  have := f1.sep
  have := f.sep
  refine J.bound (teichScale k) f1.dual hD0Spec.dual h.top (z := S.z) rfl f.dual (x := S.x) (V := S.V) (P := S.P) rfl rfl h.P_le_V h.int.1 S.φ hCompat h.right_base_of_compatible_forms.1
    h.right_base_of_compatible_forms.2.2.2 fun B hBNonneg hBMulLe hBIndexCard => hBMulLe i a (mul_le_mul_right (?_ : S.E n a ≤ B a) _ m)
  rw [Fintype.card_fin] at hBNonneg
  have hPowLeB : ∀ a, ν.κ + 1 ≤ a → S.V ^ (a - (ν.κ + 1)) ≤ B a := fun a l g m => by
    have := hBMulLe _ _ (mul_mem_mul m hBNonneg)
    rwa [mul_one, Nat.sub_add_cancel l] at this
  clear m
  induction n generalizing a with
  | zero => exact hPowLeB a l
  | succ n ih =>
    refine sup_le (hPowLeB a l) (map_le_iff_le_comap.2 fun g m => ?_)
    show S.τ (S.lam⁻¹ ^ a * g) ∈ B a
    rw [e]
    exact hBIndexCard a g (ih (l.trans (Nat.le_mul_of_pos_right _ (two_pos.trans_le h.two))) m)
theorem FrameSetup2.withinBounds.den (h : S.withinBounds k) : ∃ e, ∃ Δ ∈ S.V ^ e, Δ ≠ 0 ∧
    ∀ n a, ν.κ + 1 ≤ a → ∀ g ∈ S.E n a, Δ * g ∈ S.V ^ (e + a - (ν.κ + 1)) := by
  obtain ⟨N, p, q, r⟩ := h.realPeriodCoords (i := 0) (ρ := 1) (Submodule.one_le.1 (pow_zero S.V).ge) one_ne_zero
  refine ⟨_, N, h.mono (Nat.le_add_right _ (ν.κ + 1)) (pow_le_pow_left' h.P_le_V _ p), q, fun n a l g m => ?_⟩
  obtain ⟨θ, s, t⟩ := r g a fun j => by
    rw [add_comm, mul_comm]
    exact h.active_keys_bound_large_of_nullstellensatz l (mul_mem_mul (h.bas.2.2 j) m)
  rwa [t, one_mul, Nat.add_right_comm, Nat.add_sub_cancel]
end DerivationHeights.Frame2
