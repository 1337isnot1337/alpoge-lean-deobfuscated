/- Reading edition
Proves that nonzero scaling after a field embedding transports system points and split
forms, scales coordinate powers and preserves the valuation bound.
-/

import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.D.DegreeBoundFromInvertedCoordinate
import P.Arithmetic.V.ValuativeTracePolynomiality
import P.Arithmetic.I.InvertingIndependentCoordinates
import P.GeometricBounds.C.ConeValuationsAndCoefficientDescent

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone

open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm
open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm

namespace system_scaling_properties

variable (Q : System)

theorem aeval_comp_eq_map_aeval3 {σ K L : Type} [Field K] [Field L] (ρ : K →+* L) (y : σ → K)
    (P : MvPolynomial σ ℤ) : aeval (ρ ∘ y) P = ρ (aeval y P) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem map_scale3 {K L : Type} [Field K] [Field L] (ρ : K →+* L) (μ : K) (y : Fin Q.N → K) :
    ρ ∘ Q.scale_transfer_props μ y = Q.scale_transfer_props (ρ μ) (ρ ∘ y) := by
  funext p
  simp only [Function.comp_apply, System.scale_transfer_props, map_mul, map_zpow₀]

theorem scale_inv_cancel {L : Type} [Field L] {μ : L} (hμ : μ ≠ 0) (y : Fin Q.N → L) :
    Q.scale_transfer_props μ (Q.scale_transfer_props μ⁻¹ y) = y := by
  funext p
  simp only [System.scale_transfer_props]
  rw [← mul_assoc, ← mul_zpow, mul_inv_cancel₀ hμ, one_zpow, one_mul]

theorem inv_scale_cancel {L : Type} [Field L] {μ : L} (hμ : μ ≠ 0) (y : Fin Q.N → L) :
    Q.scale_transfer_props μ⁻¹ (Q.scale_transfer_props μ y) = y := by
  funext p
  simp only [System.scale_transfer_props]
  rw [← mul_assoc, ← mul_zpow, inv_mul_cancel₀ hμ, one_zpow, one_mul]

theorem is_point_map7 {K L : Type} [Field K] [Field L] (ρ : K →+* L) (x : Fin Q.N → K)
    (hx : Q.IsPoint2 x) : Q.IsPoint2 (ρ ∘ x) := by
  obtain ⟨h1, l, h2⟩ := hx
  refine ⟨fun i => by rw [aeval_comp_eq_map_aeval3, h1 i, map_zero], l, ?_⟩
  rw [aeval_comp_eq_map_aeval3]
  exact (map_ne_zero ρ).mpr h2

theorem map_mem_forms2 {K L : Type} [Field K] [Field L] (ρ : K →+* L) (y : Fin Q.N → K)
    (z : Fin Q.r × (Fin Q.N → K)) (hz : z ∈ Q.forms2 y) :
    (z.1, ρ ∘ z.2) ∈ Q.forms2 (ρ ∘ y) := by
  rw [System.forms2, Set.mem_ofPred_eq] at hz ⊢
  obtain ⟨b, hb⟩ := hz
  refine ⟨ρ ∘ b, fun i => ?_⟩
  have e : Sum.elim (ρ ∘ y) (Sum.elim (ρ ∘ z.2) (ρ ∘ b)) =
      ρ ∘ Sum.elim y (Sum.elim z.2 b) := by
    funext t
    rcases t with t | t | t <;> rfl
  show aeval (Sum.elim (ρ ∘ y) (Sum.elim (ρ ∘ z.2) (ρ ∘ b))) (Q.presentedSubmodule z.1 i) = 0
  rw [e, aeval_comp_eq_map_aeval3, hb i, map_zero]

theorem forms_scale_map_eq_image {K L : Type} [Field K] [CharZero K] [Field L] (ρ : K →+* L)
    (x : Fin Q.N → K) (μ : L) (hQ : Q.BoxEstimates) (hx : Q.IsPoint2 x) (hμ : μ ≠ 0)
    (hs : Q.IsSplitAlong x) :
    Q.forms2 (Q.scale_transfer_props μ (ρ ∘ x)) = (fun z => (z.1, Q.scale_transfer_props μ (ρ ∘ z.2))) '' Q.forms2 x := by
  have : CharZero L := (RingHom.charZero_iff ρ.injective).mp inferInstance
  have hMappedPoint : Q.IsPoint2 (ρ ∘ x) := is_point_map7 Q ρ x hx
  have hp := (hQ.point L (ρ ∘ x) hMappedPoint).2.2.2
  ext z
  constructor
  · intro hz
    have h1 := ((hQ.point L _ (hp μ hμ).1).2.2.2 μ⁻¹ (inv_ne_zero hμ)).2 z hz
    rw [inv_scale_cancel Q hμ] at h1
    obtain ⟨z', hz', e⟩ := hs L ρ _ h1
    refine ⟨z', hz', ?_⟩
    rw [Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    show (z'.1, Q.scale_transfer_props μ (ρ ∘ z'.2)) = z
    rw [← e1, ← e2, scale_inv_cancel Q hμ]
  · rintro ⟨z', hz', rfl⟩
    have h2 := (hp μ hμ).2 (z'.1, ρ ∘ z'.2) (map_mem_forms2 Q ρ x z' hz')
    dsimp only at h2 ⊢
    exact h2

theorem pow_scale_map {K L : Type} [Field K] [Field L] (ρ : K →+* L) (x : Fin Q.N → K) (μ : L)
    (hQ : Q.BoxEstimates) (p : Fin Q.N) : Q.pow (Q.scale_transfer_props μ (ρ ∘ x)) p = μ ^ Q.W * ρ (Q.pow x p) := by
  unfold System.pow System.scale_transfer_props
  split_ifs with h
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, Q.wt p = t :=
      ⟨(Q.wt p).toNat, (Int.toNat_of_nonneg h.le).symm⟩
    have hdvd : t ∣ Q.W := by
      have := hQ.weights.2.1 p h.ne'
      rw [ht] at this
      exact Int.natCast_dvd_natCast.mp this
    rw [ht, Int.toNat_natCast, zpow_natCast, mul_pow, ← pow_mul, Nat.mul_div_cancel' hdvd,
      Function.comp_apply, map_pow]
  · simp

theorem valuation_bound_of_scale_map {K L : Type} [Field K] [CharZero K] [Field L] (ρ : K →+* L)
    (x : Fin Q.N → K) (μ : L) (hQ : Q.BoxEstimates) (hx : Q.IsPoint2 x) (hμ : μ ≠ 0) (hs : Q.IsSplitAlong x)
    (O : ValuationSubring L) (a : K) (hb : Q.ImportedBelow x (O.comap ρ) a) :
    Q.ImportedBelow (Q.scale_transfer_props μ (ρ ∘ x)) O (μ * ρ a) := by
  intro z hz
  rw [forms_scale_map_eq_image Q ρ x μ hQ hx hμ hs] at hz
  obtain ⟨z', hz', rfl⟩ := hz
  obtain ⟨p, hp, hle⟩ := hb z' hz'
  refine ⟨p, hp, ?_⟩
  obtain ⟨c, hc⟩ := (ValuationSubring.valuation_le_iff _ _ _).mp hle
  refine (ValuationSubring.valuation_le_iff _ _ _).mpr
    ⟨⟨ρ c, ValuationSubring.mem_comap.mp c.2⟩, ?_⟩
  show ρ c * (Q.scale_transfer_props μ (ρ ∘ z'.2) p) = (μ * ρ a) ^ Q.wt p
  simp only [System.scale_transfer_props, Function.comp_apply]
  rw [mul_zpow, ← map_zpow₀ ρ, ← hc, map_mul]
  ring

end system_scaling_properties

theorem system_scaling_properties : SystemScalingProperties := by
  intro Q K L _ _ _ ρ x μ hQ hx hμ
  have : CharZero L := (RingHom.charZero_iff ρ.injective).mp inferInstance
  have hMappedPoint := system_scaling_properties.is_point_map7 Q ρ x hx
  refine ⟨((hQ.point L _ hMappedPoint).2.2.2 μ hμ).1, system_scaling_properties.pow_scale_map Q ρ x μ hQ,
    fun hs => ⟨?_,
    system_scaling_properties.forms_scale_map_eq_image Q ρ x μ hQ hx hμ hs,
    fun O a hb => system_scaling_properties.valuation_bound_of_scale_map Q ρ x μ hQ hx hμ hs O a hb⟩⟩
  intro L' _ ρ' z hz
  have e : ρ' ∘ Q.scale_transfer_props μ (ρ ∘ x) = Q.scale_transfer_props (ρ' μ) ((ρ'.comp ρ) ∘ x) := by
    rw [system_scaling_properties.map_scale3]
    rfl
  rw [e, system_scaling_properties.forms_scale_map_eq_image Q (ρ'.comp ρ) x (ρ' μ) hQ hx ((map_ne_zero ρ').mpr hμ) hs]
    at hz
  obtain ⟨z', hz', rfl⟩ := hz
  refine ⟨(z'.1, Q.scale_transfer_props μ (ρ ∘ z'.2)), ?_, ?_⟩
  · rw [system_scaling_properties.forms_scale_map_eq_image Q ρ x μ hQ hx hμ hs]
    exact ⟨z', hz', rfl⟩
  · show (z'.1, Q.scale_transfer_props (ρ' μ) ((ρ'.comp ρ) ∘ z'.2)) =
      (z'.1, ρ' ∘ Q.scale_transfer_props μ (ρ ∘ z'.2))
    rw [system_scaling_properties.map_scale3]
    rfl

end ArithmeticCore.MilnorWood2.Cone
