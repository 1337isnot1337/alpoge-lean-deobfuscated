/- Reading edition
Constructs a point on the ultraproduct core whose valuation satisfies each integral
exponential bound exactly when the component valuations eventually satisfy it.
-/

import P.Arithmetic.C.CurveHeightHypothesisChain
import P.Arithmetic.P.PointValuesUnitsAndUltraproducts

noncomputable section
namespace ArithmeticCore.Pipeline.CurveHeightHypotheses
open coordinateData.V Module Filter WithZero
open SmoothCurveData SmoothCurveData.WeightedCopyFamily Localization5
open scoped Classical

namespace UltraproductPointValuations

theorem exists_mem_exact_pole (h : LargeDegreeDimensionAndApproximation) {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [hasGraphSizeBound K L]
    (P : Place2 K L) {n : ℕ} (hn : 2 * genus2 K L ≤ n) : ∃ t ∈ combinedStageValue (n • point2 P), P.1 t = exp (n : ℤ) := by
  have d : (n • point2 P).degree = n := by simp
  have b := (h K L).1 (n • point2 P) (by omega)
  have b' := (h K L).1 (n • point2 P - point2 P) (by rw [map_sub, Finsupp.degree_single]; omega)
  rw [map_sub, Finsupp.degree_single] at b'
  obtain ⟨s, s1, s2⟩ := SetLike.not_le_iff_exists.1 fun c : combinedStageValue (n • point2 P) ≤ combinedStageValue (n • point2 P - point2 P) => by
    have a : divisorSpaceDimension _ ≤ divisorSpaceDimension _ := Submodule.finrank_mono c
    omega
  exact ⟨s, s1, by simpa using valuation_eq_of_mem_not_mem_sub_point s1 s2⟩

theorem negPart_degree_le {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [hasGraphSizeBound K L] {P : Place2 K L} {n : ℕ}
    {t : L} (h : t ∈ combinedStageValue (n • point2 P)) : (principalDivisorOfFunction K t)⁻.degree ≤ n := by
  rcases eq_or_ne t 0 with rfl | t0
  · simp [principal_divisor_zero]
  have a : (principalDivisorOfFunction K t)⁻ ≤ n • point2 P := sup_le (neg_le_iff_add_nonneg'.2 ((mem_riemann_roch_iff_effective t0).1 h))
    (nsmul_nonneg (Finsupp.single_nonneg.2 zero_le_one) n)
  have := DivisorTheory.degree_nonneg2 (sub_nonneg.2 a)
  have d : (n • point2 P).degree = n := by simp
  rw [map_sub] at this
  omega

variable {𝒰 : Ultrafilter ℕ} {E L : ℕ → Type} [∀ k, Field (E k)] [∀ k, Field (L k)] [∀ k, Algebra (E k) (L k)]
  {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {e : (∀ k, E k) →+* K} {ℓ : (∀ k, L k) →+* Ω}
  {M : IntermediateField K Ω}

theorem ultraproduct_map_inv (hl : IsUltraproductMap 𝒰 ℓ) (w : ∀ k, L k) : ℓ w⁻¹ = (ℓ w)⁻¹ := by
  by_cases c : ℓ w = 0
  · rw [c, inv_zero]
    exact (hl.2 _).2 (((hl.2 _).1 c).mono fun k a => by simp [a])
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, ← map_one ℓ, PointValuesAndUnits.ultraproduct_eq_iff_eventually_eq hl]
    exact (Ultrafilter.eventually_not.2 fun a => c ((hl.2 _).2 a)).mono fun k a => inv_mul_cancel₀ a

theorem ultraproduct_map_zpow (hl : IsUltraproductMap 𝒰 ℓ) (w : ∀ k, L k) (n : ℤ) : ℓ (w ^ n) = ℓ w ^ n := by
  cases n with
  | ofNat n => simp
  | negSucc n => rw [zpow_negSucc, zpow_negSucc, ultraproduct_map_inv hl, map_pow]

theorem exists_lift6 (hl : IsUltraproductMap 𝒰 ℓ) (P : ∀ k, ValuationSubring (L k)) :
    ∃ R : ValuationSubring Ω, ∀ w, ℓ w ∈ R ↔ ∀ᶠ k in 𝒰, w k ∈ P k := by
  let A : Subring (∀ k, L k) :=
    { carrier := {w | ∀ᶠ k in 𝒰, w k ∈ P k}
      mul_mem' := fun a b => (Eventually.and a b).mono fun _ c => mul_mem c.1 c.2
      one_mem' := Eventually.of_forall fun _ => one_mem _
      add_mem' := fun a b => (Eventually.and a b).mono fun _ c => add_mem c.1 c.2
      zero_mem' := Eventually.of_forall fun _ => zero_mem _
      neg_mem' := fun a => Eventually.mono a fun _ c => neg_mem c }
  refine ⟨⟨A.map ℓ, fun z => ?_⟩, fun w => ⟨?_, fun a => ⟨w, a, rfl⟩⟩⟩
  · obtain ⟨w, rfl⟩ := hl.1 z
    exact (Ultrafilter.eventually_or.1 (Eventually.of_forall fun k => (P k).mem_or_inv_mem (w k))).imp
      (fun a => ⟨w, a, rfl⟩) fun a => ⟨w⁻¹, a, ultraproduct_map_inv hl w⟩
  · rintro ⟨w', a, b⟩
    exact (Eventually.and a ((PointValuesAndUnits.ultraproduct_eq_iff_eventually_eq hl).1 b)).mono fun k c => c.2 ▸ c.1

theorem val_le_exp_iff_eventually (hl : IsUltraproductMap 𝒰 ℓ) {P : ∀ k, Place2 (E k) (L k)} {Q : Place2 K M}
    (h : ∀ (z : M) w, z = ℓ w → (Q.1 z ≤ 1 ↔ ∀ᶠ k in 𝒰, (P k).1 (w k) ≤ 1)) {τ : M} {t : ∀ k, L k} (ht : τ = ℓ t)
    (h1 : ∀ k, (P k).1 (t k) = exp (-1)) (z : M) (w : ∀ k, L k) (n : ℤ) (hz : z = ℓ w) :
    Q.1 z ≤ exp n ↔ ∀ᶠ k in 𝒰, (P k).1 (w k) ≤ exp n := by
  have hNotLe : ¬ (exp (-1) : ℤᵐ⁰)⁻¹ ≤ 1 := by
    rw [← exp_neg, ← exp_zero, exp_le_exp]; omega
  have small : ∀ x : ℤᵐ⁰, ¬ x⁻¹ ≤ 1 → 0 < x ∧ x ≤ exp (-1) := fun x a => by
    have x0 : 0 < x := zero_lt_iff.2 fun c => by simp [c] at a
    exact ⟨x0, DivisorTheory.lt_one_iff_le_exp_neg_one.1 (by rwa [inv_le_one₀ x0, not_le] at a)⟩
  have inv : ∀ (z : M) w, z = ℓ w → ((z⁻¹ : M) : Ω) = ℓ w⁻¹ := fun z w a => by rw [ultraproduct_map_inv hl, ← a]; rfl
  obtain ⟨a0, a1⟩ := small (Q.1 τ) fun a => by
    obtain ⟨k, c⟩ := ((h _ _ (inv _ _ ht)).1 (by rwa [map_inv₀])).exists
    rw [Pi.inv_apply, map_inv₀, h1] at c
    exact hNotLe c
  obtain ⟨u, hu⟩ := hl.1 (Q.u : M)
  have b : ∀ᶠ k in 𝒰, ¬ (P k).1 (u⁻¹ k) ≤ 1 := Ultrafilter.eventually_not.2 fun a => by
    have := (h _ _ (inv _ _ hu.symm)).2 a
    rw [map_inv₀, valuation_uniformizer] at this
    exact hNotLe this
  have c := (h (Q.u * τ⁻¹) (u * t⁻¹) (by rw [map_mul, ← inv _ _ ht, hu]; rfl)).2 (b.mono fun k a => by
    rw [Pi.inv_apply, map_inv₀] at a
    rw [Pi.mul_apply, Pi.inv_apply, map_mul, map_inv₀, h1, mul_inv_le_iff₀ exp_pos, one_mul]
    exact (small _ a).2)
  rw [map_mul, map_inv₀, mul_inv_le_iff₀ a0, one_mul, valuation_uniformizer] at c
  have q := le_antisymm a1 c
  have key : ∀ x : ℤᵐ⁰, x * exp (-1) ^ n ≤ 1 ↔ x ≤ exp n := fun x => by
    rw [← exp_zsmul, smul_neg, smul_eq_mul, mul_one, exp_neg, mul_inv_le_iff₀ exp_pos, one_mul]
  have := h (z * τ ^ n) (w * t ^ n) (by
    rw [map_mul, ultraproduct_map_zpow hl, ← ht, ← hz]; exact (map_mul M.val _ _).trans (by rw [map_zpow₀]; rfl))
  simpa only [Pi.mul_apply, Pi.pow_apply, map_mul, map_zpow₀, q, h1, key] using this

variable [∀ k, IsAlgClosed (E k)] [∀ k, hasGraphSizeBound (E k) (L k)]

theorem mem_core_of_single_pole_bound (hM : IsUltraproductSubfield 𝒰 E ℓ M) {P : ∀ k, Place2 (E k) (L k)} {n : ℕ} {w : ∀ k, L k}
    (h : ∀ k, w k ∈ combinedStageValue (n • point2 (P k))) : ℓ w ∈ M := hM.bounded n w (.of_forall fun k => negPart_degree_le (h k))

theorem exists_refinement4 [∀ k, CharZero (E k)] [IsAlgClosed K] (h : LargeDegreeDimensionAndApproximation) (he : IsUltraproductMap 𝒰 e) (hl : IsUltraproductMap 𝒰 ℓ)
    (hc : ∀ w, algebraMap K Ω (e w) = ℓ fun k => algebraMap (E k) (L k) (w k)) {g : ℕ}
    (hg : ∀ k, genus2 (E k) (L k) = g) (hM : IsUltraproductSubfield 𝒰 E ℓ M) (P : ∀ k, Place2 (E k) (L k)) : ∃ Q : Place2 K M,
      ∀ (z : M) w (n : ℤ), z = ℓ w → (Q.1 z ≤ exp n ↔ ∀ᶠ k in 𝒰, (P k).1 (w k) ≤ exp n) := by
  have := hM.fn
  choose a a1 a2 using fun k => exists_mem_exact_pole h (P k) (n := 2 * g) (by rw [hg])
  choose b hPoleBound b2 using fun k => exists_mem_exact_pole h (P k) (n := 2 * g + 1) (by rw [hg]; omega)
  obtain ⟨R, hR⟩ := exists_lift6 hl fun k => (P k).1.valuationSubring
  obtain ⟨Q, hQ⟩ := exists_place_of_valuation_subring (k := K) (R.comap (algebraMap M Ω)) (fun c => by
    have m : (⟨_, mem_core_of_single_pole_bound hM hPoleBound⟩ : M) ∈ R.comap (algebraMap M Ω) := c ▸ trivial
    obtain ⟨k, c⟩ := ((hR b).1 m).exists
    rw [Valuation.mem_valuationSubring_iff, b2, ← exp_zero, exp_le_exp] at c
    omega) fun c => by
      obtain ⟨c, rfl⟩ := he.1 c
      exact (congrArg (· ∈ R) (hc c)).mpr ((hR _).2 (.of_forall fun k => valuation_constant_le_one _ _))
  refine ⟨Q, val_le_exp_iff_eventually hl (fun z w hz => ?_) (τ := ⟨_, mem_core_of_single_pole_bound hM a1⟩ * (⟨_, mem_core_of_single_pole_bound hM hPoleBound⟩ : M)⁻¹)
    (t := a * b⁻¹) (by rw [map_mul, ultraproduct_map_inv hl]; rfl) fun k => ?_⟩
  · exact (hQ z).symm.trans ((congrArg (· ∈ R) hz).to_iff.trans (hR w))
  · rw [Pi.mul_apply, Pi.inv_apply, map_mul, map_inv₀, a2, b2, ← exp_neg, ← exp_add]
    congr 1
    omega

end UltraproductPointValuations

end ArithmeticCore.Pipeline.CurveHeightHypotheses
