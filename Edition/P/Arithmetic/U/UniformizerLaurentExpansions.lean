/- Reading edition
Characterizes uniformizers by the existence of order-preserving Laurent expansions and
identifies coefficient vanishing, leading coefficients and shifts under multiplication by
uniformizer powers.
-/

import P.Arithmetic.C.CurveHeightHypothesisChain
import P.Curves.L.LaurentExpansionsAndRationalPlaces

noncomputable section
namespace ArithmeticCore.Pipeline.CurveHeightHypotheses
open coordinateData.V IsLocalRing WithZero
open scoped Classical LaurentSeries
open SmoothCurveData.laurent_expansions_and_places

namespace UniformizerExpansions
variable {K L : Type} [Field K] [Field L] [Algebra K L] {x : Place2 K L} {u : L}

theorem val_le_exp_neg_one_of_lt_one {z : L} (h : x.1 z < 1) : x.1 z ≤ exp (-1) := by
  rcases eq_or_ne z 0 with rfl | z0
  · simp
  · have := (x.order_pos_iff_valuation_lt_one z0).2 h
    rw [x.v_eq_sum_V z0, exp_le_exp]
    omega

theorem ne_zero_of_order_eq_one (h : x.ord2 u = 1) : u ≠ 0 := fun e => by simp [e, Place2.ord2] at h

theorem valuation_zpow2 (h : x.ord2 u = 1) (n : ℤ) : x.1 (u ^ n) = exp (-n) := by
  rw [x.v_eq_sum_V (zpow_ne_zero n (ne_zero_of_order_eq_one h)), x.order_zpow2, h, mul_one]

theorem abs_div_pow_order_eq_one (h : x.ord2 u = 1) {z : L} (z0 : z ≠ 0) : x.1 (z / u ^ x.ord2 z) = 1 := by
  rw [map_div₀, valuation_zpow2 h, x.v_eq_sum_V z0, div_self exp_ne_zero]

theorem map_uniformizer_zpow {J : L →ₐ[K] K⸨X⸩} (h : J u = HahnSeries.single 1 1) (n : ℤ) :
    J (u ^ n) = HahnSeries.single n 1 := by
  rw [map_zpow₀, h, ← RatFunc.single_zpow]

theorem laurent_embedding (h : x.ord2 u = 1) {J : L →ₐ[K] K⸨X⸩} (e : J u = HahnSeries.single 1 1)
    (r : ∀ z, x.1 z ≤ 1 → 0 ≤ (J z).order) : IsCompatibleExpansion x u J := ⟨e, fun z => by
  rcases eq_or_ne z 0 with rfl | z0
  · simp [Place2.ord2]
  have p0 := zpow_ne_zero (x.ord2 z) (ne_zero_of_order_eq_one h)
  have hJNe : J (z / u ^ x.ord2 z) ≠ 0 := (map_ne_zero J).2 (div_ne_zero z0 p0)
  have h1 := r _ (abs_div_pow_order_eq_one h z0).le
  have h2 := r (z / u ^ x.ord2 z)⁻¹ (by rw [map_inv₀, abs_div_pow_order_eq_one h z0, inv_one])
  have h3 := order_add_order_inv _ hJNe
  have h4 := HahnSeries.order_mul hJNe ((map_ne_zero J).2 p0)
  rw [← map_mul, div_mul_cancel₀ _ p0, map_uniformizer_zpow e, HahnSeries.order_single one_ne_zero] at h4
  rw [map_inv₀] at h2
  omega⟩

theorem exists_expansion_of_order_one [IsAlgClosed K] [hasGraphSizeBound K L] (h : x.ord2 u = 1) : ∃ J, IsCompatibleExpansion x u J := by
  have u0 := ne_zero_of_order_eq_one h
  have hu : x.1 u = exp (-1) := by rw [x.v_eq_sum_V u0, h]
  have hu1 : x.1 u < 1 := (x.order_pos_iff_valuation_lt_one u0).1 (by omega)
  obtain ⟨P, hP⟩ : ∃ P : ValuationSubring L, ∀ z, z ∈ P ↔ x.1 z ≤ 1 := ⟨x.1.valuationSubring, fun _ => Iff.rfl⟩
  let ι : K →+* P := (algebraMap K L).codRestrict P fun a => (hP _).2 (valuation_constant_le_one x a)
  let ϖ : P := ⟨u, (hP _).2 hu1.le⟩
  have hVarpiNe : ϖ ≠ 0 := fun e => u0 (congrArg Subtype.val e)
  have hϖ : ¬IsUnit ϖ := fun e => by
    have := (hP _).1 (inv_mem_of_isUnit e)
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 u0))] at this
    exact hu1.not_ge this
  have hd : ∀ z : P, ∃ c : K, ϖ ∣ z - ι c := fun z => by
    refine ⟨x.ev z, ⟨(z - algebraMap K L (x.ev z)) / u, (hP _).2 ?_⟩, Subtype.ext ?_⟩
    · rw [map_div₀, hu]
      exact div_le_one_of_le₀ (val_le_exp_neg_one_of_lt_one (x.valuation_sub_ev_lt_one ((hP _).1 z.2))) zero_le
    · exact (mul_div_cancel₀ _ u0).symm
  let laurentMap := J ι ϖ hd hϖ hVarpiNe
  have hMapVarpi : laurentMap ϖ = PowerSeries.X := expansion_uniformizer ι ϖ hd hϖ hVarpiNe
  have hMapConst : ∀ c, laurentMap (ι c) = PowerSeries.C c := expansion_map_constant ι ϖ hd hϖ hVarpiNe
  have hinj : Function.Injective laurentMap := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    by_contra hNonzero
    have z0 : (z : L) ≠ 0 := fun e => hNonzero (Subtype.ext e)
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ((x.order_nonneg_iff_valuation_le_one2 z).2 ((hP _).1 z.2))
    have hw := abs_div_pow_order_eq_one h z0
    rw [hn, zpow_natCast] at hw
    have e : ϖ ^ n = z * ⟨(z / u ^ n)⁻¹, (hP _).2 (by rw [map_inv₀, hw, inv_one])⟩ := Subtype.ext (by
      change u ^ n = z * (z / u ^ n)⁻¹
      rw [inv_div, mul_div_cancel₀ _ z0])
    have := congrArg laurentMap e
    rw [map_mul, hz, zero_mul, map_pow, hMapVarpi] at this
    exact pow_ne_zero n PowerSeries.X_ne_zero this
  let g : P →+* K⸨X⸩ := (HahnSeries.ofPowerSeries ℤ K).comp laurentMap
  have hg : Function.Injective g := HahnSeries.ofPowerSeries_injective.comp hinj
  let liftMap : L →+* K⸨X⸩ := IsFractionRing.lift hg
  have hLiftEq : ∀ z : P, liftMap (z : L) = g z := fun z => IsFractionRing.lift_algebraMap hg z
  refine ⟨{ liftMap with commutes' := fun c => ?_ }, laurent_embedding h ?_ fun z hz => ?_⟩
  · change liftMap ((ι c : P) : L) = _
    rw [hLiftEq, RingHom.comp_apply, hMapConst, HahnSeries.ofPowerSeries_C, algebra_map_eq_C]
  · change liftMap (ϖ : L) = _
    rw [hLiftEq, RingHom.comp_apply, hMapVarpi, HahnSeries.ofPowerSeries_X]
  · change 0 ≤ (liftMap ((⟨z, (hP _).2 hz⟩ : P) : L)).order
    rw [hLiftEq, RingHom.comp_apply]
    exact ofPowerSeries_order_nonneg _

variable {J : L →ₐ[K] K⸨X⸩}

theorem joint_eq_iff (h : IsCompatibleExpansion x u J) : x.ord2 u = 1 := by rw [← h.2, h.1, HahnSeries.order_single one_ne_zero]

theorem abs_le_exp_iff_coeff (h : IsCompatibleExpansion x u J) (z : L) (n : ℤ) : x.1 z ≤ exp n ↔ ∀ l < -n, (J z).coeff l = 0 := by
  rcases eq_or_ne z 0 with rfl | z0
  · simp
  rw [← HahnSeries.le_order_iff_forall ((map_ne_zero J).2 z0), h.2, x.v_eq_sum_V z0, exp_le_exp, neg_le]

theorem shift (h : IsCompatibleExpansion x u J) (z : L) (n l : ℤ) : (J (z * u ^ n)).coeff (l + n) = (J z).coeff l := by
  rw [map_mul, map_uniformizer_zpow h.1, HahnSeries.coeff_mul_single_add, mul_one]

theorem lead [IsAlgClosed K] [hasGraphSizeBound K L] (h : IsCompatibleExpansion x u J) (z : L) (n : ℤ) (hz : x.1 z ≤ exp n) :
    (J z).coeff (-n) = x.ev (z * u ^ n) := by
  have h1 : x.1 (z * u ^ n) ≤ 1 := by
    rw [map_mul, valuation_zpow2 (joint_eq_iff h), exp_neg]
    exact mul_inv_le_one_of_le₀ hz zero_le
  have h2 := (abs_le_exp_iff_coeff h _ _).1 (val_le_exp_neg_one_of_lt_one (x.valuation_sub_ev_lt_one h1)) 0 (by omega)
  rw [map_sub, J.commutes, algebra_map_eq_C, HahnSeries.coeff_sub, HahnSeries.C_apply,
    HahnSeries.coeff_single_same, sub_eq_zero] at h2
  rw [← h2, ← shift h z n, neg_add_cancel]

end UniformizerExpansions

open UniformizerExpansions in
theorem laurent_expansion_laws (_h : BaseHypotheses2) : CurveHeightHypotheses.laurentExpansionLaw := fun _ _ _ _ _ _ _ _ _ _ =>
  ⟨⟨exists_expansion_of_order_one, fun ⟨_, h⟩ => joint_eq_iff h⟩, fun _ h z => ⟨abs_le_exp_iff_coeff h z, lead h z, shift h z⟩⟩

end ArithmeticCore.Pipeline.CurveHeightHypotheses
