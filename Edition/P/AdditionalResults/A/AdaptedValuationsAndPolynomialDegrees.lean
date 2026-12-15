/- Reading edition
Develops valuation estimates over a transcendental parameter, an integrality criterion
using valuation subrings, and polynomial degree bounds from expressions in the inverse
parameter.
-/

import Mathlib
import P.AdditionalResults.D.DerivationPolynomialAndHeightEstimates
import P.AdditionalResults.D.DerivationBoundsAtDiscreteValuations
import P.AdditionalResults.L.LegendreTransportEntryVanishing

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.L.TaylorSeriesOrderBound

open Polynomial IntermediateField

noncomputable section

section Val

variable {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E]

theorem transcendental_ne_zero3 {l : E} (hl : Transcendental F l) : l ≠ 0 := by
  rintro rfl; exact hl isAlgebraic_zero

theorem transcendental_ne_one {l : E} (hl : Transcendental F l) : l ≠ 1 := by
  rintro rfl; exact hl isAlgebraic_one

theorem val_coe {w : AddValuation E (WithTop ℤ)} {x : E} (hx : x ≠ 0) : ∃ z : ℤ, w x = z := by
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.1 (fun h => hx ((AddValuation.top_iff w).1 h))
  exact ⟨z, hz.symm⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
open IsDedekindDomain in
theorem exists_self_pairing_filtration {l : E} (hl : Transcendental F l) (hK : FiniteDimensional F⟮l⟯ E) :
    ∃ (w : AddValuation E (WithTop ℤ)) (π : E), CyclicIsogenyBounds.G.IsAdaptedValuation (κ := F) l w π ∧ 0 < w l := by
  classical
  let A := Algebra.adjoin F {l}
  have hsurj : Function.Surjective
      (aeval (⟨l, Algebra.self_mem_adjoin_singleton F l⟩ : A) : F[X] →ₐ[F] A) := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin F {l} := ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, Subtype.ext (by simp [Polynomial.aeval_subalgebra_coe])⟩
  haveI : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective _ hsurj
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  haveI : IsDedekindDomain (integralClosure A E) := integralClosure.isDedekindDomain A F⟮l⟯ E
  haveI : IsFractionRing (integralClosure A E) E :=
    integralClosure.isFractionRing_of_finite_extension F⟮l⟯ E
  have hLowerBound : l ≠ 0 := transcendental_ne_zero3 hl
  let lA2 : A := ⟨l, Algebra.self_mem_adjoin_singleton F l⟩
  let hBoundAux2 : integralClosure A E := ⟨l, isIntegral_algebraMap (R := A) (x := lA2)⟩
  have hUnit : ¬ IsUnit hBoundAux2 := by
    rintro ⟨u, hu⟩
    have hmul : ((u⁻¹ : (integralClosure A E)ˣ) : integralClosure A E) * hBoundAux2 = 1 := by
      rw [← hu]; exact u.inv_mul
    have hmulE : (((u⁻¹ : (integralClosure A E)ˣ) : integralClosure A E) : E) * l = 1 :=
      congrArg Subtype.val hmul
    have hMapInv4 : (((u⁻¹ : (integralClosure A E)ˣ) : integralClosure A E) : E) = l⁻¹ :=
      eq_inv_of_mul_eq_one_left hmulE
    have hIntegralOverAdjoin : IsIntegral A (l⁻¹) := hMapInv4 ▸ (((u⁻¹ : (integralClosure A E)ˣ) :
      integralClosure A E)).2
    let y : F⟮l⟯ := (AdjoinSimple.gen F l)⁻¹
    have hP3 : (IsScalarTower.toAlgHom A F⟮l⟯ E) y = l⁻¹ := by
      simp [y, AdjoinSimple.coe_gen]
    have hyI : IsIntegral A y :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom A F⟮l⟯ E)
        (algebraMap F⟮l⟯ E).injective).1 (hP3 ▸ hIntegralOverAdjoin)
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 hyI
    have hAMem2 : (a : E) = l⁻¹ := by
      rw [← hP3, ← ha]; rfl
    have hDTauMem : (a : E) ∈ Algebra.adjoin F {l} := a.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hDTauMem
    obtain ⟨p, hp⟩ := hDTauMem
    have h1 : l ^ 1 * aeval l p = aeval l⁻¹ (Polynomial.C (1 : F)) := by
      rw [pow_one, show (aeval l) p = (a : E) from hp, hAMem2, mul_inv_cancel₀ hLowerBound]; simp
    have hp0 := CyclicIsogenyBounds.M.LegendreTransportValuations.eq_zero_of_eventually_eval_eq_zero hl hLowerBound Nat.one_pos p _ h1
    rw [hp0, map_zero, mul_zero] at h1
    simp at h1
  obtain ⟨P, hPMaximal, hLogP2⟩ := Ideal.exists_le_maximal (Ideal.span {hBoundAux2})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  have hMemP3 : hBoundAux2 ∈ P := hLogP2 (Ideal.mem_span_singleton_self hBoundAux2)
  let v : HeightOneSpectrum (integralClosure A E) := ⟨P, hPMaximal.isPrime, fun h => by
    rw [h, Ideal.mem_bot] at hMemP3
    exact hLowerBound (congrArg Subtype.val hMemP3)⟩
  have hUpper3 : ∀ a : A, v.valuation E (a : E) ≤ 1 := fun a =>
    v.valuation_le_one (K := E) (⟨(a : E), isIntegral_algebraMap (R := A) (x := a)⟩ :
      integralClosure A E)
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer E
  have hEvalEq : v.valuation E l < 1 := (v.valuation_lt_one_iff_mem (K := E) hBoundAux2).2 hMemP3
  have hValueNeZero5 : v.valuation E l ≠ 0 := by
    rw [Ne, map_eq_zero]; exact hLowerBound
  refine ⟨CyclicIsogenyBounds.M.LegendreTransportValuations.toAddValuation2 (v.valuation E), π, ⟨fun c hc => ?_, ?_, ?_⟩, ?_⟩
  · have h1 := hUpper3 (algebraMap F A c)
    have h2 := hUpper3 (algebraMap F A c⁻¹)
    simp only [Subalgebra.coe_algebraMap] at h1 h2
    have hm : v.valuation E (algebraMap F E c) * v.valuation E (algebraMap F E c⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
    have : v.valuation E (algebraMap F E c) = 1 :=
      le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)
    rw [CyclicIsogenyBounds.M.LegendreTransportValuations.to_add_valuation_apply, CyclicIsogenyBounds.M.LegendreTransportValuations.negLogValue, this]; simp
  · rw [CyclicIsogenyBounds.M.LegendreTransportValuations.to_add_valuation_nonneg_iff]
    exact hUpper3 lA2
  · rw [CyclicIsogenyBounds.M.LegendreTransportValuations.to_add_valuation_apply, CyclicIsogenyBounds.M.LegendreTransportValuations.negLogValue, hπ]; simp
  · rw [CyclicIsogenyBounds.M.LegendreTransportValuations.to_add_valuation_apply, CyclicIsogenyBounds.M.LegendreTransportValuations.negLogValue, if_neg hValueNeZero5]
    have : (v.valuation E l).log < 0 := (WithZero.log_lt_iff_lt_exp hValueNeZero5).2 (by simpa using hEvalEq)
    exact_mod_cast (by omega : (0 : ℤ) < -(v.valuation E l).log)

variable {l : E} {w : AddValuation E (WithTop ℤ)} {hPiNeZero3 : E}

theorem valuation_aeval_eq_nat_mul (hw : CyclicIsogenyBounds.G.IsAdaptedValuation (κ := F) l w hPiNeZero3) {wl : ℕ} (hwl : w l = ((wl : ℤ) : WithTop ℤ))
    (hWlPos : 0 < wl) (p : F[X]) (hp : p ≠ 0) :
    ∃ k ≤ p.natDegree, w (aeval l p) = (((k * wl : ℕ) : ℤ) : WithTop ℤ) := by
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  simp only [map_zero, sub_zero] at hq hnd
  have hqPos2 : q.coeff 0 ≠ 0 := fun h => hnd (X_dvd_iff.2 h)
  have hqNe2 : q ≠ 0 := fun h => hqPos2 (by simp [h])
  set k := rootMultiplicity 0 p
  have hwq : w (aeval l q) = 0 := by
    have e1 : aeval l q = algebraMap F E (q.coeff 0) + l * aeval l q.divX := by
      nth_rewrite 1 [← X_mul_divX_add q]
      rw [map_add, map_mul, aeval_X, aeval_C]; ring
    rw [e1, AddValuation.map_add_eq_of_lt_left, hw.1 _ hqPos2]
    rw [hw.1 _ hqPos2, AddValuation.map_mul, hwl]
    have h2 := CyclicIsogenyBounds.G.DiscreteValuationEstimates.valuation_aeval_nonneg2 w l hw.1 hw.2.1 q.divX
    have h3 : (0 : WithTop ℤ) < ((wl : ℤ) : WithTop ℤ) := by exact_mod_cast hWlPos
    exact lt_of_lt_of_le h3 (le_add_of_nonneg_right h2)
  refine ⟨k, ?_, ?_⟩
  · have := congrArg natDegree hq
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hqNe2, natDegree_X_pow] at this
    omega
  · rw [hq, map_mul, map_pow, aeval_X, AddValuation.map_mul, AddValuation.map_pow, hwq, add_zero,
      hwl, ← WithTop.coe_nsmul]
    norm_cast

theorem valuation_adjoin_eq_int_mul (hw : CyclicIsogenyBounds.G.IsAdaptedValuation (κ := F) l w hPiNeZero3) {wl : ℕ} (hwl : w l = ((wl : ℤ) : WithTop ℤ))
    (hWlPos : 0 < wl) (c : E) (hc : c ∈ F⟮l⟯) (hc0 : c ≠ 0) :
    ∃ z : ℤ, w c = ((z * wl : ℤ) : WithTop ℤ) := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff F c).1 hc
  have hs : aeval l s ≠ 0 := fun h => hc0 (by rw [h, div_zero])
  have hr : aeval l r ≠ 0 := fun h => hc0 (by rw [h, zero_div])
  have hr0 : r ≠ 0 := fun h => hr (by rw [h, map_zero])
  have hs0 : s ≠ 0 := fun h => hs (by rw [h, map_zero])
  obtain ⟨a, -, ha⟩ := valuation_aeval_eq_nat_mul hw hwl hWlPos r hr0
  obtain ⟨b, -, hb⟩ := valuation_aeval_eq_nat_mul hw hwl hWlPos s hs0
  refine ⟨(a : ℤ) - b, ?_⟩
  rw [AddValuation.map_div, ha, hb, ← WithTop.LinearOrderedAddCommGroup.coe_sub]
  congr 1
  push_cast; ring

theorem minimal_prime_power_mul_le_ideal (hw : CyclicIsogenyBounds.G.IsAdaptedValuation (κ := F) l w hPiNeZero3) {wl : ℕ}
    (hwl : w l = ((wl : ℤ) : WithTop ℤ)) (hWlPos : 0 < wl) (K0 : IntermediateField F⟮l⟯ E) :
    ∃ e : ℕ, 0 < e ∧ (∀ x ∈ K0, x ≠ 0 → ∃ k : ℤ, w x = (((e : ℤ) * k : ℤ) : WithTop ℤ)) ∧
      ∃ π ∈ K0, π ≠ 0 ∧ w π = ((e : ℤ) : WithTop ℤ) := by
  classical
  have hLowerBound : l ≠ 0 := fun h => by
    rw [h, AddValuation.map_zero] at hwl; exact WithTop.top_ne_coe hwl
  have hLMem2 : l ∈ K0 := by
    have := K0.algebraMap_mem (AdjoinSimple.gen F l)
    simpa [AdjoinSimple.coe_gen] using this
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ x ∈ K0, x ≠ 0 ∧ w x = ((n : ℤ) : WithTop ℤ) :=
    ⟨wl, hWlPos, l, hLMem2, hLowerBound, hwl⟩
  obtain ⟨he0, π, hPiEq3, hPiNeZero, hπ⟩ := Nat.find_spec hex
  set e := Nat.find hex with he
  refine ⟨e, he0, ?_, π, hPiEq3, hPiNeZero, hπ⟩
  intro x hx hx0
  obtain ⟨hMemSet, hm⟩ := val_coe (w := w) hx0
  set q := hMemSet / (e : ℤ)
  set r := hMemSet % (e : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast he0.ne')
  have hr1 : r < e := Int.emod_lt_of_pos _ (by exact_mod_cast he0)
  have hqr : hMemSet = e * q + r := (Int.mul_ediv_add_emod hMemSet e).symm
  set a := q.toNat
  set b := (-q).toNat
  have hab : q = a - b := (Int.toNat_sub_toNat_neg q).symm
  set x' := x * π ^ b * (π ^ a)⁻¹
  have hXPrime5 : x' ∈ K0 := K0.mul_mem (K0.mul_mem hx (pow_mem hPiEq3 b)) (K0.inv_mem (pow_mem hPiEq3 a))
  have hxPrimePos : x' ≠ 0 := mul_ne_zero (mul_ne_zero hx0 (pow_ne_zero _ hPiNeZero)) (inv_ne_zero (pow_ne_zero _ hPiNeZero))
  have hwx' : w x' = ((r : ℤ) : WithTop ℤ) := by
    simp only [x', AddValuation.map_mul, AddValuation.map_inv, AddValuation.map_pow, hm, hπ,
      ← WithTop.coe_nsmul, ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add]
    congr 1
    simp only [nsmul_eq_mul]
    rw [hqr, hab]; ring
  by_contra hNonzero
  apply hNonzero
  refine ⟨q, ?_⟩
  have hrPos : r = 0 := by
    by_contra hr
    have hrp : 0 < r.toNat := by omega
    have := Nat.find_min hex (show r.toNat < e by omega)
    exact this ⟨hrp, x', hXPrime5, hxPrimePos, by rw [hwx', Int.toNat_of_nonneg hr0]⟩
  rw [hm, hqr, hrPos, add_zero]

theorem valuation_bound_in_finite_extension (hw : CyclicIsogenyBounds.G.IsAdaptedValuation (κ := F) l w hPiNeZero3) {wl : ℕ}
    (hwl : w l = ((wl : ℤ) : WithTop ℤ)) (hWlPos : 0 < wl) (K0 : IntermediateField F⟮l⟯ E)
    [FiniteDimensional F⟮l⟯ K0] (e : ℕ) (he0 : 0 < e)
    (hVal2 : ∀ x ∈ K0, x ≠ 0 → ∃ k : ℤ, w x = (((e : ℤ) * k : ℤ) : WithTop ℤ))
    (π : E) (hPiEq3 : π ∈ K0) (hPiNeZero : π ≠ 0) (hπ : w π = ((e : ℤ) : WithTop ℤ)) :
    wl ≤ e * Module.finrank F⟮l⟯ K0 := by
  classical
  have hLMem2 : l ∈ K0 := by
    have := K0.algebraMap_mem (AdjoinSimple.gen F l)
    simpa [AdjoinSimple.coe_gen] using this
  have hLowerBound : l ≠ 0 := fun h => by
    rw [h, AddValuation.map_zero] at hwl; exact WithTop.top_ne_coe hwl
  obtain ⟨kl, hCeil⟩ := hVal2 l hLMem2 hLowerBound
  rw [hwl] at hCeil
  have hWlEq : (wl : ℤ) = e * kl := WithTop.coe_inj.1 hCeil
  set k := wl / e
  have hwk : wl = e * k := by
    have : (e : ℤ) ∣ wl := ⟨kl, hWlEq⟩
    exact (Nat.mul_div_cancel' (Int.natCast_dvd_natCast.1 this)).symm
  let piElem : K0 := ⟨π, hPiEq3⟩
  have hli : LinearIndependent F⟮l⟯ (fun j : Fin k => piElem ^ (j : ℕ)) := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    by_contra hgi
    let t : Fin k → E := fun j => algebraMap F⟮l⟯ E (g j) * π ^ (j : ℕ)
    have hSumMult : ∑ j ∈ s, t j = 0 := by
      have := congrArg (fun z : K0 => (z : E)) hsum
      simpa [t, Algebra.smul_def] using this
    have hvt : ∀ j, g j ≠ 0 → ∃ z : ℤ, w (t j) = ((e * (k * z + j) : ℤ) : WithTop ℤ) := by
      intro j hj
      have hg4 : algebraMap F⟮l⟯ E (g j) ≠ 0 := by simpa using hj
      obtain ⟨z, hz⟩ := valuation_adjoin_eq_int_mul hw hwl hWlPos _ (by simp) hg4
      refine ⟨z, ?_⟩
      simp only [t, AddValuation.map_mul, AddValuation.map_pow, hz, hπ, ← WithTop.coe_nsmul,
        ← WithTop.coe_add]
      congr 1
      rw [nsmul_eq_mul, hwk]; push_cast; ring
    let s' := s.filter (fun j => g j ≠ 0)
    have hs' : s'.Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi, hgi⟩⟩
    obtain ⟨hInvJNonneg, hj0, hMin2⟩ := s'.exists_min_image (fun j => w (t j)) hs'
    have hJMem4 := (Finset.mem_filter.1 hj0).1
    have hJProp2 := (Finset.mem_filter.1 hj0).2
    obtain ⟨z0, hZero⟩ := hvt hInvJNonneg hJProp2
    have htop : w (t hInvJNonneg) ≠ ⊤ := by rw [hZero]; exact WithTop.coe_ne_top
    have key : w (∑ j ∈ s, t j) = w (t hInvJNonneg) := by
      rw [← Finset.add_sum_erase s t hJMem4]
      apply AddValuation.map_add_eq_of_lt_left
      refine AddValuation.map_lt_sum w htop fun j hj => ?_
      have hjs := Finset.mem_of_mem_erase hj
      have hNe10 := Finset.ne_of_mem_erase hj
      by_cases hGMul : g j = 0
      · have : t j = 0 := by simp [t, hGMul]
        rw [this, AddValuation.map_zero]; exact lt_top_iff_ne_top.2 htop
      · have hle := hMin2 j (Finset.mem_filter.2 ⟨hjs, hGMul⟩)
        refine lt_of_le_of_ne hle fun heq => hNe10 ?_
        obtain ⟨hOneLeZ2, hLt⟩ := hvt j hGMul
        rw [hZero, hLt, WithTop.coe_inj] at heq
        have h2 : (k : ℤ) * z0 + hInvJNonneg = k * hOneLeZ2 + j :=
          mul_left_cancel₀ (by exact_mod_cast he0.ne') heq
        have hJLtK : ((hInvJNonneg : ℕ) : ℤ) < k := by exact_mod_cast hInvJNonneg.2
        have hjk : ((j : ℕ) : ℤ) < k := by exact_mod_cast j.2
        have m1 : ((k : ℤ) * z0 + hInvJNonneg) % k = hInvJNonneg := by
          rw [add_comm, Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt (by positivity) hJLtK
        have rho_inv_mul_rho : ((k : ℤ) * hOneLeZ2 + j) % k = j := by
          rw [add_comm, Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt (by positivity) hjk
        rw [h2, rho_inv_mul_rho] at m1
        exact Fin.ext (by exact_mod_cast m1)
    rw [hSumMult, AddValuation.map_zero] at key
    exact htop key.symm
  have := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  rw [hwk]
  exact Nat.mul_le_mul_left e this


theorem isIntegral_of_valuation {l x : E}
    (hx : ∀ V : ValuationSubring E, (∀ c : F, algebraMap F E c ∈ V) → l ∈ V → x ∈ V) :
    IsIntegral (Algebra.adjoin F {l}) x := by
  have h := iInf_valuationSubring_superset (K := E) (s := Set.range (algebraMap F E) ∪ {l})
  have hmem : x ∈ (⨅ V : {V : ValuationSubring E //
      Set.range (algebraMap F E) ∪ {l} ⊆ V.toSubring}, V.1.toSubring) := by
    rw [Subring.mem_iInf]
    rintro ⟨V, hV⟩
    exact hx V (fun c => hV (Or.inl ⟨c, rfl⟩)) (hV (Or.inr rfl))
  rw [h, ← Algebra.adjoin_eq_ring_closure] at hmem
  exact hmem

theorem natDegree_le_of_inverse_aeval {l : E} (hl : Transcendental F l) (n : ℕ) (p q : F[X])
    (h : l⁻¹ ^ n * aeval l p = aeval l⁻¹ q) : p.natDegree ≤ n := by
  have hLowerBound := transcendental_ne_zero3 hl
  by_cases hp : p = 0
  · simp [hp]
  set d := q.natDegree
  letI : Invertible l⁻¹ := invertibleOfNonzero (inv_ne_zero hLowerBound)
  have hr := eval₂_reflect_mul_pow (algebraMap F E) l⁻¹ d q le_rfl
  rw [invOf_eq_inv, inv_inv] at hr
  have hr' : aeval l (q.reflect d) = l ^ d * aeval l⁻¹ q := by
    rw [aeval_def, aeval_def, ← hr, mul_comm (l ^ d), mul_assoc, ← mul_pow, inv_mul_cancel₀ hLowerBound,
      one_pow, mul_one]
  have key : aeval l (X ^ d * p) = aeval l (X ^ n * q.reflect d) := by
    rw [map_mul, map_mul, map_pow, map_pow, aeval_X, hr', ← h,
      show l ^ n * (l ^ d * (l⁻¹ ^ n * aeval l p)) = (l ^ n * l⁻¹ ^ n) * (l ^ d * aeval l p) by ring,
      ← mul_pow, mul_inv_cancel₀ hLowerBound, one_pow, one_mul]
  have hinj := (transcendental_iff_injective.1 hl) key
  have h1 := congrArg natDegree hinj
  rw [natDegree_X_pow_mul d hp] at h1
  have h2 : (X ^ n * q.reflect d).natDegree ≤ n + d := by
    refine (natDegree_mul_le).trans (add_le_add (natDegree_X_pow_le n) ?_)
    have := natDegree_reflect_le (N := d) (p := q); simpa [d] using this
  omega

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem adjoin_singleton_isPrincipal (s : E) : IsPrincipalIdealRing (Algebra.adjoin F {s}) := by
  have hsurj : Function.Surjective
      (aeval (⟨s, Algebra.self_mem_adjoin_singleton F s⟩ : Algebra.adjoin F {s}) :
        F[X] →ₐ[F] Algebra.adjoin F {s}) := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin F {s} := ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, Subtype.ext (by simp [Polynomial.aeval_subalgebra_coe])⟩
  exact IsPrincipalIdealRing.of_surjective _ hsurj

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem coeff_doubleCoverPoly {s : E} (z : E) (hint : IsIntegral (Algebra.adjoin F {s}) z) (i : ℕ) :
    ∃ p : F[X], (((minpoly F⟮s⟯ z).coeff i : F⟮s⟯) : E) = aeval s p := by
  haveI := adjoin_singleton_isPrincipal (F := F) s
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' F⟮s⟯ hint, coeff_map]
  set c := (minpoly (Algebra.adjoin F {s}) z).coeff i
  have hc : (c : E) ∈ (aeval s : F[X] →ₐ[F] E).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact c.2
  obtain ⟨p, hp⟩ := hc
  exact ⟨p, by rw [show (aeval s) p = (c : E) from hp]; rfl⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem grading_degree_le_of_relation (hl : Transcendental F l) (hw : CyclicIsogenyBounds.G.IsAdaptedValuation (κ := F) l w hPiNeZero3) {wl : ℕ}
    (hwl : w l = ((wl : ℤ) : WithTop ℤ)) (hWlPos : 0 < wl) (γ : E) (hGamma : γ ≠ 0)
    (hint : IsIntegral (Algebra.adjoin F {l}) γ)
    (hint' : IsIntegral (Algebra.adjoin F {l⁻¹}) (l⁻¹ ^ 2 * γ))
    (a : ℕ) (hValEq7 : w γ = (((a * wl : ℕ) : ℤ) : WithTop ℤ)) :
    a ≤ 2 * (minpoly F⟮l⟯ γ).natDegree := by
  classical
  have hLowerBound := transcendental_ne_zero3 hl
  haveI := adjoin_singleton_isPrincipal (F := F) l
  set μ := minpoly F⟮l⟯ γ
  have hGammaIntegral : IsIntegral F⟮l⟯ γ := hint.tower_top
  have hc0 : μ.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hGammaIntegral hGamma
  obtain ⟨p0, hp0⟩ := coeff_doubleCoverPoly γ hint 0
  have hWNonneg3 : 0 ≤ w γ := by rw [hValEq7]; exact_mod_cast Nat.zero_le _
  have hControl4 : w γ ≤ w ((μ.coeff 0 : F⟮l⟯) : E) := by
    have hRealization := minpoly.aeval F⟮l⟯ γ
    rw [aeval_eq_sum_range, Finset.sum_range_succ'] at hRealization
    have e1 : ((μ.coeff 0 : F⟮l⟯) : E) =
        -∑ i ∈ Finset.range μ.natDegree, μ.coeff (i + 1) • γ ^ (i + 1) := by
      rw [eq_neg_iff_add_eq_zero, add_comm, ← hRealization]
      simp [Algebra.smul_def, μ]
    rw [e1, AddValuation.map_neg]
    apply AddValuation.map_le_sum
    intro i _
    rw [Algebra.smul_def, AddValuation.map_mul, AddValuation.map_pow]
    obtain ⟨pi, hpi⟩ := coeff_doubleCoverPoly γ hint (i + 1)
    have h1 : 0 ≤ w (algebraMap F⟮l⟯ E (μ.coeff (i + 1))) := by
      rw [show algebraMap F⟮l⟯ E (μ.coeff (i + 1)) = ((μ.coeff (i + 1) : F⟮l⟯) : E) from rfl, hpi]
      exact CyclicIsogenyBounds.G.DiscreteValuationEstimates.valuation_aeval_nonneg2 w l hw.1 hw.2.1 pi
    rw [succ_nsmul]
    exact le_add_of_nonneg_of_le h1 (le_add_of_nonneg_left (nsmul_nonneg hWNonneg3 i))
  set g : F⟮l⟯ := (AdjoinSimple.gen F l)⁻¹ ^ 2
  have hg0 : g ≠ 0 := pow_ne_zero _ (inv_ne_zero (fun h => hLowerBound (by
    have := congrArg (fun z : F⟮l⟯ => (z : E)) h; simpa [AdjoinSimple.coe_gen] using this)))
  have hOff2 : g • γ = l⁻¹ ^ 2 * γ := by
    simp [g, Algebra.smul_def, AdjoinSimple.coe_gen]
  have hμ' : minpoly F⟮l⟯ (g • γ) = μ.scaleRoots g := IsIntegrallyClosed.minpoly_smul hg0 hGammaIntegral
  have hTriple2 : F⟮l⁻¹⟯ = F⟮l⟯ := le_antisymm
    (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self F l)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self F l⁻¹)))
  have hStepError : ∀ (pairedRowProduct BinaryField : IntermediateField F E), pairedRowProduct = BinaryField → ∀ z : E,
      (((minpoly pairedRowProduct z).coeff 0 : pairedRowProduct) : E) = (((minpoly BinaryField z).coeff 0 : BinaryField) : E) := by
    rintro pairedRowProduct BinaryField rfl z; rfl
  obtain ⟨q0, hqPos2⟩ := coeff_doubleCoverPoly (l⁻¹ ^ 2 * γ) hint' 0
  have hrel : l⁻¹ ^ (2 * μ.natDegree) * aeval l p0 = aeval l⁻¹ q0 := by
    rw [← hqPos2, hStepError _ _ hTriple2, ← hOff2, hμ', coeff_scaleRoots, Nat.sub_zero, IntermediateField.coe_mul,
      hp0, IntermediateField.coe_pow]
    simp only [g, IntermediateField.coe_pow, IntermediateField.coe_inv, AdjoinSimple.coe_gen]
    ring
  have hdeg := natDegree_le_of_inverse_aeval hl _ p0 q0 hrel
  have hP0Ne2 : p0 ≠ 0 := by
    rintro rfl
    apply hc0
    have : ((μ.coeff 0 : F⟮l⟯) : E) = 0 := by rw [hp0, map_zero]
    exact_mod_cast this
  obtain ⟨k, hk, hwk⟩ := valuation_aeval_eq_nat_mul hw hwl hWlPos p0 hP0Ne2
  rw [hp0, hwk, hValEq7] at hControl4
  have h3 : a * wl ≤ k * wl := by exact_mod_cast hControl4
  have := Nat.le_of_mul_le_mul_right h3 hWlPos
  omega

end Val

end

end CyclicIsogenyBounds.L.TaylorSeriesOrderBound
