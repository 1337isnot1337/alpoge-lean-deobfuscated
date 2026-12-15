/- Reading edition
Proves that every root of a specialized nonzero polynomial over analytic germs lifts to a
germ root after ramification, by induction on root multiplicity using derivatives and the
simple-root case.
-/

import Mathlib
import P.AdditionalResults.A.AnalyticGermRingAndPuiseuxSpecs
import P.AdditionalResults.A.AnalyticGermRingStructure
import P.AdditionalResults.G.GermRootLiftingFromSimpleRoots

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.P
namespace PuiseuxSplitting

open Polynomial Filter Topology

noncomputable section

theorem ev_ne_zero_of_isUnit2 {u : CoordPolynomial} (hu : IsUnit u) : ev u ≠ 0 := (hu.map ev).ne_zero

theorem natCast_ne_zero_germ (n : ℕ) (hn : n ≠ 0) : (n : CoordPolynomial) ≠ 0 := by
  intro h
  have h2 := congrArg ev h
  rw [map_natCast, map_zero] at h2
  exact hn (by exact_mod_cast h2)

theorem powSubst_one (f : CoordPolynomial) : x_of_ground_relation_and_m 1 f = f := by
  obtain ⟨_, g, hg, rfl⟩ := f
  apply Subtype.ext
  show (((g ∘ fun t : ℂ => t ^ ((1 : ℕ+) : ℕ)) : ℂ → ℂ) : hG7) = ((g : ℂ → ℂ) : hG7)
  congr 1
  funext t
  simp

theorem powSubst_comp2 (h0 : jNumeratorPoly2) (e e' : ℕ+) : (x_of_ground_relation_and_m e').comp (x_of_ground_relation_and_m e) = x_of_ground_relation_and_m (e' * e) :=
  RingHom.ext fun f => h0.1 e' e f

theorem rootMultiplicity_iterate_derivative (p : ℂ[X]) (t : ℂ) :
    ∀ k, k ≤ p.rootMultiplicity t →
      (derivative^[k] p).rootMultiplicity t = p.rootMultiplicity t - k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have hDerivRoot : (derivative^[k] p).IsRoot t :=
      (rootMultiplicity_pos'.mp (by omega)).2
    rw [Function.iterate_succ_apply', derivative_rootMultiplicity_of_root hDerivRoot, h1]
    omega

theorem root_lift_of_multiplicity (h0 : jNumeratorPoly2) (h1 : hMulBound6) (ν : ℕ) :
    ∀ (F : CoordPolynomial[X]) (hyPos : ℂ), F.map ev ≠ 0 → (F.map ev).rootMultiplicity hyPos = ν → 0 < ν →
      ∃ (e : ℕ+) (y : CoordPolynomial), ev y = hyPos ∧ (F.map (x_of_ground_relation_and_m e)).IsRoot y := by
  classical
  have : IsDomain CoordPolynomial := h0.2.2.2
  refine Nat.strong_induction_on ν ?_
  intro ν ih F hyPos hF hν hpos
  have hd : ((derivative^[ν-1] F).map ev).rootMultiplicity hyPos = 1 := by
    rw [← iterate_derivative_map, rootMultiplicity_iterate_derivative _ _ _ (by omega), hν]
    omega
  obtain ⟨liftPoint, hy1, hr1⟩ := h1 _ hyPos hd
  obtain ⟨G, hG⟩ : ∃ G : CoordPolynomial[X], G = taylor liftPoint F := ⟨_, rfl⟩
  have hGMap : G.map ev = taylor hyPos (F.map ev) := by
    rw [hG, map_taylor, hy1]
  have hTaylorNe : taylor hyPos (F.map ev) ≠ 0 := by rwa [Ne, taylor_eq_zero]
  have hTrailingDeg : (taylor hyPos (F.map ev)).natTrailingDegree = ν := by
    rw [← hν, rootMultiplicity_eq_natTrailingDegree, taylor_apply]
  have hLowCoeff : ∀ l, l < ν → ev (G.coeff l) = 0 := by
    intro l hl
    have h2 : (G.map ev).coeff l = 0 := by
      rw [hGMap]; exact coeff_eq_zero_of_lt_natTrailingDegree (by omega)
    rwa [coeff_map] at h2
  have hLeadCoeff4 : ev (G.coeff ν) ≠ 0 := by
    have h2 : (G.map ev).coeff ν ≠ 0 := by
      rw [hGMap, ← hTrailingDeg]; exact trailingCoeff_nonzero_iff_nonzero.mpr hTaylorNe
    rwa [coeff_map] at h2
  have hCoeffPred : G.coeff (ν - 1) = 0 := by
    have h2 : (derivative^[ν-1] F).eval liftPoint = 0 := hr1
    rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, nsmul_eq_mul,
      ← taylor_coeff, ← hG] at h2
    exact (mul_eq_zero.mp h2).resolve_left (natCast_ne_zero_germ _ (Nat.factorial_ne_zero _))
  by_cases hCoeffZero32 : G.coeff 0 = 0
  · refine ⟨1, liftPoint, hy1, ?_⟩
    have hm : F.map (x_of_ground_relation_and_m 1) = F := by
      conv_rhs => rw [← Polynomial.map_id (p := F)]
      congr 1
      exact RingHom.ext powSubst_one
    rw [hm, IsRoot.def, ← taylor_coeff_zero, ← hG]
    exact hCoeffZero32
  choose! k u hu hku using h0.2.1
  have hZeroMem : 0 ∈ (Finset.range ν).filter (fun l => G.coeff l ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpos, hCoeffZero32⟩
  obtain ⟨minIndex, hMinMem, hMinLe⟩ := ((Finset.range ν).filter (fun l => G.coeff l ≠ 0)).exists_min_image
    (fun l => (k (G.coeff l) : ℚ) / ((ν - l : ℕ) : ℚ)) ⟨0, hZeroMem⟩
  have hMinLt : minIndex < ν := Finset.mem_range.mp (Finset.mem_filter.mp hMinMem).1
  have hCoeffNe : G.coeff minIndex ≠ 0 := (Finset.mem_filter.mp hMinMem).2
  obtain ⟨p, u0, hu0, hCoeffEq16, hRest⟩ : ∃ (p : ℕ) (u0 : CoordPolynomial), IsUnit u0 ∧ G.coeff minIndex = uniformizer6 ^ p * u0 ∧
      ∀ l, l < ν → G.coeff l ≠ 0 → p * (ν - l) ≤ k (G.coeff l) * (ν - minIndex) := by
    refine ⟨k (G.coeff minIndex), u (G.coeff minIndex), hu _ hCoeffNe, hku _ hCoeffNe, ?_⟩
    intro l hl hCoeffNe2
    have h := hMinLe l (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl, hCoeffNe2⟩)
    rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < ν - minIndex))
      (by exact_mod_cast (by omega : 0 < ν - l))] at h
    exact_mod_cast h
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · exfalso
      have h3 := hLowCoeff minIndex hMinLt
      rw [hCoeffEq16, h, pow_zero, one_mul] at h3
      exact ev_ne_zero_of_isUnit2 hu0 h3
    · exact h
  obtain ⟨e, he⟩ : ∃ e : ℕ+, (e : ℕ) = ν - minIndex := ⟨⟨ν - minIndex, by omega⟩, rfl⟩
  have hScaled7 : ∀ l, ∃ c : CoordPolynomial, uniformizer6 ^ (p * ν) * c = x_of_ground_relation_and_m e (G.coeff l) * uniformizer6 ^ (p * l) := by
    intro l
    by_cases hCoeffNe2 : G.coeff l = 0
    · exact ⟨0, by rw [hCoeffNe2, map_zero, mul_zero, zero_mul]⟩
    by_cases hNuLe8 : ν ≤ l
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNuLe8
      exact ⟨x_of_ground_relation_and_m e (G.coeff (ν + d)) * uniformizer6 ^ (p * d), by rw [mul_add, pow_add]; ring⟩
    · have hl : l < ν := by omega
      have hm := hRest l hl hCoeffNe2
      have hle : p * ν ≤ (e : ℕ) * k (G.coeff l) + p * l := by
        have h5 : p * (ν - l) + p * l = p * ν := by rw [← mul_add, Nat.sub_add_cancel hl.le]
        rw [he]
        calc p * ν = p * (ν - l) + p * l := h5.symm
          _ ≤ k (G.coeff l) * (ν - minIndex) + p * l := Nat.add_le_add_right hm _
          _ = (ν - minIndex) * k (G.coeff l) + p * l := by rw [mul_comm]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      refine ⟨uniformizer6 ^ d * x_of_ground_relation_and_m e (u (G.coeff l)), ?_⟩
      have hgl := hku _ hCoeffNe2
      conv_rhs => rw [hgl]
      rw [map_mul, map_pow, powSubst_germVar, ← pow_mul]
      calc uniformizer6 ^ (p * ν) * (uniformizer6 ^ d * x_of_ground_relation_and_m e (u (G.coeff l)))
          = uniformizer6 ^ (p * ν + d) * x_of_ground_relation_and_m e (u (G.coeff l)) := by ring
        _ = uniformizer6 ^ ((e : ℕ) * k (G.coeff l) + p * l) * x_of_ground_relation_and_m e (u (G.coeff l)) := by rw [← hd]
        _ = uniformizer6 ^ ((e : ℕ) * k (G.coeff l)) * x_of_ground_relation_and_m e (u (G.coeff l)) * uniformizer6 ^ (p * l) := by ring
  choose c hc using hScaled7
  have htne : ∀ n : ℕ, uniformizer6 ^ n ≠ 0 := fun n => pow_ne_zero n germVar_ne_zero
  have hCNu : c ν = x_of_ground_relation_and_m e (G.coeff ν) := by
    have h2 := hc ν
    rw [mul_comm (x_of_ground_relation_and_m e _)] at h2
    exact mul_left_cancel₀ (htne _) h2
  have hCPred : c (ν - 1) = 0 := by
    have h2 := hc (ν - 1)
    rw [hCoeffPred, map_zero, zero_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left (htne _)
  have hCMin : c minIndex = x_of_ground_relation_and_m e u0 := by
    have h2 := hc minIndex
    rw [hCoeffEq16, map_mul, map_pow, powSubst_germVar, ← pow_mul] at h2
    have h3 : (e : ℕ) * p + p * minIndex = p * ν := by
      rw [he, mul_comm, ← mul_add, Nat.sub_add_cancel hMinLt.le]
    have h4 : uniformizer6 ^ (p * ν) * c minIndex = uniformizer6 ^ (p * ν) * x_of_ground_relation_and_m e u0 := by
      rw [h2, ← h3]; ring
    exact mul_left_cancel₀ (htne _) h4
  have hc_gt : ∀ l, ν < l → ev (c l) = 0 := by
    intro l hl
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hl
    have h2 := hc (ν + d + 1)
    have h4 : uniformizer6 ^ (p * ν) * c (ν + d + 1) =
        uniformizer6 ^ (p * ν) * (x_of_ground_relation_and_m e (G.coeff (ν + d + 1)) * uniformizer6 ^ (p * (d + 1))) := by
      rw [h2, show p * (ν + d + 1) = p * ν + p * (d + 1) by ring, pow_add]; ring
    rw [mul_left_cancel₀ (htne _) h4, map_mul, map_pow, ev_germVar,
      zero_pow (Nat.mul_pos hp (Nat.succ_pos d)).ne', mul_zero]
  have hCHigh : ∀ l, G.natDegree < l → c l = 0 := by
    intro l hl
    have h2 := hc l
    rw [coeff_eq_zero_of_natDegree_lt hl, map_zero, zero_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left (htne _)
  obtain ⟨N, hN⟩ : ∃ N, N = G.natDegree + 1 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : CoordPolynomial[X], H = ∑ l ∈ Finset.range N, C (c l) * X ^ l := ⟨_, rfl⟩
  have hCoeffH : ∀ l, H.coeff l = c l := by
    intro l
    rw [hH, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h
    · rfl
    · exact (hCHigh l (by omega)).symm
  have hMapCoeff : ∀ l, (H.map ev).coeff l = ev (c l) := fun l => by rw [coeff_map, hCoeffH]
  have hMapCoeff2 : (H.map ev).coeff ν ≠ 0 := by rw [hMapCoeff, hCNu, ev_powSubst]; exact hLeadCoeff4
  have hMapNe : H.map ev ≠ 0 := fun h => hMapCoeff2 (by rw [h, coeff_zero])
  have hNatDegree : (H.map ev).natDegree = ν := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro l hl
      rw [hMapCoeff]
      exact hc_gt l hl
    · exact le_natDegree_of_ne_zero hMapCoeff2
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (H.map ev) (by
    rw [degree_eq_natDegree hMapNe, hNatDegree]; exact_mod_cast hpos.ne')
  have hMultPos : 0 < (H.map ev).rootMultiplicity z := (rootMultiplicity_pos hMapNe).mpr hz
  have hMultLt : (H.map ev).rootMultiplicity z < ν := by
    by_contra hcon
    rw [not_lt] at hcon
    obtain ⟨q, hq⟩ := (le_rootMultiplicity_iff hMapNe).mp hcon
    have hQNeZero : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq
      exact hMapNe hq
    have hQDegZero : q.natDegree = 0 := by
      have h2 := congrArg natDegree hq
      rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero z)) hQNeZero, natDegree_pow,
        natDegree_X_sub_C, hNatDegree] at h2
      omega
    have hQCoeffNe : q.coeff 0 ≠ 0 := fun h => hQNeZero (by rw [eq_C_of_natDegree_eq_zero hQDegZero, h, C_0])
    rw [eq_C_of_natDegree_eq_zero hQDegZero, sub_eq_add_neg, ← C_neg] at hq
    have hc1 := congrArg (fun P => P.coeff (ν - 1)) hq
    have hCoeffEq := congrArg (fun P => P.coeff minIndex) hq
    simp only [coeff_mul_C, coeff_X_add_C_pow] at hc1 hCoeffEq
    rw [hMapCoeff, hCPred, map_zero, show ν - (ν - 1) = 1 by omega, pow_one,
      Nat.choose_symm (by omega : 1 ≤ ν), Nat.choose_one_right] at hc1
    have hZZero : z = 0 := by
      rcases mul_eq_zero.mp hc1.symm with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact neg_eq_zero.mp h
        · exact absurd (by exact_mod_cast h) hpos.ne'
      · exact absurd h hQCoeffNe
    rw [hMapCoeff, hCMin, ev_powSubst, hZZero, neg_zero, zero_pow (by omega : ν - minIndex ≠ 0), zero_mul,
      zero_mul] at hCoeffEq
    exact ev_ne_zero_of_isUnit2 hu0 hCoeffEq
  obtain ⟨e', y2, hy2, hIH⟩ := ih _ hMultLt H z hMapNe rfl hMultPos
  refine ⟨e' * e, x_of_ground_relation_and_m e' (x_of_ground_relation_and_m e liftPoint) + uniformizer6 ^ (p * e') * y2, ?_, ?_⟩
  · rw [map_add, map_mul, map_pow, ev_germVar, zero_pow (Nat.mul_pos hp e'.pos).ne', zero_mul,
      add_zero, ev_powSubst, ev_powSubst, hy1]
  have hCompDegLt : (G.map ((x_of_ground_relation_and_m e').comp (x_of_ground_relation_and_m e))).natDegree < N := by
    have h2 := natDegree_map_le (f := (x_of_ground_relation_and_m e').comp (x_of_ground_relation_and_m e)) (p := G)
    omega
  have hMapDegLt : (H.map (x_of_ground_relation_and_m e')).natDegree < N := by
    have h2 := natDegree_map_le (f := x_of_ground_relation_and_m e') (p := H)
    have h3 : H.natDegree ≤ G.natDegree := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro l hl
      rw [hCoeffH]
      exact hCHigh l hl
    omega
  have key : (G.map ((x_of_ground_relation_and_m e').comp (x_of_ground_relation_and_m e))).eval (uniformizer6 ^ (p * e') * y2) = 0 := by
    have hEvalSum := hIH
    rw [IsRoot.def, eval_eq_sum_range' hMapDegLt] at hEvalSum
    rw [eval_eq_sum_range' hCompDegLt]
    calc ∑ i ∈ Finset.range N, (G.map ((x_of_ground_relation_and_m e').comp (x_of_ground_relation_and_m e))).coeff i * (uniformizer6 ^ (p * e') * y2) ^ i
        = ∑ i ∈ Finset.range N, x_of_ground_relation_and_m e' (uniformizer6 ^ (p * ν)) * ((H.map (x_of_ground_relation_and_m e')).coeff i * y2 ^ i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [coeff_map, coeff_map, hCoeffH, RingHom.comp_apply]
          have hci := congrArg (x_of_ground_relation_and_m e') (hc i)
          simp only [map_mul, map_pow] at hci ⊢
          rw [powSubst_germVar] at hci ⊢
          linear_combination (-(y2 ^ i)) * hci
      _ = x_of_ground_relation_and_m e' (uniformizer6 ^ (p * ν)) * ∑ i ∈ Finset.range N, (H.map (x_of_ground_relation_and_m e')).coeff i * y2 ^ i := by
          rw [Finset.mul_sum]
      _ = 0 := by rw [hEvalSum, mul_zero]
  rw [← powSubst_comp2 h0, IsRoot.def, add_comm]
  rw [hG, map_taylor, taylor_eval, RingHom.comp_apply] at key
  exact key

theorem puiseux_root_lift_of_facts (h0 : jNumeratorPoly2) (h1 : hMulBound6) : PuiseuxRootLift := by
  intro F hyPos hF hr
  exact root_lift_of_multiplicity h0 h1 _ F hyPos hF rfl ((Polynomial.rootMultiplicity_pos hF).mpr hr)

end

end PuiseuxSplitting

theorem puiseux_root_lift_holds : PuiseuxRootLift := PuiseuxSplitting.puiseux_root_lift_of_facts germ_ring_structure defining_ideal_field_descent

end ModularUnlikelyIntersections.P
