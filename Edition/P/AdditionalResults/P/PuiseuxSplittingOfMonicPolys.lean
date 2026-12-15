/- Reading edition
P.M00771 · How do finitely many germs describe all roots of a polynomial near t = 0?

Splitting a monic polynomial (source lines 17–43). Let F be monic over the analytic germs at 0. Then
F(tᵉ, Y) is a product of factors Y − y with germs y, for some e ≥ 1. The proof is an induction on
the degree. F(0, Y) is monic of the same degree, so it has a complex root if the degree is positive.
P.M80464 extends this root to a root y of F(tᵉ, Y). The quotient by Y − y is again monic, and it
splits after a further substitution t ↦ t^(e₂). The exponents multiply, and y becomes y(t^(e₂)).

Roots of any nonzero polynomial (134–177). Let F ≠ 0 have degree d and leading coefficient a. Then
there are e ≥ 1 and finitely many germs y such that, for all small s ≠ 0, every complex root w of
F(sᵉ, Y) has the form  w = y(s)/a(sᵉ)  for one of them.
· If d = 0 there are no roots, because a(s) ≠ 0 for small s ≠ 0 (138–144).
· If d ≥ 1 the polynomial F̃ with F̃(a Y) = a^(d−1) F(Y) is monic (`integralNormalization`). Split
  it by the first part. This gives, for s near 0,
    a(sᵉ)^(d−1) F(sᵉ, Y) = ∏ (a(sᵉ) Y − y(s))   in ℂ[Y].
· At a root w one factor vanishes, and a(sᵉ) ≠ 0 for small s ≠ 0 (112–131), so one can divide.

The neighbourhood of 0 must not depend on w. For this reason the factorization is transported to
germs of functions with values in ℂ[Y] (45–110). One equality of such germs is an equality of
polynomials for every s near 0, and w is inserted only afterwards (162–177).

Example: F = tY² − 1 has a = t and F̃ = Y² − t. With e = 2 the germs are ±s, so the roots at s² are
±s/s² = ±1/s. This shows why the leading coefficient stays in the denominator.

P.M91851 uses the second part together with P.M36421.
-/

import Mathlib
import P.AdditionalResults.A.AnalyticGermRingAndPuiseuxSpecs
import P.AdditionalResults.A.AnalyticGermRingStructure
import P.AdditionalResults.G.GermRootLiftingFromSimpleRoots
import P.AdditionalResults.R.RootLiftingByRamification

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.P
namespace PuiseuxSplitting

open Polynomial Filter Topology

noncomputable section

theorem monic_splits_by_degree (n : ℕ) : ∀ F : analyticGerms[X], F.Monic → F.natDegree = n →
    ∃ (e : ℕ+) (m : Multiset analyticGerms), F.map (powSubst e) = (m.map fun a => X - C a).prod := by
  induction n with
  | zero =>
    intro F hF hn
    refine ⟨1, 0, ?_⟩
    rw [Multiset.map_zero, Multiset.prod_zero, eq_one_of_monic_natDegree_zero hF hn,
      Polynomial.map_one]
  | succ n ih =>
    intro F hF hn
    have hMonic : (F.map ev).Monic := hF.map ev
    have hDeg : (F.map ev).natDegree = n + 1 := by rw [hF.natDegree_map, hn]
    have hF0 : F.map ev ≠ 0 := hMonic.ne_zero
    obtain ⟨root, hy0⟩ := IsAlgClosed.exists_root (F.map ev) (by
      rw [degree_eq_natDegree hF0, hDeg]; exact_mod_cast n.succ_ne_zero)
    obtain ⟨e, y, -, hy⟩ := puiseux_root_lift_holds F root hF0 hy0
    have hMonicMap : (F.map (powSubst e)).Monic := hF.map _
    have hQ := mul_divByMonic_eq_iff_isRoot.mpr hy
    have hQuotMonic : (F.map (powSubst e) /ₘ (X - C y)).Monic :=
      (monic_X_sub_C y).of_mul_monic_left (by rw [hQ]; exact hMonicMap)
    have hQuotDeg : (F.map (powSubst e) /ₘ (X - C y)).natDegree = n := by
      rw [natDegree_divByMonic _ (monic_X_sub_C y), hF.natDegree_map, hn, natDegree_X_sub_C]
      omega
    obtain ⟨e2, roots, hRoots⟩ := ih _ hQuotMonic hQuotDeg
    refine ⟨e2 * e, powSubst e2 y ::ₘ roots, ?_⟩
    rw [← powSubst_comp2 germ_ring_structure, ← Polynomial.map_map, ← hQ, Polynomial.map_mul, hRoots,
      Multiset.map_cons, Multiset.prod_cons, Polynomial.map_sub, map_X, map_C]

def germConstPoly : ComplexGerm →+* Germ (𝓝 (0 : ℂ)) ℂ[X] where
  toFun f := Germ.map (fun z : ℂ => C z) f
  map_one' := by
    show Germ.map _ ((fun _ => (1 : ℂ) : ℂ → ℂ) : ComplexGerm) = ((fun _ => (1 : ℂ[X]) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])
    rw [Germ.map_coe]
    congr 1
  map_mul' f g := Germ.inductionOn₂ f g fun f g => by
    show Germ.map _ ((f * g : ℂ → ℂ) : ComplexGerm) = Germ.map _ (f : ComplexGerm) * Germ.map _ (g : ComplexGerm)
    rw [Germ.map_coe, Germ.map_coe, Germ.map_coe, ← Germ.coe_mul]
    congr 1
    try (funext z; simp)
  map_zero' := by
    show Germ.map _ ((fun _ => (0 : ℂ) : ℂ → ℂ) : ComplexGerm) = ((fun _ => (0 : ℂ[X]) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])
    rw [Germ.map_coe]
    congr 1
    try (funext z; simp)
  map_add' f g := Germ.inductionOn₂ f g fun f g => by
    show Germ.map _ ((f + g : ℂ → ℂ) : ComplexGerm) = Germ.map _ (f : ComplexGerm) + Germ.map _ (g : ComplexGerm)
    rw [Germ.map_coe, Germ.map_coe, Germ.map_coe, ← Germ.coe_add]
    congr 1
    try (funext z; simp)

def germPolyMap : analyticGerms →+* Germ (𝓝 (0 : ℂ)) ℂ[X] := germConstPoly.comp analyticGerms.subtype

theorem germPolyMap_apply (b : analyticGerms) :
    germPolyMap b = ((fun s => C (germRepresentative b s) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
  show Germ.map _ (b : ComplexGerm) = _
  rw [← germ_out_eq b, Germ.map_coe]
  rfl

theorem germPolyMap_powSubst (e : ℕ+) (b : analyticGerms) :
    germPolyMap (powSubst e b) = ((fun s => C (germRepresentative b (s ^ (e : ℕ))) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
  show Germ.map _ ((b : ComplexGerm).compTendsto (fun t : ℂ => t ^ (e : ℕ)) (tendsto_pow_nhds_zero e)) = _
  rw [← germ_out_eq b, Germ.coe_compTendsto, Germ.map_coe]
  rfl

theorem eval2_germ_eq_pointwise (φ : analyticGerms →+* Germ (𝓝 (0 : ℂ)) ℂ[X]) (g : analyticGerms → ℂ → ℂ)
    (hφ : ∀ b, φ b = ((fun s => C (g b s) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])) (F : analyticGerms[X]) :
    F.eval₂ φ ((X : ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) =
      ((fun s => ∑ j ∈ Finset.range (F.natDegree + 1), C (g (F.coeff j) s) * X ^ j :
        ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
  rw [eval₂_eq_sum_range]
  calc ∑ j ∈ Finset.range (F.natDegree + 1), φ (F.coeff j) * ((X : ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) ^ j
      = ∑ j ∈ Finset.range (F.natDegree + 1),
          Germ.coeRingHom (𝓝 (0 : ℂ)) (fun s => C (g (F.coeff j) s) * X ^ j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hφ]
        rfl
    _ = Germ.coeRingHom (𝓝 (0 : ℂ))
          (∑ j ∈ Finset.range (F.natDegree + 1), fun s => C (g (F.coeff j) s) * X ^ j) :=
        (map_sum _ _ _).symm
    _ = _ := by
        rw [Finset.sum_fn]
        rfl

theorem multiset_prod_germ (m : Multiset analyticGerms) (h : analyticGerms → ℂ → ℂ[X]) :
    (m.map fun y => ((h y : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])).prod =
      ((fun s => (m.map fun y => h y s).prod : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
  induction m using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    rfl
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih]
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rfl

theorem eventually_rep_powSubst_ne_zero (a : analyticGerms) (ha : a ≠ 0) (e : ℕ+) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), germRepresentative a (s ^ (e : ℕ)) ≠ 0 := by
  obtain ⟨g, hg, hfg⟩ := exists_analytic_rep a
  have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), germRepresentative a z ≠ 0 := by
    rcases hg.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      apply ha
      apply Subtype.ext
      rw [← germ_out_eq a]
      show ((germRepresentative a : ℂ → ℂ) : ComplexGerm) = ((fun _ => (0 : ℂ) : ℂ → ℂ) : ComplexGerm)
      exact Germ.coe_eq.mpr (hfg.trans (h.mono fun z hz => hz))
    · filter_upwards [h, hfg.filter_mono nhdsWithin_le_nhds] with z hz hz'
      rw [hz']
      exact hz
  have ht : Tendsto (fun s : ℂ => s ^ (e : ℕ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(tendsto_pow_nhds_zero e).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact pow_ne_zero _ hs
  exact ht.eventually h1


theorem approx_roots_by_germs_proof : ApproxRootsByGerms := by
  classical
  intro F hF
  have hA := eventually_rep_powSubst_ne_zero F.leadingCoeff (leadingCoeff_ne_zero.mpr hF)
  by_cases hd : F.natDegree = 0
  · refine ⟨1, 0, ?_⟩
    filter_upwards [hA 1] with s hs w hw
    exfalso
    have h2 : (specializeCoefficients F (s ^ ((1 : ℕ+) : ℕ))).eval w = germRepresentative F.leadingCoeff (s ^ ((1 : ℕ+) : ℕ)) := by
      simp [specializeCoefficients, hd, leadingCoeff]
    exact hs (h2.symm.trans hw.eq_zero)
  have hDegPos : 1 ≤ F.natDegree := Nat.one_le_iff_ne_zero.mpr hd
  obtain ⟨e, m, hm⟩ := monic_splits_by_degree _ _ (monic_integralNormalization hF) rfl
  refine ⟨e, m, ?_⟩
  have key := integralNormalization_eval₂_leadingCoeff_mul hDegPos (germPolyMap.comp (powSubst e))
    ((X : ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])
  rw [← eval₂_map, hm, eval₂_multiset_prod, Multiset.map_map,
    eval2_germ_eq_pointwise (germPolyMap.comp (powSubst e)) (fun b s => germRepresentative b (s ^ (e : ℕ)))
      (fun b => germPolyMap_powSubst e b)] at key
  have hMapEq : (m.map ((eval₂ germPolyMap ((germPolyMap.comp (powSubst e)) F.leadingCoeff *
        ((X : ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]))) ∘ fun a => X - C a)) =
      m.map fun y => ((fun s => C (germRepresentative F.leadingCoeff (s ^ (e : ℕ))) * X - C (germRepresentative y s) :
        ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
    refine Multiset.map_congr rfl fun y _ => ?_
    simp only [Function.comp_apply, eval₂_sub, eval₂_X, eval₂_C, RingHom.comp_apply]
    rw [germPolyMap_powSubst, germPolyMap_apply]
    rfl
  rw [hMapEq, multiset_prod_germ, RingHom.comp_apply, germPolyMap_powSubst] at key
  have hEventually := Germ.coe_eq.mp key
  filter_upwards [hEventually.filter_mono nhdsWithin_le_nhds, hA e] with s hs hAs w hw
  have h2 := congrArg (eval w) hs
  simp only [eval_multiset_prod, Multiset.map_map] at h2
  have h3 : eval w ((C (germRepresentative F.leadingCoeff (s ^ (e : ℕ))) ^ (F.natDegree - 1) *
      ∑ j ∈ Finset.range (F.natDegree + 1), C (germRepresentative (F.coeff j) (s ^ (e : ℕ))) * X ^ j)) = 0 := by
    rw [eval_mul]
    have h4 : eval w (∑ j ∈ Finset.range (F.natDegree + 1),
        C (germRepresentative (F.coeff j) (s ^ (e : ℕ))) * X ^ j) = 0 := hw.eq_zero
    rw [h4, mul_zero]
  have h5 := h2.trans h3
  obtain ⟨v, hvMem, hvZero⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h5)
  refine ⟨v, hvMem, ?_⟩
  simp only [Function.comp_apply, eval_sub, eval_mul, eval_C, eval_X] at hvZero
  rw [eq_div_iff hAs]
  linear_combination hvZero

end

end PuiseuxSplitting

theorem monic_splits_after_ramification_holds : MonicSplitsAfterRamification := fun F hF => PuiseuxSplitting.monic_splits_by_degree _ F hF rfl

theorem approx_roots_by_germs_holds : ApproxRootsByGerms := PuiseuxSplitting.approx_roots_by_germs_proof

theorem puiseux_splitting_holds : PuiseuxSplittingPackage := ⟨puiseux_root_lift_holds, monic_splits_after_ramification_holds, approx_roots_by_germs_holds⟩

end ModularUnlikelyIntersections.P
