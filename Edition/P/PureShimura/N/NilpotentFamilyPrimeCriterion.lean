/- Reading edition
Combines a dense period subspace hypothesis, good-point statements and further auxiliary
inputs to establish the prime criterion for bounded nilpotent families. The proof works
through a weighted power bound.
-/

import P.PureShimura.V.VanishingIdealsAndCoefficientBounds
set_option autoImplicit false
noncomputable section
namespace PureShimura2.Lattice3.SpanProof
open MvPowerSeries PureShimura2.MatrixGroup PureShimura2.ModPFrobenius PureShimura2.AsympMonotone.T
open PureShimura2.MatrixGroup.AuxiliaryBounds hiding X ext

theorem nilpotent_family_criterion_of_inputs (cn : FrameChartExistence) (hbStep : DensePeriodSubspaceIsTop) (hLevel23 : GoodPointStatement) (eg : exists_etale_subgroup_with_invariants) : nilpotent_family_prime_criterion := by
  classical
  intro T m V p G
  obtain ⟨hp, K₀, π, s, logDetDefect, weightedBound⟩ := id G
  obtain ⟨w, u⟩ := weightedBound.exists_adapted_valuation
  have h1 : ∀ f ∈ m.B V ⊥, SmallAtGaussianPlaces m V f → ∀ y, m.CoordinateFamily V y → V.valuation (T.ev y f) < 1 := fun f a n y h => by
    obtain ⟨P, -, l, e⟩ := lieCenter h
    exact translateWitt G a (T.ev y : T.R →+* ℂ) V (ev_mem_of_wittFamily h a) (fun b k => (e b).1 (l k)) fun b k => (u b).2.1 (k _ T.ι w fun g o =>
      ext_iota (T.ρ g).toRingEquiv f ▸ (valuation_comap_lt_one_iff2 w _ _).1 (n _ (u.comap2 o)))
  refine ⟨h1, fun Δ x K le h d => ?_⟩
  have h2 : ∀ f ∈ m.B V ⊥, VanishesAtPoint V Δ x f → SmallAtGaussianPlaces m V f := fun f a v w u =>
    translateWitt G a T.ι w (u.int (m.mem_integral_iff.1 a).2) (fun b => (u b).2.2) fun b k => d b fun η o t r =>
      k _ (T.ev (t • η • x) : T.R →+* ℂ) V fun g o' => vanishesToOrder_act v (le o') η o t r
  refine ⟨h2, fun cp r Δ' hDelta f a f' a' hDelta27 v => ?_⟩
  obtain ⟨I, τ, k⟩ := (hLevel23 T m V p G x).1 h
  have h3 : ∀ f ∈ m.B V ⊥, (∀ y I τ, IsGoodPoint4 m V y I τ → m.CoordinatesIn AlgNumbers y → rescaleRange V (τ f)) → ∀ η ∈ Δ, w.valuation (T.ι (T.ρ η f)) < 1 →
      SmallAtGaussianPlaces m V f := fun f a hDelta27 η o s => by
    have b := ((K η o).1.1 f).2 a
    obtain ⟨A, l, e, fx⟩ := eg T m V p G x I τ k r {T.ρ η f} (fun _ z γ q => by
      rw [Finset.mem_singleton.1 z]
      have o' := mul_mem (le q) o
      obtain ⟨I', τ', k'⟩ := (hLevel23 T m V p G _).1 (((K _ (inv_mem o')).1.2 x).2 h)
      rw [← rho_mul_apply]
      exact (modularAction hbStep G k' (τ.comp (T.ρ (γ * η) : T.R →ₐ[AlgNumbers] T.R)) (fun f => (k.2.2.1 _).trans (ev_rho ..))
        (fun b => (K _ o').2 x I τ k _) f).1 (hDelta27 _ _ _ k' fun i => ev_rho (γ * η) x _ ▸ embed2 r _))
    refine h2 f a fun g o' t r => ?_
    rw [← T.ev_smul_action η]
    exact h1 _ b (fun w' u' => cn T m V K₀ π _ p hp logDetDefect weightedBound cp A l.1 l.2.1 e w w' u u' _
      (m.mem_integral_iff.2 ⟨fx _ (Finset.mem_singleton_self _), (m.mem_integral_iff.1 b).2⟩) s) _ (((K η o).1.2 _).2 (relfinrank_bounds_of_orbit_card K h o' r))
  have := Subgroup.fintypeOfIndexNeZero hDelta
  have b := fun q : Δ ⧸ Δ'.subgroupOf Δ => ((K _ q.out.2).1.1 _).2 (mul_mem a a')
  have := h2 _ (prod_mem fun q (_ : q ∈ Finset.univ) => b q) (fun η o t r => by
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (QuotientGroup.mk ⟨η, o⟩))]
    refine valuation_mul_lt_one_of_lt V ?_ (prod_mem fun q _ => ev_mem_of_wittFamily (relfinrank_bounds_of_orbit_card K h o r) (b q))
    rw [ev_rho, T.stabilizer_proj_eq_of_cond_indep, ← mul_smul _ η]
    exact v _ (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := Δ'.subgroupOf Δ) ⟨η, o⟩))))
      t r) w u
  rw [map_prod] at this
  obtain ⟨q, e⟩ := exists_valuation_lt_one_of_prod w this
  rw [map_mul, map_mul T.ι] at e
  exact (valuation_mul_lt_one11 w e).imp (h3 f a (fun y I τ k r => (hDelta27 y I τ k r).1) _ q.out.2) (h3 f' a' (fun y I τ k r => (hDelta27 y I τ k r).2) _ q.out.2)

end PureShimura2.Lattice3.SpanProof
