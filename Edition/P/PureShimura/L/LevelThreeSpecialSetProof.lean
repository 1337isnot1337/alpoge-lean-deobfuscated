/- Reading edition
Proves the level three special set specification by building an sl2 frame at a domain
point and combining it with the established domain and frame properties.
-/

import P.PureShimura.C.CayleyChartComplexProjectors

set_option autoImplicit false
noncomputable section
namespace PureShimura2.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {D : Datum2} {y b : Vec2 D.n ℝ} {w : Vec2 D.n ℂ}

theorem level_three_special_set_spec_holds : N.LevelThreeSpecialSetSpec := fun D y h H m => by
  have p := mem_periods_of_mem_domain h
  obtain ⟨c⟩ := nonempty_of_posDef_selfAdjoint (hodgeMetric_posDef2 p) (((mem_pp_iff_anti_fixed p).1 m).sym p)
  obtain ⟨t, t1, o, k⟩ := spec p ((mem_pp_iff_anti_fixed p).1 m) c
  let σ : Fin t.card ≃ t := Fin.revPerm.trans (t.orderIsoOfFin rfl).toEquiv
  have o' : Package D.L y fun i => c.E (σ i) *ᵥ y := ⟨fun i j => ⟨(o.stabilizer_proj_eq_of_cond_indep _ _).1, fun d => (o.stabilizer_proj_eq_of_cond_indep _ _).2 (σ.injective.ne d)⟩, fun i => by
    rw [σ.sum_comp fun a => c.E a *ᵥ y + twistMatrix D.L y *ᵥ c.E a *ᵥ y]; exact o.combined_hypotheses _, fun i => o.sl2 _⟩
  exact ⟨_, _, fun i => σ i, fun i j d => (t.orderIsoOfFin rfl).strictMono (Fin.rev_lt_rev.2 d), fun i => t1 _ (σ i).2,
    ⟨o'.stabilizer_proj_eq_of_cond_indep, o'.combined_hypotheses, o'.sl2, o'.empty2 p⟩, k.trans ((σ.sum_comp _).symm.trans (sum_congr rfl fun i _ => by
      rw [realPeriodCoords, smul_smul, mul_comm]; rfl))⟩


end PureShimura2.L
