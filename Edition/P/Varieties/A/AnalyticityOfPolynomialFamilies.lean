/- Reading edition
Proves determinants of analytic matrices are analytic and partial derivatives of analytic
homogeneous polynomial families are jointly analytic, then establishes the analyticity
hypothesis for parametrized polynomial systems.
-/

import P.Varieties.A.AnalyticConstructionHypotheses
import P.Varieties.H.HomogeneousPolynomialDerivatives
import P.Varieties.H.HomogeneousPolynomialDerivativesPart2

set_option autoImplicit false

noncomputable section

open Filter Topology MvPolynomial SmoothHypersurfaces2

namespace ProjectiveVarieties2.OperatorModel
namespace AnalyticityHypothesis

theorem analyticAt_det6 {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [Fintype ι] [DecidableEq ι] {M : B → Matrix ι ι ℂ}
    {x : B} (h : ∀ i j, AnalyticAt ℂ (fun q => M q i j) x) : AnalyticAt ℂ (fun q => (M q).det) x := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun s _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)

theorem analyticAt_eval_pderiv_family {N k d : ℕ} {U : Set (E k)} (o : IsOpen U) {f : E k → ComplexPolynomial N} (h : IsHolomorphicFamily U f)
    (hd : ∀ y ∈ U, (f y).IsHomogeneous d) (q : E N × E k) (m : q.2 ∈ U) (i : Fin N) :
    AnalyticAt ℂ (fun q : E N × E k => eval q.1 (pderiv i (f q.2))) q := by
  refine modelExists2.hAnalytic2 (d := d - 1) (f := fun y => pderiv i (f y)) o (fun α y hy => ?_) (fun y hy => (hd y hy).pderiv) q m
  simp only [coeff_pderiv]
  exact (h _ y hy).mul analyticAt_const

end AnalyticityHypothesis

open AnalyticityHypothesis in
theorem analyticity_hypothesis_holds : analyticityHypothesis := by
  intro σ J J' p U G G' P hc y hy x β
  have o := hc.base.isOpen
  have hHomH : ∀ y ∈ U, ((P y).h β).IsHomogeneous σ.e := fun y hy => ((hc.patch y hy).hom β).1
  have hHomU : ∀ y ∈ U, ((P y).u β).IsHomogeneous σ.e := fun y hy => ((hc.patch y hy).hom β).2.1
  have hHomPsi : ∀ i j, ∀ y ∈ U, ((P y).ψ β i j).IsHomogeneous σ.e := fun i j y hy => (((hc.patch y hy).hom β).2.2 i).2 j
  have hAnalyticH := modelExists2.hAnalytic2 o (hc.holo β).1 hHomH (x, y) hy
  have hAnalyticU := modelExists2.hAnalytic2 o (hc.holo β).2.1 hHomU (x, y) hy
  have hAnalyticPsi := fun i j => modelExists2.hAnalytic2 o ((hc.holo β).2.2 i j) (hHomPsi i j) (x, y) hy
  have hDerivH := analyticAt_eval_pderiv_family o (hc.holo β).1 hHomH (x, y) hy
  have hDerivPsi := fun i j => analyticAt_eval_pderiv_family o ((hc.holo β).2.2 i j) (hHomPsi i j) (x, y) hy
  refine ⟨hAnalyticH, fun a ha => ⟨cellDecomposition.eval_smul_of_isHomogeneous29 (hHomH y hy) a x, ?_⟩, fun h0 => ⟨fun i => ?_, fun w => ?_⟩⟩
  · funext i j
    show eval (a • x) ((P y).ψ β i j) / eval (a • x) ((P y).h β) = eval x ((P y).ψ β i j) / eval x ((P y).h β)
    rw [cellDecomposition.eval_smul_of_isHomogeneous29 (hHomH y hy), cellDecomposition.eval_smul_of_isHomogeneous29 (hHomPsi i j y hy), mul_div_mul_left _ _ (pow_ne_zero _ ha)]
  · exact AnalyticAt.pi fun j => (hAnalyticPsi i j).div hAnalyticH h0
  · have B : ∀ {g : E σ.N' × E p → ℂ}, AnalyticAt ℂ g (x, y) →
        AnalyticAt ℂ (fun q : (E σ.N' × E p) × (Fin σ.r × Fin σ.n → E σ.N') => g q.1) ((x, y), w) := fun h =>
      AnalyticAt.comp (f := Prod.fst) (x := ((x, y), w)) h analyticAt_fst
    have W : ∀ a m, AnalyticAt ℂ (fun q : (E σ.N' × E p) × (Fin σ.r × Fin σ.n → E σ.N') => q.2 a m) ((x, y), w) :=
      fun a m => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin σ.N' => ℂ) m).analyticAt _).comp
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin σ.r × Fin σ.n => E σ.N') a).analyticAt _).comp analyticAt_snd)
    unfold PatchPolynomials.liftValue
    simp only [eval₂_id, map_sub, map_mul]
    refine (B (hAnalyticU.div hAnalyticH h0)).mul (analyticAt_det6 fun a b => ?_)
    simp only [Matrix.of_apply]
    refine Finset.analyticAt_fun_sum _ fun m _ => AnalyticAt.mul ?_ (W a m)
    exact B (((hAnalyticH.mul (hDerivPsi _ _ m)).sub ((hAnalyticPsi _ _).mul (hDerivH m))).div (hAnalyticH.pow 2) (pow_ne_zero 2 h0))

end ProjectiveVarieties2.OperatorModel
