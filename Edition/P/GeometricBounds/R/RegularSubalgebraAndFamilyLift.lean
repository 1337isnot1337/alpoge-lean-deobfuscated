/- Reading edition
Packages polynomial-growth holomorphic functions on a branched cover into a complex
subalgebra, proves polynomial pullbacks preserve holomorphicity, and assembles a
curve-family extension statement from analytic and algebraic inputs.
-/

import P.GeometricBounds.U.UniformFiltrationDifferentialFormulas
import P.GeometricBounds.P.PlaneFiberEvaluationBijection

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.FiltrationDifferentials
open Genus2 LaurentBasics
open Hyperbolic2 (ComplexVec)

variable {B Y : Type} [TopologicalSpace Y] {n : ℕ}

def polyGrowthSubalgebra (l : RegularFunctionFacts) {U : BranchedDomain Y n} (hU : U.IsFiniteCover) : Subalgebra ℂ (Y → ℂ) where
  carrier := {f | U.IsRegularFunction f}
  mul_mem' hf hg := ((l n Y U hU).2.1 _ _ hf hg).2
  add_mem' hf hg := ((l n Y U hU).2.1 _ _ hf hg).1
  algebraMap_mem' c := (l n Y U hU).2.2.1 _ _ ((l n Y U hU).1 (MvPolynomial.C c)) fun _ _ => MvPolynomial.eval_C c

theorem isHolomorphic_eval_pullback {T : BranchedDomain Y n} {S : Subalgebra ℂ (B → ℂ)} {q : Y → B} {t : Y → ℂ}
    (hS : ∀ f ∈ S, T.IsRegularAlong fun z => f (q z)) (ht : T.IsRegularAlong t) (Q : S[X]) :
    T.IsRegularAlong fun z => Q.eval₂ (pointEvalRingHom S (q z)) (t z) := fun O σ hσ => by
  simp only [eval₂_eq_sum_range, Function.comp_def]
  exact DifferentiableOn.fun_sum fun i _ => (hS _ (Q.coeff i).2 O σ hσ).mul ((ht O σ hσ).pow i)

theorem curve_family_extension_assembly : FamilyRealizationOfFiberBases := by
  intro l e coordForm du tensorPow fb reduceInteger g B _ U C G hg hU hC hc
  have hk : 0 < 2 * g := by omega
  obtain ⟨u, E, Q, N, hu, H⟩ := exists_uniform_period_point_expansion e coordForm du hg (polyGrowthSubalgebra l.hData27 hU)
    (fun x => ⟨(hC x).1, (hC x).2.1, (hC x).2.2.1⟩) hc
  choose φ f a D hDSpec14 ha hE H using H
  have hsum : ∀ x t, ∑ i : Fin (E.natDegree + 1), (E.coeff i).1 x * t ^ (i : ℕ) = E.eval₂ (pointEvalRingHom _ x) t := fun x t => by
    rw [eval₂_eq_sum_range, Finset.sum_range]
    rfl
  obtain ⟨T, hT, hp, hY, hB, hTSpec, hTExtra⟩ := reduceInteger _ _ E.natDegree B U u (fun i => (E.coeff i).1) hk hU hu
    (fun i => (E.coeff i).2) fun x _ => ⟨by
      obtain ⟨t, ht⟩ := hE x
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum x t ▸ ht)
      exact ⟨i, left_ne_zero_of_mul hi⟩, fun t ht => (H x t (hsum x t ▸ ht)).1⟩
  replace H := fun (z : B × ℂ × ℂ) (hz : z ∈ T.Ω) => H z.1 z.2.1 (hsum z.1 z.2.1 ▸ hTSpec z hz)
  have ht : T.IsRegularAlong fun z => z.2.1 := by simpa [hp] using ((l.hData27 2 _ T hT.2.1).1 (MvPolynomial.X 1)).1
  have hQ := isHolomorphic_eval_pullback (S := polyGrowthSubalgebra l.hData27 hU) (fun f hf => hB f hf.1) ht
  let h (i : Fin g) (z : B × ℂ × ℂ) : ℂ :=
    (∑ j, (N i j).eval₂ (pointEvalRingHom _ z.1) z.2.1 * z.2.2 ^ (j : ℕ)) / (Q i).eval₂ (pointEvalRingHom _ z.1) z.2.1
  have hh : ∀ i, T.IsRegularAlong (h i) := fun i O σ hσ =>
    (DifferentiableOn.fun_sum fun j _ => (hQ (N i j) O σ hσ).mul ((hY.1 O σ hσ).pow j)).mul
      ((hQ (Q i) O σ hσ).inv fun ξ hξ => ((H _ (hσ.2.2 ξ hξ).1).2 i).1)
  refine ⟨T, h, hT, hh, fun x hx M hM => ?_⟩
  have hF := ((tensorPow 0 B _ U T Prod.fst hT).2.2 x hx).1
  obtain ⟨w, hw, hbij⟩ := exists_plane_fiber_eval_bijection e.equationData e.latticeData2 (e.coordinates3.1 g _ (hC x).1) hk (hDSpec14 x).1
    (hDSpec14 x).2.1 (hC x).2.2.2 hx (hDSpec14 x).2.2.1 hp hTExtra fun z hz => (H z hz).1
  refine fb g _ (C x) (φ x) (f x) (a x) (D x) M _ _ w h (hC x).1 (hC x).2.2.2 hk (hDSpec14 x).1 (hDSpec14 x).2.1 (ha x) hM hF hbij
    ((l.hData27 1 _ _ hF).2.2.1 _ _ (hT.regular_function_fiber l.slice hx hY) fun z hz => (hw z hz).2.symm)
    fun i => ⟨hT.holomorphic_fiber l.slice hx (hh i), fun z hz => ?_⟩
  obtain rfl : z.1 = x := hz.2
  have hz' : (fiber4 U T Prod.fst z.1).p z 0 = z.2.1 := by simp [fiber4, hp]
  rw [hz', ← ((H z hz.1).2 i).2 (w z) (hw z hz).1, (hw z hz).2]

end ArithmeticCore.MilnorWood2.FiltrationDifferentials
