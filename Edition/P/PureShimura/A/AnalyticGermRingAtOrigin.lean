/- Reading edition
Defines the subalgebra of functions analytic at the origin, with directional derivatives
and linear substitutions. It shows the germ-vanishing ideal is prime and packages the
quotient as a local differential domain.
-/

import P.PureShimura.D.DifferentialRingAndWronskianSpecs

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.heightSubmodule.Q
open Matrix Filter Topology
variable {N : ℕ}

def analyticAtOrigin (N : ℕ) : Subalgebra ℂ ((Fin N → ℂ) → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  mul_mem' := AnalyticAt.mul
  add_mem' := AnalyticAt.add
  algebraMap_mem' _ := analyticAt_const
theorem analyticAtOrigin.hAnalytic2 (f : analyticAtOrigin N) : AnalyticAt ℂ f.1 0 := f.2
theorem analyticAtOrigin.logDetDefect (f : analyticAtOrigin N) : ∀ᶠ v in 𝓝 0, DifferentiableAt ℂ f.1 v :=
  (analyticAtOrigin.hAnalytic2 f).eventually_analyticAt.mono fun _ => AnalyticAt.differentiableAt
def partialDeriv2 (a : Fin N) (f : analyticAtOrigin N) : analyticAtOrigin N := ⟨fun v => fderiv ℂ f.1 v (Pi.single a 1),
  ((ContinuousLinearMap.apply ℂ ℂ (Pi.single a 1 : Fin N → ℂ)).analyticAt _).comp (analyticAtOrigin.hAnalytic2 f).fderiv⟩
def ev (v : Fin N → ℂ) : analyticAtOrigin N →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ => ℂ) v).comp (analyticAtOrigin N).val
def integralMatrixAction (T : SquareMatrix N ℂ) : (Fin N → ℂ) →L[ℂ] Fin N → ℂ := LinearMap.toContinuousLinearMap T.mulVecLin
def hbStep (T : SquareMatrix N ℂ) : analyticAtOrigin N →ₐ[ℂ] analyticAtOrigin N where
  toFun f := ⟨fun v => f.1 (integralMatrixAction T v), (analyticAtOrigin.hAnalytic2 f).comp_of_eq ((integralMatrixAction T).analyticAt 0) (map_zero _)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
def germVanishingIdeal2 (N : ℕ) : Ideal (analyticAtOrigin N) := RingHom.ker ((Germ.coeRingHom (𝓝 (0 : Fin N → ℂ))).comp (analyticAtOrigin N).val.toRingHom)
theorem mem_germVanishingIdeal_iff2 {f : analyticAtOrigin N} : f ∈ germVanishingIdeal2 N ↔ ∀ᶠ v in 𝓝 0, f.1 v = 0 := Germ.coe_eq
theorem matrixAction_tendsto_zero (T : SquareMatrix N ℂ) : Tendsto (integralMatrixAction T) (𝓝 0) (𝓝 0) := (integralMatrixAction T).continuous.tendsto' _ _ (map_zero _)
theorem germIdeal_isPrime : (germVanishingIdeal2 N).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 fun h => one_ne_zero (mem_germVanishingIdeal_iff2.1 h).self_of_nhds, fun {f g} h => ?_⟩
  rw [mem_germVanishingIdeal_iff2, mem_germVanishingIdeal_iff2, or_iff_not_imp_left]
  intro n
  obtain ⟨r, hrPos, hr⟩ := Metric.eventually_nhds_iff_ball.1 ((mem_germVanishingIdeal_iff2.1 h).and
    ((analyticAtOrigin.hAnalytic2 f).eventually_analyticAt.and (analyticAtOrigin.hAnalytic2 g).eventually_analyticAt))
  obtain ⟨p, p1, p2⟩ := ((not_eventually.1 n).and_eventually (Metric.ball_mem_nhds _ hrPos)).exists
  exact mem_of_superset (Metric.ball_mem_nhds _ hrPos) (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (fun v a => (hr v a).2.2) (convex_ball _ _).isPreconnected p2 ((((hr p p2).2.1.continuousAt.eventually_ne p1).and
      (Metric.isOpen_ball.mem_nhds p2)).mono fun v a => (mul_eq_zero.1 (hr v a.2).1).resolve_left a.1))

theorem exists_local_germ_model (N : ℕ) : ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (R : PointedDifferentialAlgebra A N) (π : analyticAtOrigin N →ₐ[ℂ] A), IsDomain A ∧ R.Loc ∧
    (∀ f g, π f = π g ↔ ∀ᶠ v in 𝓝 0, f.1 v = g.1 v) ∧ (∀ f, R.ev (π f) = f.1 0 ∧ ∀ a, R.d a (π f) = π (partialDeriv2 a f)) ∧
    ∀ T, ∃ ψ, R.Sub ψ T ∧ ∀ f, ψ (π f) = π (hbStep T f) := by
  obtain ⟨A, _, _, π, hDomain, hPiCond, eq, li⟩ : ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (π : analyticAtOrigin N →ₐ[ℂ] A), IsDomain A ∧
      Function.Surjective π ∧ (∀ f g, π f = π g ↔ ∀ᶠ v in 𝓝 0, f.1 v = g.1 v) ∧ ∀ (B : Type) [CommRing B] [Algebra ℂ B]
        (φ : analyticAtOrigin N →ₐ[ℂ] B), (∀ f, (∀ᶠ v in 𝓝 0, f.1 v = 0) → φ f = 0) → ∃ ψ : A →ₐ[ℂ] B, ∀ f, ψ (π f) = φ f :=
    ⟨analyticAtOrigin N ⧸ germVanishingIdeal2 N, _, _, Ideal.Quotient.mkₐ ℂ _, (Ideal.Quotient.isDomain_iff_prime _).2 germIdeal_isPrime, Ideal.Quotient.mk_surjective,
      fun f g => Ideal.Quotient.eq.trans (mem_germVanishingIdeal_iff2.trans (eventually_congr (.of_forall fun _ => sub_eq_zero))),
      fun B _ _ φ h => ⟨Ideal.Quotient.liftₐ _ φ fun f m => h f (mem_germVanishingIdeal_iff2.1 m), fun _ => rfl⟩⟩
  obtain ⟨ε, hε⟩ := li ℂ (ev 0) fun f h => h.self_of_nhds
  have k : ∀ a, ∃ d : Derivation ℂ A A, ∀ f, d (π f) = π (partialDeriv2 a f) := fun a => by
    obtain ⟨d, hd⟩ : ∃ d : A → A, ∀ f, d (π f) = π (partialDeriv2 a f) := ⟨fun x => π (partialDeriv2 a (hPiCond x).choose), fun f => (eq _ _).2
      ((EventuallyEq.fderiv (𝕜 := ℂ) ((eq _ _).1 (hPiCond (π f)).choose_spec)).mono fun v e => congrArg (· (Pi.single a 1)) e)⟩
    refine ⟨.mk' ⟨⟨d, hPiCond.forall₂.2 fun f g => ?_⟩, fun s => hPiCond.forall.2 fun f => ?_⟩ (hPiCond.forall₂.2 fun f g => ?_), hd⟩
    · rw [← map_add, hd, hd, hd, ← map_add]
      exact (eq _ _).2 (((analyticAtOrigin.logDetDefect f).and (analyticAtOrigin.logDetDefect g)).mono fun v e => congrArg (· (Pi.single a 1)) (fderiv_add e.1 e.2))
    · change d (s • π f) = s • d (π f)
      rw [← map_smul, hd, hd, ← map_smul]
      exact (eq _ _).2 ((analyticAtOrigin.logDetDefect f).mono fun v e => congrArg (· (Pi.single a 1)) (fderiv_const_smul e s))
    · change d (π f * π g) = π f * d (π g) + π g * d (π f)
      rw [← map_mul, hd, hd, hd, ← map_mul, ← map_mul, ← map_add]
      exact (eq _ _).2 (((analyticAtOrigin.logDetDefect f).and (analyticAtOrigin.logDetDefect g)).mono fun v e => congrArg (· (Pi.single a 1)) (fderiv_mul e.1 e.2))
  choose d hd using k
  refine ⟨A, _, _, ⟨d, ε⟩, π, hDomain, hPiCond.forall.2 fun f h => ?_, eq, fun f => ⟨hε f, fun a => hd a f⟩, fun T => ?_⟩
  · have n : f.1 0 ≠ 0 := (hε f).symm.trans_ne h
    refine isUnit_iff_exists_inv.2 ⟨π ⟨_, (analyticAtOrigin.hAnalytic2 f).inv n⟩, ?_⟩
    rw [← map_mul, ← map_one π]
    exact (eq _ _).2 (((analyticAtOrigin.hAnalytic2 f).continuousAt.eventually_ne n).mono fun v e => mul_inv_cancel₀ e)
  obtain ⟨ψ, hψ⟩ := li A (π.comp (hbStep T)) fun f h => ((eq _ 0).2 ((matrixAction_tendsto_zero T).eventually h)).trans (map_zero π)
  replace hψ : ∀ f, ψ (π f) = π (hbStep T f) := hψ
  refine ⟨ψ, hPiCond.forall.2 fun f => ⟨?_, fun a => ?_⟩, hψ⟩
  · change ε _ = ε _
    rw [hψ, hε, hε]
    exact congrArg f.1 (map_zero (integralMatrixAction T))
  · change d a _ = ∑ b, T b a • ψ (d b _)
    simp only [hψ, hd, ← map_smul π, ← map_sum π]
    refine (eq _ _).2 (((matrixAction_tendsto_zero T).eventually (analyticAtOrigin.logDetDefect f)).mono fun v e => ?_)
    refine (congrArg (· (Pi.single a 1)) (e.hasFDerivAt.comp v (integralMatrixAction T).hasFDerivAt).fderiv).trans ?_
    refine Eq.trans ?_ (map_sum (ev v) _ _).symm
    change fderiv ℂ f.1 (integralMatrixAction T v) (T *ᵥ Pi.single a 1) = ∑ b, T b a • fderiv ℂ f.1 (integralMatrixAction T v) (Pi.single b 1)
    simp only [← map_smul, ← map_sum]
    refine congrArg _ (funext fun i => ?_)
    simp [Finset.sum_apply, Pi.single_apply]

end PureShimura2.heightSubmodule.Q
