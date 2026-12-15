/- Reading edition
P.M58626 · When does a root at t = 0 extend to an analytic root?

Let F be a polynomial whose coefficients are germs at 0 of analytic functions, and let y₀ be a root
of F(0, Y) of multiplicity exactly 1 (`hF`). Then some germ y has y(0) = y₀ and F(y) = 0 (source
lines 22–96). The proof is the analytic implicit function theorem.

· Choose analytic representatives g_j of the coefficients and put G(t, Y) = Σ g_j(t) Yʲ. This is
  analytic at (0, y₀) (34–44), and G(0, Y) is the polynomial p = F(0, Y) (49–54).
· Multiplicity 1 gives p(y₀) = 0 and p′(y₀) ≠ 0 (24–33). The derivative of G in the direction of Y
  at (0, y₀) is multiplication by p′(y₀) (55–63), so it is invertible (15–20, 64–66). This is the
  only place where simplicity is used.
· The implicit function ψ is analytic at 0, has ψ(0) = y₀ and satisfies G(t, ψ(t)) = G(0, y₀) = 0
  for t near 0 (67–79).
· An equality that holds for all t near 0 is an equality of germs, so F(y) = 0 in the ring for the
  germ y of ψ (80–96).

The simple root is needed. For F = Y² − t the root 0 of F(0, Y) = Y² is double, and no analytic y
satisfies y² = t near 0. P.M80464 treats multiple roots by first substituting t ↦ tᵉ.
-/

import Mathlib
import P.AdditionalResults.A.AnalyticGermRingAndPuiseuxSpecs
import P.AdditionalResults.A.AnalyticGermRingStructure

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Filter Topology Polynomial
open scoped ContDiff

namespace ModularUnlikelyIntersections.P.AnalyticGermRing

open ModularUnlikelyIntersections.P

theorem smulRight_isInvertible {c : ℂ} (hc : c ≠ 0) :
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c⁻¹) ?_ ?_ <;>
  · apply ContinuousLinearMap.ext_ring
    simp [hc]

theorem exists_germ_root_of_simple_root (F : Polynomial CoordPolynomial) (hyPos : ℂ) (hF : (F.map ev).rootMultiplicity hyPos = 1) :
    ∃ y : CoordPolynomial, ev y = hyPos ∧ F.IsRoot y := by
  set p := F.map ev with hpDef
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, rootMultiplicity_zero] at hF
    exact absurd hF (by norm_num)
  have hIsRoot : p.IsRoot hyPos := (rootMultiplicity_pos hp0).mp (by omega)
  have hDerivNe : (derivative p).eval hyPos ≠ 0 := fun h => by
    have := (one_lt_rootMultiplicity_iff_isRoot hp0).mpr ⟨hIsRoot, h⟩
    omega
  choose g hg importedConstantH using fun j => (F.coeff j).2
  set d := F.natDegree
  set G : ℂ × ℂ → ℂ := fun v => ∑ j ∈ Finset.range (d + 1), g j v.1 * v.2 ^ j with hGEq2
  have hAnalyticG : AnalyticAt ℂ G (0, hyPos) := by
    have h := Finset.analyticAt_sum (𝕜 := ℂ) (c := ((0 : ℂ), hyPos))
      (f := fun j (v : ℂ × ℂ) => g j v.1 * v.2 ^ j) (Finset.range (d + 1))
      (fun j _ => by
        have hfst : AnalyticAt ℂ (fun v : ℂ × ℂ => v.1) ((0 : ℂ), hyPos) := analyticAt_fst
        exact ((hg j).comp_of_eq hfst rfl).mul (analyticAt_snd.pow j))
    convert h using 1
    funext v
    simp [G, Finset.sum_apply]
  have hCoeffZero : ∀ j, g j 0 = ev (F.coeff j) := fun j => by
    have hEvCoeff : ev (F.coeff j) = Germ.valueRingHom ((F.coeff j : CoordPolynomial) : hG7) := rfl
    rw [hEvCoeff, ← importedConstantH j]
    rfl
  have hGZero : ∀ y, G (0, y) = p.eval y := by
    intro y
    rw [eval_eq_sum_range' (n := d + 1)
      (lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_self _))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_map, hCoeffZero j]
  have hHasFDeriv : HasFDerivAt G (fderiv ℂ G (0, hyPos)) (0, hyPos) := hAnalyticG.differentiableAt.hasFDerivAt
  have hcomp : HasFDerivAt (fun y => G (0, y))
      (fderiv ℂ G (0, hyPos) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) hyPos :=
    hHasFDeriv.comp hyPos (hasFDerivAt_prodMk_right (0 : ℂ) hyPos)
  have hpd : HasFDerivAt (fun y => G (0, y))
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) ((derivative p).eval hyPos)) hyPos := by
    have hGZeroFun : (fun y => G (0, y)) = fun y => p.eval y := funext hGZero
    rw [hGZeroFun]
    exact (p.hasDerivAt hyPos).hasFDerivAt
  have hinv : (fderiv ℂ G (0, hyPos) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    rw [hcomp.unique hpd]
    exact smulRight_isInvertible hDerivNe
  have hc : ContDiffAt ℂ ω G (0, hyPos) := hAnalyticG.contDiffAt
  have hOmegaNe : (ω : WithTop ℕ∞) ≠ 0 := by simp
  set ψ := hc.implicitFunction hOmegaNe hinv
  have hPsiAnalytic : AnalyticAt ℂ ψ 0 := (hc.contDiffAt_implicitFunction hOmegaNe hinv).analyticAt
  have hPsiZero : ψ 0 = hyPos := hc.implicitFunction_apply_self hOmegaNe hinv
  have hGConst : ∀ᶠ x in 𝓝 (0 : ℂ), G (x, ψ x) = G (0, hyPos) :=
    hc.eventually_apply_implicitFunction hOmegaNe hinv
  have hGRoot : G (0, hyPos) = 0 := by rw [hGZero]; exact hIsRoot
  refine ⟨mk ψ hPsiAnalytic, hPsiZero, ?_⟩
  have key : ((fun x => G (x, ψ x) : ℂ → ℂ) : hG7) = 0 := by
    refine Germ.coe_eq.mpr ?_
    filter_upwards [hGConst] with x hx
    rw [hx, hGRoot]
  have hGermEq : ((fun x => G (x, ψ x) : ℂ → ℂ) : hG7) =
      ∑ j ∈ Finset.range (d + 1), ((g j : ℂ → ℂ) : hG7) * ((ψ : ℂ → ℂ) : hG7) ^ j := by
    have h := map_sum (Germ.coeRingHom (𝓝 (0 : ℂ))) (fun j => g j * ψ ^ j) (Finset.range (d + 1))
    simp only [map_mul, map_pow] at h
    refine Eq.trans ?_ h
    show ((fun x => G (x, ψ x) : ℂ → ℂ) : hG7) = (((∑ j ∈ Finset.range (d + 1), g j * ψ ^ j) : ℂ → ℂ) : hG7)
    congr 1
    funext x
    simp [G, Finset.sum_apply]
  show eval (mk ψ hPsiAnalytic) F = 0
  rw [eval_eq_sum_range]
  apply Subtype.ext
  show CoordPolynomial.subtype (∑ j ∈ Finset.range (d + 1), F.coeff j * mk ψ hPsiAnalytic ^ j) = CoordPolynomial.subtype 0
  rw [map_sum, map_zero, ← key, hGermEq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, importedConstantH j]
  rfl

end ModularUnlikelyIntersections.P.AnalyticGermRing

namespace ModularUnlikelyIntersections.P

theorem simple_root_lift_holds : SimpleRootLift := AnalyticGermRing.exists_germ_root_of_simple_root

end ModularUnlikelyIntersections.P
