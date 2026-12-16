/- Reading edition
P.M94574 · Why can the weights be written as one quadratic form plus real parts?

Let a local theta system on a full lattice Λ in ℂᵍ be given, with compatible weights φ as in
P.M09232. The theorem `IsLocalThetaSystem.flat` (source lines 163–196) changes the weights so that
for one Hermitian matrix H, every pair (W, q) and every x in W
  φ(z) = (π/2) H(z, z) + Re f(z)  near x, with f holomorphic.
The changed weights are still compatible with the system.

1. Differences of weights (lines 39–77). Let l be in Λ, with z₀ in W and z₀ + l in W'. Then
   q'(z + l) = c(z) q(z), where c is holomorphic without zeros, and φ'(z + l) − φ(z) = log |c(z)|.
   Near z₀ this is the real part of log(c(z)/c(z₀)) + log |c(z₀)|.

2. Balls of one size (lines 166–185). Some δ > 0 has the property that every ball of radius δ lies
   in one of the sets W. This is a Lebesgue number on a compact ball, moved by Λ. Put r = δ/20.
   For each x the weight on the ball of radius 10 r around x is extended to a continuous function
   Ψₓ on ℂᵍ.

3. The correction u (lines 90–111). Let M be averaging with a mollifier of radius r, and let
   G(x) = (M Ψₓ)(x) − Ψₓ(x). By step 1 and the mean value property of P.M17357, the same number
   comes from any other Ψ_y with x in the ball of radius 8 r around y. The loss of 2 r is the
   radius needed there. So G is continuous and invariant under Λ, and P.M11324 gives a continuous
   Λ-invariant u and a constant m with M u = u + m − G. For Pₓ = Ψₓ + u this means
     M Pₓ = Pₓ + m  on the ball of radius 8 r around x.

4. Smoothness (lines 112–114). M Pₓ is smooth, so Pₓ is smooth on that ball.

5. A constant Levi form (lines 115–146). By step 1 the Levi form of Pₓ at a point does not depend
   on x, and it is invariant under Λ. Averaging commutes with the Levi form, and the constant m has
   Levi form 0. So for fixed v and w the Levi form is an invariant continuous function that M
   leaves unchanged. By P.M11324 it is constant. Call the constant form B.

6. The matrix H (lines 147–158). P.M17357 gives a Hermitian H such that −(π/2) H(z, z) has Levi
   form −B. Then Pₓ(z) − (π/2) H(z, z) has Levi form 0, so it is locally a real part.

Finally u is added to every weight φ. The compatibility remains because u is invariant (lines
186–189), and step 1 carries the formula from the chosen balls to every pair (lines 190–196).
P.M80173 uses the functions f to build a global theta function.
-/

import P.AdditionalResults.R.RealPartsOfHolomorphicFunctions
import P.AdditionalResults.T.ThetaGrowthAndHermitianPositivity

namespace ThetaArithmetic.T

open CategoryTheory AlgebraicGeometry Matrix AbelianVarietyArithmetic Transcendence.K Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : ComplexSubfield} {e : AlgNumbers →+* ℂ} {B : AbelianVariety3 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ Hypotheses.CoordinateFamily B (e.comp (algebraMap M AlgNumbers))} {σ : RingAut ℂ}
namespace HermitianWeightNormalization

open Metric

theorem IsLocallyRealPartHolomorphic.congr {f f' : (Fin g → ℂ) → ℝ} {x} (h : IsLocallyRealPartHolomorphic f x) (k : ∀ᶠ y in 𝓝 x, f' y = f y) :
    IsLocallyRealPartHolomorphic f' x := h.imp fun _ h => (h.and k).mono fun _ a => ⟨a.1.1, a.2.trans a.1.2⟩

theorem IsLocallyRealPartHolomorphic.add {f f' : (Fin g → ℂ) → ℝ} {x} (h : IsLocallyRealPartHolomorphic f x) (k : IsLocallyRealPartHolomorphic f' x) :
    IsLocallyRealPartHolomorphic (fun y => f y + f' y) x := by
  obtain ⟨F, h⟩ := h
  obtain ⟨G, k⟩ := k
  exact ⟨F + G, (h.and k).mono fun _ a => ⟨a.1.1.add a.2.1, by simp [a.1.2, a.2.2]⟩⟩

theorem isBounded3 (k : IsFullLattice2 Λ) : ∃ D : ℝ, ∀ x, ∃ l ∈ Λ, ‖x - l‖ ≤ D := by
  let L := AddSubgroup.toIntSubmodule Λ
  have : DiscreteTopology L := k.1
  have : IsZLattice ℝ L := ⟨k.2⟩
  obtain ⟨D, hD⟩ := (IsZLattice.isCompact_range_of_periodic L (infDist · (Λ : Set (Fin g → ℂ)))
    (continuous_infDist_pt _) fun z w hw => by
      have := infDist_image (Isometry.of_dist_eq fun a b => dist_add_right a b w) (x := z)
        (t := (Λ : Set (Fin g → ℂ)))
      rwa [show (fun a => a + w) '' (Λ : Set (Fin g → ℂ)) = Λ from Set.ext fun y =>
        ⟨fun ⟨a, ha, e⟩ => e ▸ add_mem ha hw, fun hy => ⟨y - w, sub_mem hy hw, sub_add_cancel _ _⟩⟩]
        at this).bddAbove
  refine ⟨D + 1, fun x => ?_⟩
  obtain ⟨l, l1, routing_lower_bound⟩ := (infDist_lt_iff ⟨0, Λ.zero_mem⟩).1 ((hD ⟨x, rfl⟩).trans_lt (lt_add_one D))
  exact ⟨l, l1, (dist_eq_norm x l ▸ routing_lower_bound).le⟩

theorem trans {φ} (h : IsLocalThetaSystem Λ R) (m : IsCompatibleThetaWeight Λ R φ) {W q W' q' l z} (a : R W q) (a' : R W' q')
    (hl : l ∈ Λ) (hz : z ∈ W) (hz' : z + l ∈ W') :
    IsLocallyRealPartHolomorphic (fun y => φ W' q' (y + l) - φ W q y) z := by
  have b := h.remaining_condition l hl _ _ a'
  obtain ⟨c, c1, c2⟩ := h.rel _ _ _ _ a b
  obtain ⟨d, d1, d2⟩ := h.rel _ _ _ _ b a
  rw [Set.inter_comm] at d1 d2
  have o := (h.holomorphic _ _ a).1.inter (h.holomorphic _ _ b).1
  have k : ∀ y ∈ W ∩ (· + l) ⁻¹' W', c y ≠ 0 ∧ φ W' q' (y + l) - φ W q y = Real.log ‖c y‖ :=
    fun y hy => by
      have n := o.mem_nhds hy
      have fr := ((h.holomorphic _ _ a).2.2 y hy.1).and_eventually n
      have t1 := (c1.continuousOn.continuousAt n).tendsto
      have e1 : d y * c y = 1 := tendsto_nhds_unique_of_frequently_eq
        ((d1.continuousOn.continuousAt n).tendsto.mul t1) tendsto_const_nhds (fr.mono fun x hx => by
          have := d2 x hx.2
          rw [c2 x hx.2, smul_smul] at this
          exact smul_left_injective ℂ hx.1 (this.symm.trans (one_smul _ _).symm))
      have c0 := right_ne_zero_of_mul_eq_one e1
      have e2 : Real.exp (φ W q y) * ‖c y‖ = Real.exp (φ W' q' (y + l)) :=
        tendsto_nhds_unique_of_frequently_eq
          (((m.cont _ _ a).continuousAt ((h.holomorphic _ _ a).1.mem_nhds hy.1)).tendsto.rexp.mul t1.norm)
          (ContinuousAt.comp (f := (· + l)) ((m.cont _ _ a').continuousAt
            ((h.holomorphic _ _ a').1.mem_nhds hy.2)) (by fun_prop)).tendsto.rexp (fr.mono fun x hx => by
            have := m.rel _ _ _ _ a a' l hl x hx.2.1 hx.2.2
            rw [c2 x hx.2, norm_smul, ← mul_assoc] at this
            exact mul_right_cancel₀ (norm_ne_zero_iff.2 hx.1) this)
      have := congrArg Real.log e2
      rw [Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.2 c0), Real.log_exp, Real.log_exp] at this
      exact ⟨c0, by linarith⟩
  have n := o.mem_nhds ⟨hz, hz'⟩
  have c0 := (k z ⟨hz, hz'⟩).1
  refine ⟨fun y => Complex.log (c y / c z) + Real.log ‖c z‖, ?_⟩
  filter_upwards [n, ((c1.continuousOn.continuousAt n).div_const (c z)).eventually
    (Complex.isOpen_slitPlane.mem_nhds (by simp [c0]))]
    with y hy hs
  refine ⟨(((c1.differentiableAt (o.mem_nhds hy)).mul_const (c z)⁻¹).clog hs).add_const _, ?_⟩
  rw [(k y hy).2, Complex.add_re, Complex.log_re, Complex.ofReal_re, norm_div,
    Real.log_div (norm_ne_zero_iff.2 (k y hy).1) (norm_ne_zero_iff.2 c0), sub_add_cancel]

theorem exists_periodic_and_hermitianForm_locallyRealPartHolomorphic {r D : ℝ} (hr : 0 < r) (hD : ∀ x, ∃ l ∈ Λ, ‖x - l‖ ≤ D)
    (Ψ : (Fin g → ℂ) → (Fin g → ℂ) → ℝ) (hc : ∀ x, Continuous (Ψ x))
    (rel : ∀ x x', ∀ l ∈ Λ, ∀ y ∈ ball x (10 * r), y + l ∈ ball x' (10 * r) →
      IsLocallyRealPartHolomorphic (fun z => Ψ x' (z + l) - Ψ x z) y) :
    ∃ (u : (Fin g → ℂ) → ℝ) (H : Matrix (Fin g) (Fin g) ℂ), Continuous u ∧
      (∀ l ∈ Λ, ∀ x, u (x + l) = u x) ∧ H.IsHermitian ∧
      ∀ x, IsLocallyRealPartHolomorphic (fun y => Ψ x y + u y + -(Real.pi / 2 * (hermitianForm H y y).re)) x := by
  obtain ⟨ρ, h⟩ := exists_mollifier (g := g) hr
  obtain ⟨s1, s2⟩ := h.solve hD
  have nb : ∀ (x : Fin g → ℂ) {a : ℝ}, 0 < a → ∀ᶠ y in 𝓝 x, y ∈ ball x (a * r) := fun x _ ha =>
    ball_mem_nhds x (mul_pos ha hr)
  let G := fun x => mollify ρ (Ψ x) x - Ψ x x
  have g1 : ∀ x, ∀ l ∈ Λ, ∀ y ∈ ball x (8 * r), G (y + l) = mollify ρ (Ψ x) y - Ψ x y :=
    fun x l hl y hy => by
      have e1 := h.mollify_eq_self_of_locallyRealPart (x := y) hr fun z hz => rel x (y + l) l hl z
        (ball_subset_ball' (by linarith [mem_ball.1 hy]) hz)
        (by rw [mem_ball, dist_add_right]; linarith [mem_ball.1 hz])
      have e2 := h.add (f := fun z => Ψ (y + l) (z + l) - Ψ x z) (by have := hc; fun_prop) (hc x) y
      have hPrincipalEq : mollify ρ (Ψ (y + l)) (y + l) = _ := (h.congr fun t _ => by
        rw [sub_add_cancel, sub_add_eq_add_sub]).trans e2
      simp only [G]
      linarith
  obtain ⟨u, m, u1, huMem14, hContBound⟩ := s1 G (continuous_iff_continuousAt.2 fun x =>
    ((h.contDiff_mollify (hc x)).continuous.sub (hc x)).continuousAt.congr ((nb x (a := 8) (by norm_num)).mono
      fun y hy => by simpa using (g1 x 0 Λ.zero_mem y hy).symm))
    fun l hl x => g1 x l hl x (mem_ball_self (by positivity))
  let P := fun x y => Ψ x y + u y
  have pc : ∀ x, Continuous (P x) := fun x => (hc x).add u1
  have p1 : ∀ x, ∀ y ∈ ball x (8 * r), mollify ρ (P x) y = P x y + m := fun x y hy => by
    have := g1 x 0 Λ.zero_mem y hy
    rw [add_zero] at this
    rw [h.add (hc x) u1, hContBound, this]
    ring
  have p2 : ∀ x, ∀ y ∈ ball x (8 * r), ContDiffAt ℝ (⊤ : ℕ∞) (P x) y := fun x y hy =>
    ((h.contDiff_mollify (pc x)).sub (contDiff_const (c := m))).contDiffAt.congr_of_eventuallyEq
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hy) fun z hz => eq_sub_of_add_eq (p1 x z hz).symm)
  have l1 : ∀ v w x, ∀ l ∈ Λ, ∀ y ∈ ball x (8 * r),
      level2 (P (y + l)) (y + l) v w = level2 (P x) y v w := fun v w x l hl y hy => by
    have a := rel x (y + l) l hl y (ball_subset_ball (by linarith) hy) (mem_ball_self (by positivity))
    rw [leviForm_translate_congr (f' := fun z => P x z + (Ψ (y + l) (z + l) - Ψ x z)) (.of_forall fun z => by
      simp only [P, huMem14 l hl]; ring), leviForm_add (p2 x y hy) a.smooth, a.level2, add_zero]
  have routing_lower_bound : ∀ v w x, level2 (P x) x v w = level2 (P 0) 0 v w := fun v w => by
    choose Q hHomogeneous15 hUnitNe2 hSymm17 using fun x => extend_local_condition le_rfl (by positivity : 0 < 4 * r) (by linarith) (p2 x)
    have hLocalEq : ∀ x, ∀ y ∈ ball x (4 * r), level2 (P y) y v w = level2 (Q x) y v w := fun x y hy => by
      have a := l1 v w x 0 Λ.zero_mem y (ball_subset_ball (by linarith) hy)
      have b := leviForm_translate_congr (f := P x) (f' := Q x) (x := y) (l := 0)
        (Filter.mem_of_superset (isOpen_ball.mem_nhds hy) fun z hz => by simpa using (hSymm17 x z hz).symm) v w
      rw [add_zero] at a b
      exact a.trans b
    refine s2 (fun x => level2 (P x) x v w) (continuous_iff_continuousAt.2 fun x =>
      (continuous_leviForm (hHomogeneous15 x) v w).continuousAt.congr ((nb x (by norm_num)).mono
        fun y hy => (hLocalEq x y hy).symm)) (fun l hl x => l1 v w x l hl x (mem_ball_self (by positivity)))
      fun x => ?_
    have a : IsLocallyRealPartHolomorphic (fun _ => m) x := ⟨fun _ => m, .of_forall fun _ => ⟨differentiableAt_const _, rfl⟩⟩
    have b := leviForm_translate_congr (f := mollify ρ (Q x)) (f' := fun z => P x z + m) (x := x) (l := 0)
      ((nb x one_pos).mono fun z hz => by
        rw [add_zero, ← p1 x z (ball_subset_ball (by linarith) hz)]
        refine h.congr fun t ht => hSymm17 x _ ?_
        have := dist_triangle (z - t) z x
        rw [dist_eq_norm (z - t) z, sub_sub_cancel_left, norm_neg] at this
        rw [mem_ball] at hz ⊢
        linarith) v w
    rw [add_zero, h.leviForm_mollify_comm (hHomogeneous15 x) (hUnitNe2 x), leviForm_add (p2 x x (mem_ball_self (by positivity))) a.smooth,
      a.level2, add_zero] at b
    rw [← b]
    refine h.congr fun t ht => hLocalEq x _ ?_
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    linarith
  have p0 := p2 0 0 (mem_ball_self (by positivity))
  let J : (Fin g → ℂ) →L[ℝ] (Fin g → ℂ) := Complex.I • ContinuousLinearMap.id ℝ _
  let B := fderiv ℝ (fderiv ℝ (P 0)) 0
  obtain ⟨H, h1, h2, h3⟩ := normalize_to_quadric (B + B.bilinearComp J J)
    (fun v w => by simp [B, J, symm p0 v, symm p0 (Complex.I • v)])
    fun v w => by simp [J, smul_smul, add_comm]
  refine ⟨u, H, u1, huMem14, h1, fun x => isLocallyRealPart_of_leviForm_eq_zero (by positivity : 0 < 8 * r)
    (fun y hy => (p2 x y hy).add h2.contDiffAt) fun y hy v w => ?_⟩
  have a := l1 v w x 0 Λ.zero_mem y hy
  rw [add_zero, routing_lower_bound] at a
  rw [leviForm_add (p2 x y hy) h2.contDiffAt, ← a, h3, level2, secondDeriv_eq_fderiv_fderiv p0, secondDeriv_eq_fderiv_fderiv p0]
  simp [B, J]

end HermitianWeightNormalization

open HermitianWeightNormalization Metric in
theorem IsLocalThetaSystem.flat (h : IsLocalThetaSystem Λ R) (k : IsFullLattice2 Λ) : ∃ (φ : _) (H : Matrix (Fin g) (Fin g) ℂ),
    IsCompatibleThetaWeight Λ R φ ∧ H.IsHermitian ∧ ∀ W q, R W q → ∀ x ∈ W, ∃ f : (Fin g → ℂ) → ℂ, ∀ᶠ z in 𝓝 x,
      DifferentiableAt ℂ f z ∧ φ W q z = Real.pi / 2 * (hermitianForm H z z).re + (f z).re := by
  obtain ⟨φ, m⟩ := h.exists_compatible_weight k
  obtain ⟨D, hD⟩ := isBounded3 k
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ > 0, ∀ x, ∃ W q, R W q ∧ ball x δ ⊆ W := by
    choose W q a b using h.ex
    obtain ⟨δ, δ0, hδ⟩ := lebesgue_number_lemma_of_metric (isCompact_closedBall 0 D)
      (fun x => (h.holomorphic _ _ (b x)).1) fun x _ => Set.mem_iUnion.2 ⟨x, a x⟩
    refine ⟨δ, δ0, fun x => ?_⟩
    obtain ⟨l, l1, routing_lower_bound⟩ := hD x
    obtain ⟨i, hi⟩ := hδ _ (mem_closedBall_zero_iff.2 routing_lower_bound)
    exact ⟨_, _, h.remaining_condition _ (neg_mem l1) _ _ (b i), fun y hy => hi (by
      rwa [mem_ball, sub_eq_add_neg, dist_add_right])⟩
  choose W q a b using hδ
  have lt : 10 * (δ / 20) < δ := by linarith
  choose Ψ p1 _ hStep16 using fun x => exists_compactSupport_extension_of_continuousOn (by positivity) lt ((m.cont _ _ (a x)).mono (b x))
  have b' := fun x => (ball_subset_ball lt.le).trans (b x)
  obtain ⟨u, H, u1, huMem14, h1, h2⟩ := exists_periodic_and_hermitianForm_locallyRealPartHolomorphic (r := δ / 20) (by positivity) hD Ψ p1 fun x x' l hl y hy hy' => by
    refine (trans h m (a x) (a x') hl (b' x hy) (b' x' hy')).congr ?_
    filter_upwards [isOpen_ball.mem_nhds hy, (continuous_add_const l).continuousAt.eventually
      (isOpen_ball.mem_nhds hy')] with z c d
    rw [hStep16 _ _ c, hStep16 _ _ d]
  refine ⟨fun W q z => φ W q z + u z, H, ⟨fun W q c => (m.cont W q c).add u1.continuousOn,
    fun W q W' q' c c' l hl z hz hz' => ?_⟩, h1, fun W' q' c x hx => ?_⟩
  · rw [huMem14 l hl, Real.exp_add, Real.exp_add, mul_right_comm, m.rel _ _ _ _ c c' l hl z hz hz',
      mul_right_comm]
  · obtain ⟨f, hf⟩ := (h2 x).add (trans h m (a x) c Λ.zero_mem (b x (mem_ball_self δ0))
      (by rwa [add_zero]))
    refine ⟨f, ?_⟩
    filter_upwards [hf, ball_mem_nhds x (by positivity : 0 < 10 * (δ / 20))] with z c d
    refine ⟨c.1, ?_⟩
    rw [← c.2, hStep16 _ _ d, add_zero]
    ring

end ThetaArithmetic.T
