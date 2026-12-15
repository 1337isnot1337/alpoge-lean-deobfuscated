/- Reading edition
P.M98368 · Which statements on analytic germs are needed to expand the branches of a curve?

The definitions and statements below are numbered by line in the original file.
· `hG7` (16) is the ring of germs at 0 of functions ℂ → ℂ. `CoordPolynomial` (18–30) is its subring
  of germs of analytic functions. `ev f` is the value f(0), and `uniformizer6` is the germ of t.
· `powSubst e` (43–55) is the ring map f(t) ↦ f(tᵉ) for a positive integer e. It keeps f(0) and
  sends t to tᵉ (73–83).
· `toFun2 f` (57) is a chosen function with germ f. It agrees near 0 with an analytic one (61–64).
· `specializeCoefficients F s` (66–67) evaluates the chosen representatives of the coefficients
  of F at s. Away from 0, a germ by itself does not specify a value at s.

Statements about germs, with the module that proves each one:
· `GermRingStructure` (130–134), P.M56658: substitutions compose, a nonzero germ is tᵏ times a
  unit, a unit is the exponential of a germ, and the ring is a domain.
· `SimpleRootLift` (136–138), P.M58626: a simple root of F(0, Y) extends to a germ y with F(y) = 0.
· `PuiseuxRootLift` (140–142), P.M80464: if F(0, Y) ≠ 0, each of its roots extends after some
  substitution t ↦ tᵉ.
· `MonicSplitsAfterRamification` and `ApproxRootsByGerms` (144–153), P.M00771: a monic F splits
  after such a substitution. For F ≠ 0 and small s ≠ 0, every root of F at sᵉ is the value
  at s of one of finitely many representatives divided by the leading coefficient at sᵉ.
· `AnalyticReparametrization` (157–159), P.M60410: given h ≠ 0 and h(0) = y(0) = 0, find
  a positive integer m and a germ ψ with ψ(0) = 0 and h(ψ(s)) = y(sᵐ).
· `GermRatioAsJ` (161–165), P.M36421: if b ≠ 0, then for some e > 0 and each m > 0,
  write a(q^(e·m))/b(q^(e·m)) as j(e′u + φ(q)) for q = exp(2πiu) and large enough Im u.

The remaining definitions state facts on j and on lattices (97–128), and say how finitely many
parametrizations cover an algebraic curve up to finitely many points (169–189).
-/

import Mathlib
import P.AdditionalResults.M.ModularUnlikelyIntersectionsSetup
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.C.CyclicIsogenyPeriodFramework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.P

open Filter Topology UpperHalfPlane Metric ModularForm
open scoped MatrixGroups

noncomputable section

abbrev hG7 : Type := Germ (𝓝 (0 : ℂ)) ℂ

def CoordPolynomial : Subring hG7 where
  carrier := {f | ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ (g : hG7) = f}
  mul_mem' := by
    rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨g * h, hg.mul hh, rfl⟩
  one_mem' := ⟨fun _ => 1, analyticAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨g + h, hg.add hh, rfl⟩
  zero_mem' := ⟨fun _ => 0, analyticAt_const, rfl⟩
  neg_mem' := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨-g, hg.neg, rfl⟩

def CoordPolynomial.const (c : ℂ) : CoordPolynomial := ⟨((fun _ => c : ℂ → ℂ) : hG7), ⟨fun _ => c, analyticAt_const, rfl⟩⟩

def ev : CoordPolynomial →+* ℂ := Germ.valueRingHom.comp CoordPolynomial.subtype

def uniformizer6 : CoordPolynomial := ⟨((fun t => t : ℂ → ℂ) : hG7), ⟨fun t => t, analyticAt_id, rfl⟩⟩

theorem tendsto_pow_nhds_zero (e : ℕ+) : Tendsto (fun t : ℂ => t ^ (e : ℕ)) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun t : ℂ => t ^ (e : ℕ)) (𝓝 0) (𝓝 ((0 : ℂ) ^ (e : ℕ))) :=
    (continuous_pow (e : ℕ)).tendsto 0
  rwa [zero_pow (PNat.ne_zero e)] at h

def germPowSubst (e : ℕ+) : hG7 →+* hG7 where
  toFun f := f.compTendsto (fun t : ℂ => t ^ (e : ℕ)) (tendsto_pow_nhds_zero e)
  map_one' := rfl
  map_mul' f g := Germ.inductionOn₂ f g fun _ _ => rfl
  map_zero' := rfl
  map_add' f g := Germ.inductionOn₂ f g fun _ _ => rfl

def powSubst (e : ℕ+) : CoordPolynomial →+* CoordPolynomial :=
  ((germPowSubst e).comp CoordPolynomial.subtype).codRestrict CoordPolynomial (by
    rintro ⟨_, g, hg, rfl⟩
    refine ⟨g ∘ fun t : ℂ => t ^ (e : ℕ), AnalyticAt.comp_of_eq hg (analyticAt_id.pow _) ?_, ?_⟩
    · simp [PNat.ne_zero e]
    · exact (Germ.coe_compTendsto g (tendsto_pow_nhds_zero e)).symm)

def toFun2 (f : CoordPolynomial) : ℂ → ℂ := Quotient.out (f : hG7)

theorem germ_out_eq (f : CoordPolynomial) : ((toFun2 f : ℂ → ℂ) : hG7) = f := Quotient.out_eq _

theorem exists_analytic_rep (f : CoordPolynomial) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ toFun2 f =ᶠ[𝓝 0] g := by
  obtain ⟨g, hg, hgf⟩ := f.2
  refine ⟨g, hg, Germ.coe_eq.mp ?_⟩
  rw [germ_out_eq, hgf]

def specializeCoefficients (F : Polynomial CoordPolynomial) (s : ℂ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (F.natDegree + 1), Polynomial.C (toFun2 (F.coeff j) s) * Polynomial.X ^ j

theorem exists_eventually_eq (c : ℂ) : ev (CoordPolynomial.const c) = c := rfl

theorem ev_germVar : ev uniformizer6 = 0 := rfl

theorem ev_powSubst (e : ℕ+) (f : CoordPolynomial) : ev (powSubst e f) = ev f := by
  obtain ⟨_, g, hg, rfl⟩ := f
  show (g ∘ fun t : ℂ => t ^ (e : ℕ)) 0 = g 0
  simp [PNat.ne_zero e]

theorem powSubst_germVar (e : ℕ+) : powSubst e uniformizer6 = uniformizer6 ^ (e : ℕ) := by
  apply Subtype.ext
  show ((((fun t : ℂ => t) ∘ fun t : ℂ => t ^ (e : ℕ)) : ℂ → ℂ) : hG7) =
    ((fun t : ℂ => t : ℂ → ℂ) : hG7) ^ (e : ℕ)
  rw [← Germ.coe_pow]
  rfl

theorem arithmeticAction_one_apply {n : ℕ} (z : Fin n → ℂ) : act2 (fun _ => 1) z = z := by
  funext k
  simp [act2, mobius_action]

theorem germVar_ne_zero : uniformizer6 ≠ 0 := by
  intro h
  have h1 : ((fun t : ℂ => t : ℂ → ℂ) : hG7) = ((fun _ => (0 : ℂ) : ℂ → ℂ) : hG7) :=
    congrArg Subtype.val h
  have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t = 0 := nhdsWithin_le_nhds (Germ.coe_eq.mp h1)
  obtain ⟨t, ht, ht'⟩ := (h2.and self_mem_nhdsWithin).exists
  exact ht' (Set.mem_singleton_iff.mpr ht)

def discriminantRatioCuspFunction : ℂ → ℂ := UpperHalfPlane.cuspFunction 1 (fun τ => discriminant τ / E₄ τ ^ 3)

def JInvariantProperties : Prop :=
  (DifferentiableOn ℂ jComplex upperHalf ∧
      DifferentiableOn ℂ (fun z => discriminant (UpperHalfPlane.ofComplex z)) upperHalf) ∧
    (∀ (γ : SL(2, ℤ)) (τ : ℍ), jScaled (γ • τ) = jScaled τ ∧
      discriminant (γ • τ) =
        (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
          ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ 12 * discriminant τ) ∧
    (∀ hyPos : ℝ, 0 < hyPos → ∃ C : ℝ, ∀ τ : ℍ, hyPos ≤ τ.im →
      ‖discriminant τ‖ ≤ C * Real.exp (-2 * Real.pi * τ.im)) ∧
    AnalyticAt ℂ discriminantRatioCuspFunction 0 ∧ discriminantRatioCuspFunction 0 = 0 ∧
    ∃ approxPoint C : ℝ, ∀ z : ℂ, approxPoint ≤ z.im →
      jComplex z * discriminantRatioCuspFunction (hIdem4 z) = 1 ∧ 2 * Real.pi * z.im - C ≤ Real.log ‖jComplex z‖

def hLambdaBounds : Prop := Function.Surjective jScaled

def periodJInvariant (L : PeriodPair) : ℂ := 1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2)

def InvariantsDetermineLattice : Prop :=
  ∀ L L' : PeriodPair, L.g₂ = L'.g₂ → L.g₃ = L'.g₃ → L.lattice = L'.lattice

def LatticeJProperties : Prop :=
  (∀ L : PeriodPair, 0 < (L.ω₂ / L.ω₁).im → periodJInvariant L = jComplex (L.ω₂ / L.ω₁)) ∧
    (∀ (L : PeriodPair) (l : ℂ), CyclicIsogenyBounds.PeriodMethod.ad_cube_zero_real_cast L (CyclicIsogenyBounds.legendreA2Coeff l) = CyclicIsogenyBounds.f l →
      periodJInvariant L = (CyclicIsogenyBounds.legendreCurveAt l).c₄ ^ 3 / (CyclicIsogenyBounds.legendreCurveAt l).Δ) ∧
    ∀ L L' : PeriodPair, periodJInvariant L = periodJInvariant L' →
      ∃ s : ℂ, s ≠ 0 ∧ (L'.lattice : Set ℂ) = (fun z => s * z) '' (L.lattice : Set ℂ)

def JFiberIsOrbit : Prop := ∀ τ τ' : ℍ, jScaled τ = jScaled τ' → ∃ γ : SL(2, ℤ), τ' = γ • τ

def hJCube : Prop := InvariantsDetermineLattice ∧ LatticeJProperties ∧ JFiberIsOrbit

def GermRingStructure : Prop :=
  (∀ (e e' : ℕ+) (f : CoordPolynomial), powSubst e (powSubst e' f) = powSubst (e * e') f) ∧
    (∀ f : CoordPolynomial, f ≠ 0 → ∃ (k : ℕ) (u : CoordPolynomial), IsUnit u ∧ f = uniformizer6 ^ k * u) ∧
    (∀ u : CoordPolynomial, IsUnit u → ∃ g : CoordPolynomial, (u : hG7) = Germ.map Complex.exp (g : hG7)) ∧
    IsDomain CoordPolynomial

def SimpleRootLift : Prop :=
  ∀ (F : Polynomial CoordPolynomial) (hyPos : ℂ), (F.map ev).rootMultiplicity hyPos = 1 →
    ∃ y : CoordPolynomial, ev y = hyPos ∧ F.IsRoot y

def PuiseuxRootLift : Prop :=
  ∀ (F : Polynomial CoordPolynomial) (hyPos : ℂ), F.map ev ≠ 0 → (F.map ev).IsRoot hyPos →
    ∃ (e : ℕ+) (y : CoordPolynomial), ev y = hyPos ∧ (F.map (powSubst e)).IsRoot y

def MonicSplitsAfterRamification : Prop :=
  ∀ F : Polynomial CoordPolynomial, F.Monic →
    ∃ (e : ℕ+) (m : Multiset CoordPolynomial),
      F.map (powSubst e) = (m.map fun a => Polynomial.X - Polynomial.C a).prod

def ApproxRootsByGerms : Prop :=
  ∀ F : Polynomial CoordPolynomial, F ≠ 0 →
    ∃ (e : ℕ+) (m : Multiset CoordPolynomial), ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ w : ℂ,
      (specializeCoefficients F (s ^ (e : ℕ))).IsRoot w →
        ∃ y ∈ m, w = toFun2 y s / toFun2 F.leadingCoeff (s ^ (e : ℕ))

def BinaryPolynomial2 : Prop := PuiseuxRootLift ∧ MonicSplitsAfterRamification ∧ ApproxRootsByGerms

def AnalyticReparametrization : Prop :=
  ∀ h y : CoordPolynomial, h ≠ 0 → ev h = 0 → ev y = 0 →
    ∃ (m : ℕ+) (ψ : CoordPolynomial), ev ψ = 0 ∧ (fun s => toFun2 h (toFun2 ψ s)) =ᶠ[𝓝 0] toFun2 (powSubst m y)

def GermRatioAsJ : Prop :=
  ∀ a b : CoordPolynomial, b ≠ 0 → ∃ e : ℕ+, ∀ m : ℕ+, ∃ (e' : ℕ) (φ : CoordPolynomial),
    (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ approxPoint : ℝ, ∀ u : ℂ, approxPoint ≤ u.im →
      toFun2 a (hIdem4 u ^ ((e * m : ℕ+) : ℕ)) / toFun2 b (hIdem4 u ^ ((e * m : ℕ+) : ℕ)) =
        jComplex ((e' : ℂ) * u + toFun2 φ (hIdem4 u))

def hErrorNonneg2 : Prop := AnalyticReparametrization ∧ GermRatioAsJ

def PuncturedNeighborhoodParametrization : Prop :=
  ∀ (n : ℕ) (V : AlgebraicCurveData n) (i : Fin n), i ∈ V.S → ∀ z0 ∈ upperHalf,
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ 𝓑 : Set (UpperHalfPlaneParametrization n), 𝓑.Finite ∧ (∀ β ∈ 𝓑, Over β V) ∧
      (∀ z : Fin n → ℂ, (∀ k, z k ∈ upperHalf) → jMap z ∈ V.V → 0 < ‖z i - z0‖ → ‖z i - z0‖ < ρ →
        ∃ β ∈ 𝓑, ∃ u ∈ R, ∃ γ : Fin n → SL(2, ℤ), γ i = 1 ∧ z = act2 γ (β.β u)) ∧
      ∀ β ∈ 𝓑, ∀ w : ℂ, 0 < ‖w - z0‖ → ‖w - z0‖ < ρ → ∃ u ∈ upperHalf, β.β u i = w

def CuspParametrization : Prop :=
  ∀ (n : ℕ) (V : AlgebraicCurveData n) (i : Fin n), i ∈ V.S →
    ∃ Y : ℝ, ∃ 𝓑 : Set (UpperHalfPlaneParametrization n), 𝓑.Finite ∧ (∀ β ∈ 𝓑, Over β V ∧ 0 < β.e i) ∧
      (∀ z : Fin n → ℂ, (∀ k, z k ∈ upperHalf) → jMap z ∈ V.V → Y < (z i).im →
        ∃ β ∈ 𝓑, ∃ u ∈ R, ∃ γ : Fin n → SL(2, ℤ),
          γ i ∈ Subgroup.zpowers ModularGroup.T ∧ z = act2 γ (β.β u)) ∧
      ∀ β ∈ 𝓑, ∀ w : ℂ, Y < w.im → ∃ u ∈ upperHalf, β.β u i = w

def hProductNonneg2 : Prop := PuncturedNeighborhoodParametrization ∧ CuspParametrization

def hFirstProduct2 : Prop :=
  ∀ (n : ℕ) (V : AlgebraicCurveData n), V.S.Nonempty →
    ∃ 𝓑 : Set (UpperHalfPlaneParametrization n), 𝓑.Finite ∧ (∀ β ∈ 𝓑, Over β V) ∧
      ∃ vector_field_vanishes_of_kernel : Set (Fin n → ℂ), vector_field_vanishes_of_kernel.Finite ∧ V.V ⊆ vector_field_vanishes_of_kernel ∪ ⋃ β ∈ 𝓑, jMap '' (β.β '' R)

def PuiseuxToolkit : Prop := GermRingStructure ∧ SimpleRootLift ∧ BinaryPolynomial2 ∧ hErrorNonneg2 ∧ hProductNonneg2 ∧ hFirstProduct2

def ToolkitFromJFacts : Prop := JInvariantProperties → hLambdaBounds → hJCube → PuiseuxToolkit

end

end ModularUnlikelyIntersections.P
