/- Reading edition
P.M98368 · Which statements on analytic germs are needed to expand the branches of a curve?

The definitions and statements below are numbered by line in the original file.
· `ComplexGerm` (16) is the ring of germs at 0 of functions ℂ → ℂ. `analyticGerms` (18–30) is its subring
  of germs of analytic functions. `ev f` is the value f(0), and `germVar` is the germ of t.
· `powSubst e` (43–55) is the ring map f(t) ↦ f(tᵉ) for a positive integer e. It keeps f(0) and
  sends t to tᵉ (73–83).
· `germRepresentative f` (57) is a chosen function with germ f. It agrees near 0 with an analytic one (61–64).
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

abbrev ComplexGerm : Type := Germ (𝓝 (0 : ℂ)) ℂ

def analyticGerms : Subring ComplexGerm where
  carrier := {f | ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ (g : ComplexGerm) = f}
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

def analyticGerms.const (c : ℂ) : analyticGerms := ⟨((fun _ => c : ℂ → ℂ) : ComplexGerm), ⟨fun _ => c, analyticAt_const, rfl⟩⟩

def ev : analyticGerms →+* ℂ := Germ.valueRingHom.comp analyticGerms.subtype

def germVar : analyticGerms := ⟨((fun t => t : ℂ → ℂ) : ComplexGerm), ⟨fun t => t, analyticAt_id, rfl⟩⟩

theorem tendsto_pow_nhds_zero (e : ℕ+) : Tendsto (fun t : ℂ => t ^ (e : ℕ)) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun t : ℂ => t ^ (e : ℕ)) (𝓝 0) (𝓝 ((0 : ℂ) ^ (e : ℕ))) :=
    (continuous_pow (e : ℕ)).tendsto 0
  rwa [zero_pow (PNat.ne_zero e)] at h

def germPowSubst (e : ℕ+) : ComplexGerm →+* ComplexGerm where
  toFun f := f.compTendsto (fun t : ℂ => t ^ (e : ℕ)) (tendsto_pow_nhds_zero e)
  map_one' := rfl
  map_mul' f g := Germ.inductionOn₂ f g fun _ _ => rfl
  map_zero' := rfl
  map_add' f g := Germ.inductionOn₂ f g fun _ _ => rfl

def powSubst (e : ℕ+) : analyticGerms →+* analyticGerms :=
  ((germPowSubst e).comp analyticGerms.subtype).codRestrict analyticGerms (by
    rintro ⟨_, g, hg, rfl⟩
    refine ⟨g ∘ fun t : ℂ => t ^ (e : ℕ), AnalyticAt.comp_of_eq hg (analyticAt_id.pow _) ?_, ?_⟩
    · simp [PNat.ne_zero e]
    · exact (Germ.coe_compTendsto g (tendsto_pow_nhds_zero e)).symm)

def germRepresentative (f : analyticGerms) : ℂ → ℂ := Quotient.out (f : ComplexGerm)

theorem germ_out_eq (f : analyticGerms) : ((germRepresentative f : ℂ → ℂ) : ComplexGerm) = f := Quotient.out_eq _

theorem exists_analytic_rep (f : analyticGerms) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ germRepresentative f =ᶠ[𝓝 0] g := by
  obtain ⟨g, hg, hgf⟩ := f.2
  refine ⟨g, hg, Germ.coe_eq.mp ?_⟩
  rw [germ_out_eq, hgf]

def specializeCoefficients (F : Polynomial analyticGerms) (s : ℂ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (F.natDegree + 1), Polynomial.C (germRepresentative (F.coeff j) s) * Polynomial.X ^ j

theorem ev_const (c : ℂ) : ev (analyticGerms.const c) = c := rfl

theorem ev_germVar : ev germVar = 0 := rfl

theorem ev_powSubst (e : ℕ+) (f : analyticGerms) : ev (powSubst e f) = ev f := by
  obtain ⟨_, g, hg, rfl⟩ := f
  show (g ∘ fun t : ℂ => t ^ (e : ℕ)) 0 = g 0
  simp [PNat.ne_zero e]

theorem powSubst_germVar (e : ℕ+) : powSubst e germVar = germVar ^ (e : ℕ) := by
  apply Subtype.ext
  show ((((fun t : ℂ => t) ∘ fun t : ℂ => t ^ (e : ℕ)) : ℂ → ℂ) : ComplexGerm) =
    ((fun t : ℂ => t : ℂ → ℂ) : ComplexGerm) ^ (e : ℕ)
  rw [← Germ.coe_pow]
  rfl

theorem arithmeticAction_one_apply {n : ℕ} (z : Fin n → ℂ) : act2 (fun _ => 1) z = z := by
  funext k
  simp [act2, mobius_action]

theorem germVar_ne_zero : germVar ≠ 0 := by
  intro h
  have h1 : ((fun t : ℂ => t : ℂ → ℂ) : ComplexGerm) = ((fun _ => (0 : ℂ) : ℂ → ℂ) : ComplexGerm) :=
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
    (∀ minIm : ℝ, 0 < minIm → ∃ C : ℝ, ∀ τ : ℍ, minIm ≤ τ.im →
      ‖discriminant τ‖ ≤ C * Real.exp (-2 * Real.pi * τ.im)) ∧
    AnalyticAt ℂ discriminantRatioCuspFunction 0 ∧ discriminantRatioCuspFunction 0 = 0 ∧
    ∃ minHeight C : ℝ, ∀ z : ℂ, minHeight ≤ z.im →
      jComplex z * discriminantRatioCuspFunction (expTwoPiI z) = 1 ∧ 2 * Real.pi * z.im - C ≤ Real.log ‖jComplex z‖

def JSurjective : Prop := Function.Surjective jScaled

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

def LatticeAndJFiberProperties : Prop := InvariantsDetermineLattice ∧ LatticeJProperties ∧ JFiberIsOrbit

def GermRingStructure : Prop :=
  (∀ (e e' : ℕ+) (f : analyticGerms), powSubst e (powSubst e' f) = powSubst (e * e') f) ∧
    (∀ f : analyticGerms, f ≠ 0 → ∃ (k : ℕ) (u : analyticGerms), IsUnit u ∧ f = germVar ^ k * u) ∧
    (∀ u : analyticGerms, IsUnit u → ∃ g : analyticGerms, (u : ComplexGerm) = Germ.map Complex.exp (g : ComplexGerm)) ∧
    IsDomain analyticGerms

def SimpleRootLift : Prop :=
  ∀ (F : Polynomial analyticGerms) (rootValue : ℂ), (F.map ev).rootMultiplicity rootValue = 1 →
    ∃ y : analyticGerms, ev y = rootValue ∧ F.IsRoot y

def PuiseuxRootLift : Prop :=
  ∀ (F : Polynomial analyticGerms) (rootValue : ℂ), F.map ev ≠ 0 → (F.map ev).IsRoot rootValue →
    ∃ (e : ℕ+) (y : analyticGerms), ev y = rootValue ∧ (F.map (powSubst e)).IsRoot y

def MonicSplitsAfterRamification : Prop :=
  ∀ F : Polynomial analyticGerms, F.Monic →
    ∃ (e : ℕ+) (m : Multiset analyticGerms),
      F.map (powSubst e) = (m.map fun a => Polynomial.X - Polynomial.C a).prod

def ApproxRootsByGerms : Prop :=
  ∀ F : Polynomial analyticGerms, F ≠ 0 →
    ∃ (e : ℕ+) (m : Multiset analyticGerms), ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ w : ℂ,
      (specializeCoefficients F (s ^ (e : ℕ))).IsRoot w →
        ∃ y ∈ m, w = germRepresentative y s / germRepresentative F.leadingCoeff (s ^ (e : ℕ))

def PuiseuxSplittingPackage : Prop := PuiseuxRootLift ∧ MonicSplitsAfterRamification ∧ ApproxRootsByGerms

def AnalyticReparametrization : Prop :=
  ∀ h y : analyticGerms, h ≠ 0 → ev h = 0 → ev y = 0 →
    ∃ (m : ℕ+) (ψ : analyticGerms), ev ψ = 0 ∧ (fun s => germRepresentative h (germRepresentative ψ s)) =ᶠ[𝓝 0] germRepresentative (powSubst m y)

def GermRatioAsJ : Prop :=
  ∀ a b : analyticGerms, b ≠ 0 → ∃ e : ℕ+, ∀ m : ℕ+, ∃ (e' : ℕ) (φ : analyticGerms),
    (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ minHeight : ℝ, ∀ u : ℂ, minHeight ≤ u.im →
      germRepresentative a (expTwoPiI u ^ ((e * m : ℕ+) : ℕ)) / germRepresentative b (expTwoPiI u ^ ((e * m : ℕ+) : ℕ)) =
        jComplex ((e' : ℂ) * u + germRepresentative φ (expTwoPiI u))

def ReparametrizationAndJRatio : Prop := AnalyticReparametrization ∧ GermRatioAsJ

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

def LocalCurveParametrizations : Prop := PuncturedNeighborhoodParametrization ∧ CuspParametrization

def FiniteCurveCover : Prop :=
  ∀ (n : ℕ) (V : AlgebraicCurveData n), V.S.Nonempty →
    ∃ 𝓑 : Set (UpperHalfPlaneParametrization n), 𝓑.Finite ∧ (∀ β ∈ 𝓑, Over β V) ∧
      ∃ exceptionalPoints : Set (Fin n → ℂ), exceptionalPoints.Finite ∧ V.V ⊆ exceptionalPoints ∪ ⋃ β ∈ 𝓑, jMap '' (β.β '' R)

def PuiseuxToolkit : Prop := GermRingStructure ∧ SimpleRootLift ∧ PuiseuxSplittingPackage ∧ ReparametrizationAndJRatio ∧ LocalCurveParametrizations ∧ FiniteCurveCover

def ToolkitFromJFacts : Prop := JInvariantProperties → JSurjective → LatticeAndJFiberProperties → PuiseuxToolkit

end

end ModularUnlikelyIntersections.P
