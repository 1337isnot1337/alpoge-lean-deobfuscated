/- Reading edition
Builds the fraction field of admissible functions restricted to a domain, defines
pointwise evaluation of quotients, extends chart partial derivatives to derivations, and
proves their commutators follow the Lie bracket.
-/

import Mathlib
import P.PureShimura.Q.QuasiPeriodicFieldsAndJetRows
import P.PureShimura.P.PolynomialGrowthHolomorphicAlgebra

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.deprecated false
set_option linter.unusedVariables false
noncomputable section
namespace PureShimura2.matrixSubring2
open Matrix Filter Topology Complex
open scaleFactor5 (LocalAlgebraicChart isChartAnalyticAt)
open EntrywiseAnalyticAt.P (relMatrix mem_polynomialGrowth_of_eqOn holomorphic_iff_chart continuousOn_of_holomorphic2 polyGrowth_comp_arithmeticAction arithmeticAction_mem_of_terms base_point_mem_domain)

namespace ChartDerivations2

structure PointCountHypotheses : Prop where
  it : scaleFactor5.ChartAnalyticityLaws
  valuation_criterion_of_bound : scaleFactor5.valuationModelCriterion
  hcLe2 : scaleFactor5.torsionLevelFromThreeBounds
  cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance
  hOrderAux : EntrywiseAnalyticAt.HasPermutationExpansion

variable (D : Datum2)
def project2 : (Vec2 D.n ℝ → ℂ) →ₐ[ℂ] (D.X → ℂ) where
  toFun f y := f y.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
@[irreducible] def R : Subalgebra ℂ (D.X → ℂ) := (relMatrix D).map (project2 D)
theorem mem_iff6 {F : D.X → ℂ} : F ∈ R D ↔ ∃ f ∈ relMatrix D, project2 D f = F := by unfold R; exact Subalgebra.mem_map
def evalAt5 (p : D.X) : R D →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ => ℂ) p).comp (R D).val
variable {D}
theorem evalAt_apply3 (p : D.X) (F : R D) : evalAt5 D p F = F.1 p := rfl
def lift (F : R D) : Vec2 D.n ℝ → ℂ := ((mem_iff6 D).1 F.2).choose
theorem lift_mem (F : R D) : lift F ∈ D.polynomialGrowthFunctions := ((mem_iff6 D).1 F.2).choose_spec.1
theorem lift_apply2 (F : R D) (p : D.X) : lift F p.1 = F.1 p := congrFun ((mem_iff6 D).1 F.2).choose_spec.2 p
def mk (f : Vec2 D.n ℝ → ℂ) (m : f ∈ D.polynomialGrowthFunctions) : R D := ⟨project2 D f, (mem_iff6 D).2 ⟨f, m, rfl⟩⟩
theorem mk_apply2 (f : Vec2 D.n ℝ → ℂ) (m : f ∈ D.polynomialGrowthFunctions) (p : D.X) : (mk f m).1 p = f p.1 := rfl
theorem ext_of_eval {F G : R D} (h : ∀ p : D.X, F.1 p = G.1 p) : F = G := Subtype.ext (funext h)

theorem holomorphic (h : PointCountHypotheses) {F : Vec2 D.n ℝ → ℂ} (m : F ∈ D.polynomialGrowthFunctions) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) : isChartAnalyticAt D F y :=
  (h.it D F).1.1 m.1 y hy
theorem eqOn_of_eventuallyEq3 (h : PointCountHypotheses) {F G : Vec2 D.n ℝ → ℂ} (m : F ∈ D.polynomialGrowthFunctions) (m' : G ∈ D.polynomialGrowthFunctions) {y : Vec2 D.n ℝ} (hy : y ∈ D.X)
    (e : F =ᶠ[𝓝[D.X] y] G) : ∀ x ∈ D.X, F x = G x :=
  (h.it D F).2.2 G _ (fun _ h' => ⟨h', self_mem_nhdsWithin⟩) isPreconnected_connectedComponentIn
    (fun _ h' => ⟨holomorphic h m h', holomorphic h m' h'⟩) y hy e
theorem zero_mem5 : (0 : Vec2 D.n ℝ → ℂ) ∈ D.polynomialGrowthFunctions := (relMatrix D).zero_mem

theorem add_mul_identity {K : Type} [CommRing K] (a b g g' f f' : K) (e : a * g = f) (e' : b * g' = f') :
    (a + b) * (g * g') = f * g' + f' * g := by rw [← e, ← e']; ring
theorem mul_mul_identity {K : Type} [CommRing K] (a b g g' f f' : K) (e : a * g = f) (e' : b * g' = f') :
    a * b * (g * g') = f * f' := by rw [← e, ← e']; ring
theorem quotient_derivative_consistent {K : Type} [Field K] {f g f' g' df2 dg df' dg2 : K} (hg : g ≠ 0) (hg' : g' ≠ 0)
    (c : f' * g = f * g') (hDerivEq17 : f' * dg + g * df' = f * dg2 + g' * df2) :
    (df' * g' - f' * dg2) / g' ^ 2 = (df2 * g - f * dg) / g ^ 2 := by
  rw [div_eq_div_iff (pow_ne_zero 2 hg') (pow_ne_zero 2 hg)]
  linear_combination (g * g') * hDerivEq17 - (dg * g' + dg2 * g) * c
theorem quotient_derivative_add2 {K : Type} [Field K] {f g f' g' df2 dg df' dg2 : K} (hg : g ≠ 0) (hg' : g' ≠ 0) :
    ((f * dg2 + g' * df2 + (f' * dg + g * df')) * (g * g') - (f * g' + f' * g) * (g * dg2 + g' * dg)) / (g * g') ^ 2 =
      (df2 * g - f * dg) / g ^ 2 + (df' * g' - f' * dg2) / g' ^ 2 := by
  field_simp; ring
theorem quotient_derivative_mul2 {K : Type} [Field K] {f g f' g' df2 dg df' dg2 : K} (hg : g ≠ 0) (hg' : g' ≠ 0) :
    ((f * df' + f' * df2) * (g * g') - (f * f') * (g * dg2 + g' * dg)) / (g * g') ^ 2 =
      f / g * ((df' * g' - f' * dg2) / g' ^ 2) + f' / g' * ((df2 * g - f * dg) / g ^ 2) := by
  field_simp; ring
theorem quotient_derivative_const_mul {L : Type} [Field L] (k f g df2 dg : L) :
    (k * df2 * g - k * f * dg) / g ^ 2 = k * ((df2 * g - f * dg) / g ^ 2) := by ring
theorem eq_of_linear_relations {K : Type} [Field K] {a g x1 xTwo3 xThird2 xFourth rhsA rhsB : K} (hg : g ≠ 0)
    (e1 : a * xThird2 + g * x1 = rhsA) (e2 : a * xFourth + g * xTwo3 = rhsB) (h1 : xThird2 = xFourth) (h2 : rhsA = rhsB) : x1 = xTwo3 := by
  subst h1 h2; exact mul_left_cancel₀ hg (by linear_combination e1 - e2)

theorem hermitianDomain2 (h : PointCountHypotheses) : IsDomain (R D) := by
  have : Nonempty D.X := ⟨⟨_, base_point_mem_domain⟩⟩
  have : NoZeroDivisors (R D) := ⟨fun {F G} e => by
    have e' : ∀ x ∈ D.X, lift F x * lift G x = 0 := fun x hx => by
      rw [lift_apply2 F ⟨x, hx⟩, lift_apply2 G ⟨x, hx⟩]; exact congrFun (congrArg Subtype.val e) ⟨x, hx⟩
    have ev : (fun x => lift F x * lift G x) =ᶠ[𝓝[D.X] D.y₀] 0 := eventually_nhdsWithin_of_forall e'
    rcases (h.it D (lift F)).2.1 _ base_point_mem_domain (holomorphic h (lift_mem F) base_point_mem_domain) |>.2.2 _ (holomorphic h (lift_mem G) base_point_mem_domain) ev with a | a
    · left; exact ext_of_eval fun p => (lift_apply2 F p).symm.trans (eqOn_of_eventuallyEq3 h (lift_mem F) zero_mem5 base_point_mem_domain a _ p.2)
    · right; exact ext_of_eval fun p => (lift_apply2 G p).symm.trans (eqOn_of_eventuallyEq3 h (lift_mem G) zero_mem5 base_point_mem_domain a _ p.2)⟩
  exact NoZeroDivisors.to_isDomain _

section
variable [IsDomain (R D)]
variable (D) in
def M : Type := FractionRing (R D)
set_option maxHeartbeats 1000000 in
instance : Field (M D) := inferInstanceAs (Field (FractionRing (R D)))
set_option maxHeartbeats 1000000 in
instance : Algebra (R D) (M D) := inferInstanceAs (Algebra (R D) (FractionRing (R D)))
set_option maxHeartbeats 1000000 in
instance : Algebra ℂ (M D) := inferInstanceAs (Algebra ℂ (FractionRing (R D)))
set_option maxHeartbeats 1000000 in
instance : IsScalarTower ℂ (R D) (M D) := inferInstanceAs (IsScalarTower ℂ (R D) (FractionRing (R D)))
set_option maxHeartbeats 1000000 in
instance : IsFractionRing (R D) (M D) := inferInstanceAs (IsFractionRing (R D) (FractionRing (R D)))
abbrev ι : R D →+* M D := algebraMap (R D) (M D)
theorem algebraMap_injective2 : Function.Injective (ι (D := D)) := IsFractionRing.injective (R D) (M D)
theorem iota_ne_zero {G : R D} (g : G ≠ 0) : ι G ≠ 0 := fun e => g (algebraMap_injective2 (e.trans (map_zero _).symm))
theorem iota_algebraMap (c : ℂ) : ι (algebraMap ℂ (R D) c) = algebraMap ℂ (M D) c := (IsScalarTower.algebraMap_apply ℂ (R D) (M D) c).symm

def DegreeCompatible (y : Vec2 D.n ℝ) (a : M D) (F G : R D) : Prop := ∃ hy : y ∈ D.X, evalAt5 D ⟨y, hy⟩ G ≠ 0 ∧ a * ι G = ι F
open Classical in
def val (y : Vec2 D.n ℝ) (a : M D) : ℂ :=
  if h : ∃ z : ℂ, ∃ F G, ∃ hy : y ∈ D.X, evalAt5 D ⟨y, hy⟩ G ≠ 0 ∧ a * ι G = ι F ∧ z * evalAt5 D ⟨y, hy⟩ G = evalAt5 D ⟨y, hy⟩ F
  then h.choose else 0

theorem cross_mul_eq {a : M D} {F G F' G' : R D} (e : a * ι G = ι F) (e' : a * ι G' = ι F') : F * G' = F' * G :=
  algebraMap_injective2 (by rw [map_mul, map_mul, ← e, ← e']; exact mul_right_comm _ _ _)

theorem val_mul_eval {y : Vec2 D.n ℝ} {a : M D} {F G : R D} (r : DegreeCompatible y a F G) :
    val y a * evalAt5 D ⟨y, r.1⟩ G = evalAt5 D ⟨y, r.1⟩ F := by
  obtain ⟨hy, g, e⟩ := r
  have ex : ∃ z : ℂ, ∃ F G, ∃ hy : y ∈ D.X, evalAt5 D ⟨y, hy⟩ G ≠ 0 ∧ a * ι G = ι F ∧
      z * evalAt5 D ⟨y, hy⟩ G = evalAt5 D ⟨y, hy⟩ F :=
    ⟨evalAt5 D ⟨y, hy⟩ F / evalAt5 D ⟨y, hy⟩ G, F, G, hy, g, e, div_mul_cancel₀ _ g⟩
  have hValEq : val y a = ex.choose := by unfold val; exact dif_pos ex
  obtain ⟨F', G', hy', g', e', z⟩ := ex.choose_spec
  rw [hValEq]
  have c := congrArg (evalAt5 D ⟨y, hy⟩) (cross_mul_eq e e')
  simp only [map_mul] at c
  apply mul_right_cancel₀ g'
  rw [mul_right_comm, z, c]

theorem val_eq_div {y : Vec2 D.n ℝ} {a : M D} {F G : R D} (r : DegreeCompatible y a F G) :
    val y a = evalAt5 D ⟨y, r.1⟩ F / evalAt5 D ⟨y, r.1⟩ G := eq_div_of_mul_eq r.2.1 (val_mul_eval r)

theorem exists_fraction_repr4 (a : M D) : ∃ F G : R D, G ≠ 0 ∧ a * ι G = ι F := by
  obtain ⟨⟨F, G⟩, e⟩ := IsLocalization.surj (nonZeroDivisors (R D)) a
  exact ⟨F, G, nonZeroDivisors.ne_zero G.2, e⟩

theorem one8 {y : Vec2 D.n ℝ} (hy : y ∈ D.X) : DegreeCompatible y (1 : M D) 1 1 := ⟨hy, by simp, by simp⟩
theorem mul27 {y : Vec2 D.n ℝ} {a b : M D} {F G F' G' : R D} (r : DegreeCompatible y a F G) (r' : DegreeCompatible y b F' G') :
    DegreeCompatible y (a * b) (F * F') (G * G') :=
  ⟨r.1, by rw [map_mul]; exact mul_ne_zero r.2.1 r'.2.1, by
    rw [map_mul, map_mul]; exact mul_mul_identity _ _ _ _ _ _ r.2.2 r'.2.2⟩
theorem add8 {y : Vec2 D.n ℝ} {a b : M D} {F G F' G' : R D} (r : DegreeCompatible y a F G) (r' : DegreeCompatible y b F' G') :
    DegreeCompatible y (a + b) (F * G' + F' * G) (G * G') :=
  ⟨r.1, by rw [map_mul]; exact mul_ne_zero r.2.1 r'.2.1, by
    rw [map_mul, map_add, map_mul, map_mul]; exact add_mul_identity _ _ _ _ _ _ r.2.2 r'.2.2⟩
theorem represents_algebraMap {y : Vec2 D.n ℝ} (hy : y ∈ D.X) (c : ℂ) : DegreeCompatible y (algebraMap ℂ (M D) c) (algebraMap ℂ (R D) c) 1 :=
  ⟨hy, by simp, by rw [map_one, mul_one, iota_algebraMap]⟩
theorem represents_iota {y : Vec2 D.n ℝ} (hy : y ∈ D.X) (F : R D) : DegreeCompatible y (ι F) F 1 := ⟨hy, by simp, by simp⟩

variable (D) in
def CoordPolynomial (y : Vec2 D.n ℝ) : Subalgebra ℂ (M D) where
  carrier := {a | y ∈ D.X → ∃ F G, DegreeCompatible y a F G}
  mul_mem' := fun {a b} ha hb hy => by
    obtain ⟨F, G, r⟩ := ha hy; obtain ⟨F', G', r'⟩ := hb hy; exact ⟨_, _, mul27 r r'⟩
  add_mem' := fun {a b} ha hb hy => by
    obtain ⟨F, G, r⟩ := ha hy; obtain ⟨F', G', r'⟩ := hb hy; exact ⟨_, _, add8 r r'⟩
  algebraMap_mem' := fun c hy => ⟨_, _, represents_algebraMap hy c⟩

theorem mem_localRing2 {y : Vec2 D.n ℝ} {a : M D} {F G : R D} (r : DegreeCompatible y a F G) : a ∈ CoordPolynomial D y := fun _ => ⟨F, G, r⟩

def ε {y : Vec2 D.n ℝ} (hy : y ∈ D.X) : CoordPolynomial D y →ₐ[ℂ] ℂ where
  toFun a := val y a
  map_one' := by
    have := val_mul_eval (one8 (D := D) hy); simpa using this
  map_mul' a b := by
    obtain ⟨F, G, r⟩ := a.2 hy; obtain ⟨F', G', r'⟩ := b.2 hy
    have e := val_mul_eval (mul27 r r'); have e1 := val_mul_eval r; have e2 := val_mul_eval r'
    simp only [map_mul] at e
    apply mul_right_cancel₀ (mul_ne_zero r.2.1 r'.2.1)
    change val y (a.1 * b.1) * _ = _
    rw [e, ← e1, ← e2]; ring
  map_zero' := by
    have := val_mul_eval (y := y) (a := (0 : M D)) (F := 0) (G := 1) ⟨hy, by simp, by simp⟩; simpa using this
  map_add' a b := by
    obtain ⟨F, G, r⟩ := a.2 hy; obtain ⟨F', G', r'⟩ := b.2 hy
    have e := val_mul_eval (add8 r r'); have e1 := val_mul_eval r; have e2 := val_mul_eval r'
    simp only [map_mul, map_add] at e
    apply mul_right_cancel₀ (mul_ne_zero r.2.1 r'.2.1)
    change val y (a.1 + b.1) * _ = _
    rw [e, ← e1, ← e2]; ring
  commutes' c := by
    have := val_mul_eval (represents_algebraMap (D := D) hy c); simpa using this
end

section
variable [IsDomain (R D)]
theorem iota_smul2 (c : ℂ) (F : R D) : ι (c • F) = algebraMap ℂ (M D) c * ι F := by
  rw [Algebra.smul_def, map_mul, iota_algebraMap]

def quotientDerivative5 (d : Derivation ℂ (R D) (R D)) (F G : R D) : M D := (ι (d F) * ι G - ι F * ι (d G)) / ι G ^ 2

theorem quotient_derivative_well_defined2 (d : Derivation ℂ (R D) (R D)) {a : M D} {F G F' G' : R D} (g : G ≠ 0) (g' : G' ≠ 0)
    (e : a * ι G = ι F) (e' : a * ι G' = ι F') : quotientDerivative5 d F' G' = quotientDerivative5 d F G := by
  have c0 := cross_mul_eq e' e
  have c : ι F' * ι G = ι F * ι G' := by rw [← map_mul, ← map_mul, c0]
  have l : F' * d G + G * d F' = F * d G' + G' * d F :=
    (d.leibniz F' G).symm.trans ((congrArg d c0).trans (d.leibniz F G'))
  have hDerivEq17 : ι F' * ι (d G) + ι G * ι (d F') = ι F * ι (d G') + ι G' * ι (d F) := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, l]
  exact quotient_derivative_consistent (iota_ne_zero g) (iota_ne_zero g') c hDerivEq17

def ext (d : Derivation ℂ (R D) (R D)) (a : M D) : M D :=
  quotientDerivative5 d (exists_fraction_repr4 a).choose (exists_fraction_repr4 a).choose_spec.choose

theorem ext_apply_quotient (d : Derivation ℂ (R D) (R D)) {a : M D} {F G : R D} (g : G ≠ 0) (e : a * ι G = ι F) :
    ext d a = (ι (d F) * ι G - ι F * ι (d G)) / ι G ^ 2 :=
  quotient_derivative_well_defined2 d g (exists_fraction_repr4 a).choose_spec.choose_spec.1 e (exists_fraction_repr4 a).choose_spec.choose_spec.2

theorem ext_algebraMap3 (d : Derivation ℂ (R D) (R D)) (F : R D) : ext d (ι F) = ι (d F) := by
  rw [ext_apply_quotient d (a := ι F) (F := F) (G := 1) one_ne_zero (by rw [map_one, mul_one]), Derivation.map_one_eq_zero]
  simp only [map_one, map_zero, mul_one, mul_zero, sub_zero, one_pow, div_one]

def hNoPrimeFactor (d : Derivation ℂ (R D) (R D)) : Derivation ℂ (M D) (M D) :=
  Derivation.mk'
    { toFun := ext d
      map_add' := fun a b => by
        obtain ⟨F, G, g, e⟩ := exists_fraction_repr4 a; obtain ⟨F', G', g', e'⟩ := exists_fraction_repr4 b
        have r : (a + b) * ι (G * G') = ι (F * G' + F' * G) := by
          rw [map_mul, map_add, map_mul, map_mul, ← e, ← e']; ring
        rw [ext_apply_quotient d (mul_ne_zero g g') r, ext_apply_quotient d g e, ext_apply_quotient d g' e']
        simp only [map_add, Derivation.leibniz, smul_eq_mul, map_mul]
        exact quotient_derivative_add2 (iota_ne_zero g) (iota_ne_zero g')
      map_smul' := fun c a => by
        obtain ⟨F, G, g, e⟩ := exists_fraction_repr4 a
        have r : (c • a) * ι G = ι (c • F) := by rw [iota_smul2, smul_mul_assoc, e, Algebra.smul_def]
        rw [ext_apply_quotient d g r, ext_apply_quotient d g e, d.map_smul, iota_smul2, iota_smul2, RingHom.id_apply, Algebra.smul_def]
        exact quotient_derivative_const_mul _ _ _ _ _ }
    fun a b => by
      obtain ⟨F, G, g, e⟩ := exists_fraction_repr4 a; obtain ⟨F', G', g', e'⟩ := exists_fraction_repr4 b
      have r : a * b * ι (G * G') = ι (F * F') := by
        rw [map_mul, map_mul, ← e, ← e']; ring
      change ext d (a * b) = a * ext d b + b * ext d a
      rw [ext_apply_quotient d (mul_ne_zero g g') r, ext_apply_quotient d g e, ext_apply_quotient d g' e']
      have hAEq : a = ι F / ι G := eq_div_of_mul_eq (iota_ne_zero g) e
      have hBEq : b = ι F' / ι G' := eq_div_of_mul_eq (iota_ne_zero g') e'
      rw [hAEq, hBEq]
      simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add]
      exact quotient_derivative_mul2 (iota_ne_zero g) (iota_ne_zero g')

theorem extendDerivation_iota (d : Derivation ℂ (R D) (R D)) (F : R D) : hNoPrimeFactor d (ι F) = ι (d F) := ext_algebraMap3 d F

theorem derivation_ext_of_iota {d1 d2 : Derivation ℂ (M D) (M D)} (h : ∀ F : R D, d1 (ι F) = d2 (ι F)) : d1 = d2 := by
  ext a
  obtain ⟨F, G, g, e⟩ := exists_fraction_repr4 a
  have e1 := congrArg d1 e; have e2 := congrArg d2 e
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at e1 e2
  exact eq_of_linear_relations (iota_ne_zero g) e1 e2 (h G) (h F)
end

section
variable (K : LocalAlgebraicChart D)
def W (x : Vec2 D.n ℂ) (y : Vec2 D.n ℝ) : Fin K.N → ℂ := K.A *ᵥ (D.e2 (-(K.B *ᵥ K.cd y)) *ᵥ x)
def hTLeL (f : Vec2 D.n ℝ → ℂ) : (Fin K.N → ℂ) → ℂ := fun u => f (K.pt u)
variable {K}
theorem chart_mem_domain {y : Vec2 D.n ℝ} (hy : y ∈ D.X) : K.cd y ∈ K.Ω := (K.bij.2 y hy).1
theorem pullback_chart_eq {f : Vec2 D.n ℝ → ℂ} {y : Vec2 D.n ℝ} (hy : y ∈ D.X) : hTLeL K f (K.cd y) = f y :=
  congrArg f (K.bij.2 y hy).2.1
theorem differentiableAt_pullback {f : Vec2 D.n ℝ → ℂ} (m : f ∈ D.polynomialGrowthFunctions) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) :
    DifferentiableAt ℂ (hTLeL K f) (K.cd y) :=
  ((holomorphic_iff_chart K.toThetaCoordinateChange).1 m.1 _ (chart_mem_domain hy)).differentiableAt (K.op.1.mem_nhds (chart_mem_domain hy))
theorem pullback_eventuallyEq {f g : Vec2 D.n ℝ → ℂ} (e : ∀ x ∈ D.X, f x = g x) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) :
    hTLeL K f =ᶠ[𝓝 (K.cd y)] hTLeL K g :=
  Filter.mem_of_superset (K.op.1.mem_nhds (chart_mem_domain hy)) fun u hu => e _ (K.bij.1 u hu).1
theorem eq_fderiv {f : Vec2 D.n ℝ → ℂ} (m : f ∈ D.polynomialGrowthFunctions) (x : Vec2 D.n ℂ) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) :
    K.directionalDerivative11 0 x f y = fderiv ℂ (hTLeL K f) (K.cd y) (W K x y) := by
  have hd := (differentiableAt_pullback (K := K) m hy).hasFDerivAt
  have e : (fun p : ℂ × (Fin K.N → ℂ) => p.1 ^ 0 * f (K.pt p.2)) = hTLeL K f ∘ Prod.snd := by
    funext p; simp [hTLeL]
  show fderiv ℂ (fun p : ℂ × (Fin K.N → ℂ) => p.1 ^ 0 * f (K.pt p.2)) (1, K.cd y) (K.V (0, x) (1, K.cd y)) = _
  rw [e, (HasFDerivAt.comp (1, K.cd y) hd hasFDerivAt_snd).fderiv]
  rfl

variable (K) in
def directionalDerivative13 (h : PointCountHypotheses) (x : Vec2 D.n ℂ) (F : R D) : R D :=
  mk (K.directionalDerivative11 0 x (lift F)) ((h.valuation_criterion_of_bound D K).2.2.2.1 0 x _ (lift_mem F))

theorem partial_apply_eq_fderiv (h : PointCountHypotheses) (x : Vec2 D.n ℂ) (F : R D) {f : Vec2 D.n ℝ → ℂ} (m : f ∈ D.polynomialGrowthFunctions)
    (e : ∀ p : D.X, f p.1 = F.1 p) (p : D.X) :
    (directionalDerivative13 K h x F).1 p = fderiv ℂ (hTLeL K f) (K.cd p.1) (W K x p.1) := by
  show K.directionalDerivative11 0 x (lift F) p.1 = _
  rw [eq_fderiv (lift_mem F) x p.2, (pullback_eventuallyEq (K := K) (fun y hy => (lift_apply2 F ⟨y, hy⟩).trans (e ⟨y, hy⟩).symm) p.2).fderiv_eq]

variable (K) in
def coordinateDerivation3 (h : PointCountHypotheses) (x : Vec2 D.n ℂ) : Derivation ℂ (R D) (R D) :=
  Derivation.mk'
    { toFun := directionalDerivative13 K h x
      map_add' := fun F G => ext_of_eval fun p => by
        have m : lift F + lift G ∈ D.polynomialGrowthFunctions := (relMatrix D).add_mem (lift_mem F) (lift_mem G)
        rw [partial_apply_eq_fderiv h x (F + G) m (fun q => show lift F q.1 + lift G q.1 = F.1 q + G.1 q by rw [lift_apply2, lift_apply2]) p]
        change _ = (directionalDerivative13 K h x F).1 p + (directionalDerivative13 K h x G).1 p
        rw [partial_apply_eq_fderiv h x F (lift_mem F) (lift_apply2 F) p, partial_apply_eq_fderiv h x G (lift_mem G) (lift_apply2 G) p]
        show fderiv ℂ (hTLeL K (lift F) + hTLeL K (lift G)) _ _ = _
        rw [((differentiableAt_pullback (lift_mem F) p.2).hasFDerivAt.add (differentiableAt_pullback (lift_mem G) p.2).hasFDerivAt).fderiv]; rfl
      map_smul' := fun c F => ext_of_eval fun p => by
        have m : c • lift F ∈ D.polynomialGrowthFunctions := (relMatrix D).smul_mem (lift_mem F) c
        rw [partial_apply_eq_fderiv h x (c • F) m (fun q => show c • lift F q.1 = c • F.1 q by rw [lift_apply2]) p]
        change _ = c * (directionalDerivative13 K h x F).1 p
        rw [partial_apply_eq_fderiv h x F (lift_mem F) (lift_apply2 F) p]
        show fderiv ℂ (c • hTLeL K (lift F)) _ _ = _
        rw [((differentiableAt_pullback (lift_mem F) p.2).hasFDerivAt.const_smul c).fderiv]; rfl }
    fun F G => ext_of_eval fun p => by
      have m : lift F * lift G ∈ D.polynomialGrowthFunctions := (relMatrix D).mul_mem (lift_mem F) (lift_mem G)
      change (directionalDerivative13 K h x (F * G)).1 p = F.1 p * (directionalDerivative13 K h x G).1 p + G.1 p * (directionalDerivative13 K h x F).1 p
      rw [partial_apply_eq_fderiv h x (F * G) m (fun q => show lift F q.1 * lift G q.1 = F.1 q * G.1 q by rw [lift_apply2, lift_apply2]) p,
        partial_apply_eq_fderiv h x F (lift_mem F) (lift_apply2 F) p, partial_apply_eq_fderiv h x G (lift_mem G) (lift_apply2 G) p]
      show fderiv ℂ (hTLeL K (lift F) * hTLeL K (lift G)) _ _ = _
      rw [((differentiableAt_pullback (lift_mem F) p.2).hasFDerivAt.mul (differentiableAt_pullback (lift_mem G) p.2).hasFDerivAt).fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, pullback_chart_eq p.2, lift_apply2]
end

section
variable [IsDomain (R D)] (K : LocalAlgebraicChart D) (h : PointCountHypotheses)
theorem coordDerivation_apply (x : Vec2 D.n ℂ) (F : R D) (p : D.X) :
    (coordinateDerivation3 K h x F).1 p = fderiv ℂ (hTLeL K (lift F)) (K.cd p.1) (W K x p.1) := partial_apply_eq_fderiv h x F (lift_mem F) (lift_apply2 F) p
theorem direction_add (x z : Vec2 D.n ℂ) (y : Vec2 D.n ℝ) : W K (x + z) y = W K x y + W K z y := by simp only [W, mulVec_add]
theorem direction_smul (c : ℂ) (x : Vec2 D.n ℂ) (y : Vec2 D.n ℝ) : W K (c • x) y = c • W K x y := by simp only [W, mulVec_smul]

def derivationMap : Vec2 D.n ℂ →ₗ[ℂ] Derivation ℂ (M D) (M D) where
  toFun x := hNoPrimeFactor (coordinateDerivation3 K h x)
  map_add' x z := derivation_ext_of_iota fun F => by
    rw [Derivation.add_apply, extendDerivation_iota, extendDerivation_iota, extendDerivation_iota, ← map_add]
    congr 1
    exact ext_of_eval fun p => by
      change (coordinateDerivation3 K h (x + z) F).1 p = (coordinateDerivation3 K h x F).1 p + (coordinateDerivation3 K h z F).1 p
      rw [coordDerivation_apply, coordDerivation_apply, coordDerivation_apply, direction_add, map_add]
  map_smul' c x := derivation_ext_of_iota fun F => by
    rw [Derivation.smul_apply, extendDerivation_iota, extendDerivation_iota, RingHom.id_apply, Algebra.smul_def (A := M D), ← iota_smul2]
    congr 1
    exact ext_of_eval fun p => by
      change (coordinateDerivation3 K h (c • x) F).1 p = c * (coordinateDerivation3 K h x F).1 p
      rw [coordDerivation_apply, coordDerivation_apply, direction_smul, map_smul, smul_eq_mul]
theorem coordDerivation_iota (x : Vec2 D.n ℂ) (F : R D) : derivationMap K h x (ι F) = ι (coordinateDerivation3 K h x F) := extendDerivation_iota _ F

theorem chart_coord_mem_functions (q : Fin K.N) : (fun y => K.cd y q) ∈ D.polynomialGrowthFunctions := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 K.op.2.2.1
  refine ⟨⟨fun z => (K.A *ᵥ z) q, ?_, fun y hy => ?_⟩, C, 0, fun y hy => ?_⟩
  · show DifferentiableOn ℂ (fun z : Fin D.n → ℂ => ∑ j, K.A q j * z j) _
    fun_prop
  · show K.cd y q = (K.A *ᵥ D.co D.y₀ y) q
    rw [← (K.bij.2 y hy).2.2, mulVec_mulVec, K.exists_fourth_roots.1, one_mulVec]
  · simpa using (norm_le_pi_norm (K.cd y) q).trans (hC _ (chart_mem_domain hy))
def basisElement (q : Fin K.N) : R D := mk _ (chart_coord_mem_functions K q)
end

section
variable [IsDomain (R D)] {K : LocalAlgebraicChart D} (h : PointCountHypotheses)
theorem div_sq_mul_self {L : Type} [Field L] {u g : L} (hg : g ≠ 0) : u / g ^ 2 * (g * g) = u := by
  rw [← sq]; exact div_mul_cancel₀ u (pow_ne_zero 2 hg)
theorem ne_zero_of_eval_ne_zero3 {y : Vec2 D.n ℝ} {hy : y ∈ D.X} {G : R D} (g : evalAt5 D ⟨y, hy⟩ G ≠ 0) : G ≠ 0 := by
  rintro rfl; exact g (map_zero _)

theorem chartCoord_regular_val {y : Vec2 D.n ℝ} (hy : y ∈ D.X) (q : Fin K.N) : ι (basisElement K q) ∈ CoordPolynomial D y ∧ val y (ι (basisElement K q)) = K.cd y q := by
  refine ⟨mem_localRing2 (represents_iota hy _), ?_⟩
  rw [val_eq_div (represents_iota hy _), map_one, div_one]; rfl

theorem exists_regular_multiplier {y : Vec2 D.n ℝ} (hy : y ∈ D.X) (a : M D) : ∃ b ∈ CoordPolynomial D y, b ≠ 0 ∧ b * a ∈ CoordPolynomial D y := by
  obtain ⟨F, G, g, e⟩ := exists_fraction_repr4 a
  exact ⟨ι G, mem_localRing2 (represents_iota hy G), iota_ne_zero g, by rw [mul_comm, e]; exact mem_localRing2 (represents_iota hy F)⟩

theorem inv_mem_localRing {y : Vec2 D.n ℝ} {a : M D} {F G : R D} (r : DegreeCompatible y a F G) (n : val y a ≠ 0) : a⁻¹ ∈ CoordPolynomial D y := by
  rw [val_eq_div r] at n
  have hNumNeZero : evalAt5 D ⟨y, r.1⟩ F ≠ 0 := left_ne_zero_of_mul (by rwa [div_eq_mul_inv] at n)
  have a0 : a ≠ 0 := by
    rintro rfl
    have := r.2.2
    rw [zero_mul] at this
    exact ne_zero_of_eval_ne_zero3 hNumNeZero (algebraMap_injective2 (this.symm.trans (map_zero _).symm))
  exact mem_localRing2 ⟨r.1, hNumNeZero, (congrArg (a⁻¹ * ·) r.2.2).symm.trans (inv_mul_cancel_left₀ a0 _)⟩

theorem represents_derivation (x : Vec2 D.n ℂ) {y : Vec2 D.n ℝ} {a : M D} {F G : R D} (r : DegreeCompatible y a F G) :
    DegreeCompatible y (derivationMap K h x a) (coordinateDerivation3 K h x F * G - F * coordinateDerivation3 K h x G) (G * G) := by
  refine ⟨r.1, by rw [map_mul]; exact mul_ne_zero r.2.1 r.2.1, ?_⟩
  change ext (coordinateDerivation3 K h x) a * ι (G * G) = _
  rw [ext_apply_quotient _ (ne_zero_of_eval_ne_zero3 r.2.1) r.2.2, map_mul, map_sub, map_mul, map_mul]
  exact div_sq_mul_self (iota_ne_zero (ne_zero_of_eval_ne_zero3 r.2.1))

theorem eventually_val_eq_div (K : LocalAlgebraicChart D) {y : Vec2 D.n ℝ} {a : M D} {F G : R D} (r : DegreeCompatible y a F G) :
    ∀ᶠ x in 𝓝[D.X] y, ∃ hx : x ∈ D.X, DegreeCompatible x a F G ∧ val x a = lift F x / lift G x := by
  have c := (continuousOn_of_holomorphic2 K.toThetaCoordinateChange (lift_mem G).1 y r.1).eventually_ne (by rw [lift_apply2 G ⟨y, r.1⟩]; exact r.2.1)
  filter_upwards [c, self_mem_nhdsWithin] with x hx m
  have hRel22 : DegreeCompatible x a F G := ⟨m, by rw [evalAt_apply3, ← lift_apply2 G ⟨x, m⟩]; exact hx, r.2.2⟩
  exact ⟨m, hRel22, by rw [val_eq_div hRel22, evalAt_apply3, evalAt_apply3, ← lift_apply2 F ⟨x, m⟩, ← lift_apply2 G ⟨x, m⟩]⟩

theorem val_chart_analytic (h : PointCountHypotheses) (K : LocalAlgebraicChart D) {y : Vec2 D.n ℝ} {a : M D} {F G : R D} (r : DegreeCompatible y a F G) : isChartAnalyticAt D (val · a) y := by
  obtain ⟨φ, hAnalytic2, ev⟩ := holomorphic h (lift_mem F) r.1
  obtain ⟨ψ, hPsiHolo, hPsiEq⟩ := holomorphic h (lift_mem G) r.1
  have hDenomNe12 : ψ (D.co D.y₀ y) ≠ 0 := by
    rw [← hPsiEq.self_of_nhdsWithin r.1, lift_apply2 G ⟨y, r.1⟩]; exact r.2.1
  refine ⟨fun z => φ z / ψ z, hAnalytic2.div hPsiHolo hDenomNe12, ?_⟩
  filter_upwards [eventually_val_eq_div K r, ev, hPsiEq] with x ⟨_, _, e⟩ e1 e2
  rw [e, e1, e2]

theorem eq_zero_of_eventually_val (h : PointCountHypotheses) (K : LocalAlgebraicChart D) {y : Vec2 D.n ℝ} {a : M D} {F G : R D} (r : DegreeCompatible y a F G)
    (z : (val · a) =ᶠ[𝓝[D.X] y] 0) : a = 0 := by
  have e : lift F =ᶠ[𝓝[D.X] y] 0 := by
    filter_upwards [eventually_val_eq_div K r, z] with x ⟨m, hRel22, e⟩ e'
    have g := hRel22.2.1
    rw [evalAt_apply3, ← lift_apply2 G ⟨x, m⟩] at g
    rw [e'] at e
    exact (div_eq_zero_iff.1 e.symm).resolve_right g
  have hFZero : F = 0 := ext_of_eval fun p => (lift_apply2 F p).symm.trans (eqOn_of_eventuallyEq3 h (lift_mem F) zero_mem5 r.1 e _ p.2)
  have := r.2.2
  rw [hFZero, map_zero] at this
  exact (mul_eq_zero.1 this).resolve_right (iota_ne_zero (ne_zero_of_eval_ne_zero3 r.2.1))
end

section
variable [IsDomain (R D)]
theorem exists_quotient_element (f g : Vec2 D.n ℝ → ℂ) (hfGrowth : f ∈ D.polynomialGrowthFunctions) (hgGrowth2 : g ∈ D.polynomialGrowthFunctions) :
    ∃ a : M D, ∀ y ∈ D.X, g y ≠ 0 → a ∈ CoordPolynomial D y ∧ val y a * g y = f y := by
  by_cases hDenomNe12 : mk g hgGrowth2 = 0
  · refine ⟨0, fun y hy n => absurd ?_ n⟩
    have := congrArg (fun F : R D => F.1 ⟨y, hy⟩) hDenomNe12
    exact this
  · refine ⟨ι (mk f hfGrowth) / ι (mk g hgGrowth2), fun y hy n => ?_⟩
    have r : DegreeCompatible y (ι (mk f hfGrowth) / ι (mk g hgGrowth2)) (mk f hfGrowth) (mk g hgGrowth2) := ⟨hy, n, div_mul_cancel₀ _ (iota_ne_zero hDenomNe12)⟩
    exact ⟨mem_localRing2 r, val_mul_eval r⟩
end

section
variable {K : LocalAlgebraicChart D}
theorem partial_congr_on_domain {f g : Vec2 D.n ℝ → ℂ} (hfGrowth : f ∈ D.polynomialGrowthFunctions) (hgGrowth2 : g ∈ D.polynomialGrowthFunctions) (e : ∀ x ∈ D.X, f x = g x)
    (x : Vec2 D.n ℂ) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) : K.directionalDerivative11 0 x f y = K.directionalDerivative11 0 x g y := by
  rw [eq_fderiv hfGrowth x hy, eq_fderiv hgGrowth2 x hy, (pullback_eventuallyEq e hy).fderiv_eq]

theorem partial_commutator (h : PointCountHypotheses) {f : Vec2 D.n ℝ → ℂ} (m : f ∈ D.polynomialGrowthFunctions) (x z : Vec2 D.n ℂ) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) :
    K.directionalDerivative11 0 x (K.directionalDerivative11 0 z f) y - K.directionalDerivative11 0 z (K.directionalDerivative11 0 x f) y = -K.directionalDerivative11 0 (ad D.L ℂ x *ᵥ z) f y := by
  obtain ⟨-, hs⟩ := (h.valuation_criterion_of_bound D K).2.2.2.2 y hy
  obtain ⟨hAnalytic2, ev⟩ := (hs 1).2 0 f
  have H := holomorphic h m hy
  have a := (hAnalytic2 one_ne_zero).1 H
  have e1 := ev H (0, z); have e2 := ev H (0, x)
  have hCommute := (h.valuation_criterion_of_bound D K).2.2.1 (0, x) (0, z) (1, K.cd y) (K.hat 0 f) a
  dsimp only at e1 e2 hCommute
  simp only [Nat.cast_zero, zero_mul, zero_smul, zero_add] at e1 e2
  have hWeightXZ : scaleFactor5.coordWeight K.V (0, x) (scaleFactor5.coordWeight K.V (0, z) (K.hat 0 f)) (1, K.cd y) =
      scaleFactor5.coordWeight K.V (0, x) (K.hat 0 (K.directionalDerivative11 0 z f)) (1, K.cd y) := by
    show fderiv ℂ (scaleFactor5.coordWeight K.V (0, z) (K.hat 0 f)) _ _ = fderiv ℂ (K.hat 0 (K.directionalDerivative11 0 z f)) _ _
    rw [e1.fderiv_eq]
  have hWeightZX : scaleFactor5.coordWeight K.V (0, z) (scaleFactor5.coordWeight K.V (0, x) (K.hat 0 f)) (1, K.cd y) =
      scaleFactor5.coordWeight K.V (0, z) (K.hat 0 (K.directionalDerivative11 0 x f)) (1, K.cd y) := by
    show fderiv ℂ (scaleFactor5.coordWeight K.V (0, x) (K.hat 0 f)) _ _ = fderiv ℂ (K.hat 0 (K.directionalDerivative11 0 x f)) _ _
    rw [e2.fderiv_eq]
  rw [hWeightXZ, hWeightZX] at hCommute
  exact hCommute

variable [IsDomain (R D)]
theorem derivation_commutator (h : PointCountHypotheses) (x z : Vec2 D.n ℂ) (F : R D) :
    coordinateDerivation3 K h x (coordinateDerivation3 K h z F) - coordinateDerivation3 K h z (coordinateDerivation3 K h x F) = -coordinateDerivation3 K h (ad D.L ℂ x *ᵥ z) F := ext_of_eval fun p => by
  have hChainZ : K.directionalDerivative11 0 z (lift F) ∈ D.polynomialGrowthFunctions := (h.valuation_criterion_of_bound D K).2.2.2.1 0 z _ (lift_mem F)
  have hChainX : K.directionalDerivative11 0 x (lift F) ∈ D.polynomialGrowthFunctions := (h.valuation_criterion_of_bound D K).2.2.2.1 0 x _ (lift_mem F)
  change K.directionalDerivative11 0 x (lift (coordinateDerivation3 K h z F)) p.1 - K.directionalDerivative11 0 z (lift (coordinateDerivation3 K h x F)) p.1 = -K.directionalDerivative11 0 (ad D.L ℂ x *ᵥ z) (lift F) p.1
  rw [partial_congr_on_domain (lift_mem _) hChainZ (fun q hq => lift_apply2 (coordinateDerivation3 K h z F) ⟨q, hq⟩) x p.2,
    partial_congr_on_domain (lift_mem _) hChainX (fun q hq => lift_apply2 (coordinateDerivation3 K h x F) ⟨q, hq⟩) z p.2]
  exact partial_commutator h (lift_mem F) x z p.2

theorem coordDerivation_commutator (h : PointCountHypotheses) (x z : Vec2 D.n ℂ) (a : M D) :
    derivationMap K h x (derivationMap K h z a) - derivationMap K h z (derivationMap K h x a) = -derivationMap K h (ad D.L ℂ x *ᵥ z) a := by
  have : ⁅derivationMap K h x, derivationMap K h z⁆ = -derivationMap K h (ad D.L ℂ x *ᵥ z) := derivation_ext_of_iota fun F => by
    rw [Derivation.commutator_apply, coordDerivation_iota, coordDerivation_iota, coordDerivation_iota, coordDerivation_iota, Derivation.neg_apply, coordDerivation_iota, ← map_sub, ← map_neg, derivation_commutator]
  have := congrArg (· a) this
  simpa only [Derivation.commutator_apply, Derivation.neg_apply] using this
end
end ChartDerivations2
end PureShimura2.matrixSubring2
