import RationalAbc.LocalEstimate.FrameRegularity
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Tactic.Abel

/-!
# Vector-valued rational sections with prescribed poles

A section has coefficients in W. At a node c, a coefficient in
the level a can have a pole of order a, encoded by multiplying by
(X − c)⁻ᵃ. Negative levels instead require vanishing. Away from nodes
the section must be regular. The final test multiplies by Xᶜ at
infinity and requires regularity there.

The span over the function field in the last definition is distinct
from the sections themselves. Its coefficients can have poles. To
read a value, we must also have a regular representative at the query.

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M41642.
-/

open Polynomial TensorProduct
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame

variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]

-- Project 11 · P.M27062 · lines 27–68, 70, 75–78, 98–99
theorem regularAt_mul {s : OnePoint K} {r r' : RatFunc K} (h : regularAt s r) (h' : regularAt s r') : regularAt s (r * r') := by
  induction s using OnePoint.rec with
  | infty =>
    rw [regularAt_infty] at *
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    rcases eq_or_ne r' 0 with rfl | hr'
    · simp
    rw [RatFunc.intDegree_mul hr hr']; omega
  | coe c =>
    intro h₀
    have := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd r r') h₀
    rw [eval_mul] at this
    exact mul_ne_zero h h' this

theorem regularAt_add {s : OnePoint K} {r r' : RatFunc K} (h : regularAt s r) (h' : regularAt s r') : regularAt s (r + r') := by
  induction s using OnePoint.rec with
  | infty =>
    rw [regularAt_infty] at *
    rcases eq_or_ne r' 0 with rfl | hr'
    · simpa using h
    rcases eq_or_ne (r + r') 0 with h₀ | h₀
    · simp [h₀]
    exact (RatFunc.intDegree_add_le hr' h₀).trans (max_le h h')
  | coe c =>
    intro h₀
    have := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_add_dvd r r') h₀
    rw [eval_mul] at this
    exact mul_ne_zero h h' this

theorem regularAt_const (s : OnePoint K) (a : K) : regularAt s (RatFunc.C a) := by
  induction s using OnePoint.rec with
  | infty => simp [regularAt_infty]
  | coe c => simp [regularAt]

def regularAlgebra (s : OnePoint K) : Subalgebra K (RatFunc K) where
  carrier := {r | regularAt s r}
  mul_mem' := regularAt_mul
  add_mem' := regularAt_add
  algebraMap_mem' := regularAt_const s

theorem mem_regularAlgebra {s : OnePoint K} {r : RatFunc K} : r ∈ regularAlgebra s ↔ regularAt s r := Iff.rfl
theorem regular_parameter (c c' : K) : parameter c' ∈ regularAlgebra (c : OnePoint K) := embed_parameter c' ▸ regular_polynomial c _
theorem regular_parameter_pow (c : K) {a : ℤ} (ha : 0 ≤ a) : parameter c ^ a ∈ regularAlgebra (c : OnePoint K) := by
  lift a to ℕ using ha
  rw [zpow_natCast]
  exact pow_mem (regular_parameter c c) a
theorem regular_X_pow_at_infty {a : ℤ} (ha : a ≤ 0) : RatFunc.X ^ a ∈ regularAlgebra (OnePoint.infty : OnePoint K) := by
  rwa [mem_regularAlgebra, regularAt_infty, intDegree_X_zpow]

-- Project 11 · P.M28492 · lines 25–28
def regularVectors (s : OnePoint K) (S : Submodule K W) : Submodule K (RatFunc K ⊗[K] W) :=
  Submodule.span K {w | ∃ r x, regularAt s r ∧ x ∈ S ∧ w = r ⊗ₜ x}
def HasValue (c : K) (w : RatFunc K ⊗[K] W) (x : W) : Prop :=
  ∃ w' ∈ regularVectors (c : OnePoint K) (⊤ : Submodule K W), w = 1 ⊗ₜ x + (RatFunc.X - RatFunc.C c) • w'

-- Project 11 · P.M41642 · lines 12–29
theorem regular_tensor {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} {x : W} (hr : r ∈ regularAlgebra s) (hx : x ∈ S) :
    r ⊗ₜ x ∈ regularVectors s S := Submodule.subset_span ⟨r, x, hr, hx, rfl⟩

theorem regular_induction {V : Type} [AddCommGroup V] [Module K V] [Module (RatFunc K) V]
    [IsScalarTower K (RatFunc K) V] (f : RatFunc K ⊗[K] W →ₗ[RatFunc K] V) (N : Submodule K V) {s : OnePoint K}
    {S : Submodule K W} (h : ∀ r ∈ regularAlgebra s, ∀ x ∈ S, f (r ⊗ₜ x) ∈ N) {w} (hw : w ∈ regularVectors s S) : f w ∈ N := by
  have : regularVectors s S ≤ N.comap (f.restrictScalars K) := Submodule.span_le.2 <| by
    rintro _ ⟨r, x, hr, hx, rfl⟩
    exact h r hr x hx
  exact this hw

theorem regular_smul {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} (hr : r ∈ regularAlgebra s) {w}
    (hw : w ∈ regularVectors s S) : r • w ∈ regularVectors s S :=
  regular_induction (r • LinearMap.id) _ (fun _ hr' _ hx => regular_tensor (mul_mem hr hr') hx) hw

theorem regular_baseChange {s : OnePoint K} {S S' : Submodule K W} (f : Module.End K W) (hf : ∀ x ∈ S, f x ∈ S')
    {w} (hw : w ∈ regularVectors s S) : f.baseChange (RatFunc K) w ∈ regularVectors s S' :=
  regular_induction _ _ (fun _ hr x hx => regular_tensor hr (hf x hx)) hw

-- Project 11 · P.M41642 · lines 31–42
/-- Probe a vector-valued section by a scalar-valued coordinate. -/
def extendFunctional (φ : Module.Dual K W) : RatFunc K ⊗[K] W →ₗ[RatFunc K] RatFunc K :=
  LinearMap.liftBaseChange (RatFunc K) (Algebra.linearMap K (RatFunc K) ∘ₗ φ)
theorem extendFunctional_tmul (φ : Module.Dual K W) (r : RatFunc K) (x : W) : extendFunctional φ (r ⊗ₜ x) = φ x • r := by
  simp [extendFunctional, RatFunc.smul_eq_C_mul, mul_comm]
theorem regular_of_functional {s : OnePoint K} {S : Submodule K W} (φ : Module.Dual K W) {w} (hw : w ∈ regularVectors s S) :
    extendFunctional φ w ∈ regularAlgebra s :=
  regular_induction (extendFunctional φ) (Subalgebra.toSubmodule (regularAlgebra s))
    (fun r hr x _ => extendFunctional_tmul φ r x ▸ Submodule.smul_mem _ _ hr) hw
theorem extendFunctional_sum {J : Type} [Fintype J] (φ : Module.Dual K W) (f : J → K[X]) (x : J → W) :
    extendFunctional φ (∑ j, embedPolynomial (f j) ⊗ₜ x j) = embedPolynomial (∑ j, φ (x j) • f j) := by
  simp only [map_sum, extendFunctional_tmul, Algebra.smul_def, map_mul]
  rfl

-- Project 11 · P.M41642 · lines 44–80
-- A value at c is the remainder modulo the local parameter X − c.
section Val
variable {c : K} {w w' : RatFunc K ⊗[K] W} {x x' : W}
theorem value_zero (c : K) : HasValue c (0 : RatFunc K ⊗[K] W) 0 := ⟨0, zero_mem _, by simp⟩
theorem value_add (h : HasValue c w x) (h' : HasValue c w' x') : HasValue c (w + w') (x + x') := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨u', hu', rfl⟩ := h'
  exact ⟨u + u', add_mem hu hu', by rw [tmul_add, smul_add]; abel⟩
theorem value_sum {J : Type} (s : Finset J) {w : J → RatFunc K ⊗[K] W} {x : J → W}
    (h : ∀ j ∈ s, HasValue c (w j) (x j)) : HasValue c (∑ j ∈ s, w j) (∑ j ∈ s, x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using value_zero c
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact value_add (h j (Finset.mem_insert_self j s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem value_regular (h : HasValue c w x) : w ∈ regularVectors (c : OnePoint K) (⊤ : Submodule K W) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact add_mem (regular_tensor (one_mem _) trivial) (regular_smul (regular_parameter c c) hu)
theorem value_polynomial_smul (p : K[X]) (h : HasValue c w x) : HasValue c (embedPolynomial p • w) (p.eval c • x) := by
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := c) (p := p)
  have hp : embedPolynomial p = RatFunc.C (p.eval c) + parameter c * embedPolynomial q := by
    rw [← embed_parameter, ← map_mul, ← hq, map_sub, RatFunc.algebraMap_C]; ring
  have hw := value_regular h
  obtain ⟨u, hu, e⟩ := h
  refine ⟨p.eval c • u + embedPolynomial q • w, add_mem (Submodule.smul_mem _ _ hu) (regular_smul (regular_polynomial c q) hw), ?_⟩
  have hC : RatFunc.C (p.eval c) • w = p.eval c • w := algebraMap_smul (RatFunc K) (p.eval c) w
  rw [hp, add_smul, mul_smul, hC, smul_add, tmul_smul, ← add_assoc, smul_comm (parameter c) (p.eval c), ← smul_add, ← e]
theorem value_polynomial_tensor (c : K) (p : K[X]) (x : W) : HasValue c (embedPolynomial p ⊗ₜ[K] x) (p.eval c • x) := by
  have := value_polynomial_smul p (⟨0, zero_mem _, by simp⟩ : HasValue c ((1 : RatFunc K) ⊗ₜ[K] x) x)
  rwa [smul_tmul', smul_eq_mul, mul_one] at this
theorem value_parameter_smul (hw : w ∈ regularVectors (c : OnePoint K) (⊤ : Submodule K W)) : HasValue c (parameter c • w) 0 :=
  ⟨w, hw, by simp⟩
theorem value_baseChange (f : Module.End K W) (h : HasValue c w x) : HasValue c (f.baseChange (RatFunc K) w) (f x) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨_, regular_baseChange (S := ⊤) (S' := ⊤) f (fun _ _ => trivial) hu,
    by rw [map_add, map_smul, LinearMap.baseChange_tmul]⟩
end Val

-- Project 11 · P.M41642 · lines 82–101
/-- Generate the lattice over the base field using all regular
multipliers, with the power of the local parameter set by the level. -/
def localLattice (c : K) (z : ℤ → Submodule K W) : Submodule K (RatFunc K ⊗[K] W) :=
  Submodule.span K {w | ∃ (a : ℤ), ∃ r ∈ regularAlgebra (c : OnePoint K), ∃ x ∈ z a, w = parameter c ^ (-a) • r ⊗ₜ x}

section localLattice
variable {c : K} {z z' : ℤ → Submodule K W}
theorem lattice_generator (a : ℤ) {r : RatFunc K} (hr : r ∈ regularAlgebra (c : OnePoint K)) {x : W} (hx : x ∈ z a) :
    parameter c ^ (-a) • r ⊗ₜ x ∈ localLattice c z := Submodule.subset_span ⟨a, r, hr, x, hx, rfl⟩
theorem lattice_regular (a : ℤ) {u} (hu : u ∈ regularVectors (c : OnePoint K) (z a)) : parameter c ^ (-a) • u ∈ localLattice c z :=
  regular_induction (parameter c ^ (-a) • LinearMap.id) _ (fun _ hr _ hx => lattice_generator a hr hx) hu
theorem lattice_induction {V : Type} [AddCommGroup V] [Module K V] [Module (RatFunc K) V]
    [IsScalarTower K (RatFunc K) V] (f : RatFunc K ⊗[K] W →ₗ[RatFunc K] V) (N : Submodule K V)
    (h : ∀ a, ∀ r ∈ regularAlgebra (c : OnePoint K), ∀ x ∈ z a, parameter c ^ (-a) • f (r ⊗ₜ x) ∈ N) {w} (hw : w ∈ localLattice c z) :
    f w ∈ N := by
  have : localLattice c z ≤ N.comap (f.restrictScalars K) := Submodule.span_le.2 <| by
    rintro _ ⟨a, r, hr, x, hx, rfl⟩
    simpa using h a r hr x hx
  exact this hw
theorem lattice_baseChange (f : Module.End K W) (hf : ∀ a, ∀ x ∈ z a, f x ∈ z' a) {w} (hw : w ∈ localLattice c z) :
    f.baseChange (RatFunc K) w ∈ localLattice c z' :=
  lattice_induction _ _ (fun a _ hr x hx => lattice_generator a hr (hf a x hx)) hw

-- Project 11 · P.M41642 · lines 102–117
-- A uniform upper bound on levels bounds all poles. For an antitone
-- filtration, a probe killing step a also admits the bound a − 1.
theorem clear_poles {R : ℕ} (hz : ∀ a : ℤ, (R : ℤ) < a → z a = ⊥) {w} (hw : w ∈ localLattice c z) :
    parameter c ^ R • w ∈ regularVectors (c : OnePoint K) (⊤ : Submodule K W) := by
  refine lattice_induction (parameter c ^ R • LinearMap.id) _ (fun a r hr x hx => ?_) hw
  rcases lt_or_ge (R : ℤ) a with ha | ha
  · obtain rfl : x = 0 := by simpa [hz a ha] using hx
    simp
  · rw [LinearMap.smul_apply, smul_smul, ← zpow_natCast, ← zpow_add₀ (parameter_ne_zero c)]
    exact regular_smul (regular_parameter_pow c (by omega)) (regular_tensor hr trivial)
theorem regular_of_annihilator (anti : Antitone z) {a : ℤ} {φ : Module.Dual K W} (hφ : ∀ x ∈ z a, φ x = 0) {w}
    (hw : w ∈ localLattice c z) : parameter c ^ (a - 1) * extendFunctional φ w ∈ regularAlgebra (c : OnePoint K) := by
  refine lattice_induction (parameter c ^ (a - 1) • extendFunctional φ) (Subalgebra.toSubmodule (regularAlgebra c)) (fun a' r hr x hx => ?_) hw
  rw [LinearMap.smul_apply, smul_smul, ← zpow_add₀ (parameter_ne_zero c), extendFunctional_tmul]
  rcases le_or_gt a a' with ha | ha
  · simp [hφ x (anti ha hx)]
  · exact (regularAlgebra _).mul_mem (regular_parameter_pow c (by omega)) ((regularAlgebra _).smul_mem hr _)
end localLattice

-- Project 11 · P.M41642 · lines 119–138
structure SectionAt {k : ℕ} (b : Fin k → K) (z : Fin k → ℤ → Submodule K W) (c : ℤ) (w : RatFunc K ⊗[K] W) : Prop where
  node : ∀ v, w ∈ localLattice (b v) (z v)
  off : ∀ s : K, (∀ v, s ≠ b v) → w ∈ regularVectors (s : OnePoint K) (⊤ : Submodule K W)
  infty : (RatFunc.X : RatFunc K) ^ c • w ∈ regularVectors OnePoint.infty (⊤ : Submodule K W)

namespace SectionAt
variable {k : ℕ} {b : Fin k → K} {z : Fin k → ℤ → Submodule K W} {c c' : ℤ} {w : RatFunc K ⊗[K] W}
theorem weaken (h : SectionAt b z c w) (hc : c' ≤ c) : SectionAt b z c' w := by
  refine ⟨h.node, h.off, ?_⟩
  have := regular_smul (regular_X_pow_at_infty (sub_nonpos.2 hc)) h.infty
  rwa [smul_smul, ← zpow_add₀ RatFunc.X_ne_zero, sub_add_cancel] at this
theorem map_levels (h : SectionAt b z c w) (f : Module.End K W) (hf : ∀ v a, ∀ x ∈ z v a, f x ∈ z v a) :
    SectionAt b z c (f.baseChange (RatFunc K) w) := by
  refine ⟨fun v => lattice_baseChange f (hf v) (h.node v),
    fun s hs => regular_baseChange (S := ⊤) (S' := ⊤) f (fun _ _ => trivial) (h.off s hs), ?_⟩
  rw [← map_smul]
  exact regular_baseChange (S := ⊤) (S' := ⊤) f (fun _ _ => trivial) h.infty
end SectionAt
def sectionSpan {k : ℕ} (b : Fin k → K) (z : Fin k → ℤ → Submodule K W) (c : ℤ) :
    Submodule (RatFunc K) (RatFunc K ⊗[K] W) := Submodule.span (RatFunc K) {w | SectionAt b z c w}

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame
