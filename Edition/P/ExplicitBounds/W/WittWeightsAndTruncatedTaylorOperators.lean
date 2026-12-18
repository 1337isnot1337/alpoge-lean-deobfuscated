/- Reading edition
Relates index weights to their natural number form, constructs a scaled weight
filtration and homogenization, and defines evaluated exact weight pieces, denominator
corrections, a truncated Taylor operator, and a transformed derivative span. The bound
quantities at the end are definitions only. No bound using them is proved here.
-/

import P.ExplicitBounds.W.WittTeichmullerGeometricFactor
import P.ExplicitBounds.T.TruncatedWittPolynomialRelationToolkit

open scoped BigOperators
noncomputable section

namespace ArithBounds.WittRegularity

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section Weight

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def natIndexWeight (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : WittMultiIndex dep) : ℕ :=
  Finsupp.weight (fun v : CoordIndex dep => p ^ v.1.2) I

omit [Fact p.Prime] in
theorem index_weight_eq_nat_weight_mul_scale {ι : Type} (I : WittMultiIndex fun _ : ι => n) :
    indexWeight p 1 I = (natIndexWeight p I : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  simp only [indexWeight, natIndexWeight, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [coordWeight, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

theorem nat_weight_le_of_index_weight_le {ι : Type} (hn : 0 < n) {I : WittMultiIndex fun _ : ι => n} {k : ℕ}
    (h : indexWeight p 1 I ≤ k) : natIndexWeight p I ≤ p ^ (n - 1) * k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [index_weight_eq_nat_weight_mul_scale, pow_succ, div_mul_eq_div_div_swap, div_self hp.ne',
    ← div_eq_mul_one_div, div_le_iff₀ (by positivity)] at h
  rw [Nat.add_sub_cancel]
  exact_mod_cast h.trans_eq (mul_comm _ _)

def indicesWeightAtMost2 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (b : ℝ) :
    Finset (WittMultiIndex dep) :=
  (finite_index_weight_le (p := p) (dep := dep) b).toFinset

def indicesWeightBelow2 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (t : ℝ) :
    Finset (WittMultiIndex dep) :=
  (indicesWeightAtMost2 p dep t).filter fun I => indexWeight p 1 I < t

theorem mem_indicesWeightAtMost_iff {ι : Type} [Finite ι] {dep : ι → ℕ} {b : ℝ} {I : WittMultiIndex dep} :
    I ∈ indicesWeightAtMost2 p dep b ↔ indexWeight p 1 I ≤ b := by
  rw [indicesWeightAtMost2, Set.Finite.mem_toFinset]
  rfl

theorem mem_indicesWeightBelow_iff2 {ι : Type} [Finite ι] {dep : ι → ℕ} {t : ℝ} {I : WittMultiIndex dep} :
    I ∈ indicesWeightBelow2 p dep t ↔ indexWeight p 1 I < t := by
  rw [indicesWeightBelow2, Finset.mem_filter, mem_indicesWeightAtMost_iff]
  exact ⟨And.right, fun h => ⟨h.le, h⟩⟩

end Weight

section Degrees
variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem eq_zero_of_mem_const_support {σ R : Type} [CommSemiring R] {r : R} {a : σ →₀ ℕ}
    (h : a ∈ (C r : MvPolynomial σ R).support) : a = 0 := by
  classical
  rw [mem_support_iff, coeff_C] at h
  exact (ite_ne_right_iff.1 h).1.symm

theorem index_weight_zero2 (ω : ι → ℝ) : indexWeight p ω (0 : WittMultiIndex dep) = 0 := by
  rw [indexWeight, map_zero]

theorem index_weight_add (ω : ι → ℝ) (a b : WittMultiIndex dep) : indexWeight p ω (a + b) = indexWeight p ω a + indexWeight p ω b := by
  rw [indexWeight, indexWeight, indexWeight, map_add]

theorem index_weight_single_one (v : CoordIndex dep) : indexWeight p 1 (Finsupp.single v 1) = coordWeight p v := by
  simp [indexWeight, Finsupp.weight_apply]

variable [Fact p.Prime]

theorem const_mem_weight_at_most {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : 0 ≤ γ) : (C r : CoordPolynomial K dep) ∈ weightAtMost p dep K ω γ :=
  mem_weightAtMost_iff.2 fun a ha => by rwa [eq_zero_of_mem_const_support ha, index_weight_zero2]

theorem const_mem_weight_at_least {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : γ ≤ 0) : (C r : CoordPolynomial K dep) ∈ weightAtLeast p dep K ω γ :=
  mem_weightAtLeast_iff.2 fun a ha => by rwa [eq_zero_of_mem_const_support ha, index_weight_zero2]

theorem one_mem_weight_at_most {ω : ι → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) : (1 : CoordPolynomial K dep) ∈ weightAtMost p dep K ω γ := by
  simpa using const_mem_weight_at_most (1 : K) hγ

theorem one_mem_weight_at_least {ω : ι → ℝ} {γ : ℝ} (hγ : γ ≤ 0) : (1 : CoordPolynomial K dep) ∈ weightAtLeast p dep K ω γ := by
  simpa using const_mem_weight_at_least (1 : K) hγ

theorem variable_mem_weight_at_most [Nontrivial K] {γ : ℝ} (v : CoordIndex dep) (h : coordWeight p v ≤ γ) :
    (X v : CoordPolynomial K dep) ∈ weightAtMost p dep K 1 γ :=
  mem_weightAtMost_iff.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rwa [ha, index_weight_single_one]

theorem variable_mem_weight_at_least [Nontrivial K] {γ : ℝ} (v : CoordIndex dep) (h : γ ≤ coordWeight p v) :
    (X v : CoordPolynomial K dep) ∈ weightAtLeast p dep K 1 γ :=
  mem_weightAtLeast_iff.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rwa [ha, index_weight_single_one]

theorem weight_at_most_mono6 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : weightAtMost p dep K ω γ ≤ weightAtMost p dep K ω γ' :=
  fun _ hQ => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

theorem weight_at_least_antitone {ω : ι → ℝ} {γ γ' : ℝ} (h : γ' ≤ γ) : weightAtLeast p dep K ω γ ≤ weightAtLeast p dep K ω γ' :=
  fun _ hQ => mem_weightAtLeast_iff.2 fun a ha => h.trans (mem_weightAtLeast_iff.1 hQ a ha)

end Degrees

section Filtration

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)

def scaledWeightFiltration3 {ι : Type} (ω : ι → ℝ) (u : ℝ) : WittAuxiliary.Filtration2 (Construction6.TruncWittPoly K n ι) where
  F x := (weightAtMost p _ K ω (x * u)).toAddSubgroup
  one := by
    change (1 : Construction6.TruncWittPoly K n ι) ∈ weightAtMost p _ K ω (((0 : ℤ) : ℝ) * u)
    rw [Int.cast_zero, zero_mul, ← C_1]
    exact (mem_restrictSupport_iff K).2 fun a ha => by
      rw [eq_zero_of_mem_const_support ha, Set.mem_ofPred_eq, index_weight_zero2]
  mul {x y A B} hA hB := by
    classical
    change A * B ∈ weightAtMost p _ K ω (((x + y : ℤ) : ℝ) * u)
    refine (mem_restrictSupport_iff K).2 fun c hc => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul A B hc)
    rw [Set.mem_ofPred_eq, index_weight_add, Int.cast_add, add_mul]
    exact add_le_add ((mem_restrictSupport_iff K).1 hA ha) ((mem_restrictSupport_iff K).1 hB hb)

variable {p K n}

omit [Fact p.Prime] in
theorem mem_weight_filtration_iff {ι : Type} {ω : ι → ℝ} {u : ℝ} {x : ℤ}
    {A : Construction6.TruncWittPoly K n ι} :
    A ∈ (scaledWeightFiltration3 p K n ω u).F x ↔ A ∈ weightAtMost p _ K ω (x * u) := Iff.rfl

theorem weight_filtration_mono {ι : Type} (ω : ι → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    Monotone (scaledWeightFiltration3 p K n ω u).F :=
  fun _ _ hxy _ hA => weight_at_most_mono6 (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hxy) hu) hA

end Filtration

section System

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def homogenizeWittPoly {ζ : Type} (k : ℕ) (R : Construction6.TruncWittPoly K n ζ) :
    Construction6.TruncWittPoly K n (Option ζ) :=
  ∑ a ∈ R.support, R.coeff a • ((wittVariables p (fun _ : Option ζ => n) K none).coeff 0 ^
      (n * (p ^ (n - 1) * k - natIndexWeight p a)) *
    ev K _ (fun w => wittVariables p (fun _ : Option ζ => n) K (some w) *
      teichmullerGeometricFactor n (wittVariables p (fun _ : Option ζ => n) K none)) (monomial a 1))

def evaluatedExactWeight {ι κ : Type} (w : ℝ) (r : CoordinateFamily p κ (Construction6.TruncWittPoly K n ι)) :
    Submodule K (Construction6.TruncWittPoly K n ι) :=
  (exactWeight p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap

variable {α β : Type} (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

def denominatorWittVector : WittVector p (Construction6.TruncWittPoly K n (α ⊕ β)) :=
  Construction6.wittEval p K (fun a => wittVariables p _ K (.inl a)) den

def denominatorCorrection : CoordinateFamily p (α ⊕ β) (Construction6.TruncWittPoly K n (α ⊕ β)) :=
  Sum.elim 0 fun l =>
    Construction6.clearedFractionVector p K n den num l * -teichmullerGeometricFactor n (denominatorWittVector p K n den)

def clearedTaylorOperator [Finite α] [Finite β] (t : ℕ) :
    Construction6.TruncWittPoly K n (α ⊕ β) →ₗ[K] Construction6.TruncWittPoly K n (α ⊕ β) :=
  ∑ I ∈ indicesWeightBelow2 p (fun _ : α ⊕ β => n) t,
    LinearMap.mulRight K ((denominatorWittVector p K n den).coeff 0 ^
        (n * (p ^ (n - 1) * t - natIndexWeight p I)) *
      ev K _ (denominatorCorrection p K n den num) (monomial I 1)) ∘ₗ D p K I

omit [CharP K p] in
theorem clearedTaylorOperator_apply [Finite α] [Finite β] (t : ℕ)
    (A : Construction6.TruncWittPoly K n (α ⊕ β)) :
    clearedTaylorOperator p K n den num t A =
      ∑ I ∈ indicesWeightBelow2 p (fun _ : α ⊕ β => n) t, D p K I A *
        ((denominatorWittVector p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - natIndexWeight p I)) *
          ev K _ (denominatorCorrection p K n den num) (monomial I 1)) := by
  simp [clearedTaylorOperator, LinearMap.sum_apply, mul_assoc]

def transformedPowerDerivativeSpan {ι : Type} (T : Construction6.TruncWittPoly K n ι →ₗ[K] Construction6.TruncWittPoly K n ι)
    (θ a : ℕ) (P : Construction6.TruncWittPoly K n ι) :
    Submodule K (Construction6.TruncWittPoly K n ι) :=
  Submodule.span K
    {x | ∃ I : WittMultiIndex fun _ : ι => n, indexWeight p 1 I ≤ (θ : ℝ) - 1 ∧ x = D p K I (T (P ^ (a + θ)))}

end System

def derivativeOrderBound (s n : ℕ) : ℕ := 2 * s * (n - 1) + 1

def taylorDenominatorExponent (n k θ a : ℕ) : ℕ := n * ((a + θ) * (k + 1)) * θ

def derivativeWeightBound (n k θ a : ℕ) : ℕ :=
  (k + 2) * ((a + θ) * (k + 1) * (n * k + 1)) + a + (a + θ) * k + (n * k + k + 2) * θ

def quadraticDenominatorExponent (n k θ a : ℕ) : ℕ := (n + 1) * ((a + θ) * (k * k + 2 * k + 1)) * θ

def quadraticTaylorWeightBound (n k θ a : ℕ) : ℕ :=
  (k + 2) * (2 * n * k + 2) * ((a + θ) * (k * k + 2 * k + 1))

def derivativeProductWeightBound (n k θ a : ℕ) : ℕ := (a + θ) * k + (n * k + k + 1) * θ

def ExistsHomogeneousLiftInDerivativeIdeal (S N₁ κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι]
      (dep : ι → ℕ) (Q : CoordPolynomial K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 →
      Q ∈ exactWeight p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
        wittFrobeniusSubstitution p dep K h ∈ derivativeIdeal p (2 * S) Q

end ArithBounds.WittRegularity
