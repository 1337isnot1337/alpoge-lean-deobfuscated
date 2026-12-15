import RationalAbc.Weights.Coordinates

/-!
# Integer weights and polynomial evaluation

We need both upper and lower bounds on degrees. Using integer weights
lets us reverse an inequality by changing the sign of all the weights.

A product adds filtration indices. Thus a monomial of weight x evaluates
in F x if the coefficients have weight zero and each variable is sent into
the prescribed subgroup. For a sum of such monomials of exactly the same
weight, no monotonicity assumption on F is needed.

The last two definitions in Q.M32042 below specialize this bookkeeping
to Witt vectors. At level j the two bounds use γ pʲ and (γ + j) pʲ.
-/

open MvPolynomial

noncomputable section

namespace RationalAbcReading.WeightedCount.Support

-- Project 11 · Q.M32042 · lines 17–20
structure Filtration (S : Type*) [CommRing S] where
  F : ℤ → AddSubgroup S
  one : (1 : S) ∈ F 0
  mul : ∀ {x y : ℤ} {a b : S}, a ∈ F x → b ∈ F y → a * b ∈ F (x + y)

-- Project 11 · Q.M32042 · lines 32–39
section Witt
variable (p : ℕ) [Fact p.Prime] {n : ℕ}

def DegreeBound {p : ℕ} {S : Type*} [CommRing S] (Φ : Filtration S) (γ : ℤ) (m : ℕ) (a : WittVector p S) : Prop :=
  ∀ j ≤ m, a.coeff j ∈ Φ.F (γ * (p : ℤ) ^ j)

def LevelBound {p : ℕ} {S : Type*} [CommRing S] (Φ : Filtration S) (γ : ℤ) (m : ℕ) (a : WittVector p S) : Prop :=
  ∀ j ≤ m, a.coeff j ∈ Φ.F ((γ + j) * (p : ℤ) ^ j)

end Witt

-- Project 11 · Q.M18194 · lines 11–34 · adapted
-- Use the current name coeff_X.
variable {σ R : Type*} [CommRing R] {w : σ → ℕ}

namespace Monomial

theorem weight_variable {M : Type*} [AddCommMonoid M] (u : σ → M) (v : σ) :
    Finsupp.weight u (Finsupp.single v 1) = u v := by
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

theorem index_of_mem_C {c : R} {a : σ →₀ ℕ} (ha : a ∈ (C c : MvPolynomial σ R).support) : a = 0 := by
  classical
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h0
  · exact h0.symm
  · exact absurd rfl ha

theorem index_of_mem_X {v : σ} {a : σ →₀ ℕ} (ha : a ∈ (X v : MvPolynomial σ R).support) :
    a = Finsupp.single v 1 := by
  classical
  rw [mem_support_iff, coeff_X] at ha
  split_ifs at ha with h0
  · exact h0.symm
  · exact absurd rfl ha
end Monomial

open Monomial

-- Project 11 · Q.M18194 · lines 230–260 · adapted
-- Omit unused binders and a redundant simp argument.
-- Only exponents with weight at most x are allowed in F x.
def weightFiltration (R : Type*) [CommRing R] (u : σ → ℤ) : Filtration (MvPolynomial σ R) where
  F x := { carrier := {P | ∀ a ∈ P.support, Finsupp.weight u a ≤ x}
           zero_mem' := fun a ha => by simp at ha
           add_mem' := fun {P Q} hP hQ a ha => by
             classical
             rcases Finset.mem_union.mp (support_add ha) with h | h
             exacts [hP a h, hQ a h]
           neg_mem' := fun {P} hP a ha => hP a (by simpa using ha) }
  one := by
    show ∀ a ∈ (1 : MvPolynomial σ R).support, Finsupp.weight u a ≤ 0
    intro a ha
    rw [← C_1] at ha
    rw [index_of_mem_C ha]; simp
  mul := by
    intro x y a b ha hb
    show ∀ c ∈ (a * b).support, Finsupp.weight u c ≤ x + y
    classical
    intro c hc
    -- An exponent in the product comes from adding two exponents.
    obtain ⟨d, hd, e, he, rfl⟩ := Finset.mem_add.mp (support_mul a b hc)
    rw [map_add]; exact add_le_add (ha d hd) (hb e he)

theorem mem_weightFiltration {u : σ → ℤ} {x : ℤ} {P : MvPolynomial σ R} :
    P ∈ (weightFiltration R u).F x ↔ ∀ a ∈ P.support, Finsupp.weight u a ≤ x := Iff.rfl

theorem weightFiltration_mono (u : σ → ℤ) : Monotone (weightFiltration R u).F := fun _ _ hxy _ hP =>
  mem_weightFiltration.2 fun a ha => (mem_weightFiltration.1 hP a ha).trans hxy

theorem constant_mem (u : σ → ℤ) (c : R) : C c ∈ (weightFiltration R u).F 0 :=
  mem_weightFiltration.2 fun a ha => by rw [index_of_mem_C ha]; simp

theorem variable_mem (u : σ → ℤ) (v : σ) : X v ∈ (weightFiltration R u).F (u v) :=
  mem_weightFiltration.2 fun a ha => by rw [index_of_mem_X ha, weight_variable]

theorem weight_cast (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => (w v : ℤ)) a = (Finsupp.weight w a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

-- Project 11 · Q.M18194 · lines 275–316 · adapted
-- Use the current name mem_vars_iff_mem_support and omit a redundant simp argument.
theorem Filtration.pow {S : Type*} [CommRing S] (Φ : Filtration S) {x : ℤ} {a : S} (h : a ∈ Φ.F x) (r : ℕ) :
    a ^ r ∈ Φ.F (r * x) := by
  induction r with
  | zero => simpa using Φ.one
  | succ r ih =>
    have := Φ.mul ih h
    rw [pow_succ]
    convert this using 2
    push_cast; ring

theorem Filtration.prod {S ι : Type*} [CommRing S] (Φ : Filtration S) {t : Finset ι} {x : ι → ℤ} {a : ι → S}
    (h : ∀ i ∈ t, a i ∈ Φ.F (x i)) : ∏ i ∈ t, a i ∈ Φ.F (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Φ.mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem Filtration.intCast {S : Type*} [CommRing S] (Φ : Filtration S) (c : ℤ) : (c : S) ∈ Φ.F 0 := by
  rw [← zsmul_one]
  exact AddSubgroup.zsmul_mem _ Φ.one c

namespace Monomial
-- Multiply the coefficient by the evaluated powers of the variables.
theorem Filtration.term {S : Type*} [CommRing S] [Algebra R S] (Φ : Filtration S)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (P : MvPolynomial σ R)
    (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (a : σ →₀ ℕ) (ha : a ∈ P.support) :
    algebraMap R S (AddMonoidAlgebra.coeff P a) * ∏ i ∈ a.support, g i ^ a i ∈ Φ.F (Finsupp.weight u a) := by
  have h2 : ∏ i ∈ a.support, g i ^ a i ∈ Φ.F (∑ i ∈ a.support, (a i : ℤ) * u i) :=
    Φ.prod fun i hi => Φ.pow (hg i ((mem_vars_iff_mem_support i).2 ⟨a, ha, hi⟩)) (a i)
  have := Φ.mul (hR (AddMonoidAlgebra.coeff P a)) h2
  rw [zero_add] at this
  convert this using 2
  simp [Finsupp.weight_apply, Finsupp.sum]
end Monomial

-- Expand the evaluation and add the terms inside the common subgroup.
theorem Filtration.aeval_of_equal_weight {S : Type*} [CommRing S] [Algebra R S] (Φ : Filtration S)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (x : ℤ) (P : MvPolynomial σ R)
    (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (hP : ∀ a ∈ P.support, Finsupp.weight u a = x) :
    aeval g P ∈ Φ.F x := by
  rw [aeval_def, eval₂_eq]
  refine sum_mem fun a ha => ?_
  rw [← hP a ha]
  exact Monomial.Filtration.term Φ hR u g P hg a ha

end RationalAbcReading.WeightedCount.Support
