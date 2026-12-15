import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import RationalAbc.Product.Budget

/-!
# Powers of the three summands

For one selected factor, the stage membership condition lies in a sum
of three spaces times a space of bounded weight. A sufficiently long
product contains enough copies from at least one of the summands.
The other factors are charged to the weight of a multiplier.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.LocalEstimate RationalAbcReading.WeightedPoint
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Preliminary

-- Project 11 · P.M65920 · lines 12–48
section Pow
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] {S S' W Z : Submodule K A}

-- With a + b factors either a come from S or b come from S'.
theorem sup_pow_le (h : S ≤ W) (h' : S' ≤ W) (a b : ℕ) :
    (S ⊔ S') ^ (a + b) ≤ S ^ a * W ^ b ⊔ S' ^ b * W ^ a := by
  induction a generalizing b with
  | zero => simpa using le_sup_of_le_left (pow_le_pow_left' (sup_le h h') b)
  | succ a iha =>
    induction b with
    | zero => simpa using le_sup_of_le_right (pow_le_pow_left' (sup_le h h') (a + 1))
    | succ b ihb =>
      rw [← add_assoc, pow_succ', Submodule.sup_mul]
      refine sup_le ?_ ?_
      · grw [show a + 1 + b = a + (b + 1) by omega, iha, Submodule.mul_sup]
        exact sup_le_sup (le_of_eq (by ring)) ((mul_le_mul' h le_rfl).trans_eq (by ring))
      · grw [ihb, Submodule.mul_sup]
        exact sup_le_sup ((mul_le_mul' h' le_rfl).trans_eq (by ring)) (le_of_eq (by ring))

theorem product_mem_power {m : ℕ} {P : Fin m → A} (h : ∀ a, P a ∈ S) : ∏ a, P a ∈ S ^ m :=
  Submodule.pow_subset_pow (M := S) <| Set.mem_pow.2 ⟨fun a => ⟨P a, h a⟩, List.prod_ofFn⟩

theorem power_le_of_products {m : ℕ} (h : ∀ P : Fin m → A, (∀ a, P a ∈ S) → ∏ a, P a ∈ Z) :
    S ^ m ≤ Z := by
  rw [Submodule.pow_eq_span_pow_set, Submodule.span_le]
  intro x hx
  obtain ⟨P, rfl⟩ := Set.mem_pow.1 hx
  simpa [List.prod_ofFn] using h (fun a => P a) fun a => (P a).2

end Pow

-- To test the image of a polynomial, test its monomials with coefficient one.
theorem eval_mem_of_monomials {K σ A : Type} [Field K] [CommRing A] [Algebra K A]
    (ψ : MvPolynomial σ K →ₐ[K] A) {Z : Submodule K A} {B : MvPolynomial σ K}
    (h : ∀ a ∈ B.support, ψ (monomial a 1) ∈ Z) : ψ B ∈ Z := by
  rw [B.as_sum, map_sum]
  refine Z.sum_mem fun a ha => ?_
  rw [← mul_one (B.coeff a), ← smul_eq_mul, ← smul_monomial, map_smul]
  exact Z.smul_mem _ (h a ha)

-- Project 11 · P.M42359 · lines 13–106
section Degree
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ} {x y : ℝ}
  {S S' S'' Z : Submodule K (WittCoordinatePolynomial K dep)}
omit [Fact p.Prime] in
theorem raise_weight_limit (h : x ≤ y) : weightAtMost p dep K ω x ≤ weightAtMost p dep K ω y :=
  fun _ hQ => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

theorem mul_weightAtMost_le : weightAtMost p dep K ω x * weightAtMost p dep K ω y ≤ weightAtMost p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ h _ h' => Membership.mul_mem_weightAtMost h h'

theorem power_le_weightAtMost (h : S ≤ weightAtMost p dep K ω x) (b : ℕ) : S ^ b ≤ weightAtMost p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using pow_mem_weightAtMost (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans mul_weightAtMost_le

theorem power_le_weightAtLeast (h : S ≤ weightAtLeast p dep K ω x) (b : ℕ) : S ^ b ≤ weightAtLeast p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using pow_mem_weightAtLeast (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans (Submodule.mul_le.2 fun _ h _ h' => mul_mem_weightAtLeast h h')

theorem group_weights (e f : ℕ) : (S * weightAtMost p dep K ω x) ^ e * weightAtMost p dep K ω y ^ f ≤
    S ^ e * weightAtMost p dep K ω (e * x + f * y) := by
  rw [mul_pow, mul_assoc]
  exact mul_le_mul' le_rfl
    ((mul_le_mul' (power_le_weightAtMost le_rfl e) (power_le_weightAtMost le_rfl f)).trans mul_weightAtMost_le)

-- E copies of the lifted factor, b relations, or c earlier terms suffice.
theorem split_three_powers {E b c : ℕ} (h : S ≤ weightAtMost p dep K ω y) (h' : S' ≤ weightAtMost p dep K ω y)
    (h'' : S'' ≤ weightAtMost p dep K ω y)
    (z₁ : S ^ E * weightAtMost p dep K ω (E * x + (b + c : ℕ) * (y + x)) ≤ Z)
    (z₂ : S' ^ b * weightAtMost p dep K ω (b * x + (E + c : ℕ) * (y + x)) ≤ Z)
    (z₃ : S'' ^ c * weightAtMost p dep K ω (c * x + (E + b : ℕ) * (y + x)) ≤ Z) :
    ((S ⊔ S' ⊔ S'') * weightAtMost p dep K ω x) ^ (E + b + c) ≤ Z := by
  have w : ∀ {T : Submodule K (WittCoordinatePolynomial K dep)}, T ≤ weightAtMost p dep K ω y →
      T * weightAtMost p dep K ω x ≤ weightAtMost p dep K ω (y + x) :=
    fun hT => (mul_le_mul' hT le_rfl).trans mul_weightAtMost_le
  rw [Submodule.sup_mul, Submodule.sup_mul]
  refine (sup_pow_le (sup_le (w h) (w h')) (w h'') _ _).trans
    (sup_le ?_ ((group_weights _ _).trans z₃))
  refine (mul_le_mul' (sup_pow_le (w h) (w h') _ _) le_rfl).trans ?_
  rw [Submodule.sup_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
  exact sup_le ((group_weights _ _).trans z₁) ((group_weights _ _).trans z₂)

end Degree
section FiltrationPowers
variable {ι κ φ : Type} {p : ℕ} [Fact p.Prime] {n k : ℕ}
  {r : WittFamily p κ (WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
  {U : ℕ → φ → WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι => n}
theorem filtration_step (j : ℕ) :
    nullFiltration p _ n k r τ γ U (j + 1) = nullFiltration p _ n k r τ γ U j ⊔
    newStage p n k r τ γ U j :=
  rfl

theorem newStage_le_weight (j : ℕ) : newStage p n k r τ γ U j ≤ weightAtMost p _ _ 1 k :=
  inf_le_left.trans inf_le_left

theorem filtration_le_weight (j : ℕ) : nullFiltration p _ n k r τ γ U j ≤ weightAtMost p _ _ 1 k := by
  induction j with
  | zero => exact bot_le
  | succ j ih => exact (filtration_step j).le.trans (sup_le ih (newStage_le_weight j))

-- If a product uses 1 + ∑ mⱼ terms of the old space, one earlier
-- stage j contributes enough terms to invoke its own bound.
theorem filtration_power_le (m : ℕ → ℕ)
    {Z : Submodule (PrimeFieldClosure p) (WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι => n)} (i : ℕ) (y : ℝ)
    (h : ∀ j < i, newStage p n k r τ γ U j ^ m j *
      weightAtMost p _ _ 1 ((1 + ∑ a ∈ Finset.range i, m a : ℕ) * (k : ℝ) + y) ≤ Z) :
    nullFiltration p _ n k r τ γ U i ^ (1 + ∑ a ∈ Finset.range i, m a) * weightAtMost p _ _ 1 y ≤ Z := by
  induction i generalizing y with
  | zero =>
    rw [Finset.sum_range_zero, add_zero, pow_one]
    exact (Submodule.bot_mul _).le.trans bot_le
  | succ i ih =>
    rw [Finset.sum_range_succ, ← add_assoc] at h ⊢
    rw [filtration_step]
    refine (mul_le_mul' (sup_pow_le (filtration_le_weight i) (newStage_le_weight i) _ _) le_rfl).trans ?_
    rw [Submodule.sup_mul, mul_assoc, mul_assoc]
    have hk : ∀ (e : ℕ) (z : ℝ), weightAtMost p (fun _ : ι => n) (PrimeFieldClosure p) 1 k ^ e *
        weightAtMost p _ _ 1 z ≤ weightAtMost p _ _ 1 (e * k + z) :=
      fun e z => (mul_le_mul' (power_le_weightAtMost le_rfl e) le_rfl).trans mul_weightAtMost_le
    refine sup_le ((mul_le_mul' le_rfl (hk _ _)).trans (ih _ fun j hj => ?_)) ?_
    · refine (mul_le_mul' le_rfl (raise_weight_limit (le_of_eq ?_))).trans (h j (by omega))
      push_cast
      ring
    · refine (mul_le_mul' le_rfl ((hk _ _).trans (raise_weight_limit ?_))).trans (h i (by omega))
      have : (0 : ℝ) ≤ m i * k := by positivity
      push_cast
      linarith

end FiltrationPowers

-- Project 11 · P.M42359 · lines 107–135
section Length
variable {L V : Type} [DecidableEq L] (p : ℕ) [Fact p.Prime] (dep : L → ℕ) (N : ℝ)
    (y : V → L → ℤ)
-- Pass from the subtype to the ambient ring so that test spaces can
-- be compared with submodule products. Meets here become sums.
def ambientConstraints (w : LatticeExpression (Constraint L V)) : Submodule (PrimeFieldClosure p) (WittCoordinatePolynomial (PrimeFieldClosure p) dep) :=
  (truncatedConstraints p dep N y w).map (truncatedSpace p dep (PrimeFieldClosure p) N).subtype

variable {p dep N y}
theorem mem_ambientConstraints {w : LatticeExpression (Constraint L V)} {Q : WittCoordinatePolynomial (PrimeFieldClosure p) dep} : Q ∈
    ambientConstraints p dep N y w ↔
    ∃ h : Q ∈ truncatedSpace p dep (PrimeFieldClosure p) N, (⟨Q, h⟩ : truncatedSpace p dep (PrimeFieldClosure p) N) ∈
        truncatedConstraints p dep N y w :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩

theorem ambientConstraints_inf (w w' : LatticeExpression (Constraint L V)) : ambientConstraints p dep N y (w ⊓ w') =
    ambientConstraints p dep N y w ⊔ ambientConstraints p dep N y w' :=
  Submodule.map_sup _ _ _

theorem mem_ambient_joinList {w : LatticeExpression (Constraint L V)} {l : List (LatticeExpression (Constraint L V))}
    {Q : WittCoordinatePolynomial (PrimeFieldClosure p) dep}
    (h : Q ∈ ambientConstraints p dep N y w) (hl : ∀ x ∈ l, Q ∈ ambientConstraints p dep N y x) : Q ∈
        ambientConstraints p dep N y (.joinList w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h₁, h₂⟩ := mem_ambientConstraints.1 (hl x List.mem_cons_self)
    obtain ⟨_, h₃⟩ := mem_ambientConstraints.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact mem_ambientConstraints.2 ⟨h₁, h₂, h₃⟩

end Length

end RationalAbcReading.Preliminary
