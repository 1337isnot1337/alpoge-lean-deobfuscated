/- Reading edition
Defines the additive submonoid of Witt evaluation functions with a fixed weight, shows
closure under monomials, products and list products, and computes slot degrees of scaled
slot indices.
-/

module

public import P.CoordinateModels.G.GaussianWittRepresentationModelsPart2
public import P.CoordinateModels.A.AffineLineGradingsAndWittCoefficientBoundsPart2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate

variable {B : Type} [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}

section Algebra
variable {A : Type} [Ring A] [Algebra (PrimeFieldClosure2 p) A]

variable (p j A) in
def ArithmeticCompatibleForms (w : B → ℤ) : AddSubmonoid (WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p) → A) where
  carrier := {F | ∃ co : WittPolynomials.WittMultiIndex (slotLengths j) →₀ A,
    (∀ I ∈ co.support, ∀ β, (WittPolynomials.slotDegree p I β : ℤ) = w β) ∧ ∀ ξ, F ξ = evaluate2 co ξ}
  zero_mem' := ⟨0, by simp, fun ξ => by simp [WittPolynomials.val]⟩
  add_mem' := by
    classical
    rintro F F' ⟨co, hw, hF⟩ ⟨compat10, hw', hF'⟩
    refine ⟨co + compat10, fun I hI => (Finset.mem_union.1 (Finsupp.support_add hI)).elim (hw I) (hw' I),
      fun ξ => ?_⟩
    rw [Pi.add_apply, hF, hF']
    exact (Finsupp.sum_add_index' (fun _ => smul_zero _) fun _ _ _ => smul_add _ _ _).symm

theorem monomial_smul_mem_forms {w : B → ℤ} {I : WittPolynomials.WittMultiIndex (slotLengths j)}
    (hI : ∀ β, (WittPolynomials.slotDegree p I β : ℤ) = w β) (a : A) :
    (fun ξ => WittPolynomials.ev (PrimeFieldClosure2 p) (slotLengths j) ξ (MvPolynomial.monomial I 1) • a) ∈ ArithmeticCompatibleForms p j A w :=
  ⟨.single I a, fun I' h' => Finset.mem_singleton.1 (Finsupp.support_single_subset h') ▸ hI,
    fun _ => by simp [WittPolynomials.val]⟩

theorem one_mem_forms_zero : 1 ∈ ArithmeticCompatibleForms p j A 0 := by
  convert monomial_smul_mem_forms (p := p) (j := j) (w := 0) (I := 0) (fun _ => by simp [WittPolynomials.slotDegree])
    (1 : A)
  simp [MvPolynomial.monomial_zero', MvPolynomial.C_1]

theorem mul_mem_forms_add {w w' : B → ℤ} {F F' : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p) → A} (h : F ∈ ArithmeticCompatibleForms p j A w)
    (h' : F' ∈ ArithmeticCompatibleForms p j A w') :
    F * F' ∈ ArithmeticCompatibleForms p j A (w + w') := by
  obtain ⟨co, hw, hF⟩ := h
  obtain ⟨compat10, hw', hF'⟩ := h'
  rw [funext hF, funext hF']
  simp only [Pi.mul_def, evaluate2, WittPolynomials.val, Finsupp.sum, Finset.sum_mul_sum,
    smul_mul_smul_comm, ← map_mul, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [← Finset.sum_fn]
  refine sum_mem fun I hI => ?_
  rw [← Finset.sum_fn]
  refine sum_mem fun I' hI' => monomial_smul_mem_forms (fun β => ?_) _
  simpa [WittPolynomials.slotDegree] using congrArg₂ (· + ·) (hw I hI β) (hw' I' hI' β)

theorem list_prod_mem_forms_sum {w : B → B → ℤ} {F : B → WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p) → A}
    (h : ∀ β, F β ∈ ArithmeticCompatibleForms p j A (w β)) (l : List B) :
    (fun ξ => (l.map fun β => F β ξ).prod) ∈ ArithmeticCompatibleForms p j A (l.map w).sum := by
  induction l with
  | nil => exact one_mem_forms_zero
  | cons β l ih => exact (List.sum_cons (a := w β) ▸ mul_mem_forms_add (h β) ih :)
end Algebra

def slotCoord (β : B) (i : Fin (j β + 1)) : WittPolynomials.CoordIndex (slotLengths j) := ⟨(β, i), i.2⟩

variable (p) in
def scaledSlotIndex (β : B) (I : Fin (j β + 1) →₀ ℕ) : WittPolynomials.WittMultiIndex (slotLengths j) :=
  ∑ i, Finsupp.single (slotCoord β i) (p ^ (j β - i) * I i)

omit [DecidableEq B] in
theorem ev_scaledSlotIndex (ξ : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) (β : B) (I : Fin (j β + 1) →₀ ℕ) :
    WittPolynomials.ev (PrimeFieldClosure2 p) (slotLengths j) ξ (MvPolynomial.monomial (scaledSlotIndex p β I) 1) =
      wittMonomial (ξ β) I := by
  simp only [scaledSlotIndex, MvPolynomial.monomial_sum_one, map_prod, WittPolynomials.ev, slotCoord, wittMonomial,
    Nat.add_sub_cancel]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [MvPolynomial.aeval_monomial, map_one, one_mul]
  exact (Finsupp.prod_single_index (by simp)).trans (pow_mul _ _ _)

omit [Fact p.Prime] in
theorem slotDegree_scaledSlotIndex (β β' : B) (I : Fin (j β + 1) →₀ ℕ) :
    WittPolynomials.slotDegree p (scaledSlotIndex p β I) β' = if β = β' then (∑ i, I i) * p ^ j β else 0 := by
  simp only [WittPolynomials.slotDegree, scaledSlotIndex, map_sum]
  rcases eq_or_ne β β' with rfl | h
  · rw [if_pos rfl, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => (Finsupp.weight_single _ _ _).trans ?_
    simp only [smul_eq_mul, slotCoord, if_true]
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 i.2), mul_comm]
  · exact (if_neg h).symm ▸ Finset.sum_eq_zero fun i _ =>
      (Finsupp.weight_single _ _ _).trans (by simp [slotCoord, h])

theorem _root_.AuxiliaryTheory.CoordinateModels.weightedCoeffBound.block_mem_single_slot_forms {M : FiniteRankModel.{0} (PrimeFieldClosure2 p)} {β : B} {N : GradingRep M} {D : ℕ}
    {f : WittVector p (PrimeFieldClosure2 p) → Compatibility M} {co : (Fin (j β + 1) →₀ ℕ) → Compatibility M} (h : weightedCoeffBound N D f co)
    (a b : ℤ) :
    (fun ξ => N.prob p D a * f (ξ β) * N.prob p D b) ∈
      ArithmeticCompatibleForms p j (Compatibility M) (Pi.single β ((b - a) * p ^ j β)) := by
  rcases lt_or_ge b a with hba | hab
  · convert zero_mem (ArithmeticCompatibleForms p j (Compatibility M) _)
    exact h.up _ _ _ hba
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a + k := ⟨(b - a).toNat, by omega⟩
  simp_rw [h.poly, ← ev_scaledSlotIndex (j := j), ← Finset.sum_fn]
  refine sum_mem fun I hI => monomial_smul_mem_forms (fun β' => ?_) _
  rw [slotDegree_scaledSlotIndex]
  rcases eq_or_ne β β' with rfl | hNonzero
  · rw [if_pos rfl, (Finset.mem_finsuppAntidiag.1 hI).1]
    simp
  · simp [hNonzero, hNonzero.symm]

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
