import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.Adjugate

open Matrix

namespace CyclicCokernel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Integer vectors modulo the integer combinations of the columns of `A`. -/
abbrev Cokernel (A : Matrix ι ι ℤ) : Type _ := (ι → ℤ) ⧸ LinearMap.range (toLin' A)

/-- The entries have no common divisor except `1` and `-1`. -/
def Primitive (A : Matrix ι ι ℤ) : Prop := ∀ d : ℤ, (∀ i j, d ∣ A i j) → IsUnit d

-- Project 04 · P.M70969 · lines 12–24 · adapted
-- The integers `b` with `n ∣ e * b` form an ideal. It contains the entries, hence 1.
omit [Fintype ι] [DecidableEq ι] in
theorem Primitive.dvd {A : Matrix ι ι ℤ} (primitive : Primitive A) {n e : ℤ}
    (h : ∀ i j, n ∣ e * A i j) : n ∣ e := by
  let entries : Ideal ℤ := Ideal.span {b | ∃ i j, A i j = b}
  obtain ⟨d, hd⟩ : ∃ d, entries = Ideal.span {d} :=
    (IsPrincipalIdealRing.principal entries).principal
  have unit : IsUnit d := primitive d fun i j => by
    rw [← Ideal.mem_span_singleton, ← hd]
    exact Ideal.subset_span ⟨i, j, rfl⟩
  have all : entries ≤ Submodule.comap (LinearMap.mulLeft ℤ e) (Ideal.span {n}) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, j, rfl⟩
    exact Ideal.mem_span_singleton.mpr (h i j)
  have one : (1 : ℤ) ∈ entries := by
    rw [hd]
    exact Ideal.mem_span_singleton.mpr unit.dvd
  simpa using Ideal.mem_span_singleton.mp (all one)

-- Project 04 · P.M70969 · lines 49–72 · adapted
-- Multiplication by `e` kills the cokernel exactly when `e * A⁻¹` is an integer matrix.
theorem kills_iff {A : Matrix ι ι ℤ} (det : A.det ≠ 0) (e : ℤ) :
    (∀ x : Cokernel A, e • x = 0) ↔ ∀ i j, A.det ∣ e * A.adjugate i j := by
  constructor
  · intro kills i j
    have h := kills (Submodule.Quotient.mk (Pi.single j 1))
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h
    obtain ⟨m, hm⟩ := h
    have adj := congrArg (fun v => (A.adjugate *ᵥ v) i) hm
    simp only [toLin'_apply, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul,
      mulVec_single_one, Pi.smul_apply, smul_eq_mul, col_apply] at adj
    exact ⟨m i, adj.symm⟩
  · intro divides x
    choose B hB using divides
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    refine ⟨of B *ᵥ v, smul_right_injective _ det ?_⟩
    have scaled : A.det • of B = e • A.adjugate := by
      ext i j
      simp [hB]
    change A.det • (A *ᵥ (of B *ᵥ v)) = A.det • (e • v)
    rw [← mulVec_smul, ← smul_mulVec, scaled, smul_mulVec, mulVec_smul, mulVec_mulVec,
      mul_adjugate, smul_mulVec, one_mulVec, smul_comm]

-- Project 04 · P.M70969 · lines 31–47 · adapted
theorem card_cokernel {A : Matrix ι ι ℤ} (det : A.det ≠ 0) :
    Nat.card (Cokernel A) = A.det.natAbs := by
  have injective : Function.Injective (toLin' A) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    have h : A.adjugate *ᵥ (A *ᵥ v) = 0 := by rw [← toLin'_apply A, hv, mulVec_zero]
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec] at h
    exact (smul_eq_zero.mp h).resolve_left det
  have h := Submodule.natAbs_det_equiv _ (LinearEquiv.ofInjective (toLin' A) injective)
  rw [← h, ← LinearMap.det_toLin' A]
  rfl

theorem finite_cokernel {A : Matrix ι ι ℤ} (det : A.det ≠ 0) : Finite (Cokernel A) :=
  Nat.finite_of_card_ne_zero (by rwa [card_cokernel det, Int.natAbs_ne_zero])

-- Project 04 · P.M70969 · lines 47–82 · adapted
-- Any exponent is a multiple of the determinant, which is the number of elements.
theorem isAddCyclic_of_primitive_adjugate {A : Matrix ι ι ℤ} (det : A.det ≠ 0)
    (primitive : Primitive A.adjugate) : IsAddCyclic (Cokernel A) := by
  have := finite_cokernel det
  refine IsAddCyclic.of_exponent_eq_card (Nat.dvd_antisymm AddGroup.exponent_dvd_nat_card ?_)
  rw [card_cokernel det, ← Int.natCast_dvd_natCast, Int.natAbs_dvd]
  refine primitive.dvd ((kills_iff det _).mp fun x => ?_)
  rw [natCast_zsmul]
  exact AddMonoid.exponent_nsmul_eq_zero x

-- A common divisor `d` of the minors lets `det A / d` kill the whole cokernel.
theorem primitive_adjugate_of_isAddCyclic [Nonempty ι] {A : Matrix ι ι ℤ} (det : A.det ≠ 0)
    (cyclic : IsAddCyclic (Cokernel A)) : Primitive A.adjugate := by
  intro d hd
  have := finite_cokernel det
  obtain ⟨i⟩ := ‹Nonempty ι›
  have divides : d ∣ A.det := by
    have entry := congrFun (congrFun (mul_adjugate A) i) i
    rw [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, mul_apply] at entry
    exact entry ▸ Finset.dvd_sum fun j _ => (hd j i).mul_left _
  obtain ⟨e, he⟩ := divides
  have kills : ∀ x : Cokernel A, e • x = 0 := (kills_iff det e).mpr fun i j => by
    rw [he, mul_comm d e]
    exact mul_dvd_mul_left e (hd i j)
  have small : A.det ∣ e := by
    have h : AddMonoid.exponent (Cokernel A) ∣ e.natAbs :=
      AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun x => by
        rcases Int.natAbs_eq e with h | h <;> have hx := kills x <;> rw [h] at hx
        · simpa using hx
        · simpa using hx
    rw [IsAddCyclic.exponent_eq_card, card_cokernel det] at h
    exact Int.natAbs_dvd_natAbs.mp h
  have nonzero : e ≠ 0 := by rintro rfl; simp [he] at det
  refine isUnit_of_dvd_one ((mul_dvd_mul_iff_right nonzero).mp ?_)
  rwa [one_mul, ← he]

theorem isAddCyclic_iff [Nonempty ι] {A : Matrix ι ι ℤ} (det : A.det ≠ 0) :
    IsAddCyclic (Cokernel A) ↔ Primitive A.adjugate :=
  ⟨primitive_adjugate_of_isAddCyclic det, isAddCyclic_of_primitive_adjugate det⟩

-- Project 04 · P.M70969 · lines 73–80 · adapted
-- For two rows the adjugate has the same entries as the matrix, up to sign and order.
theorem primitive_adjugate_fin_two {A : Matrix (Fin 2) (Fin 2) ℤ} :
    Primitive A.adjugate ↔ Primitive A := by
  simp only [Primitive, adjugate_fin_two, Fin.forall_fin_two, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val_fin_one, dvd_neg]
  exact forall_congr' fun d => by tauto

-- Project 04 · P.M70969 · lines 87–110 · adapted
-- A homomorphism whose kernel is the column lattice carries a generator to its image.
theorem exists_generator {G : Type*} [AddCommGroup G] {A : Matrix ι ι ℤ} (det : A.det ≠ 0)
    (primitive : Primitive A.adjugate) (φ : (ι → ℤ) →+ G)
    (kernel : ∀ w, φ w = 0 ↔ ∃ m, A *ᵥ m = w) :
    ∃ g, addOrderOf (φ g) = A.det.natAbs ∧ ∀ w, φ w ∈ AddSubgroup.zmultiples (φ g) := by
  have := isAddCyclic_of_primitive_adjugate det primitive
  have zero : ∀ w, (Submodule.Quotient.mk w : Cokernel A) = 0 ↔ φ w = 0 := fun w => by
    rw [Submodule.Quotient.mk_eq_zero, kernel]
    rfl
  obtain ⟨x, generates⟩ := IsAddCyclic.exists_generator (α := Cokernel A)
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine ⟨g, ?_, fun w => ?_⟩
  · rw [← card_cokernel det, ← addOrderOf_eq_card_of_forall_mem_zmultiples generates]
    refine addOrderOf_eq_addOrderOf_iff.mpr fun n => ?_
    rw [← map_nsmul, ← zero, Submodule.Quotient.mk_smul]
  · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (generates (Submodule.Quotient.mk w))
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
    rw [← map_zsmul, ← sub_eq_zero, ← map_sub, ← zero, Submodule.Quotient.mk_sub,
      Submodule.Quotient.mk_smul, hk, sub_self]

end CyclicCokernel
