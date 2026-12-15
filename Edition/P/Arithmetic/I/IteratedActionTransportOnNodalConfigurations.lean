/- Reading edition
Shows that iterating a group action on a nodal configuration transports components by
algebra isomorphisms compatible with the induced place map. Such isomorphisms are unique,
and together these facts establish the packaged transport statement.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds
import P.Arithmetic.R.ReductionMapsAndBranchLocalOrders

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset
open scoped NNReal Classical

namespace IterateTransport

variable {L : Type} [Field L] {S : NodalConfiguration L} (G : GraphAutomorphism S)

theorem gen (k : ℕ) (i i' : S.ι) (h : (G.σ ^ k) i = i') : ∃ φ : S.K i ≃ₐ[L] S.K i',
    (∀ f, (G.Φ ^ k) f i' = φ (f i)) ∧
      ∀ P, (G.π ^ k) ⟨i, P⟩ = ⟨i', P.mapPlace ⟨φ.toRingEquiv, .refl L, φ.commutes⟩⟩ := by
  induction k generalizing i' with
  | zero =>
    obtain rfl : i = i' := h
    exact ⟨.refl, fun _ => rfl, fun P => congrArg (Sigma.mk i) (Place5.ext_of_ring_eq (by ext a; rfl))⟩
  | succ k ih =>
    obtain ⟨φ, h1, h2⟩ := ih _ rfl
    rw [pow_succ', Equiv.Perm.mul_apply] at h
    subst h
    refine ⟨φ.trans (G.I.φ _), fun f => ?_, fun P => ?_⟩
    · rw [pow_succ', AlgEquiv.mul_apply]
      exact (G.map _ _).trans (by rw [h1]; rfl)
    · rw [pow_succ', Equiv.Perm.mul_apply, h2, G.mapBranch]
      exact congrArg (Sigma.mk _) (Place5.ext_of_ring_eq (by ext a; rfl))

theorem eq_of_actsLocallyBy {k : ℕ} {i : S.ι} {φ ψ : S.K i ≃ₐ[L] S.K i} (h : G.ActsLocallyBy k i φ) (h' : ∀ f, (G.Φ ^ k) f i = ψ (f i)) :
    ψ = φ := AlgEquiv.ext fun y => by
  simpa using (h' (Pi.single i y)).symm.trans (h.2.1 (Pi.single i y))

end IterateTransport

open IterateTransport in
theorem iterate_transport_statement : ActionPropsGoal := by
  intro hC hS hA L _ S G e ζ lam D
  obtain ⟨hd, hcu, -, hIdentity, hStructure, -, hiso⟩ := hS L S
  obtain ⟨n1, hn1Spec⟩ := (hiso S G.I).2 fun β => by rw [← G.mapBranch, ← G.mapBranch, G.other4]
  have hGen : ∀ (k : ℕ) i, (G.σ ^ k) i = i → ∃ φ, G.ActsLocallyBy k i φ := fun k i h =>
    have ⟨φ, h1, h2⟩ := gen G k i i h
    ⟨φ, h, h1, h2⟩
  have hSigmaPow : G.σ ^ e = 1 := Equiv.ext fun i => by
    obtain ⟨φ, h, -⟩ := gen G e i _ rfl
    have := h (Pi.single i 1)
    rw [D.pow, Pi.single_eq_same, map_one, AlgEquiv.one_apply] at this
    by_contra h'
    rw [Pi.single_eq_of_ne (show (G.σ ^ e) i ≠ i from h')] at this
    exact zero_ne_one this
  have hPiInv : ∀ β, (G.π β ∈ S.nodeSupport2 ↔ β ∈ S.nodeSupport2) ∧ (G.π β ∈ S.positiveDegreeBranches ↔ β ∈ S.positiveDegreeBranches) := fun β => by
    refine ⟨G.mapBranch β ▸ n1 β, ?_⟩
    rw [NodalConfiguration.positiveDegreeBranches, mem_filter, mem_filter, G.mapBranch, n1, ← (hn1Spec β.1).1]
    rfl
  have fst : ∀ β, (G.π β).1 = G.σ β.1 := fun β => by rw [G.mapBranch]; rfl
  have hPiPowInv : ∀ (k : ℕ) β, (G.π ^ k) β ∈ S.nodeSupport2 ↔ β ∈ S.nodeSupport2 := fun k β => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, (hPiInv _).1, ih]
  have hPowMul : ∀ k i φ, G.ActsLocallyBy k i φ → ∀ m, G.ActsLocallyBy (k * m) i (φ ^ m) := fun k i φ h m => by
    obtain ⟨ψ, hψ⟩ := hGen (k * m) i (by rw [pow_mul]; exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self h.1 m)
    rwa [eq_of_actsLocallyBy G hψ (ψ := φ ^ m) ?_]
    clear hψ
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih => exact fun f => by rw [Nat.mul_succ, add_comm, pow_add, AlgEquiv.mul_apply, h.2.1, ih, pow_succ',
        AlgEquiv.mul_apply]
  refine ⟨hSigmaPow, Equiv.ext fun ⟨i, P⟩ => ?_, fun k β => ?_, hPiInv, fun β hβ => ?_, hGen,
    fun k i φ h => ⟨fun ψ h' => eq_of_actsLocallyBy G h h'.2.1, hPowMul k i φ h, fun hi => ?_⟩,
    fun h => AlgEquiv.ext fun f => funext fun i => (h i).2.1 f⟩
  · obtain ⟨φ, h⟩ := hGen e i (by rw [hSigmaPow]; rfl)
    rw [h.2.2, ← eq_of_actsLocallyBy G h (ψ := 1) fun f => by rw [D.pow]; rfl, ((hA L _ (S.X i)).1 P).1]
    rfl
  · induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      simp only [pow_succ', Equiv.Perm.mul_apply]
      rw [fst, ih.1, ih.2, G.other4]
      exact ⟨rfl, rfl⟩
  · have h1 := (mem_filter.1 hβ).1
    have h2 := (hPiInv β).1.2 h1
    obtain ⟨a1, a2, -, hKeyProp⟩ := hIdentity β h1 ((hStructure D.validity β h1).2 hβ).1
    obtain ⟨-, -, -, hKeyShift⟩ := hIdentity _ h2 ((hStructure D.validity _ h2).2 ((hPiInv β).2.2 hβ)).1
    have hMemIff := (hKeyProp _ (S.swap_mem_branches_iff.2 a1)).2 (.inr rfl)
    rcases (hKeyShift (S.other4 (G.π (S.proximity2 β))) (S.swap_mem_branches_iff.2 ((hPiInv _).1.2 a1))).1
      (by rw [← G.other4, ← G.other4, fst, fst, hMemIff]) with h | h
    · exact (a2 (G.π.injective (S.swap_injective2 h))).elim
    · exact (S.swap_injective2 h).symm
  · have h1 := hd i
    have h2 : S.d i = 2 * genus2 L (S.K i) - 2 + (S.indicatorDivisor i).indexWeight := by
      rw [NodalConfiguration.d, Divisor2.degree_add3, hC.degreeAdd]
    refine ⟨D.pos, D.prim, (eq_of_actsLocallyBy G (hPowMul k i φ h e) fun f => ?_).symm, fun P => ?_, fun P => ?_, by omega, by omega,
      by omega⟩
    · rw [mul_comm, pow_mul, D.pow, one_pow]
      rfl
    · rw [hcu]
      split_ifs <;> simp
    · rw [hcu, hcu, ← h.2.2]
      simp only [hPiPowInv]

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms
