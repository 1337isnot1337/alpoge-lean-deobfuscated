/- Reading edition
Combines specification and auxiliary inputs to bound sections of prescribed order at a
place of a model, assembling a slope estimate from the given hypotheses.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

theorem section_spec_bound_at_place : DiagonalOrderStep := by
  intro cl hK hSK hSBasic hStandard hSSpec hCAux k F _ _ _ _ X hg Q hS Δ hΔ o m i hm s hs hs0 P hP
  have hKSpec := (hK k F X).2
  obtain ⟨inj, hInjSpec, -⟩ := hSBasic k F X hg Q
  obtain ⟨K0, -, unit, -⟩ := (hSK k F X hg Q).2 P hP
  have hStandardPart := (hStandard k F X hg Q Δ hΔ i).1
  have hg' : (2 : ℤ) ≤ genus2 k F := by exact_mod_cast hg
  have hι : Q.ι s ≠ 0 := (map_ne_zero_iff _ inj).2 hs0
  have reg : ∀ R, Q.IsRegularOnSecondFactor R → ∀ t, R.OrderAtLeast3 0 (Q.ι t) := fun R hR t => box_induction_on (p := fun t => R.OrderAtLeast3 0 (Q.ι t))
    (fun u _ q _ => by simpa [Q.iota_tmul] using R.bounded_mul67 cl.existence3 (R.ordGe_zero_algebraMap cl.valZero (Q.i u)) (hR q))
    (fun s s' h h' => by rw [map_add]; exact cl.dualSpan _ _ R 0 _ _ h h') (mem_box_top t)
  have lift : ∀ (n : ℤ) (E : Divisor2 k F), ∀ t ∈ box (riemannRochSpace2 k E) (riemannRochSpace2 k E), genus2 k F + E.indexWeight ≤ n * (2 * genus2 k F - 2) →
      Δ.OrderAtLeast3 i (Q.ι t) → Q.ι t ≠ 0 → ∃ s' ∈ jetTensorSpace X n n i, s' ≠ 0 ∧ P.order3 (Q.ι s') = P.order3 (Q.ι t) := by
    intro n E t ht hd h1 h2
    obtain ⟨η, hη, hEtaBound⟩ := (hKSpec (n • X.K + 0 - E)).2.2.2.1 (by rw [degree_sub, add_zero, degree_zsmul2, cl.degreeAdd]; omega)
    have mul : ∀ f ∈ riemannRochSpace2 k E, η * f ∈ X.R n 0 := fun f hf => by
      simpa only [sub_add_cancel, Frame.R] using (hKSpec _).2.1 E η hη f hf
    have h3 : Q.j η ≠ 0 := by simpa using hEtaBound
    have h4 : Q.i η ≠ 0 := by simpa using hEtaBound
    refine ⟨η ⊗ₜ η * t, ⟨tmul_mul_mem_box mul mul ht, (hStandardPart _).2 ?_⟩, fun h => ?_, ?_⟩
    · simpa only [map_mul, zero_add] using Δ.bounded_mul67 cl.existence3 (reg Δ hΔ.1 (η ⊗ₜ η)) h1
    · have := congrArg Q.ι h
      simp [Q.iota_tmul, hEtaBound, h2] at this
    · rw [map_mul, Q.iota_tmul, mul_assoc, P.order_const_mul cl.existence3 cl.valZero h4, cl.existence3 _ _ P _ _ h3 h2, unit,
        zero_add]
  have low := (P.upperTail_iff_of_ne_zero hι).1 (reg P hP s)
  have high : P.order3 (Q.ι s) ≤ 6 * genus2 k F - 6 := by
    obtain ⟨s', h1, h2, h3⟩ := lift 3 _ s hs.1 (by rw [degree_single7]; omega) ((hStandardPart _).1 hs.2) hι
    have := ((hK _ _ Q.Y).2 _).2.2.2.2.2.1 _ (hInjSpec 3 s' (box_mono le_top le_rfl h1.1))
      ((map_ne_zero_iff _ inj).2 h2) {P}
    rw [Finset.sum_singleton, add_zero, degree_zsmul2, cl.degreeAdd, Q.genus_eq, Finsupp.smul_apply, K0, smul_zero, h3] at this
    omega
  refine ⟨⟨low, high⟩, lift 12 _ s hs.1 (by rw [degree_single7]; omega) ((hStandardPart _).1 hs.2) hι, fun hMem => ?_⟩
  obtain ⟨tan, cross⟩ := hCAux k F X hg Q Δ hΔ
  obtain ⟨y, hy⟩ := cross P hP hMem
  obtain ⟨d, a, ha⟩ := hS y
  obtain ⟨a', A, hA⟩ := Q.exists_dualising_nodal_derivation2 d a ha.1
  have iter : ∀ n : ℕ, n ≤ P.order3 (Q.ι s) → ∃ t ∈ box (riemannRochSpace2 k (.single o (m + n) + .single y (2 * n)))
      (riemannRochSpace2 k (.single o (m + n) + .single y (2 * n))),
        Δ.OrderAtLeast3 i (Q.ι t) ∧ Q.ι t ≠ 0 ∧ P.order3 (Q.ι t) = P.order3 (Q.ι s) - n := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨s, by simpa using hs.1, (hStandardPart _).1 hs.2, hι, by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨t, ht, h1, h2, h3⟩ := ih (by omega)
      obtain ⟨t', ht', e⟩ := hSSpec k F X hg Q o y d a a' A ha hA _ _ t ht
      obtain ⟨h4, h5⟩ := hy d a a' A ha hA (Q.ι t) (by omega)
      refine ⟨t', ?_, e ▸ tan a a' A hA _ _ h1, e ▸ h4, by rw [e]; omega⟩
      simpa only [Nat.cast_succ, mul_add, mul_one, add_assoc] using ht'
  obtain ⟨t, ht, h1, h2, h3⟩ := iter (P.order3 (Q.ι s)).toNat (by omega)
  obtain ⟨s', h4, h5, hLift⟩ := lift 12 _ t ht (by rw [degree_add3, degree_single7, degree_single7]; omega) h1 h2
  exact ⟨s', h4, h5, by omega⟩

end ArithmeticCore.ValuedFunctionFields.riemannRoch
