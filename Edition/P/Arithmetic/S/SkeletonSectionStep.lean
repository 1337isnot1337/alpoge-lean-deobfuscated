/- Reading edition
Proves a step from transport skeleton data, extracting weight equalities, cusp and
generation facts and sections, then assembling the required divisors for each vertex.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

theorem skeleton_section_step_holds : FiberInterpolationStep := by
  intro cl hm hSkel L _ S n m t hsum
  obtain ⟨hSkelBase, hcusp, hgen, -, -, hSkelAux, -⟩ := hm.skel L S
  let E : ∀ v, Divisor2 L (S.K v) := fun v => n • (S.X v).K + (n - 1) • S.indicatorDivisor v
  let T : ∀ v, Finset (Place5 L (S.K v)) := fun v =>
    (S.positiveDegreeBranches.filter fun β => β.1 = v).preimage (fun P : Place5 L (S.K v) => (⟨v, P⟩ : S.ComponentPlace))
      (fun a _ b _ h => by simpa using h)
  have hT : ∀ v P, P ∈ T v ↔ (⟨v, P⟩ : S.ComponentPlace) ∈ S.positiveDegreeBranches := by
    intro v P
    exact ⟨fun h => (Finset.mem_filter.1 (Finset.mem_preimage.1 h)).1,
      fun h => Finset.mem_preimage.2 (Finset.mem_filter.2 ⟨h, rfl⟩)⟩
  have hMemSupp : ∀ v P, P ∈ T v → (⟨v, P⟩ : S.ComponentPlace) ∈ S.nodeSupport2 := fun v P h =>
    (Finset.mem_filter.1 ((hT v P).1 h)).1
  have hE : ∀ v (P : Place5 L (S.K v)), (⟨v, P⟩ : S.ComponentPlace) ∈ S.nodeSupport2 → E v P + 1 = n * ((S.X v).K P + 1) := by
    intro v P hP
    simp only [E, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hcusp, if_pos hP]
    ring
  have hGenPowOrder : ∀ β : S.ComponentPlace, β ∈ S.nodeSupport2 → β.2.order3 (S.gen β ^ n) = n * ((S.X β.1).K β.2 + 1) := by
    intro β hβ
    rw [β.2.order_zpow2 cl.existence3 (hgen β).1, (hgen β).2, hcusp, if_pos hβ]
  have hExistsF : ∀ v, 0 < S.d v → ∃ f ∈ riemannRochSpace2 L (E v), ∀ P ∈ T v, ∀ N ∈ Finset.Icc 1 (m ⟨v, P⟩),
      P.laurentCoeff P.uniformizer5 N (f * S.gen ⟨v, P⟩ ^ n) = t ⟨v, P⟩ N := by
    intro v hWitness
    refine hSkel L (S.K v) (S.X v) (E v) (T v) (fun P => m ⟨v, P⟩) (fun P => S.gen ⟨v, P⟩ ^ n)
      (fun P N => t ⟨v, P⟩ N) ?_ ?_
    · intro P hP
      have hvP := hMemSupp v P hP
      refine ⟨zpow_ne_zero _ (hgen ⟨v, P⟩).1, ?_⟩
      show P.order3 (S.gen ⟨v, P⟩ ^ n) = E v P + 1
      rw [hGenPowOrder ⟨v, P⟩ hvP, hE v P hvP]
    · have hDegE : (E v).indexWeight = 2 * (genus2 L (S.K v) : ℤ) - 2 + (n - 1) * S.d v := by
        have hd : S.d v = ((S.X v).K + S.indicatorDivisor v).indexWeight := rfl
        rw [degree_add3, cl.degreeAdd] at hd
        show (n • (S.X v).K + (n - 1) • S.indicatorDivisor v).indexWeight = _
        rw [degree_add3, degree_zsmul2, degree_zsmul2, cl.degreeAdd, hd]
        ring
      have hs : ∑ P ∈ T v, (m ⟨v, P⟩ : ℤ) = ∑ β ∈ S.positiveDegreeBranches with β.1 = v, (m β : ℤ) := by
        refine Finset.sum_preimage (fun P : Place5 L (S.K v) => (⟨v, P⟩ : S.ComponentPlace)) _ _ (fun β => (m β : ℤ)) fun β hβ hr => absurd ?_ hr
        obtain ⟨w, P⟩ := β
        have hw : w = v := (Finset.mem_filter.1 hβ).2
        subst hw
        exact ⟨P, rfl⟩
      have key : 2 * (genus2 L (S.K v) : ℤ) - 2 < (E v).indexWeight - ∑ P ∈ T v, (m ⟨v, P⟩ : ℤ) := by
        rw [hDegE, hs]
        linarith [hsum v hWitness]
      exact_mod_cast key
  choose f hFunctionMem hfc using hExistsF
  let y : ∀ i, S.K i := fun v => if h : 0 < S.d v then f v h else 0
  have hVanish : ∀ β ∈ S.nodeSupport2, β.2.val (y β.1 * S.gen β ^ n) = 0 := by
    intro β hβ
    apply β.2.val_eq_measure cl.existence3 cl.dualSpan cl.valZero cl.valMul
    rw [map_zero, sub_zero]
    by_cases h : 0 < S.d β.1
    · have hy : y β.1 = f β.1 h := dif_pos h
      rw [hy]
      have hf := hFunctionMem β.1 h
      rw [cl.spaceMono] at hf
      have hg : β.2.OrderAtLeast3 (n * ((S.X β.1).K β.2 + 1)) (S.gen β ^ n) := Or.inr (hGenPowOrder β hβ).ge
      have h1 := β.2.bounded_mul67 cl.existence3 (hf β.2) hg
      refine β.2.bounded_mono232 (le_of_eq ?_) h1
      have := hE β.1 β.2 hβ
      linarith
    · have hy : y β.1 = 0 := dif_neg h
      rw [hy, zero_mul]
      exact β.2.upperTail_zero2 1
  refine ⟨y, (hSkelAux n 0 y (fun β _ => by simp)).2 ⟨fun v => ?_, fun β hβ => ?_⟩, fun β hβ N hN => ?_⟩
  · by_cases h : 0 < S.d v
    · have hy : y v = f v h := dif_pos h
      rw [hy]
      have hle : E v ≤ n • (S.X v).K + (n • S.indicatorDivisor v + (0 : ∀ i, Divisor2 L (S.K i)) v) := fun P => by
        simp only [E, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hcusp, Pi.zero_apply,
          add_zero]
        split_ifs <;> linarith
      exact riemann_roch_space_mono cl.spaceMono hle (hFunctionMem v h)
    · have hy : y v = 0 := dif_neg h
      rw [hy]
      exact Submodule.zero_mem _
  · rw [hVanish β hβ, hVanish (S.other4 β) (S.swap_mem_branches_iff.2 hβ), mul_zero]
  · obtain ⟨v, P⟩ := β
    have hWitness : 0 < S.d v := (Finset.mem_filter.1 hβ).2
    have hPMemT : P ∈ T v := (hT v P).2 hβ
    have hy : y v = f v hWitness := dif_pos hWitness
    show P.laurentCoeff P.uniformizer5 N (y v * S.gen ⟨v, P⟩ ^ n) = t ⟨v, P⟩ N
    rw [hy]
    exact hfc v hWitness P hPMemT N hN

end ArithmeticCore.ValuedFunctionFields.riemannRoch
