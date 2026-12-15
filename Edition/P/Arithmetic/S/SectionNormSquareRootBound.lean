/- Reading edition
Uses the standard frame package and several analytic inputs to bound nonzero sections of a
submodule at a place, extracting a square root style estimate from submodule membership.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

theorem section_bound_of_sqrt_le : OrderTransferStep := by
  intro hC basicFacts hN hL hK hKAux k F _ _ _ _ X hg Q E i hE s hs hs0 P' P hP
  obtain ⟨hs1, hsMem⟩ := Submodule.mem_inf.1 hs
  obtain ⟨r, u, q, hu, hq, huSpan, hqAux, rfl⟩ := hN k F F (riemannRochSpace2 k E) (riemannRochSpace2 k E) _ hs1
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h; simp at hs0
    · exact h
  have hqNe : ∀ l, q l ≠ 0 := fun l => hq.ne_zero l
  obtain ⟨l₀, -, hl₀⟩ :=
    Finset.exists_min_image Finset.univ (fun l => P.order3 (q l)) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  set e := P.order3 (q l₀) with he
  have heLe : ∀ l, e ≤ P.order3 (q l) := fun l => hl₀ l (Finset.mem_univ _)
  obtain ⟨-, -, hPointSpec11⟩ := (hK k F X hg Q).1 P' P hP
  have hM := hC.existence3
  have hTailPreserve : ∀ f, P.OrderAtLeast3 0 f → P'.OrderAtLeast3 0 (Q.j f) := by
    intro f hf
    by_cases h0 : f = 0
    · left; rw [h0, map_zero]
    · right; rw [hP f]; exact (P.upperTail_iff_of_ne_zero h0).1 hf
  have hjNe : ∀ f, f ≠ 0 → Q.j f ≠ 0 := fun f h0 h => h0 (Q.j.toRingHom.injective (by simpa using h))
  set t := P.uniformizer5 with htDef2
  have ht : P.order3 t = 1 := P.order_uniformizer hC.valNeZero
  have htNe : t ≠ 0 := P.uniformizer_ne_zero4 hC.valNeZero
  set q' : Fin r → F := fun l => q l * t ^ (-e) with hMulEq10
  have hqScaledNe : ∀ l, q' l ≠ 0 := fun l => mul_ne_zero (hqNe l) (zpow_ne_zero _ htNe)
  have hOrderSub : ∀ l, P.order3 (q' l) = P.order3 (q l) - e := fun l => by
    show P.order3 (q l * t ^ (-e)) = _
    rw [hM k F P _ _ (hqNe l) (zpow_ne_zero _ htNe), P.order_zpow2 hM htNe, ht]; ring
  have hUpperTail4 : ∀ l, P.OrderAtLeast3 0 (q' l) := fun l => (P.upperTail_iff_of_ne_zero (hqScaledNe l)).2 (by rw [hOrderSub]; linarith [heLe l])
  have hqEq : ∀ l, q l = q' l * t ^ e := fun l => by
    rw [hMulEq10, mul_assoc, ← zpow_add₀ htNe, neg_add_cancel, zpow_zero, mul_one]
  set c : Fin r → k := fun l => P.val (q' l) with hcEq
  have hc0 : c l₀ ≠ 0 := by
    intro h
    have := P.sub_val_upperTail hC.valMul (hUpperTail4 l₀)
    rw [show P.val (q' l₀) = 0 from h, map_zero, sub_zero, P.upperTail_iff_of_ne_zero (hqScaledNe l₀), hOrderSub] at this
    omega
  set w : Q.G := ∑ l, algebraMap Q.Φ Q.G (Q.i (u l)) * Q.j (q' l) with hwDef
  have hIotaEq : Q.ι (∑ l, u l ⊗ₜ[k] q l) = Q.j t ^ e * w := by
    rw [hwDef, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [BaseChangeData.iota_tmul, hqEq l, map_mul, map_zpow₀]
    ring
  have hwTail : P'.OrderAtLeast3 0 w := P'.bounded_sum27 hC.dualSpan _ 0 _ fun l _ => by
    simpa using P'.bounded_mul67 hM (P'.ordGe_zero_algebraMap hC.valZero _) (hTailPreserve _ (hUpperTail4 l))
  have hValW : P'.val w = Q.i (∑ l, c l • u l) := by
    rw [map_sum]
    apply P'.val_eq_measure hM hC.dualSpan hC.valZero hC.valMul
    have e1 : w - algebraMap Q.Φ Q.G (∑ l, Q.i (c l • u l)) = ∑ l, algebraMap Q.Φ Q.G (Q.i (u l)) *
        (Q.j (q' l) - algebraMap Q.Φ Q.G (P'.val (Q.j (q' l)))) := by
      rw [hwDef, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hPointSpec11 _ (hUpperTail4 l), map_smul, Algebra.smul_def, hcEq]
      simp only [map_mul, mul_sub]
      ring
    rw [e1]
    refine P'.bounded_sum27 hC.dualSpan _ 1 _ fun l _ => ?_
    simpa using P'.bounded_mul67 hM (P'.ordGe_zero_algebraMap hC.valZero _) (P'.sub_val_upperTail hC.valMul (hTailPreserve _ (hUpperTail4 l)))
  have hValWNe : P'.val w ≠ 0 := by
    rw [hValW]
    intro h
    have h2 : ∑ l, c l • u l = 0 := Q.i.toRingHom.injective (by simpa using h)
    exact hc0 (Fintype.linearIndependent_iff.1 hu c h2 l₀)
  have hw0 : w ≠ 0 := fun h => hValWNe (by
    rw [h]; exact P'.val_eq_measure hM hC.dualSpan hC.valZero hC.valMul (c := 0) (Or.inl (by simp)))
  have hwOrderZero : P'.order3 w = 0 := by
    have h0 := (P'.upperTail_iff_of_ne_zero hw0).1 hwTail
    by_contra hNonzero
    apply hValWNe
    exact P'.val_eq_measure hM hC.dualSpan hC.valZero hC.valMul (c := 0) (Or.inr (by rw [map_zero, sub_zero]; omega))
  have hMapPowNeZero : Q.j t ^ e ≠ 0 := zpow_ne_zero _ (hjNe t htNe)
  have hTensorOrder : P'.order3 (Q.ι (∑ l, u l ⊗ₜ[k] q l)) = e := by
    rw [hIotaEq, hM Q.Φ Q.G P' _ _ hMapPowNeZero hw0, P'.order_zpow2 hM (hjNe t htNe), hP t, ht, hwOrderZero]
    ring
  have hIotaNe : Q.ι (∑ l, u l ⊗ₜ[k] q l) ≠ 0 := by rw [hIotaEq]; exact mul_ne_zero hMapPowNeZero hw0
  have hNegLe : -E P ≤ e := (P.upperTail_iff_of_ne_zero (hqNe l₀)).1 ((hC.spaceMono k F _ _).1 (hqAux l₀) P)
  set E₁ : Divisor2 k F := E + Finsupp.single P (-e - E P) with hWithin
  have hqMemStage : ∀ l, q l ∈ riemannRochSpace2 k E₁ := by
    intro l
    refine (hC.spaceMono k F _ _).2 fun P'' => ?_
    by_cases hPEq18 : P'' = P
    · rw [hPEq18, hWithin, Finsupp.add_apply, Finsupp.single_eq_same]
      exact (P.upperTail_iff_of_ne_zero (hqNe l)).2 (by have := heLe l; omega)
    · rw [hWithin, Finsupp.add_apply, Finsupp.single_eq_of_ne hPEq18, add_zero]
      exact (hC.spaceMono k F _ _).1 (hqAux l) P''
  set D₀ : Divisor2 k F := (12 : ℤ) • X.K - E with hDZeroEq
  set D₁ : Divisor2 k F := (12 : ℤ) • X.K - E₁ with hDegreeEq15
  have hTwoLe : (2 : ℤ) ≤ genus2 k F := by exact_mod_cast hg
  have hCanonical := hC.degreeAdd k F X
  have hDZeroWeight : D₀.indexWeight = 12 * (2 * genus2 k F - 2) - E.indexWeight := by rw [hDZeroEq, degree_sub, degree_zsmul2, hCanonical]
  have hDOneWeight : D₁.indexWeight = 12 * (2 * genus2 k F - 2) - (E.indexWeight - e - E P) := by
    rw [hDegreeEq15, hWithin, degree_sub, degree_zsmul2, hCanonical, degree_add3, degree_single7]; ring
  obtain ⟨-, -, -, hDZeroProp, -, -, -⟩ := (basicFacts k F X).2 D₀
  obtain ⟨η, hη, hEta⟩ := hDZeroProp (by rw [hDZeroWeight]; linarith)
  obtain ⟨-, -, -, -, hDOneProp, -, -⟩ := (basicFacts k F X).2 D₁
  obtain ⟨η', hEtaMem, hEtaAux, hEtaSpec7⟩ := hDOneProp (by rw [hDOneWeight]; linarith) P
  have hDivisorAtPoint : D₁ P = 12 * X.K P + e := by
    rw [hDegreeEq15, hWithin]
    simp [Finsupp.single_eq_same]
  refine ⟨η ⊗ₜ[k] η' * ∑ l, u l ⊗ₜ[k] q l, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun l _ => ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    refine tmul_mem_box ?_ ?_
    · have := ((basicFacts k F X).2 D₀).2.1 E η hη (u l) (huSpan l)
      rwa [hDZeroEq, sub_add_cancel, ← add_zero ((12 : ℤ) • X.K)] at this
    · have := ((basicFacts k F X).2 D₁).2.1 E₁ η' hEtaMem (q l) (hqMemStage l)
      rwa [hDegreeEq15, sub_add_cancel, ← add_zero ((12 : ℤ) • X.K)] at this
  · have := (hL k F X.D 1 η η' i _ hsMem).1
    rwa [one_smul] at this
  · have hMapEtaNeZero : algebraMap Q.Φ Q.G (Q.i η) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap Q.Φ Q.G).injective]
      exact fun h => hEta (Q.i.toRingHom.injective (by simpa using h))
    intro h
    have := congrArg Q.ι h
    rw [map_mul, BaseChangeData.iota_tmul, map_zero] at this
    exact mul_ne_zero (mul_ne_zero hMapEtaNeZero (hjNe η' hEtaAux)) hIotaNe this
  · have hMapEtaNeZero : Q.i η ≠ 0 := fun h => hEta (Q.i.toRingHom.injective (by simpa using h))
    have hc : algebraMap Q.Φ Q.G (Q.i η) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap Q.Φ Q.G).injective]; exact hMapEtaNeZero
    rw [map_mul, BaseChangeData.iota_tmul, hM Q.Φ Q.G P' _ _ (mul_ne_zero hc (hjNe η' hEtaAux)) hIotaNe,
      hM Q.Φ Q.G P' _ _ hc (hjNe η' hEtaAux), hC.valZero Q.Φ Q.G P' _ hMapEtaNeZero, hP η', hTensorOrder]
    rw [hDivisorAtPoint] at hEtaSpec7
    linarith

end ArithmeticCore.ValuedFunctionFields.riemannRoch
