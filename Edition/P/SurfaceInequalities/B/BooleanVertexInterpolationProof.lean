/- Reading edition
Computes orders of generator powers and uses existence of sections with prescribed values
on finite sets of points to prove interpolation at boolean vertices.
-/

import P.SurfaceInequalities.L.LocalEstimateStatementCatalog

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open Module ValuedFunctionFields Val
open scoped NNReal Classical

namespace BooleanInterpolationStep

theorem gen_pow_ne_zero_and_order (T : AuxiliaryInputs) {L : Type} [Field L] (S : NodalConfiguration L) (n : ℤ) (β : S.ComponentPlace) :
    S.gen β ^ n ≠ 0 ∧ β.2.order3 (S.gen β ^ n) = (n • (S.X β.1).K + n • S.indicatorDivisor β.1) β.2 := by
  obtain ⟨-, -, hg, -⟩ := T.loc.skel L S
  refine ⟨zpow_ne_zero n (hg β).1, ?_⟩
  rw [β.2.order_zpow2 T.point_bound_inputs.saturated_of_lift_base.existence3 (hg β).1 n, (hg β).2, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

theorem exists_section_with_prescribed_values (T : AuxiliaryInputs) {L : Type} [Field L] (S : NodalConfiguration L) (n : ℤ) (i : S.ι)
    (Z : Finset (Place5 L (S.K i))) (c : Place5 L (S.K i) → L)
    (h : 2 * (genus2 L (S.K i) : ℤ) - 2 + Z.card < n * S.d i) :
    ∃ q ∈ (S.X i).R n (n • S.indicatorDivisor i + (0 : ∀ j, Divisor2 L (S.K j)) i),
      ∀ P ∈ Z, P.val (q * S.gen ⟨i, P⟩ ^ n) = c P := by
  have hDegEq : (n • (S.X i).K + n • S.indicatorDivisor i).indexWeight = n * S.d i := by
    rw [Divisor2.degree_add3, Divisor2.degree_zsmul, Divisor2.degree_zsmul, NodalConfiguration.d, Divisor2.degree_add3]
    ring
  obtain ⟨q, hq, hWitness⟩ := T.point_bound_inputs.form.eval L (S.K i) (n • (S.X i).K + n • S.indicatorDivisor i) Z
    (fun P => S.gen ⟨i, P⟩ ^ n) c (fun P _ => gen_pow_ne_zero_and_order T S n ⟨i, P⟩) (by rw [hDegEq]; exact h)
  refine ⟨q, ?_, hWitness⟩
  simpa only [Frame.R, Pi.zero_apply, add_zero] using hq

theorem card_branch_preimage_eq_valence {L : Type} [Field L] (S : NodalConfiguration L) (i : S.ι) :
    (S.nodeSupport2.preimage (Sigma.mk i) sigma_mk_injective.injOn).card = S.val i := by
  rw [Finset.card_preimage]
  unfold NodalConfiguration.val
  congr 1
  apply Finset.filter_congr
  rintro ⟨j, Q⟩ -
  constructor
  · rintro ⟨P, hP⟩
    exact (congrArg Sigma.fst hP).symm
  · rintro rfl
    exact ⟨Q, rfl⟩

end BooleanInterpolationStep

open BooleanInterpolationStep in
theorem boolean_vertex_interpolation : BooleanInterpolationStep := by
  intro T L _ S E n l hB hE hHyp hn
  obtain ⟨hd, -, -, hSkeletonSpec, hEndpoint, hmem, -⟩ := T.loc.skel L S
  have hEMemPos : ∀ β ∈ E, β ∈ S.nodeSupport2 ∧ 0 < S.d β.1 := fun β hβ => by
    have := hE hβ
    simp only [NodalConfiguration.positiveDegreeBranches, Finset.mem_filter] at this
    exact this
  have hDegZeroExists : ∀ i, S.d i = 0 → ∃ q ∈ (S.X i).R n (n • S.indicatorDivisor i + (0 : ∀ j, Divisor2 L (S.K j)) i),
      ∀ P ∈ (E.image S.other4).preimage (Sigma.mk i) sigma_mk_injective.injOn,
        P.val (q * S.gen ⟨i, P⟩ ^ n) = (-1) ^ n * l (S.other4 ⟨i, P⟩) := by
    intro i hi
    apply exists_section_with_prescribed_values T S n i
    have hg := (hB.1 i).2 hi
    have hcard : ((E.image S.other4).preimage (Sigma.mk i) sigma_mk_injective.injOn).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro P hP P' hP'
      rw [Finset.mem_preimage, Finset.mem_image] at hP hP'
      obtain ⟨β, hBetaMem, hβ⟩ := hP
      obtain ⟨β', hBetaPrime3, hβ'⟩ := hP'
      have hFirst25 := (hEMemPos β hBetaMem).1
      have hBetaPrimeMemSet := (hEMemPos β' hBetaPrime3).1
      obtain ⟨hEndpointLeft, -⟩ := (hEndpoint hB β hFirst25).2 (hE hBetaMem)
      obtain ⟨-, -, -, hiff⟩ := hSkeletonSpec β hFirst25 hEndpointLeft
      have hc := (hiff (S.other4 β') (S.swap_mem_branches_iff.mpr hBetaPrimeMemSet)).mp (by rw [hβ', hβ])
      rcases hc with h | h
      · rw [hβ', hβ] at h
        exact (sigma_mk_injective h).symm
      · exfalso
        exact hHyp β hBetaMem (S.swap_injective2 h ▸ hBetaPrime3)
    rw [hi, mul_zero, hg]
    push_cast
    omega
  choose yb hyb hValNeZero6 using hDegZeroExists
  let y₁ : ∀ i, S.K i := fun i => if h : S.d i = 0 then yb i h else 0
  have hy₁ : ∀ i (h : S.d i = 0), y₁ i = yb i h := fun i h => by simp [y₁, h]
  have hst : ∀ i, 0 < S.d i → ∃ q ∈ (S.X i).R n (n • S.indicatorDivisor i + (0 : ∀ j, Divisor2 L (S.K j)) i),
      ∀ P ∈ S.nodeSupport2.preimage (Sigma.mk i) sigma_mk_injective.injOn,
        P.val (q * S.gen ⟨i, P⟩ ^ n) =
          (-1) ^ n * (S.other4 ⟨i, P⟩).2.val (y₁ (S.other4 ⟨i, P⟩).1 * S.gen (S.other4 ⟨i, P⟩) ^ n) := by
    intro i hi
    apply exists_section_with_prescribed_values T S n i
    rw [card_branch_preimage_eq_valence]
    have := hd i
    nlinarith
  choose choiceRoot hBoundE2 hPreimage7 using hst
  let y : ∀ i, S.K i := fun i => if h : S.d i = 0 then y₁ i else choiceRoot i (lt_of_le_of_ne (hB.1 i).1 (Ne.symm h))
  have hy0 : ∀ i, S.d i = 0 → y i = y₁ i := fun i h => by simp [y, h]
  have hy1 : ∀ i (h : 0 < S.d i), y i = choiceRoot i h := fun i h => by simp [y, h.ne']
  have hDegreeZero : ∀ β ∈ S.nodeSupport2, 0 < S.d β.1 → S.d (S.other4 β).1 = 0 := fun β hβ h => by
    have := (hB.2 (S.other4 β) (S.swap_mem_branches_iff.mpr hβ)).mpr (by rw [S.mapEq]; exact h)
    exact this
  have hNegOnePowSq : ∀ a : L, (-1 : L) ^ n * ((-1) ^ n * a) = a := fun a => by
    rw [← mul_assoc, ← mul_zpow, neg_one_mul, neg_neg, one_zpow, one_mul]
  refine ⟨y, (hmem n 0 y (fun _ _ => by simp)).mpr ⟨fun i => ?_, fun β hβ => ?_⟩, fun β hβ => ?_⟩
  · by_cases h : S.d i = 0
    · rw [hy0 i h, hy₁ i h]
      exact hyb i h
    · rw [hy1 i (lt_of_le_of_ne (hB.1 i).1 (Ne.symm h))]
      exact hBoundE2 i _
  · obtain ⟨i, P⟩ := β
    rcases (hB.1 i).1.eq_or_lt with h | h
    ·
      have hj := (hB.2 ⟨i, P⟩ hβ).mp h.symm
      have hon := S.swap_mem_branches_iff.mpr hβ
      generalize hγ : S.other4 ⟨i, P⟩ = γ at hj hon ⊢
      obtain ⟨j, Q⟩ := γ
      have hγ' : S.other4 ⟨j, Q⟩ = ⟨i, P⟩ := by rw [← hγ, S.mapEq]
      have hWitness := hPreimage7 j hj Q (Finset.mem_preimage.mpr hon)
      rw [hγ'] at hWitness
      show P.val (y i * S.gen ⟨i, P⟩ ^ n) = (-1) ^ n * Q.val (y j * S.gen ⟨j, Q⟩ ^ n)
      rw [hy0 i h.symm, hy1 j hj, hWitness, hNegOnePowSq]
    ·
      have hWitness := hPreimage7 i h P (Finset.mem_preimage.mpr hβ)
      rw [hy1 i h, hy0 _ (hDegreeZero _ hβ h)]
      exact hWitness
  · obtain ⟨hFirst25, hBetaPos⟩ := hEMemPos β hβ
    obtain ⟨i, P⟩ := β
    have hj := hDegreeZero _ hFirst25 hBetaPos
    have hWitness := hPreimage7 i hBetaPos P (Finset.mem_preimage.mpr hFirst25)
    show P.val (y i * S.gen ⟨i, P⟩ ^ n) = l ⟨i, P⟩
    rw [hy1 i hBetaPos, hWitness]
    generalize hγ : S.other4 ⟨i, P⟩ = γ at hj ⊢
    obtain ⟨j, Q⟩ := γ
    have hγ' : S.other4 ⟨j, Q⟩ = ⟨i, P⟩ := by rw [← hγ, S.mapEq]
    have hb := hValNeZero6 j hj Q (Finset.mem_preimage.mpr (Finset.mem_image.mpr ⟨⟨i, P⟩, hβ, hγ⟩))
    rw [hγ'] at hb
    show (-1) ^ n * Q.val (y₁ j * S.gen ⟨j, Q⟩ ^ n) = l ⟨i, P⟩
    rw [hy₁ j hj, hb, hNegOnePowSq]

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
