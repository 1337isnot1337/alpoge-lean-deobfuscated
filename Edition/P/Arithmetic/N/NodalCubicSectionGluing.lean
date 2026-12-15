/- Reading edition
Builds sections on nodal configurations by twisting with three times the canonical plus
node divisor, checking node coefficients, interpolating prescribed values, and gluing
compatible local sections into the coefficient space.
-/

import P.Arithmetic.H.HeightInequalityFramework
import P.Arithmetic.D.DivisorSectionInterpolation

namespace ArithmeticCore.ValuedFunctionFields.Height

open scoped Classical

namespace NodalGluing

variable {L : Type} [Field L] (S : NodalConfiguration L)

noncomputable def tripleCanonicalNodeDivisor (i : S.ι) : Divisor2 L (S.K i) := (3 : ℤ) • (S.X i).K + (3 : ℤ) • S.indicatorDivisor i

theorem gen_cube_ne_zero_and_order_eq (hC : FunctionFieldInputs) (hM : ModelProperties) (i : S.ι) (P : Place5 L (S.K i)) :
    S.gen ⟨i, P⟩ ^ (3 : ℤ) ≠ 0 ∧ P.order3 (S.gen ⟨i, P⟩ ^ (3 : ℤ)) = tripleCanonicalNodeDivisor S i P := by
  obtain ⟨h0, hSkel⟩ := (hM.skel L S).2.2.1 ⟨i, P⟩
  refine ⟨zpow_ne_zero _ h0, ?_⟩
  rw [P.order_zpow2 hC.existence3 h0, hSkel]
  simp [tripleCanonicalNodeDivisor]
  ring

theorem nodeDivisor_coeff_eq_one_of_mem_support (hM : ModelProperties) (i : S.ι) : ∀ P ∈ (S.indicatorDivisor i).support, S.indicatorDivisor i P = 1 := by
  intro P hP
  rw [Finsupp.mem_support_iff, (hM.skel L S).2.1 i P] at hP
  rw [(hM.skel L S).2.1 i P]
  split_ifs at hP ⊢ <;> simp_all

theorem mem_nodeDivisor_support_of_mem_branch (hM : ModelProperties) {δ : S.ComponentPlace} (hδ : δ ∈ S.nodeSupport2) : δ.2 ∈ (S.indicatorDivisor δ.1).support := by
  rw [Finsupp.mem_support_iff, (hM.skel L S).2.1 δ.1 δ.2]
  simp [hδ]

theorem mem_coefficientSpace_of_node_compat (y : ∀ i, S.K i) (hy : ∀ i, y i ∈ riemannRochSpace2 L (tripleCanonicalNodeDivisor S i))
    (hnd : ∀ δ ∈ S.nodeSupport2, δ.2.val (y δ.1 * S.gen δ ^ (3 : ℤ)) =
      (-1) ^ (3 : ℤ) * (S.other4 δ).2.val (y (S.other4 δ).1 * S.gen (S.other4 δ) ^ (3 : ℤ))) : y ∈ S.gluedDifferentials 3 0 :=
  Submodule.subset_span ⟨fun i => by simpa [Frame.R, tripleCanonicalNodeDivisor] using hy i, hnd⟩

theorem exists_section_with_prescribed_values2 (hC : FunctionFieldInputs) (hM : ModelProperties) (i : S.ι) (hi : 0 < S.d i) (B : Divisor2 L (S.K i))
    (hB : ∀ P ∈ B.support, B P = 1) (hWeightLe17 : B.indexWeight ≤ (S.indicatorDivisor i).indexWeight + 1) (c : Place5 L (S.K i) → L) :
    ∃ f ∈ riemannRochSpace2 L (tripleCanonicalNodeDivisor S i), ∀ P ∈ B.support, P.OrderAtLeast3 0 (f * S.gen ⟨i, P⟩ ^ (3 : ℤ)) ∧
      P.val (f * S.gen ⟨i, P⟩ ^ (3 : ℤ)) = c P :=
  exists_section_interpolating_values hC (tripleCanonicalNodeDivisor S i) B hB (by
    have hK := hC.degreeAdd L (S.K i) (S.X i)
    have hd : S.d i = ((S.X i).K).indexWeight + (S.indicatorDivisor i).indexWeight := Divisor2.degree_add3 _ _
    rw [tripleCanonicalNodeDivisor, Divisor2.degree_sub, Divisor2.degree_add3, Divisor2.degree_zsmul, Divisor2.degree_zsmul]
    omega) (fun P => S.gen ⟨i, P⟩ ^ (3 : ℤ)) (fun P _ => gen_cube_ne_zero_and_order_eq S hC hM i P) c

theorem scheme_geometric_inputs (hC : FunctionFieldInputs) (hM : ModelProperties) (hS : S.IsStableDegreeData) (j : S.ι) (hj : S.d j = 0) :
    ∃ y ∈ S.gluedDifferentials 3 0, (∀ i (P : Place5 L (S.K i)), P.OrderAtLeast3 0 (y i * S.gen ⟨i, P⟩ ^ (3 : ℤ))) ∧
      (∀ δ ∈ S.nodeSupport2, δ.2.val (y δ.1 * S.gen δ ^ (3 : ℤ)) =
        (-1) ^ (3 : ℤ) * (S.other4 δ).2.val (y (S.other4 δ).1 * S.gen (S.other4 δ) ^ (3 : ℤ))) ∧
      y j ≠ 0 ∧ ∀ P : Place5 L (S.K j), P.order3 (y j * S.gen ⟨j, P⟩ ^ (3 : ℤ)) = 0 := by
  obtain ⟨hd, hDegIff⟩ := hS
  obtain ⟨s, hs, hs0, hsP⟩ := exists_section_of_genus_zero_degree_zero hC (tripleCanonicalNodeDivisor S j) ((hd j).2 hj) (by
    have h : S.d j = ((S.X j).K).indexWeight + (S.indicatorDivisor j).indexWeight := Divisor2.degree_add3 _ _
    rw [tripleCanonicalNodeDivisor, Divisor2.degree_add3, Divisor2.degree_zsmul, Divisor2.degree_zsmul]
    omega)
  let z : ∀ i, S.K i := Pi.single j s
  have hExistsF : ∀ i, ∃ f : S.K i, 0 < S.d i → f ∈ riemannRochSpace2 L (tripleCanonicalNodeDivisor S i) ∧ ∀ P ∈ (S.indicatorDivisor i).support,
      P.OrderAtLeast3 0 (f * S.gen ⟨i, P⟩ ^ (3 : ℤ)) ∧ P.val (f * S.gen ⟨i, P⟩ ^ (3 : ℤ)) =
        -(S.other4 ⟨i, P⟩).2.val (z (S.other4 ⟨i, P⟩).1 * S.gen (S.other4 ⟨i, P⟩) ^ (3 : ℤ)) := fun i => by
    by_cases hi : 0 < S.d i
    · obtain ⟨f, hf, hfv⟩ := exists_section_with_prescribed_values2 S hC hM i hi (S.indicatorDivisor i) (nodeDivisor_coeff_eq_one_of_mem_support S hM i) (by omega) _
      exact ⟨f, fun _ => ⟨hf, hfv⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose f hf using hExistsF
  let y : ∀ i, S.K i := fun i => if 0 < S.d i then f i else z i
  have hCoordsMem2 : ∀ i, y i ∈ riemannRochSpace2 L (tripleCanonicalNodeDivisor S i) := fun i => by
    by_cases hi : 0 < S.d i
    · simp only [y, hi, ↓reduceIte]
      exact (hf i hi).1
    · simp only [y, hi, z, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        simpa using hs
      · rw [Pi.single_eq_of_ne hij]
        exact Submodule.zero_mem _
  have hyj : y j = s := by simp [y, hj, z]
  have hnd : ∀ δ ∈ S.nodeSupport2, δ.2.val (y δ.1 * S.gen δ ^ (3 : ℤ)) =
      (-1) ^ (3 : ℤ) * (S.other4 δ).2.val (y (S.other4 δ).1 * S.gen (S.other4 δ) ^ (3 : ℤ)) := by
    intro δ hδ
    by_cases hi : 0 < S.d δ.1
    · have hDegPos21 : ¬ 0 < S.d (S.other4 δ).1 := fun h => by have := (hDegIff δ hδ).mpr h; omega
      have := ((hf δ.1 hi).2 δ.2 (mem_nodeDivisor_support_of_mem_branch S hM hδ)).2
      simp only [y, hi, hDegPos21, ↓reduceIte]
      rw [this]
      norm_num
    · have hdZero : S.d δ.1 = 0 := le_antisymm (not_lt.mp hi) (hd δ.1).1
      have hDegPos21 : 0 < S.d (S.other4 δ).1 := (hDegIff δ hδ).mp hdZero
      have := ((hf _ hDegPos21).2 _ (mem_nodeDivisor_support_of_mem_branch S hM (S.swap_mem_branches_iff.mpr hδ))).2
      simp only [y, hi, hDegPos21, ↓reduceIte]
      rw [this, S.mapEq]
      norm_num
  refine ⟨y, mem_coefficientSpace_of_node_compat S y hCoordsMem2 hnd, fun i P => order_nonneg_mul_of_mem_riemann_roch_space hC (hCoordsMem2 i) (gen_cube_ne_zero_and_order_eq S hC hM i P).2, hnd,
    hyj ▸ hs0, fun P => ?_⟩
  rw [hyj, hC.existence3 L (S.K j) P _ _ hs0 (gen_cube_ne_zero_and_order_eq S hC hM j P).1, hsP, (gen_cube_ne_zero_and_order_eq S hC hM j P).2]
  ring

end NodalGluing

open NodalGluing in
theorem nodal_section_gluing_holds : CubicSectionStep := by
  intro hC hM L _ S hS β
  obtain ⟨hd, hDegIff⟩ := hS
  have h3 : S.gen β ^ 3 = S.gen β ^ (3 : ℤ) := (zpow_ofNat _ 3).symm
  rw [h3]
  by_cases hcNe9 : S.d β.1 = 0
  · obtain ⟨y, hy, -, -, hy0, hyo⟩ := scheme_geometric_inputs S hC hM ⟨hd, hDegIff⟩ β.1 hcNe9
    exact ⟨y, hy, hy0, hyo β.2⟩
  by_cases hn : β ∈ S.nodeSupport2
  · have hj : S.d (S.other4 β).1 = 0 := by
      have h2 := hDegIff β hn
      have := (hd (S.other4 β).1).1
      by_contra h
      exact hcNe9 (h2.mpr (lt_of_le_of_ne this (Ne.symm h)))
    obtain ⟨y, hy, hreg, hnd, hy0, hyo⟩ := scheme_geometric_inputs S hC hM ⟨hd, hDegIff⟩ _ hj
    have hValNe : (S.other4 β).2.val (y (S.other4 β).1 * S.gen (S.other4 β) ^ (3 : ℤ)) ≠ 0 := by
      have hp := hyo (S.other4 β).2
      have h0 : y (S.other4 β).1 * S.gen (S.other4 β) ^ (3 : ℤ) ≠ 0 :=
        mul_ne_zero hy0 (gen_cube_ne_zero_and_order_eq S hC hM _ (S.other4 β).2).1
      exact ((S.other4 β).2.val_ne_zero_iff2 hC h0 (Or.inr hp.ge)).mpr hp
    have hValNeZero11 : β.2.val (y β.1 * S.gen β ^ (3 : ℤ)) ≠ 0 := by
      rw [hnd β hn]
      simpa using hValNe
    have h0 : y β.1 * S.gen β ^ (3 : ℤ) ≠ 0 := fun h => hValNeZero11 (by rw [h]; exact val_zero2 hC _)
    exact ⟨y, hy, left_ne_zero_of_mul h0, (β.2.val_ne_zero_iff2 hC h0 (hreg β.1 β.2)).mp hValNeZero11⟩
  have hi : 0 < S.d β.1 := lt_of_le_of_ne (hd β.1).1 (Ne.symm hcNe9)
  have hNodeZero : S.indicatorDivisor β.1 β.2 = 0 := by
    rw [(hM.skel L S).2.1 β.1 β.2]
    simp [hn]
  set B : Divisor2 L (S.K β.1) := S.indicatorDivisor β.1 + Finsupp.single β.2 1 with hSupport47
  have hB : ∀ P ∈ B.support, B P = 1 := by
    intro P hP
    by_cases hBetaAux5 : P = β.2
    · subst hBetaAux5
      simp [hSupport47, hNodeZero]
    · rw [Finsupp.mem_support_iff] at hP
      simp only [hSupport47, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Ne.symm hBetaAux5, ↓reduceIte,
        add_zero] at hP ⊢
      exact nodeDivisor_coeff_eq_one_of_mem_support S hM β.1 P (Finsupp.mem_support_iff.mpr hP)
  obtain ⟨f, hf, hfv⟩ := exists_section_with_prescribed_values2 S hC hM β.1 hi _ hB
    (by rw [hSupport47, Divisor2.degree_add3, degree_single6]) (fun P => if P = β.2 then 1 else 0)
  have hsupp : ∀ P, S.indicatorDivisor β.1 P ≠ 0 → P ∈ B.support := by
    intro P hP
    by_cases hBetaAux5 : P = β.2
    · subst hBetaAux5; simp [hSupport47, hNodeZero]
    · rw [Finsupp.mem_support_iff]
      simpa [hSupport47, Finsupp.single_apply, Ne.symm hBetaAux5] using hP
  let y : ∀ i, S.K i := Pi.single β.1 f
  have hValZero : ∀ δ ∈ S.nodeSupport2, δ.2.val (y δ.1 * S.gen δ ^ (3 : ℤ)) = 0 := by
    rintro ⟨j, P⟩ hδ
    obtain rfl | hj := eq_or_ne j β.1
    · have hP : P ≠ β.2 := fun h => hn (by subst h; exact hδ)
      have hc := (hfv P (hsupp P (by rw [nodeDivisor_coeff_eq_one_of_mem_support S hM _ P (mem_nodeDivisor_support_of_mem_branch S hM hδ)]; norm_num))).2
      simp only [y, Pi.single_eq_same]
      simp only [hc, hP, ↓reduceIte]
    · simp only [y, Pi.single_eq_of_ne hj, zero_mul]
      exact val_zero2 hC _
  have hCoordsMem2 : ∀ i, y i ∈ riemannRochSpace2 L (tripleCanonicalNodeDivisor S i) := fun i => by
    obtain rfl | hij := eq_or_ne i β.1
    · simpa [y] using hf
    · simp only [y, Pi.single_eq_of_ne hij]
      exact Submodule.zero_mem _
  have hy := mem_coefficientSpace_of_node_compat S y hCoordsMem2 fun δ hδ => by
    rw [hValZero δ hδ, hValZero _ (S.swap_mem_branches_iff.mpr hδ), mul_zero]
  have hMemSupport : β.2 ∈ B.support := by simp [hSupport47, hNodeZero]
  obtain ⟨hreg, hValNeZero11⟩ := hfv β.2 hMemSupport
  simp only [↓reduceIte] at hValNeZero11
  have h0 : f * S.gen β ^ (3 : ℤ) ≠ 0 := fun h => by rw [h, val_zero2 hC] at hValNeZero11; exact zero_ne_one hValNeZero11
  refine ⟨y, hy, ?_, ?_⟩
  · simpa [y] using left_ne_zero_of_mul h0
  · simp only [y, Pi.single_eq_same]
    exact (β.2.val_ne_zero_iff2 hC h0 hreg).mp (by rw [hValNeZero11]; exact one_ne_zero)

end ArithmeticCore.ValuedFunctionFields.Height
