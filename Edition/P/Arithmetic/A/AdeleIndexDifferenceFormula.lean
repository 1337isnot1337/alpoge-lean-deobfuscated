/- Reading edition
Uses leading coefficients at a place to compare adele spaces of divisors differing by one
point, then inducts on degree to express index differences via degree minus section
dimension changes.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

namespace AdeleIndexFormula

private noncomputable def leadingCoeffAt (P : Place5 k F) (n : ℤ) (α : Place5 k F → F) : k :=
  P.val (P.uniformizer5 ^ n * α P)

private noncomputable def singlePoleAdele (P : Place5 k F) (n : ℤ) : Place5 k F → F :=
  fun Q => if Q = P then P.uniformizer5 ^ n else 0

private theorem mem_divisor_family_iff (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) {E : Divisor2 k F}
    {α : Place5 k F → F} : α ∈ boundedRepartitions E ↔ ∀ P : Place5 k F, P.OrderAtLeast3 (-(E P)) (α P) := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => intro P; exact P.upperTail_zero2 _
    | add x y _ _ hx hy => intro P; exact hA k F P _ _ _ (hx P) (hy P)
    | smul c x _ hx =>
      intro P
      have h := P.bounded_mul67 hM (P.ordGe_zero_algebraMap hC c) (hx P)
      simp only [zero_add] at h
      simpa only [Pi.smul_apply, Algebra.smul_def] using h
  · intro h
    exact Submodule.subset_span h

private theorem divisor_family_mono {D E : Divisor2 k F} (h : D ≤ E) : boundedRepartitions D ≤ boundedRepartitions E :=
  Submodule.span_mono fun _ hα P => P.bounded_mono232 (neg_le_neg (h P)) (hα P)

omit [IsCurveFunctionField k F] in
private theorem mem_diagonal_iff2 {g : Place5 k F → F} : g ∈ diagonalSubmodule k F ↔ ∃ f : F, g = fun _ => f := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f, rfl⟩
  · rintro ⟨f, rfl⟩
    exact ⟨f, rfl⟩

private theorem mem_divisor_space_iff_const_mem (hI : memRRSpaceIff) (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero)
    {E : Divisor2 k F} {f : F} : f ∈ riemannRochSpace2 k E ↔ (fun _ : Place5 k F => f) ∈ boundedRepartitions E := by
  rw [hI k F, mem_divisor_family_iff hM hA hC]

private theorem orderAtLeast_uniformizer_pow_mul_iff (hM : OrderMul) (hP : existsUniformizer) (P : Place5 k F)
    {m n : ℤ} {x : F} : P.OrderAtLeast3 m (P.uniformizer5 ^ n * x) ↔ P.OrderAtLeast3 (m - n) x := by
  by_cases hx : x = 0
  · simp [hx, Place5.OrderAtLeast3]
  have ht := P.uniformizer_ne_zero4 hP
  have hNonzero : P.uniformizer5 ^ n * x ≠ 0 := mul_ne_zero (zpow_ne_zero n ht) hx
  rw [P.upperTail_iff_of_ne_zero hNonzero, P.upperTail_iff_of_ne_zero hx, hM k F P _ _ (zpow_ne_zero n ht) hx, P.order_zpow2 hM ht,
    P.order_uniformizer hP]
  omega

private theorem residue_sub_smul (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) (hV : subValUpperTailOne)
    (P : Place5 k F) {x y : F} (hx : P.OrderAtLeast3 0 x) (hy : P.OrderAtLeast3 0 y) (c : k) :
    P.val (x - algebraMap k F c * y) = P.val x - c * P.val y := by
  apply P.val_eq_measure hM hA hC hV
  have h : x - algebraMap k F c * y - algebraMap k F (P.val x - c * P.val y) =
      (x - algebraMap k F (P.val x)) - algebraMap k F c * (y - algebraMap k F (P.val y)) := by
    rw [map_sub, map_mul]
    ring
  rw [h]
  refine P.bounded_sub8 hM hA (P.sub_val_upperTail hV hx) ?_
  simpa using P.bounded_mul67 hM (P.ordGe_zero_algebraMap hC c) (P.sub_val_upperTail hV hy)

private theorem val_eq_zero_iff_order_ge_one2 (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) (hV : subValUpperTailOne)
    (P : Place5 k F) {y : F} (hy : P.OrderAtLeast3 0 y) : P.val y = 0 ↔ P.OrderAtLeast3 1 y := by
  constructor
  · intro h
    simpa [h] using P.sub_val_upperTail hV hy
  · intro h
    exact P.val_eq_measure hM hA hC hV (by simpa using h)

private theorem leadingCoeffAt_sub_smul (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) (hP : existsUniformizer)
    (hV : subValUpperTailOne) {E : Divisor2 k F} (P : Place5 k F) {a b : Place5 k F → F} (ha : a ∈ boundedRepartitions E)
    (hb : b ∈ boundedRepartitions E) (c : k) :
    leadingCoeffAt P (E P) (a - c • b) = leadingCoeffAt P (E P) a - c * leadingCoeffAt P (E P) b := by
  rw [mem_divisor_family_iff hM hA hC] at ha hb
  have h0 : ∀ β : Place5 k F → F, (∀ Q : Place5 k F, Q.OrderAtLeast3 (-(E Q)) (β Q)) →
      P.OrderAtLeast3 0 (P.uniformizer5 ^ (E P) * β P) := fun β hβ => by
    rw [orderAtLeast_uniformizer_pow_mul_iff hM hP]
    simpa using hβ P
  unfold leadingCoeffAt
  have h : P.uniformizer5 ^ (E P) * (a - c • b) P =
      P.uniformizer5 ^ (E P) * a P - algebraMap k F c * (P.uniformizer5 ^ (E P) * b P) := by
    rw [Pi.sub_apply, Pi.smul_apply, Algebra.smul_def]
    ring
  rw [h, residue_sub_smul hM hA hC hV P (h0 a ha) (h0 b hb)]

private theorem mem_adeles_iff_leadingCoeff_zero (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero)
    (hP : existsUniformizer) (hV : subValUpperTailOne) {A C : Divisor2 k F} {P : Place5 k F} (hCAtP : C P = A P + 1)
    (hMulDet : ∀ Q : Place5 k F, Q ≠ P → C Q = A Q) {α : Place5 k F → F} (hα : α ∈ boundedRepartitions C) :
    α ∈ boundedRepartitions A ↔ leadingCoeffAt P (C P) α = 0 := by
  rw [mem_divisor_family_iff hM hA hC] at hα ⊢
  have h0 : P.OrderAtLeast3 0 (P.uniformizer5 ^ (C P) * α P) := by
    rw [orderAtLeast_uniformizer_pow_mul_iff hM hP]
    simpa using hα P
  unfold leadingCoeffAt
  rw [val_eq_zero_iff_order_ge_one2 hM hA hC hV P h0, orderAtLeast_uniformizer_pow_mul_iff hM hP, hCAtP,
    show (1 : ℤ) - (A P + 1) = -(A P) by ring]
  constructor
  · intro h
    exact h P
  · intro h Q
    by_cases hQ : Q = P
    · rw [hQ]
      exact h
    · rw [← hMulDet Q hQ]
      exact hα Q

private theorem index_diff_of_add_single (hFiniteDim4 : rrSpaceFiniteDim) (hSt : SectionsGrowthBound) (hI : memRRSpaceIff) (hM : OrderMul)
    (hA : upperTailAdd) (hC : orderConstZero) (hP : existsUniformizer) (hV : subValUpperTailOne) (A C : Divisor2 k F)
    (P : Place5 k F) (hCs : C = A + Finsupp.single P 1) (hfin : FiniteDimensional k (closureRing k A)) :
    FiniteDimensional k (closureRing k C) ∧ (cohomologyDim k A : ℤ) - cohomologyDim k C =
      1 - ((Module.finrank k (riemannRochSpace2 k C) : ℤ) - Module.finrank k (riemannRochSpace2 k A)) := by
  have hCAtP : C P = A P + 1 := by simp [hCs]
  have hMulDet : ∀ Q : Place5 k F, Q ≠ P → C Q = A Q := fun Q hQ => by
    simp [hCs, Ne.symm hQ]
  have hAC : A ≤ C := Finsupp.le_def.mpr fun Q => by
    by_cases hQ : Q = P
    · rw [hQ, hCAtP]
      omega
    · rw [hMulDet Q hQ]
  have hWeightDiff2 : (C - A).indexWeight = 1 := by
    simp [hCs, Divisor2.indexWeight]
  have hStepAC := hSt k F A C hAC
  rw [hWeightDiff2] at hStepAC
  have := hFiniteDim4 k F A
  have := hFiniteDim4 k F C
  have hSpaceLe : riemannRochSpace2 k A ≤ riemannRochSpace2 k C := riemann_roch_space_mono hI hAC
  have hmono := Submodule.finrank_mono hSpaceLe
  have hsup : boundedRepartitions A ⊔ diagonalSubmodule k F ≤ boundedRepartitions C ⊔ diagonalSubmodule k F := sup_le_sup_right (divisor_family_mono hAC) _
  unfold cohomologyDim
  by_cases hStageLe3 : riemannRochSpace2 k C ≤ riemannRochSpace2 k A
  ·
    have hSpaceEq : riemannRochSpace2 k C = riemannRochSpace2 k A := le_antisymm hStageLe3 hSpaceLe
    have heC : singlePoleAdele P (-(C P)) ∈ boundedRepartitions C := by
      rw [mem_divisor_family_iff hM hA hC]
      intro Q
      by_cases hQ : Q = P
      · rw [hQ]
        simp only [singlePoleAdele, ↓reduceIte]
        refine Or.inr ?_
        rw [P.order_zpow2 hM (P.uniformizer_ne_zero4 hP), P.order_uniformizer hP, mul_one]
      · simp only [singlePoleAdele, hQ, ↓reduceIte]
        exact Q.upperTail_zero2 _
    have hLeadCoeffOne : leadingCoeffAt P (C P) (singlePoleAdele P (-(C P))) = 1 := by
      simp only [leadingCoeffAt, singlePoleAdele, ↓reduceIte]
      rw [← zpow_add₀ (P.uniformizer_ne_zero4 hP), add_neg_cancel, zpow_zero]
      simpa using P.valuation_algebraMap_eq_one3 hM hA hC hV (1 : k)
    have hLocalMem4 : singlePoleAdele P (-(C P)) ∈ repartitionSpace k F := by
      apply Submodule.subset_span
      refine (Set.finite_singleton P).subset fun Q hQ => ?_
      rw [Set.mem_singleton_iff]
      by_contra hNonzero
      apply hQ
      simp only [singlePoleAdele, hNonzero, ↓reduceIte]
      exact Q.upperTail_zero2 0
    set subA := Submodule.comap (repartitionSpace k F).subtype (boundedRepartitions A ⊔ diagonalSubmodule k F) with hSA
    set subC := Submodule.comap (repartitionSpace k F).subtype (boundedRepartitions C ⊔ diagonalSubmodule k F) with hSC
    have hS : subA ≤ subC := Submodule.comap_mono hsup
    let e : repartitionSpace k F := ⟨singlePoleAdele P (-(C P)), hLocalMem4⟩
    have heMem : e ∈ subC := by
      rw [hSC, Submodule.mem_comap]
      exact Submodule.mem_sup_left heC
    have heNotMem : e ∉ subA := by
      intro h
      rw [hSA, Submodule.mem_comap, Submodule.mem_sup] at h
      obtain ⟨a, ha, g, hg, hEq80⟩ := h
      obtain ⟨f, rfl⟩ := mem_diagonal_iff2.mp hg
      have hSinglePoleEq : singlePoleAdele P (-(C P)) = a + fun _ => f := hEq80.symm
      have hfC : (fun _ : Place5 k F => f) ∈ boundedRepartitions C := by
        have h' : (fun _ : Place5 k F => f) = singlePoleAdele P (-(C P)) - a := by
          rw [hSinglePoleEq]
          abel
        rw [h']
        exact sub_mem heC (divisor_family_mono hAC ha)
      have hfA : (fun _ : Place5 k F => f) ∈ boundedRepartitions A :=
        (mem_divisor_space_iff_const_mem hI hM hA hC).mp (hStageLe3 ((mem_divisor_space_iff_const_mem hI hM hA hC).mpr hfC))
      have hSinglePoleMem : singlePoleAdele P (-(C P)) ∈ boundedRepartitions A := by
        rw [hSinglePoleEq]
        exact add_mem ha hfA
      have h0 := (mem_adeles_iff_leadingCoeff_zero hM hA hC hP hV hCAtP hMulDet heC).mp hSinglePoleMem
      rw [hLeadCoeffOne] at h0
      exact one_ne_zero h0
    have hK : subC.map subA.mkQ = k ∙ subA.mkQ e := by
      apply le_antisymm
      · rintro _ ⟨x, hx, rfl⟩
        simp only [SetLike.mem_coe, hSC, Submodule.mem_comap, Submodule.mem_sup] at hx
        obtain ⟨a, ha, g, hg, hEq80⟩ := hx
        rw [Submodule.mem_span_singleton]
        refine ⟨leadingCoeffAt P (C P) a, (sub_eq_zero.mp ?_).symm⟩
        rw [← map_smul, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hSA,
          Submodule.mem_comap, Submodule.mem_sup]
        refine ⟨a - leadingCoeffAt P (C P) a • singlePoleAdele P (-(C P)), ?_, g, hg, ?_⟩
        · rw [mem_adeles_iff_leadingCoeff_zero hM hA hC hP hV hCAtP hMulDet (sub_mem ha (Submodule.smul_mem _ _ heC)),
            leadingCoeffAt_sub_smul hM hA hC hP hV P ha heC, hLeadCoeffOne, mul_one, sub_self]
        · simp only [Submodule.subtype_apply, Submodule.coe_sub, Submodule.coe_smul, e]
          rw [show (x : Place5 k F → F) = a + g from hEq80.symm]
          abel
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact ⟨e, heMem, rfl⟩
    have hNonzero : subA.mkQ e ≠ 0 := by
      rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
      exact heNotMem
    have hK1 : Module.finrank k (subC.map subA.mkQ) = 1 := by
      rw [hK]
      exact finrank_span_singleton hNonzero
    let eqv := Submodule.quotientQuotientEquivQuotient subA subC hS
    have : FiniteDimensional k (closureRing k C) := LinearEquiv.finiteDimensional eqv
    refine ⟨this, ?_⟩
    have h1 := Submodule.finrank_quotient_add_finrank (subC.map subA.mkQ)
    rw [LinearEquiv.finrank_eq eqv, hK1] at h1
    rw [hSpaceEq]
    change ((Module.finrank k (repartitionSpace k F ⧸ subA) : ℕ) : ℤ) - Module.finrank k (repartitionSpace k F ⧸ subC) = _
    omega
  ·
    obtain ⟨f, hfC, hfA⟩ := SetLike.not_le_iff_exists.mp hStageLe3
    have hlt : Module.finrank k (riemannRochSpace2 k A) < Module.finrank k (riemannRochSpace2 k C) :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hSpaceLe fun h => hfA (h ▸ hfC))
    have hb := (mem_divisor_space_iff_const_mem hI hM hA hC).mp hfC
    have hConstNotMem : (fun _ : Place5 k F => f) ∉ boundedRepartitions A := fun h => hfA ((mem_divisor_space_iff_const_mem hI hM hA hC).mpr h)
    have hLeadCoeffNeZero : leadingCoeffAt P (C P) (fun _ : Place5 k F => f) ≠ 0 := fun h =>
      hConstNotMem ((mem_adeles_iff_leadingCoeff_zero hM hA hC hP hV hCAtP hMulDet hb).mpr h)
    have heq : Submodule.comap (repartitionSpace k F).subtype (boundedRepartitions A ⊔ diagonalSubmodule k F) =
        Submodule.comap (repartitionSpace k F).subtype (boundedRepartitions C ⊔ diagonalSubmodule k F) := by
      refine le_antisymm (Submodule.comap_mono hsup) fun x hx => ?_
      rw [Submodule.mem_comap, Submodule.mem_sup] at hx ⊢
      obtain ⟨a, ha, g, hg, hEq80⟩ := hx
      set r := leadingCoeffAt P (C P) a / leadingCoeffAt P (C P) (fun _ : Place5 k F => f)
      refine ⟨a - r • (fun _ : Place5 k F => f), ?_, r • (fun _ : Place5 k F => f) + g, ?_, ?_⟩
      · rw [mem_adeles_iff_leadingCoeff_zero hM hA hC hP hV hCAtP hMulDet (sub_mem ha (Submodule.smul_mem _ _ hb)),
          leadingCoeffAt_sub_smul hM hA hC hP hV P ha hb, div_mul_cancel₀ _ hLeadCoeffNeZero, sub_self]
      · exact add_mem (Submodule.smul_mem _ _ (mem_diagonal_iff2.mpr ⟨f, rfl⟩)) hg
      · rw [← hEq80]
        abel
    let eqv := Submodule.quotEquivOfEq _ _ heq
    have : FiniteDimensional k (closureRing k C) := LinearEquiv.finiteDimensional eqv
    refine ⟨this, ?_⟩
    have h2 : Module.finrank k (closureRing k A) = Module.finrank k (closureRing k C) := eqv.finrank_eq
    omega

omit [IsCurveFunctionField k F] in
private theorem eq_zero_of_nonneg_degree_zero (D : Divisor2 k F) (h0 : 0 ≤ D) (hd : D.indexWeight = 0) :
    D = 0 := by
  unfold Divisor2.indexWeight Finsupp.sum at hd
  rw [Finset.sum_eq_zero_iff_of_nonneg fun P _ => h0 P] at hd
  ext P
  by_cases hP : P ∈ D.support
  · exact hd P hP
  · simpa using Finsupp.notMem_support_iff.mp hP

private theorem index_difference_of_degree (hFiniteDim4 : rrSpaceFiniteDim) (hSt : SectionsGrowthBound) (hI : memRRSpaceIff) (hM : OrderMul)
    (hA : upperTailAdd) (hC : orderConstZero) (hP : existsUniformizer) (hV : subValUpperTailOne) (n : ℕ) :
    ∀ A B : Divisor2 k F, A ≤ B → (B - A).indexWeight = n → FiniteDimensional k (closureRing k A) →
      FiniteDimensional k (closureRing k B) ∧ (cohomologyDim k A : ℤ) - cohomologyDim k B =
        (B - A).indexWeight - ((Module.finrank k (riemannRochSpace2 k B) : ℤ) - Module.finrank k (riemannRochSpace2 k A)) := by
  induction n with
  | zero =>
    intro A B hAB hd hfin
    have hBA : B - A = 0 :=
      eq_zero_of_nonneg_degree_zero _ (sub_nonneg.mpr hAB) (by simpa using hd)
    obtain rfl : B = A := sub_eq_zero.mp hBA
    exact ⟨hfin, by simp [Divisor2.indexWeight]⟩
  | succ n ih =>
    intro A B hAB hd hfin
    have hNonzero : B - A ≠ 0 := by
      intro h
      rw [h] at hd
      simp [Divisor2.indexWeight] at hd
      omega
    obtain ⟨P, hDiffNeZero⟩ : ∃ P, (B - A) P ≠ 0 := by
      by_contra h
      exact hNonzero (Finsupp.ext fun Q => not_not.mp fun hQ => h ⟨Q, hQ⟩)
    have hlt : A P < B P := by
      have h1 := hAB P
      have h2 : B P - A P ≠ 0 := by simpa using hDiffNeZero
      omega
    set C := A + Finsupp.single P 1 with hCs
    have hCB : C ≤ B := Finsupp.le_def.mpr fun Q => by
      by_cases hQ : Q = P
      · rw [hQ]
        simp [C]
        omega
      · have := hAB Q
        simp [C, Ne.symm hQ, this]
    have hWeightDiff2 : (B - C).indexWeight = n := by
      rw [hCs, sub_add_eq_sub_sub, Divisor2.degree_sub, hd]
      simp [Divisor2.indexWeight]
    obtain ⟨hfC, h1⟩ := index_diff_of_add_single hFiniteDim4 hSt hI hM hA hC hP hV A C P hCs hfin
    obtain ⟨hfB, h2⟩ := ih C B hCB hWeightDiff2 hfC
    refine ⟨hfB, ?_⟩
    rw [hd]
    rw [hWeightDiff2] at h2
    push_cast
    omega

end AdeleIndexFormula

theorem index_difference_formula : CohomologyDimDiffStep := by
  intro _ hFiniteDim4 hSt hI hM hA hC _ hP hV k F _ _ _ _ A B hAB hfin
  have hdn : (B - A).indexWeight = ((B - A).indexWeight.toNat : ℤ) := by
    have : 0 ≤ (B - A).indexWeight := by
      unfold Divisor2.indexWeight Finsupp.sum
      exact Finset.sum_nonneg fun P _ => sub_nonneg.mpr (hAB P)
    omega
  exact AdeleIndexFormula.index_difference_of_degree hFiniteDim4 hSt hI hM hA hC hP hV _ A B hAB hdn hfin

end ArithmeticCore.ValuedFunctionFields
