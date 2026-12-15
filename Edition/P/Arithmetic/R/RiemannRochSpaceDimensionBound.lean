/- Reading edition
Proves the spaces attached to divisors are finite dimensional, with dimension growing by
at most the degree difference, by adding one point at a time and bounding the quotient by
one dimension.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private theorem upperTail_zero_mul_uniformizer_pow (hI : memRRSpaceIff) (hM : OrderMul) (hP : existsUniformizer)
    {A : Divisor2 k F} {P : Place5 k F} {f : F} (hf : f ∈ riemannRochSpace2 k (A + Finsupp.single P 1)) :
    P.OrderAtLeast3 0 (f * P.uniformizer5 ^ (A P + 1)) := by
  have h := (hI k F _ f).mp hf P
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at h
  by_cases hFZero11 : f = 0
  · exact Or.inl (by simp [hFZero11])
  have ht := P.uniformizer_ne_zero4 hP
  right
  rw [hM k F P _ _ hFZero11 (zpow_ne_zero _ ht), P.order_zpow2 hM ht, P.order_uniformizer hP]
  rcases h with h | h
  · exact absurd h hFZero11
  · linarith

private theorem mem_space_of_higher_order (hI : memRRSpaceIff) (hM : OrderMul) (hP : existsUniformizer)
    {A : Divisor2 k F} {P : Place5 k F} {f : F} (hf : f ∈ riemannRochSpace2 k (A + Finsupp.single P 1))
    (hOrderCond2 : P.OrderAtLeast3 1 (f * P.uniformizer5 ^ (A P + 1))) : f ∈ riemannRochSpace2 k A := by
  by_cases hFZero11 : f = 0
  · rw [hFZero11]
    exact Submodule.zero_mem _
  rw [hI k F]
  intro Q
  by_cases hQ : Q = P
  · subst hQ
    have ht := Q.uniformizer_ne_zero4 hP
    right
    rcases hOrderCond2 with h | h
    · exact absurd h (mul_ne_zero hFZero11 (zpow_ne_zero _ ht))
    rw [hM k F Q _ _ hFZero11 (zpow_ne_zero _ ht), Q.order_zpow2 hM ht, Q.order_uniformizer hP] at h
    linarith
  · have h := (hI k F _ f).mp hf Q
    simpa only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne' (Ne.symm hQ),
      add_zero] using h

private theorem space_add_single_le_sup_span (hI : memRRSpaceIff) (hM : OrderMul) (hA : upperTailAdd)
    (hC : orderConstZero) (hP : existsUniformizer) (hV : subValUpperTailOne) (A : Divisor2 k F) (P : Place5 k F) :
    ∃ g : F, riemannRochSpace2 k (A + Finsupp.single P 1) ≤ riemannRochSpace2 k A ⊔ Submodule.span k {g} := by
  by_cases hg : ∃ g ∈ riemannRochSpace2 k (A + Finsupp.single P 1), g ∉ riemannRochSpace2 k A
  · obtain ⟨g, hgMem, hgA⟩ := hg
    refine ⟨g, fun f hf => ?_⟩
    have hb : P.val (g * P.uniformizer5 ^ (A P + 1)) ≠ 0 := by
      intro h0
      apply hgA
      apply mem_space_of_higher_order hI hM hP hgMem
      simpa [h0] using P.sub_val_upperTail hV (upperTail_zero_mul_uniformizer_pow hI hM hP hgMem)
    set c := P.val (f * P.uniformizer5 ^ (A P + 1)) / P.val (g * P.uniformizer5 ^ (A P + 1)) with hc
    have hfc : f - c • g ∈ riemannRochSpace2 k A := by
      apply mem_space_of_higher_order hI hM hP (Submodule.sub_mem _ hf (Submodule.smul_mem _ c hgMem))
      have hcb : c * P.val (g * P.uniformizer5 ^ (A P + 1)) = P.val (f * P.uniformizer5 ^ (A P + 1)) :=
        div_mul_cancel₀ _ hb
      have e : (f - c • g) * P.uniformizer5 ^ (A P + 1) =
          (f * P.uniformizer5 ^ (A P + 1) - algebraMap k F (P.val (f * P.uniformizer5 ^ (A P + 1)))) -
            algebraMap k F c * (g * P.uniformizer5 ^ (A P + 1) -
              algebraMap k F (P.val (g * P.uniformizer5 ^ (A P + 1)))) := by
        rw [Algebra.smul_def, ← hcb, map_mul]
        ring
      rw [e]
      refine P.bounded_sub8 hM hA (P.sub_val_upperTail hV (upperTail_zero_mul_uniformizer_pow hI hM hP hf)) ?_
      have h := P.bounded_mul67 hM (P.ordGe_zero_algebraMap hC c) (P.sub_val_upperTail hV (upperTail_zero_mul_uniformizer_pow hI hM hP hgMem))
      rwa [zero_add] at h
    have hsplit : f = (f - c • g) + c • g := by abel
    rw [hsplit]
    exact Submodule.add_mem_sup hfc (Submodule.smul_mem _ c (Submodule.subset_span rfl))
  · simp only [not_exists, not_and, not_not] at hg
    exact ⟨0, fun f hf => Submodule.mem_sup_left (hg f hf)⟩

private theorem finrank_add_single_le_succ (hI : memRRSpaceIff) (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero)
    (hP : existsUniformizer) (hV : subValUpperTailOne) (A : Divisor2 k F) (P : Place5 k F)
    [FiniteDimensional k (riemannRochSpace2 k A)] :
    FiniteDimensional k (riemannRochSpace2 k (A + Finsupp.single P 1)) ∧
      Module.finrank k (riemannRochSpace2 k (A + Finsupp.single P 1)) ≤ Module.finrank k (riemannRochSpace2 k A) + 1 := by
  obtain ⟨g, hg⟩ := space_add_single_le_sup_span hI hM hA hC hP hV A P
  refine ⟨Submodule.finiteDimensional_of_le hg, ?_⟩
  have hSpanRankLe : Module.finrank k (Submodule.span k ({g} : Set F)) ≤ 1 := by
    simpa using finrank_span_le_card (R := k) ({g} : Set F)
  calc Module.finrank k (riemannRochSpace2 k (A + Finsupp.single P 1))
      ≤ Module.finrank k (riemannRochSpace2 k A ⊔ Submodule.span k {g} : Submodule k F) :=
        Submodule.finrank_mono hg
    _ ≤ Module.finrank k (riemannRochSpace2 k A) + Module.finrank k (Submodule.span k ({g} : Set F)) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ Module.finrank k (riemannRochSpace2 k A) + 1 := by omega

omit [IsCurveFunctionField k F] in
private theorem degree_nonneg_of_nonneg {D : Divisor2 k F} (hD : 0 ≤ D) : 0 ≤ D.indexWeight := by
  unfold Divisor2.indexWeight Finsupp.sum
  exact Finset.sum_nonneg fun P _ => by simpa using Finsupp.le_def.mp hD P

omit [IsCurveFunctionField k F] in
private theorem eq_zero_of_effective_of_degree_zero {D : Divisor2 k F} (hD : 0 ≤ D)
    (hSizeZero2 : D.indexWeight = 0) : D = 0 := by
  unfold Divisor2.indexWeight Finsupp.sum at hSizeZero2
  have hAllZero := (Finset.sum_eq_zero_iff_of_nonneg fun P _ =>
    (by simpa using Finsupp.le_def.mp hD P : (0 : ℤ) ≤ D P)).mp hSizeZero2
  ext P
  by_cases hP : P ∈ D.support
  · simpa using hAllZero P hP
  · simpa using hP

omit [IsCurveFunctionField k F] in
private theorem degree_single_one (P : Place5 k F) :
    Divisor2.indexWeight (Finsupp.single P (1 : ℤ) : Divisor2 k F) = 1 := by
  unfold Divisor2.indexWeight
  rw [Finsupp.sum_single_index rfl]

omit [IsCurveFunctionField k F] in
private theorem sub_nonneg_of_le {A B : Divisor2 k F} (hAB : A ≤ B) : 0 ≤ B - A :=
  Finsupp.le_def.mpr fun P => by
    have h := Finsupp.le_def.mp hAB P
    simp only [Finsupp.coe_sub, Finsupp.coe_zero, Pi.sub_apply, Pi.zero_apply]
    omega

private theorem finrank_le_add_degree_diff (hI : memRRSpaceIff) (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero)
    (hP : existsUniformizer) (hV : subValUpperTailOne) (n : ℕ) :
    ∀ A B : Divisor2 k F, A ≤ B → (B - A).indexWeight = n → FiniteDimensional k (riemannRochSpace2 k A) →
      FiniteDimensional k (riemannRochSpace2 k B) ∧
        (Module.finrank k (riemannRochSpace2 k B) : ℤ) ≤ Module.finrank k (riemannRochSpace2 k A) + n := by
  induction n with
  | zero =>
    intro A B hAB hSizeZero2 hfin
    have hBA : B - A = 0 :=
      eq_zero_of_effective_of_degree_zero (sub_nonneg_of_le hAB) (by simpa using hSizeZero2)
    rw [sub_eq_zero.mp hBA]
    exact ⟨hfin, by simp⟩
  | succ n ih =>
    intro A B hAB hSizeZero2 hfin
    by_cases hBA : B = A
    · subst hBA
      exact ⟨hfin, by omega⟩
    obtain ⟨P, hlt⟩ : ∃ P, A P < B P := by
      by_contra hNonzero
      simp only [not_exists, not_lt] at hNonzero
      exact hBA (le_antisymm (Finsupp.le_def.mpr hNonzero) hAB)
    have hnext : A + Finsupp.single P 1 ≤ B := by
      rw [Finsupp.le_def]
      intro Q
      by_cases hQ : Q = P
      · subst hQ
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
        omega
      · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne' (Ne.symm hQ),
          add_zero]
        exact Finsupp.le_def.mp hAB Q
    have hDegEqN : (B - (A + Finsupp.single P 1)).indexWeight = (n : ℤ) := by
      rw [sub_add_eq_sub_sub, Divisor2.degree_sub, hSizeZero2, degree_single_one]
      push_cast
      ring
    obtain ⟨hStep, hrank⟩ := finrank_add_single_le_succ hI hM hA hC hP hV A P
    obtain ⟨hChainB, hIH5⟩ := ih _ B hnext hDegEqN hStep
    exact ⟨hChainB, by push_cast; omega⟩

theorem riemannRoch_space_finite_dim : SectionsFiniteGrowthStep := by
  intro hI hM hA hC hIndex hP hV hN
  have hchain : ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
      (A B : Divisor2 k F), A ≤ B → FiniteDimensional k (riemannRochSpace2 k A) →
        FiniteDimensional k (riemannRochSpace2 k B) ∧
          (Module.finrank k (riemannRochSpace2 k B) : ℤ) ≤ Module.finrank k (riemannRochSpace2 k A) + (B - A).indexWeight := by
    intro k F _ _ _ _ A B hAB hfin
    have h0 : 0 ≤ (B - A).indexWeight := degree_nonneg_of_nonneg (sub_nonneg_of_le hAB)
    have h := finrank_le_add_degree_diff hI hM hA hC hP hV (B - A).indexWeight.toNat A B hAB (by omega) hfin
    rwa [Int.toNat_of_nonneg h0] at h
  have hfinite : rrSpaceFiniteDim := by
    intro k F _ _ _ _ E
    let D : Divisor2 k F := Finsupp.mapRange (fun n : ℤ => |n|) abs_zero E
    have hD : 0 ≤ D := Finsupp.le_def.mpr fun P => by simp [D]
    have hELeD : E ≤ D := Finsupp.le_def.mpr fun P => by simp [D, le_abs_self]
    have hconst : riemannRochSpace2 k (0 : Divisor2 k F) ≤ Submodule.span k {(1 : F)} := by
      intro f hf
      rw [hI k F] at hf
      obtain ⟨c, rfl⟩ := hN k F f fun P => by simpa using hf P
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
    have : FiniteDimensional k (riemannRochSpace2 k (0 : Divisor2 k F)) :=
      Submodule.finiteDimensional_of_le hconst
    have := (hchain k F 0 D (by simpa using hD) inferInstance).1
    exact Submodule.finiteDimensional_of_le (riemann_roch_space_mono hI hELeD)
  exact ⟨hfinite, fun k F _ _ _ _ A B hAB => (hchain k F A B hAB (hfinite k F A)).2⟩

end ArithmeticCore.ValuedFunctionFields
