/- Reading edition
Establishes eventual additivity of heights for powers of a finite set and an elementary
inequality, then combines regular function and totals estimates to prove the height
transfer lower bound.
-/

import P.SurfaceInequalities.H.HeightTheoryStatementsBundle

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph

open Filter Module ValuedFunctionFields IntermediateField Coordinates4
open scoped Classical Pointwise

namespace AuxLemmas21

theorem sub_le_epsilon_mul_add_abs {m n : ℕ} {ε x y h c : ℝ} (hε : 0 < ε) (hm : 1 < ε * m) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hh : 0 ≤ h) (hIneq6 : ((m * n + 1 : ℕ) : ℝ) * x ≤ ((m * n : ℕ) : ℝ) * y + n * h + c) :
    x - y ≤ ε * h + |c| := by
  have hc := le_abs_self c
  have hc0 := abs_nonneg c
  have hMulNonneg := mul_nonneg hε.le hh
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hIneq6
    linarith
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hm' : (1 : ℝ) ≤ m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0
        simp at hm
        linarith
      · exact_mod_cast h0
    push_cast at hIneq6
    have hN : (1 : ℝ) ≤ m * n := by nlinarith
    have h1 : 0 ≤ n * h * (ε * m - 1) := mul_nonneg (mul_nonneg (by linarith) hh) (by linarith)
    have h2 : 0 ≤ (m * n - 1) * |c| := mul_nonneg (by linarith) hc0
    have h3 : (m * n : ℝ) * (x - y) ≤ (m * n) * (ε * h + |c|) := by nlinarith
    exact le_of_mul_le_mul_left h3 (by linarith)

variable {I : Type} {U : Filter I} {K : Type} [Field K] {φ : I → K → Qbar}

theorem height_pow_eq_mul (hH : ∀ S T : Finset K, (∃ s ∈ S, s ≠ 0) → (∃ s ∈ T, s ≠ 0) →
      (∀ᶠ i in U, 0 ≤ finsetHeight (φ i) S ∧ finsetHeight (φ i) (S * T) = finsetHeight (φ i) S + finsetHeight (φ i) T) ∧
      (IsValuationDominated S T → ∃ C, ∀ᶠ i in U, finsetHeight (φ i) S ≤ finsetHeight (φ i) T + C))
    (h1 : ∀ f i, finsetHeight (φ i) {f} = 0) (R : Finset K) {r : K} (hr : r ∈ R) (hr0 : r ≠ 0) :
    ∀ k : ℕ, ∀ᶠ i in U, finsetHeight (φ i) (R ^ k) = k * finsetHeight (φ i) R := by
  intro k
  induction k with
  | zero => exact Eventually.of_forall fun i => by rw [pow_zero, ← Finset.singleton_one, h1]; simp
  | succ k ih =>
    filter_upwards [ih, (hH (R ^ k) R ⟨r ^ k, Finset.pow_mem_pow hr, pow_ne_zero _ hr0⟩ ⟨r, hr, hr0⟩).1]
      with i hi hi'
    rw [pow_succ, hi'.2, hi]
    push_cast
    ring

end AuxLemmas21

open AuxLemmas21 in
theorem global_height_reduction : FirstMomentLowerBoundReduction := by
  intro hA hH hM hPowBound hSumBound I U K _ _ _ φ κ _ a hφ halg A f hf hfAux ε hε
  obtain ⟨S, T, hSA, hTA, ⟨s0, hs0Mem, hs0⟩, ⟨t0, ht0, ht0Ne⟩, hfe⟩ := hf
  have hSn : ∃ s ∈ S, s ≠ 0 := ⟨s0, hs0Mem, hs0⟩
  have hTNonzero : ∃ s ∈ T, s ≠ 0 := ⟨t0, ht0, ht0Ne⟩
  have hTransfer33 : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
      ∀ i : K →+* Ω, mean2 (fun b : NormalizedPlace L t => Real.log (ValuedPoint.max3 ⟨Ω, i, valuationToAbsoluteValue b.1⟩ T)) ≤
        mean2 fun b : NormalizedPlace L t => Real.log (ValuedPoint.max3 ⟨Ω, i, valuationToAbsoluteValue b.1⟩ S) := by
    intro L Ω _ _ _ t ht i
    have h0 := hfAux L Ω t ht i
    have heq : (fun b : NormalizedPlace L t => f ⟨Ω, i, valuationToAbsoluteValue b.1⟩) = fun b =>
        Real.log (ValuedPoint.max3 ⟨Ω, i, valuationToAbsoluteValue b.1⟩ S) - Real.log (ValuedPoint.max3 ⟨Ω, i, valuationToAbsoluteValue b.1⟩ T) :=
      funext fun b => of_eventually_gen i hfe (valuationToAbsoluteValue b.1)
    rw [heq] at h0
    have hSMean := ((hM K L Ω t ht i).2 S s0 hs0Mem hs0).1
    have hTs := ((hM K L Ω t ht i).2 T t0 ht0 ht0Ne).1
    have hMean := hA.mean L Ω t ht
    have hsub := hMean.map₂ (fun x y => x - y) _ _ (by simp) hSMean hTs
    have hAdd := hMean.linear2.add _ _ hsub hTs
    have e2 : ((fun b : NormalizedPlace L t => Real.log (ValuedPoint.max3 ⟨Ω, i, valuationToAbsoluteValue b.1⟩ S) -
        Real.log (ValuedPoint.max3 ⟨Ω, i, valuationToAbsoluteValue b.1⟩ T)) + fun b : NormalizedPlace L t => Real.log (ValuedPoint.max3 ⟨Ω, i, valuationToAbsoluteValue b.1⟩ T)) =
        fun b : NormalizedPlace L t => Real.log (ValuedPoint.max3 ⟨Ω, i, valuationToAbsoluteValue b.1⟩ S) := by
      funext b
      simp
    rw [e2] at hAdd
    linarith
  have : Fintype κ := Fintype.ofFinite κ
  set H : Finset K := insert 1 (Finset.univ.image a) with hHDef
  have hOneH : (1 : K) ∈ H := Finset.mem_insert_self _ _
  have hadj : adjoin ℚ (H : Set K) = adjoin ℚ (Set.range a) := by
    apply le_antisymm
    · rw [adjoin_le_iff]
      intro x hx
      rw [hHDef, Finset.coe_insert, Set.mem_insert_iff] at hx
      rcases hx with rfl | hx
      · exact one_mem _
      · simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hx
        exact subset_adjoin _ _ hx
    · rw [adjoin_le_iff]
      rintro x ⟨j, rfl⟩
      exact subset_adjoin _ _ (by simp [hHDef])
  have hAlgAdj : Algebra.IsAlgebraic (adjoin ℚ (H : Set K)) K := by
    rw [hadj]
    exact halg
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hEpsM : 1 < ε * m := by
    rw [div_lt_iff₀ hε] at hm
    linarith
  obtain ⟨g, n, hg, hdom⟩ := hPowBound K S T H m hOneH hSn hTNonzero hAlgAdj hTransfer33
  obtain ⟨hOneLeH, hEntropyLe, hHessianSum⟩ := hH I U K φ κ a hφ halg
  have hGTNonzero : ∃ s ∈ {g} * T ^ (m * n + 1), s ≠ 0 :=
    ⟨g * t0 ^ (m * n + 1), Finset.mul_mem_mul (Finset.mem_singleton_self g) (Finset.pow_mem_pow ht0),
      mul_ne_zero hg (pow_ne_zero _ ht0Ne)⟩
  have hSHNonzero : ∃ s ∈ S ^ (m * n) * H ^ n, s ≠ 0 :=
    ⟨s0 ^ (m * n) * 1 ^ n, Finset.mul_mem_mul (Finset.pow_mem_pow hs0Mem) (Finset.pow_mem_pow hOneH),
      by simp [hs0]⟩
  have hHNonzero : ∃ s ∈ H, s ≠ 0 := ⟨1, hOneH, one_ne_zero⟩
  have hgn : ∃ s ∈ ({g} : Finset K), s ≠ 0 := ⟨g, Finset.mem_singleton_self g, hg⟩
  have hPowNonzero : ∀ (R : Finset K) (r : K), r ∈ R → r ≠ 0 → ∀ k : ℕ, ∃ s ∈ R ^ k, s ≠ 0 :=
    fun R r hr hr0 k => ⟨r ^ k, Finset.pow_mem_pow hr, pow_ne_zero _ hr0⟩
  obtain ⟨C', hC'⟩ := (hOneLeH _ _ hGTNonzero hSHNonzero).2 hdom
  have hGTBound := (hOneLeH {g} (T ^ (m * n + 1)) hgn (hPowNonzero T t0 ht0 ht0Ne _)).1
  have hSHBound := (hOneLeH (S ^ (m * n)) (H ^ n) (hPowNonzero S s0 hs0Mem hs0 _) (hPowNonzero H 1 hOneH one_ne_zero _)).1
  have hTEntropy := height_pow_eq_mul hOneLeH hEntropyLe T ht0 ht0Ne (m * n + 1)
  have pS := height_pow_eq_mul hOneLeH hEntropyLe S hs0Mem hs0 (m * n)
  have hHEntropy := height_pow_eq_mul hOneLeH hEntropyLe H hOneH one_ne_zero n
  have hST := (hOneLeH S T hSn hTNonzero).1
  have hTS := (hOneLeH T S hTNonzero hSn).1
  have hHS := (hOneLeH H S hHNonzero hSn).1
  have hHessian := hHessianSum κ a
  have tot := hSumBound I U K φ κ a hφ halg S T hSn hTNonzero f hfe
  refine ⟨|C'|, S ∪ T, ?_, ?_⟩
  · rw [Finset.coe_union]
    exact Set.union_subset hSA hTA
  filter_upwards [hC', hGTBound, hSHBound, hTEntropy, pS, hHEntropy, hST, hTS, hHS, hHessian, tot] with
    i hC hDetLeft hDetRight2 hCoeffEq30 hTraceEq5 hSumEq22 hSuppY hSuppX hSuppZ2 hWPSDef supp_spec
  intro E _ _ _ T' hIneq6
  obtain ⟨hsupp, hSuppBound⟩ := supp_spec E T' hIneq6
  refine ⟨hsupp, ?_⟩
  rw [hSuppBound]
  have hHeightIneq : ((m * n + 1 : ℕ) : ℝ) * finsetHeight (φ i) T ≤ ((m * n : ℕ) : ℝ) * finsetHeight (φ i) S +
      n * finsetHeight (φ i) H + C' := by
    rw [hDetLeft.2, hDetRight2.2, hCoeffEq30, hTraceEq5, hSumEq22, hEntropyLe] at hC
    linarith
  have hk := sub_le_epsilon_mul_add_abs hε hEpsM hSuppX.1 hSuppY.1 hSuppZ2.1 hHeightIneq
  have hWPS : finsetHeight (φ i) H = ht fun j => φ i (a j) := hWPSDef
  rw [hWPS] at hk
  have hd : (0 : ℝ) ≤ finrank ℚ E := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left hk hd
  linarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph
