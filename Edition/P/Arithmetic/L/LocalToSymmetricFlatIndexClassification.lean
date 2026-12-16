/- Reading edition
Combines valuation estimates, logarithmic derivative identities and permutation arguments
to show that the local hypothesis forces a nonempty symmetric flat index set to contain
all four indices or exactly two.
-/

import P.Arithmetic.F.FourPolynomialDegreeAndPlaceReductions

noncomputable section

namespace ArithmeticCore.DiophantineExamples

open ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth Polynomial Equiv
open Classical

namespace local_to_flat_index_classification

theorem dim_nonpos_of_le_one2 {γ : Γ} (h0 : γ ≠ 0) (h1 : γ ≤ 1) : size2 γ ≤ 0 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hx : x ≤ 1 := WithZero.coe_le_one.mp h1
  simp only [size2, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  have : Multiplicative.toAdd x ≤ 0 := hx
  rcases (Prod.Lex.le_iff).mp this with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem le_one_of_dim_nonpos_order_zero2 {γ : Γ} (h0 : γ ≠ 0) (hl : size2 γ ≤ 0) (ho : secondaryOrder γ = 0) : γ ≤ 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hl ho
  refine WithZero.coe_le_one.mpr ?_
  show Multiplicative.toAdd x ≤ 0
  rcases hl.lt_or_eq with h | h
  · exact (Prod.Lex.le_iff).mpr (Or.inl h)
  · exact (Prod.Lex.le_iff).mpr (Or.inr ⟨h, le_of_eq ho⟩)

theorem square_step_order_at_base {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem p K F D) {g : F} (hg : S.projectedUnitValuation g ≤ 1)
    (hc : ∀ c : K, ¬ S.projectedUnitValuation (g - algebraMap K F c) < 1) : ∃ d, 0 < secondaryOrder (S.w d g) := by
  by_contra hNonzero
  simp only [not_exists, not_lt] at hNonzero
  have hgNeZero11 : g ≠ 0 := by
    rintro rfl
    exact hc 0 (by simp)
  have hfin : (Function.support fun d => secondaryOrder (S.w d g)).Finite := S.fin g
  have hSurjective8 : ∀ d, secondaryOrder (S.w d g) = 0 := by
    have hs := S.sum g
    rw [finsum_eq_sum _ hfin] at hs
    have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun d _ => hNonzero d)).mp hs
    intro d
    by_contra h
    exact h (hz d (by simpa using h))
  have hle : ∀ d, S.w d g ≤ 1 := fun d =>
    le_one_of_dim_nonpos_order_zero2 ((S.w d).ne_zero_iff.mpr hgNeZero11)
      (by rw [S.size]; exact dim_nonpos_of_le_one2 ((S.projectedUnitValuation).ne_zero_iff.mpr hgNeZero11) hg) (hSurjective8 d)
  obtain ⟨c, hc'⟩ := S.regular g hle
  exact hc c hc'

theorem binary_square_step_order {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (u : Fin 4 → F) (hm : HasNonconstantReduction u S) :
    ∃ i j d, S.projectedUnitValuation (u i) = maxCoordValuation S.projectedUnitValuation u ∧ 0 < secondaryOrder (S.w d (u j / u i)) := by
  obtain ⟨i, j, hi, hc⟩ := hm
  have huiNeZero : u i ≠ 0 := by
    intro h
    apply hc 0
    simp [h]
  have hle : S.projectedUnitValuation (u j / u i) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((S.projectedUnitValuation).ne_zero_iff.mpr huiNeZero)), hi]
    exact Finset.le_sup (f := fun k => S.projectedUnitValuation (u k)) (Finset.mem_univ j)
  obtain ⟨d, hd⟩ := square_step_order_at_base S hle hc
  exact ⟨i, j, d, hi, hd⟩

def doubleTransposition : Perm (Fin 4) := swap 0 2 * swap 1 3

theorem maxValuation_comp_perm {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (ρ : Perm (Fin 4)) :
    maxCoordValuation w (v ∘ ρ) = maxCoordValuation w v := by
  unfold maxCoordValuation
  apply le_antisymm
  · exact Finset.sup_le fun k _ => Finset.le_sup (f := fun k => w (v k)) (Finset.mem_univ (ρ k))
  · refine Finset.sup_le fun k _ => ?_
    have := Finset.le_sup (f := fun k => w ((v ∘ ρ) k)) (Finset.mem_univ (ρ.symm k))
    simpa using this

theorem derivative_bound_comp_pair_swap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) : pairValuationMax D w (v ∘ doubleTransposition) = pairValuationMax D w v := by
  unfold pairValuationMax pp
  rw [maxValuation_comp_perm]
  simp [doubleTransposition, swap_apply_of_ne_of_ne, max_comm]

theorem exists_perm_lt_of_swap_invariant {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (I : Set (Fin 4)) (hI : I.Nonempty) (i : Fin 3)
    (hz : pairValuationMax D w (permutePairing i u) < pairValuationSup D w u)
    (hFirstPair4 : swap 1 i.succ 0 ∈ I ↔ swap 1 i.succ 1 ∈ I)
    (h23 : swap 1 i.succ 2 ∈ I ↔ swap 1 i.succ 3 ∈ I) :
    ∃ σ : Perm (Fin 4), pairValuationMax D w (u ∘ σ) < pairValuationSup D w u ∧
      (I = Set.univ ∨ I = {σ 0, σ 1}) := by
  set τ : Perm (Fin 4) := swap 1 i.succ with hτ
  have hPermutedLt : pairValuationMax D w (u ∘ τ) < pairValuationSup D w u := hz
  have hSurjective8 : ∀ k, ∃ m, k = τ m := fun k => ⟨τ.symm k, by simp⟩
  obtain ⟨maxIndex7, hMaxIndex⟩ := hI
  by_cases a : τ 0 ∈ I
  · refine ⟨τ, hPermutedLt, ?_⟩
    by_cases b : τ 2 ∈ I
    · left
      ext k
      obtain ⟨m, rfl⟩ := hSurjective8 k
      fin_cases m <;> simp [a, b, hFirstPair4.mp a, h23.mp b]
    · right
      ext k
      obtain ⟨m, rfl⟩ := hSurjective8 k
      have hSwap6 : τ 3 ∉ I := fun h => b (h23.mpr h)
      fin_cases m <;> simp [a, b, hSwap6, hFirstPair4.mp a, τ.injective.eq_iff]
  · have a1 : τ 1 ∉ I := fun h => a (hFirstPair4.mpr h)
    have b : τ 2 ∈ I := by
      obtain ⟨m, rfl⟩ := hSurjective8 maxIndex7
      fin_cases m
      · exact absurd hMaxIndex a
      · exact absurd hMaxIndex a1
      · exact hMaxIndex
      · exact h23.mpr hMaxIndex
    refine ⟨τ * doubleTransposition, ?_, Or.inr ?_⟩
    · have : u ∘ ⇑(τ * doubleTransposition) = (u ∘ τ) ∘ doubleTransposition := rfl
      rw [this, derivative_bound_comp_pair_swap]
      exact hPermutedLt
    · ext k
      obtain ⟨m, rfl⟩ := hSurjective8 k
      have e0 : (τ * doubleTransposition) 0 = τ 2 := by
        show τ (doubleTransposition 0) = τ 2
        rw [show doubleTransposition 0 = 2 by decide]
      have e1 : (τ * doubleTransposition) 1 = τ 3 := by
        show τ (doubleTransposition 1) = τ 3
        rw [show doubleTransposition 1 = 3 by decide]
      rw [e0, e1]
      fin_cases m <;> simp [a, a1, b, h23.mp b, τ.injective.eq_iff]

def NonemptyFlatIndexReduction : Prop := ForallCorrectedSquareSteps fun {_ _} _ _ _ {D} u S _ q => ∀ I, I.Nonempty → FlatWithActiveSet u S q I →
  HasNonconstantReduction u S → (∀ d, pairValuationSup D (S.w d) u ≤ pairValuationSup D S.projectedUnitValuation u) → HasSubmaximalPairing D S.projectedUnitValuation u

def SymmetricFlatIndexReduction : Prop := ForallCorrectedSquareSteps fun {_ _} _ _ _ {D} u S _ q => ∀ I, FlatWithActiveSet u S q I → HasNonconstantReduction u S →
  (∀ d, pairValuationSup D (S.w d) u ≤ pairValuationSup D S.projectedUnitValuation u) → ∀ i : Fin 3, pairValuationMax D S.projectedUnitValuation (permutePairing i u) < pairValuationSup D S.projectedUnitValuation u →
  (swap 1 i.succ 0 ∈ I ↔ swap 1 i.succ 1 ∈ I) ∧
    (swap 1 i.succ 2 ∈ I ↔ swap 1 i.succ 3 ∈ I)

theorem reduction_of_cases (h1 : NonemptyFlatIndexReduction) (h2 : SymmetricFlatIndexReduction) : SymmetricFlatIndexClassification := by
  intro K F _ _ _ _ _ D u hs S q0 q hb hCorrectionBounds hf I hI hT hM hE
  obtain ⟨i, hi⟩ := h1 K F D u hs S q0 q hb hCorrectionBounds hf I hI hT hM hE
  obtain ⟨a, b⟩ := h2 K F D u hs S q0 q hb hCorrectionBounds hf I hT hM hE i hi
  exact exists_perm_lt_of_swap_invariant D S.projectedUnitValuation u I hI i hi a b

def LocalSetup {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (S : DirectionalValuationSystem 2 K F D) (q0 : F → F) (q : S.Dir → F → F) (I : Set (Fin 4)) :
    Prop :=
  Loc ∧ NondegenerateSolution D u ∧ (∃ t, IsDerivativeControlParameter2 S t) ∧ QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0 ∧ (∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d)) ∧
    FlatWithActiveSet u S q I ∧ HasNonconstantReduction u S ∧ ∀ d, pairValuationSup D (S.w d) u ≤ pairValuationSup D S.projectedUnitValuation u

theorem product_compatibility_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (ρ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (v ∘ ρ) i j = pp D w v (ρ i) (ρ j) := by
  unfold pp
  rw [maxValuation_comp_perm]
  rfl

theorem product_compatibility_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (ρ : Perm (Fin 4)) : pairValuationSup D w (v ∘ ρ) = pairValuationSup D w v := by
  unfold pairValuationSup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [product_compatibility_bound]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
      (Finset.mem_univ (ρ c.1, ρ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (v ∘ ρ) c.1 c.2)
      (Finset.mem_univ (ρ.symm c.1, ρ.symm c.2))
    simpa [product_compatibility_bound] using this

theorem blockVector_inv {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) {g : F}
    (hg : g ≠ 0) : logDeriv2 D g⁻¹ = -logDeriv2 D g := by
  unfold logDeriv2
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem log_deriv_inv_valuation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4) : pp D w v i j = pp D w v j i := by
  unfold pp
  congr 1
  by_cases hi : v i = 0
  · simp [hi]
  by_cases hj : v j = 0
  · simp [hj]
  have h : logDeriv2 D (v j / v i) = -logDeriv2 D (v i / v j) := by
    rw [show v j / v i = (v i / v j)⁻¹ by rw [inv_div]]
    exact blockVector_inv D (div_ne_zero hi hj)
  rw [h, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (v j)]

theorem log_deriv_product_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) : pairValuationMax D w (v ∘ swap 0 1) = pairValuationMax D w v := by
  unfold pairValuationMax
  rw [product_compatibility_bound, product_compatibility_bound, show (swap 0 1 : Perm (Fin 4)) 0 = 1 by decide,
    show (swap 0 1 : Perm (Fin 4)) 1 = 0 by decide, show (swap 0 1 : Perm (Fin 4)) 2 = 2 by decide,
    show (swap 0 1 : Perm (Fin 4)) 3 = 3 by decide, log_deriv_inv_valuation D w v 1 0]

theorem dim_and_order_mul2 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    size2 (a * b) = size2 a + size2 b ∧ secondaryOrder (a * b) = secondaryOrder a + secondaryOrder b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul,
    ofLex_add, Prod.fst_add, Prod.snd_add, neg_add]
  exact ⟨trivial, trivial⟩

theorem dim_and_order_one6 : size2 (1 : Γ) = 0 ∧ secondaryOrder (1 : Γ) = 0 := by
  rw [← WithZero.coe_one]
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero]
  exact ⟨rfl, rfl⟩

theorem dim_and_order_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) :
    size2 (a ^ n) = n * size2 a ∧ secondaryOrder (a ^ n) = n * secondaryOrder a := by
  induction n with
  | zero => simpa using dim_and_order_one6
  | succ n ih =>
    rw [pow_succ, (dim_and_order_mul2 (pow_ne_zero n ha) ha).1,
      (dim_and_order_mul2 (pow_ne_zero n ha) ha).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem lt_of_dim_lt5 {a b : Γ} (hb : b ≠ 0) (h : size2 a < size2 b) : a < b := by
  by_cases ha : a = 0
  · rw [ha]
    exact zero_lt_iff.mpr hb
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [size2, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  refine WithZero.coe_lt_coe.mpr ?_
  show Multiplicative.toAdd x < Multiplicative.toAdd y
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem dim_neg_of_lt_one_order_zero4 {γ : Γ} (h0 : γ ≠ 0) (h : γ < 1) (ho : secondaryOrder γ = 0) : size2 γ < 0 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hx : Multiplicative.toAdd x < 0 := WithZero.coe_lt_one.mp h
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at ho ⊢
  rcases Prod.Lex.lt_iff.mp hx with h1 | ⟨-, h2⟩
  · exact h1
  · exfalso
    have : (ofLex (Multiplicative.toAdd x)).2 < 0 := h2
    omega

theorem flat_product_compatibility {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : NondegenerateSolution D u) (σ : Perm (Fin 4)) :
    NondegenerateSolution D (u ∘ σ) where
  eq := by
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ u]
    exact hs.eq
  ne i := hs.ne (σ i)
  off i j h := hs.off (σ i) (σ j) (σ.injective.ne h)
  exists_nondegenerate_index := by
    obtain ⟨i, j, h⟩ := hs.exists_nondegenerate_index
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem label_symmetry_product_compatibility {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} (h : HasNonconstantReduction u S)
    (σ : Perm (Fin 4)) : HasNonconstantReduction (u ∘ σ) S := by
  obtain ⟨i, j, hi, hc⟩ := h
  refine ⟨σ.symm i, σ.symm j, ?_, ?_⟩
  · rw [maxValuation_comp_perm]
    simpa using hi
  · simpa using hc

theorem nu_eq_valuation_pow {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (X : F) :
    nu2 w v X = w ((∏ i, v i) ^ 2 / v 0) ^ 7 * w X ^ 49 := by
  unfold nu2
  rw [mul_div_right_comm, map_mul, map_pow, mul_pow, ← pow_mul]

theorem nu_mono_of_valuation_le {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    {X Y : F} (h : w X ≤ w Y) : nu2 w v X ≤ nu2 w v Y := by
  rw [nu_eq_valuation_pow, nu_eq_valuation_pow]
  gcongr

theorem nu_comp_perm_eq_of_head_eq {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (a b : Perm (Fin 4)) (h : a 0 = b 0) (X : F) : nu2 w (u ∘ a) X = nu2 w (u ∘ b) X := by
  unfold nu2
  simp only [Function.comp_apply, Equiv.prod_comp, h]

theorem flat_nu_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hIndexPermInvariance : RadiusProperties) (hAdmissibleEstimates : AdmissibleValueEstimates)
    (hs : NondegenerateSolution D u) {w : Valuation F Γ} {δ q : F → F} (hw : w 2 < 1) (ha : IsApproximateDerivation2 2 w δ)
    (hf : QuadraticCorrectionBounds w δ q) (σ : Perm (Fin 4)) (k : Fin 4) :
    to_absolute_value_apply D w δ q (u ∘ σ) k ≤ max (to_absolute_value_apply D w δ q u (σ k)) (w 2 ^ 49 * pairingGrowth D w δ u) ∧
      (w 2 ^ 49 * pairingGrowth D w δ u < to_absolute_value_apply D w δ q u (σ k) →
        to_absolute_value_apply D w δ q (u ∘ σ) k = to_absolute_value_apply D w δ q u (σ k)) := by
  obtain ⟨hSpecU, -⟩ := hAdmissibleEstimates K F D (u ∘ σ) (flat_product_compatibility hs σ) w δ q hw ha hf
  obtain ⟨hSpec, -⟩ := hAdmissibleEstimates K F D u hs w δ q hw ha hf
  have h1 : ∃ c : Perm (Fin 4) × F, c.1 0 = k ∧ IsAdmissibleAuxiliaryValue D w δ q ((u ∘ σ) ∘ c.1) c.2 := by
    obtain ⟨τ, E, h0, hE⟩ := hSpecU k
    exact ⟨(τ, E), h0, hE⟩
  have h2 : ∃ c : Perm (Fin 4) × F, c.1 0 = σ k ∧ IsAdmissibleAuxiliaryValue D w δ q (u ∘ c.1) c.2 := by
    obtain ⟨τ, E, h0, hE⟩ := hSpec (σ k)
    exact ⟨(τ, E), h0, hE⟩
  unfold to_absolute_value_apply
  rw [dif_pos h1, dif_pos h2]
  obtain ⟨e1, n1⟩ := h1.choose_spec
  obtain ⟨e2, hSecondPairMax⟩ := h2.choose_spec
  generalize h1.choose = a at e1 n1 ⊢
  generalize h2.choose = b at e2 hSecondPairMax ⊢
  obtain ⟨-, hN2⟩ := hAdmissibleEstimates K F D (u ∘ b.1) (flat_product_compatibility hs b.1) w δ q hw ha hf
  have hρ : (b.1⁻¹ * (σ * a.1) : Perm (Fin 4)) 0 = 0 := by
    rw [Perm.mul_apply, Perm.mul_apply, e1, ← e2]
    simp
  have hcomp : (u ∘ b.1) ∘ ⇑(b.1⁻¹ * (σ * a.1)) = (u ∘ σ) ∘ a.1 := by
    funext x
    simp
  have hd := (hN2 b.2 hSecondPairMax).2 _ a.2 hρ (by rw [hcomp]; exact n1)
  rw [(hIndexPermInvariance K F D u hs w δ q hw ha hf).2.1 b.1] at hd
  have hp : nu2 w ((u ∘ σ) ∘ a.1) a.2 = nu2 w (u ∘ b.1) a.2 :=
    nu_comp_perm_eq_of_head_eq w u (σ * a.1) b.1 (by rw [Perm.mul_apply, e1, e2]) a.2
  rw [hp]
  have key : w a.2 = w (b.2 - (b.2 - a.2)) := by rw [sub_sub_cancel]
  constructor
  · rcases le_total (w b.2) (w (b.2 - a.2)) with h | h
    · have : w a.2 ≤ w (b.2 - a.2) := by
        rw [key]
        exact (w.map_sub _ _).trans (max_le h le_rfl)
      exact le_max_of_le_right ((nu_mono_of_valuation_le w _ this).trans hd)
    · have : w a.2 ≤ w b.2 := by
        rw [key]
        exact (w.map_sub _ _).trans (max_le le_rfl h)
      exact le_max_of_le_left (nu_mono_of_valuation_le w _ this)
  · intro hlt
    have hlt' : w (b.2 - a.2) < w b.2 := by
      by_contra hc
      push_neg at hc
      exact absurd (hd.trans_lt hlt) (not_lt.mpr (nu_mono_of_valuation_le w _ hc))
    have hab : w a.2 = w b.2 := by
      rw [key]
      exact w.map_sub_eq_of_lt_left hlt'
    rw [nu_eq_valuation_pow, nu_eq_valuation_pow, hab]

theorem symmetric_flat_nu_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : LocalSetup u S q0 q I) (σ : Perm (Fin 4)) :
    LocalSetup (u ∘ σ) S q0 q (σ ⁻¹' I) := by
  obtain ⟨hL, hs, hb, hCorrectionBounds, hf, ⟨hLocalRadiusOrderZero, hT⟩, hM, hE⟩ := hS
  have hIndexPermInvariance : RadiusProperties := hL.2.1
  have hSelectionNondegeneracy : RadiusDimInvariant := hL.2.2.1
  have hAdmissibleEstimates : AdmissibleValueEstimates := hL.2.2.2.1
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (_root_.map_ne_zero _).mpr two_ne_zero
  have hw0 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hDimTwo : size2 (S.projectedUnitValuation 2) < 0 :=
    dim_neg_of_lt_one_order_zero4 ((S.projectedUnitValuation).ne_zero_iff.mpr h2) hw0 (S.real2 2)
  have hDimTwoAll : ∀ d, size2 (S.w d 2) < 0 := fun d => by rw [S.size]; exact hDimTwo
  have hTwoLtOne2 : ∀ d, S.w d 2 < 1 := fun d =>
    lt_of_dim_lt5 one_ne_zero (by rw [dim_and_order_one6.1]; exact hDimTwoAll d)
  have hOrderZero24 : ∀ d, secondaryOrder (S.w d 2) = 0 := fun d => by
    have := S.const d 2
    rwa [map_ofNat] at this
  have special_bot := hIndexPermInvariance K F D u hs S.projectedUnitValuation S.δ0 q0 hw0 S.generatorPencil2 hCorrectionBounds
  have trivialCase : ∀ d, _ := fun d => hIndexPermInvariance K F D u hs (S.w d) (S.δ d) (q d) (hTwoLtOne2 d) (S.ap d) (hf d)
  refine ⟨hL, flat_product_compatibility hs σ, hb, hCorrectionBounds, hf, ⟨?_, ?_⟩, label_symmetry_product_compatibility hM σ, ?_⟩
  · intro d
    show secondaryOrder (pairingGrowth D (S.w d) (S.δ d) (u ∘ σ)) = 0
    rw [(trivialCase d).2.1 σ]
    exact hLocalRadiusOrderZero d
  · intro k d
    rw [special_bot.2.1 σ]
    have hR : pairingGrowth D S.projectedUnitValuation S.δ0 u ≠ 0 := special_bot.1
    have hLocalRadiusNeZero : pairingGrowth D (S.w d) (S.δ d) u ≠ 0 := (trivialCase d).1
    have hLocalTwo3 : S.w d 2 ≠ 0 := (S.w d).ne_zero_iff.mpr h2
    have hm := dim_and_order_mul2 (pow_ne_zero 49 hLocalTwo3) hLocalRadiusNeZero
    have hp := dim_and_order_pow hLocalTwo3 49
    have hla : size2 (S.w d 2 ^ 49 * pairingGrowth D (S.w d) (S.δ d) u) < size2 (pairingGrowth D S.projectedUnitValuation S.δ0 u) := by
      rw [hm.1, hp.1, hSelectionNondegeneracy K F D u hs S q0 q hb hCorrectionBounds hf d]
      have := hDimTwoAll d
      push_cast
      linarith
    have hDimLt3 := lt_of_dim_lt5 hR hla
    have hScaledOrderZero : secondaryOrder (S.w d 2 ^ 49 * pairingGrowth D (S.w d) (S.δ d) u) = 0 := by
      rw [hm.2, hp.2, hOrderZero24 d]
      have : secondaryOrder (pairingGrowth D (S.w d) (S.δ d) u) = 0 := hLocalRadiusOrderZero d
      rw [this]
      ring
    obtain ⟨hle, heq⟩ := flat_nu_bound hIndexPermInvariance hAdmissibleEstimates hs (hTwoLtOne2 d) (S.ap d) (hf d) σ k
    obtain ⟨hI, hnI⟩ := hT (σ k) d
    constructor
    · intro hk
      rw [heq (by rw [hI hk]; exact hDimLt3), hI hk]
    · intro hk
      obtain ⟨Y, hErrorBound24, hYBound3, hStrictUpper⟩ := hnI hk
      refine ⟨max Y _, ?_, hle.trans (max_le_max hYBound3 le_rfl), max_lt hStrictUpper hDimLt3⟩
      rcases max_choice Y (S.w d 2 ^ 49 * pairingGrowth D (S.w d) (S.δ d) u) with h | h <;> rw [h]
      · exact hErrorBound24
      · exact hScaledOrderZero
  · intro d
    rw [product_compatibility_comp_perm, product_compatibility_comp_perm]
    exact hE d

theorem valuation_order_zero11 : secondaryOrder (0 : Γ) = 0 := by
  simp [secondaryOrder]

theorem valuation_order_one9 : secondaryOrder (1 : Γ) = 0 := by
  rw [← WithZero.coe_one]
  simp only [secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem order_zero_mul {a b : Γ} (ha : secondaryOrder a = 0) (hb : secondaryOrder b = 0) : secondaryOrder (a * b) = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [secondaryOrder]
  rcases eq_or_ne b 0 with rfl | hbNeZero22
  · simp [secondaryOrder]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hbNeZero22
  rw [← WithZero.coe_mul]
  simp only [secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add] at ha hb ⊢
  linarith

theorem order_zero_inv {a : Γ} (ha : secondaryOrder a = 0) : secondaryOrder a⁻¹ = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [secondaryOrder]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha0
  rw [← WithZero.coe_inv]
  simp only [secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_inv, ofLex_neg,
    Prod.snd_neg] at ha ⊢
  linarith

theorem order_zero_div {a b : Γ} (ha : secondaryOrder a = 0) (hb : secondaryOrder b = 0) : secondaryOrder (a / b) = 0 := by
  rw [div_eq_mul_inv]
  exact order_zero_mul ha (order_zero_inv hb)

theorem order_zero_pow {a : Γ} (ha : secondaryOrder a = 0) (n : ℕ) : secondaryOrder (a ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero]; exact valuation_order_one9
  | succ n ih => rw [pow_succ]; exact order_zero_mul ih ha

theorem order_zero_max {a b : Γ} (ha : secondaryOrder a = 0) (hb : secondaryOrder b = 0) : secondaryOrder (max a b) = 0 := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem order_zero_min {a b : Γ} (ha : secondaryOrder a = 0) (hb : secondaryOrder b = 0) : secondaryOrder (min a b) = 0 := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem order_zero_finset_sup {ι : Type} (s : Finset ι) (f : ι → Γ) (hf : ∀ i, secondaryOrder (f i) = 0) :
    secondaryOrder (s.sup f) = 0 := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sup_empty]; exact valuation_order_zero11
  | cons a s _ ih =>
    rw [Finset.sup_cons]
    rcases le_total (f a) (s.sup f) with h | h
    · rw [sup_of_le_right h]; exact ih
    · rw [sup_of_le_left h]; exact hf a

theorem coordinate_sup_order_zero3 {F : Type} [Field F] {w : Valuation F Γ} (h0 : ∀ g, secondaryOrder (w g) = 0)
    (v : Fin 4 → F) : secondaryOrder (maxCoordValuation w v) = 0 :=
  order_zero_finset_sup _ _ fun i => h0 (v i)

theorem derivative_bound_order_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} (h0 : ∀ g, secondaryOrder (w g) = 0) (v : Fin 4 → F) (i j : Fin 4) :
    secondaryOrder (pp D w v i j) = 0 := by
  unfold pp
  exact order_zero_div (h0 _) (order_zero_pow (coordinate_sup_order_zero3 h0 v) 2)

theorem log_deriv_bound_order_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} (h0 : ∀ g, secondaryOrder (w g) = 0) (v : Fin 4 → F) : secondaryOrder (pairValuationSup D w v) = 0 := by
  unfold pairValuationSup
  exact order_zero_finset_sup _ _ fun c => derivative_bound_order_zero D h0 v c.1 c.2

theorem permuted_bound_order_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} (h0 : ∀ g, secondaryOrder (w g) = 0) (v : Fin 4 → F) : secondaryOrder (pairValuationMax D w v) = 0 := by
  unfold pairValuationMax
  exact order_zero_max (derivative_bound_order_zero D h0 v 0 1) (derivative_bound_order_zero D h0 v 2 3)

theorem nu_order_zero {F : Type} [Field F] {w : Valuation F Γ} (h0 : ∀ g, secondaryOrder (w g) = 0)
    (v : Fin 4 → F) : secondaryOrder (pairMaxRatio w v) = 0 := by
  unfold pairMaxRatio
  exact order_zero_div (order_zero_min (order_zero_max (h0 _) (h0 _))
    (order_zero_max (h0 _) (h0 _))) (coordinate_sup_order_zero3 h0 v)

theorem product_bound_order_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} (δ : F → F) (h0 : ∀ g, secondaryOrder (w g) = 0) (v : Fin 4 → F) :
    secondaryOrder (normalizedRankWeight D w δ v) = 0 := by
  unfold normalizedRankWeight
  exact order_zero_div (h0 _) (order_zero_pow (coordinate_sup_order_zero3 h0 v) 4)

theorem pair_bound_order_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} (δ : F → F) (h0 : ∀ g, secondaryOrder (w g) = 0) (v : Fin 4 → F) :
    secondaryOrder (ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ v) = 0 := by
  unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize
  split_ifs
  · exact order_zero_mul (h0 _) (order_zero_pow (coordinate_sup_order_zero3 h0 v) 3)
  · exact product_bound_order_zero D δ h0 v
  · exact product_bound_order_zero D δ h0 _

theorem index_bound_order_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} (δ : F → F) (h0 : ∀ g, secondaryOrder (w g) = 0)
    (v : Fin 4 → F) : secondaryOrder (ArithmeticCore.DiophantineExamples.localValuationBound D w δ v) = 0 := by
  have e := log_deriv_bound_order_zero D h0 v
  have n := permuted_bound_order_zero D h0 v
  have s := nu_order_zero h0 v
  have j := pair_bound_order_zero D δ h0 v
  have a := coordinate_sup_order_zero3 h0 v
  unfold ArithmeticCore.DiophantineExamples.localValuationBound
  refine order_zero_max (order_zero_max ?_ ?_) (order_zero_max ?_ ?_)
  · exact order_zero_pow (order_zero_mul e n) 7
  · exact order_zero_pow (order_zero_div (order_zero_mul
      (order_zero_pow (order_zero_div (h0 _) a) 7) (order_zero_pow e 2))
      (order_zero_pow s 5)) 7
  · exact order_zero_mul (order_zero_pow (order_zero_mul s e) 6)
      (order_zero_pow j 8)
  · exact order_zero_pow j 14

theorem global_bound_order_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} (δ : F → F) (h0 : ∀ g, secondaryOrder (w g) = 0)
    (v : Fin 4 → F) : secondaryOrder (ArithmeticCore.DiophantineExamples.pairingGrowth D w δ v) = 0 := by
  unfold ArithmeticCore.DiophantineExamples.pairingGrowth
  split_ifs
  · exact index_bound_order_zero D δ h0 _
  · exact order_zero_pow (order_zero_max (log_deriv_bound_order_zero D h0 v)
      (order_zero_finset_sup _ _ fun k => product_bound_order_zero D δ h0 _)) 14

theorem dim_le_of_le13 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : size2 a ≤ size2 b := by
  have hb : b ≠ 0 := fun e => ha (le_zero_iff.mp (e ▸ h))
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  simp only [size2, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem lt_of_dim_lt_right_ne_zero3 {a b : Γ} (hb : b ≠ 0) (h : size2 a < size2 b) : a < b := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_lt_iff.mpr hb
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [size2, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  refine WithZero.coe_lt_coe.mpr (not_le.mp fun hyx => ?_)
  have hyx' : Multiplicative.toAdd y ≤ Multiplicative.toAdd x := hyx
  rcases (Prod.Lex.le_iff).mp hyx' with h' | ⟨h', _⟩
  · exact absurd h (not_lt.mpr h'.le)
  · exact absurd h (not_lt.mpr h'.le)

theorem eq_of_dim_eq_order_eq4 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : size2 a = size2 b)
    (ho : secondaryOrder a = secondaryOrder b) : a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at hl ho
  have hxy : x = y :=
    Multiplicative.toAdd.injective (ofLex.injective (Prod.ext hl ho))
  rw [hxy]

theorem binary_step_dim_comparison {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  by_cases h2 : (2 : F) = 0
  · rw [h2, map_zero]
    exact zero_lt_one
  have h0 : S.projectedUnitValuation 2 ≠ 0 := (S.projectedUnitValuation).ne_zero_iff.mpr h2
  have hs : S.projectedUnitValuation 2 < 1 := S.small
  have hOneNe : (1 : Γ) ≠ 0 := one_ne_zero
  have hl : size2 (S.projectedUnitValuation 2) < size2 1 := by
    rcases (dim_le_of_le13 h0 hs.le).lt_or_eq with h | h
    · exact h
    · exact absurd (eq_of_dim_eq_order_eq4 h0 hOneNe h (by rw [S.real2, valuation_order_one9])) hs.ne
  apply lt_of_dim_lt_right_ne_zero3 hOneNe
  rw [S.size]
  exact hl

theorem nu_le_of_valuation_le {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) {X X' : F}
    (h : w X ≤ w X') : nu2 w v X ≤ nu2 w v X' := by
  have key : ∀ E : F, nu2 w v E = (w (∏ i, v i) ^ 2 * w E ^ 7 / w (v 0)) ^ 7 := by
    intro E
    rw [nu2, map_div₀, map_mul, map_pow, map_pow]
  rw [key, key, div_eq_mul_inv, div_eq_mul_inv]
  exact pow_le_pow_left' (mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _) 7


theorem flat_index_dim_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : LocalSetup u S q0 q I) (σ : Perm (Fin 4)) (E : F)
    (hE : IsAdmissibleAuxiliaryValue D S.projectedUnitValuation S.δ0 q0 (u ∘ σ) E) :
    (σ 0 ∈ I → nu2 S.projectedUnitValuation (u ∘ σ) E = pairingGrowth D S.projectedUnitValuation S.δ0 u) ∧
      (σ 0 ∉ I → nu2 S.projectedUnitValuation (u ∘ σ) E < pairingGrowth D S.projectedUnitValuation S.δ0 u) := by
  have hSym := symmetric_flat_nu_bound hS σ
  obtain ⟨hL, hs, hB, hF0, hF, ⟨-, hT⟩, hM, -⟩ := hS
  obtain ⟨-, hLocal, -, hFoundation, hLocalSpec, -⟩ := hL
  have hMatchedSigma2 : NondegenerateSolution D (u ∘ σ) := hSym.2.1
  obtain ⟨-, -, d, -, -⟩ := binary_square_step_order S u hM
  have hnl := hFoundation K F D u hs (S.w d) (S.δ d) (q d) (binary_step_dim_comparison S d) (S.ap d) (hF d)
  have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      IsAdmissibleAuxiliaryValue D (S.w d) (S.δ d) (q d) (u ∘ c.1) c.2 := by
    obtain ⟨τ, E', h0, h1⟩ := hnl.1 (σ 0)
    exact ⟨(τ, E'), h0, h1⟩
  have hEncodeEq : to_absolute_value_apply D (S.w d) (S.δ d) (q d) u (σ 0) =
      nu2 (S.w d) (u ∘ hex.choose.1) hex.choose.2 := by
    unfold to_absolute_value_apply
    exact dite_eq_left_of_eq_true (eq_true hex)
  obtain ⟨hc0, hAdmissibleBound2⟩ := hex.choose_spec
  set c := hex.choose.1 with hc
  set E' := hex.choose.2 with hEDef8
  have hFixesZero : (σ⁻¹ * c) 0 = 0 := by
    simp [Perm.mul_apply, hc0]
  have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * c) = u ∘ c := by
    funext x
    simp
  have hPermComparison := hLocalSpec K F D (u ∘ σ) hMatchedSigma2 S q0 q hB hF0 hF d (σ⁻¹ * c) E E' hFixesZero hE
    (by rw [hcomp]; exact hAdmissibleBound2)
  have hsy := hLocal K F D u hs S.projectedUnitValuation S.δ0 q0 S.small S.generatorPencil2 hF0
  rw [hsy.2.1 σ] at hPermComparison
  have hRadiusNeZero3 : pairingGrowth D S.projectedUnitValuation S.δ0 u ≠ 0 := hsy.1
  have hBaseOrderZero : secondaryOrder (pairingGrowth D S.projectedUnitValuation S.δ0 u) = 0 := global_bound_order_zero D S.δ0 S.real2 u
  have hStrictBound10 : S.projectedUnitValuation 2 ^ 49 * pairingGrowth D S.projectedUnitValuation S.δ0 u < pairingGrowth D S.projectedUnitValuation S.δ0 u :=
    mul_lt_of_lt_one_left (zero_lt_iff.mpr hRadiusNeZero3) (pow_lt_one₀ zero_le S.small (by norm_num))
  have hLtTrans := lt_of_le_of_lt hPermComparison hStrictBound10
  set y := (∏ i, (u ∘ σ) i) ^ 2 * E' ^ 7 / (u ∘ σ) 0 with hy
  have e1 : (∏ i, (u ∘ c) i) ^ 2 * E' ^ 7 / (u ∘ c) 0 = y := by
    rw [hy, Function.comp_apply, Function.comp_apply, hc0]
    congr 3
    exact (Equiv.prod_comp c u).trans (Equiv.prod_comp σ u).symm
  have hEncodeY : to_absolute_value_apply D (S.w d) (S.δ d) (q d) u (σ 0) = S.w d (y ^ 7) := by
    rw [hEncodeEq, nu2, e1, map_pow]
  have hy0 : nu2 S.projectedUnitValuation (u ∘ σ) E' = S.projectedUnitValuation (y ^ 7) := by
    rw [nu2, map_pow]
  have hDimEq : size2 (S.projectedUnitValuation (y ^ 7)) = size2 (S.w d (y ^ 7)) := (S.size d _).symm
  have hOrderZero24 : secondaryOrder (S.projectedUnitValuation (y ^ 7)) = 0 := S.real2 _
  have hmax : nu2 S.projectedUnitValuation (u ∘ σ) E ≤ max (nu2 S.projectedUnitValuation (u ∘ σ) E') (nu2 S.projectedUnitValuation (u ∘ σ) (E - E')) := by
    have h : S.projectedUnitValuation E ≤ max (S.projectedUnitValuation E') (S.projectedUnitValuation (E - E')) := by
      calc S.projectedUnitValuation E = S.projectedUnitValuation (E' + (E - E')) := by rw [add_sub_cancel]
        _ ≤ _ := S.projectedUnitValuation.map_add _ _
    rcases le_max_iff.mp h with h | h
    · exact le_max_of_le_left (nu_le_of_valuation_le _ _ h)
    · exact le_max_of_le_right (nu_le_of_valuation_le _ _ h)
  constructor
  · intro hk
    have hWitness : S.w d (y ^ 7) = pairingGrowth D S.projectedUnitValuation S.δ0 u := by
      rw [← hEncodeY]
      exact (hT (σ 0) d).1 hk
    have hNonzero : S.projectedUnitValuation (y ^ 7) ≠ 0 := by
      have h1 : S.w d (y ^ 7) ≠ 0 := by rw [hWitness]; exact hRadiusNeZero3
      exact (S.projectedUnitValuation).ne_zero_iff.mpr ((S.w d).ne_zero_iff.mp h1)
    have heq : nu2 S.projectedUnitValuation (u ∘ σ) E' = pairingGrowth D S.projectedUnitValuation S.δ0 u := by
      rw [hy0]
      exact eq_of_dim_eq_order_eq4 hNonzero hRadiusNeZero3 (by rw [hDimEq, hWitness]) (by rw [hOrderZero24, hBaseOrderZero])
    have hDiffLt : S.projectedUnitValuation (E - E') < S.projectedUnitValuation E' := by
      by_contra hNotLt14
      have h2 := nu_le_of_valuation_le S.projectedUnitValuation (u ∘ σ) (not_lt.mp hNotLt14)
      rw [heq] at h2
      exact absurd hLtTrans (not_lt.mpr h2)
    have hValEq : S.projectedUnitValuation E = S.projectedUnitValuation E' := S.projectedUnitValuation.map_eq_of_sub_lt hDiffLt
    rw [← heq]
    exact le_antisymm (nu_le_of_valuation_le _ _ hValEq.le) (nu_le_of_valuation_le _ _ hValEq.ge)
  · intro hk
    obtain ⟨Y, hErrorBound24, hScaledEq, hYStrict⟩ := (hT (σ 0) d).2 hk
    rw [hEncodeY] at hScaledEq
    have h1 : nu2 S.projectedUnitValuation (u ∘ σ) E' < pairingGrowth D S.projectedUnitValuation S.δ0 u := by
      rw [hy0]
      by_cases hz : S.w d (y ^ 7) = 0
      · have h7 : y ^ 7 = 0 := (S.w d).zero_iff.mp hz
        rw [h7, map_zero]
        exact zero_lt_iff.mpr hRadiusNeZero3
      · have hYNe : Y ≠ 0 := fun h => hz (le_antisymm (h ▸ hScaledEq) zero_le)
        have hDimLt : size2 Y < size2 (pairingGrowth D S.projectedUnitValuation S.δ0 u) := by
          rcases (dim_le_of_le13 hYNe hYStrict.le).lt_or_eq with h | h
          · exact h
          · exact absurd (eq_of_dim_eq_order_eq4 hYNe hRadiusNeZero3 h (by rw [hErrorBound24, hBaseOrderZero])) hYStrict.ne
        apply lt_of_dim_lt_right_ne_zero3 hRadiusNeZero3
        rw [hDimEq]
        exact lt_of_le_of_lt (dim_le_of_le13 hz hScaledEq) hDimLt
    exact lt_of_le_of_lt hmax (max_lt h1 hLtTrans)


theorem flat_index_strict_dim_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : LocalSetup u S q0 q I) :
    ∀ i j, i ≠ j → S.projectedUnitValuation (u i) < maxCoordValuation S.projectedUnitValuation u → S.projectedUnitValuation (u j) = maxCoordValuation S.projectedUnitValuation u := by
  intro a b hab ha
  obtain ⟨-, hs, -, -, -, -, ⟨i, j, hi, hc⟩, -⟩ := hS
  by_contra hbNeZero22
  have hb : S.projectedUnitValuation (u b) < maxCoordValuation S.projectedUnitValuation u :=
    lt_of_le_of_ne (Finset.le_sup (f := fun k => S.projectedUnitValuation (u k)) (Finset.mem_univ b)) hbNeZero22
  have huiNeZero : u i ≠ 0 := hs.ne i
  have hpos : 0 < S.projectedUnitValuation (u i) := zero_lt_iff.mpr ((S.projectedUnitValuation).ne_zero_iff.mpr huiNeZero)
  have small : ∀ x : F, S.projectedUnitValuation x < maxCoordValuation S.projectedUnitValuation u → S.projectedUnitValuation (x / u i) < 1 := fun x hx => by
    rw [map_div₀, div_lt_one₀ hpos, hi]
    exact hx
  have hia : i ≠ a := fun h => ha.ne (h ▸ hi)
  have hib : i ≠ b := fun h => hb.ne (h ▸ hi)
  by_cases hji : j = i
  · apply hc 1
    rw [hji, div_self huiNeZero, map_one, sub_self, map_zero]
    exact zero_lt_one
  by_cases hjEqA2 : j = a
  · apply hc 0
    rw [map_zero, sub_zero, hjEqA2]
    exact small _ ha
  by_cases hjEqB : j = b
  · apply hc 0
    rw [map_zero, sub_zero, hjEqB]
    exact small _ hb
  have hu : ∀ a b i j : Fin 4, a ≠ b → i ≠ a → i ≠ b → j ≠ i → j ≠ a → j ≠ b →
      (Finset.univ : Finset (Fin 4)) = {j, i, a, b} := by decide
  have hsum := hs.eq
  rw [hu a b i j hab hia hib hji hjEqA2 hjEqB, Finset.sum_insert (by simp [hji, hjEqA2, hjEqB]),
    Finset.sum_insert (by simp [hia, hib]), Finset.sum_pair hab] at hsum
  apply hc (-1)
  have e : u j / u i - algebraMap K F (-1) = -(u a + u b) / u i := by
    rw [map_neg, map_one, sub_neg_eq_add, eq_div_iff huiNeZero, add_mul, div_mul_cancel₀ _ huiNeZero]
    linear_combination hsum
  rw [e]
  apply small
  rw [Valuation.map_neg]
  exact (S.projectedUnitValuation).map_add_lt ha hb

theorem mul_le_of_scaled_product_le {N a b c x y : Γ} (hN : 0 < N) (hb : b ≤ N) (hc : c ≤ N)
    (h : N * x ≤ b * y) : a * c * x ^ 7 ≤ a * b * y ^ 7 := by
  have hxy : x ≤ y := by
    have h2 : N * x ≤ N * y := h.trans (by gcongr)
    exact le_of_mul_le_mul_left h2 hN
  calc a * c * x ^ 7 = a * (c * x) * x ^ 6 := by rw [pow_succ' x 6]; ac_rfl
    _ ≤ a * (N * x) * y ^ 6 := by gcongr
    _ ≤ a * (b * y) * y ^ 6 := by gcongr
    _ = a * b * y ^ 7 := by rw [pow_succ' y 6]; ac_rfl

theorem valuation_cross_product_bound {F : Type} [Field F] (w : Valuation F Γ) {N : Γ}
    {a a' c c' x x' y y' : F} (hN : 0 < N) (ha : w a ≤ N) (ha' : w a' ≤ N) (hc : w c ≤ N)
    (hc' : w c' ≤ N) (h0 : a + a' + c + c' = 0) (h1 : a * x + a' * x' + c * y + c' * y' = 0)
    (hs : w (a + a') = N) :
    w (a * c * (x - y) ^ 7) ≤ max (w (a * a' * (x - x') ^ 7)) (w (c * c' * (y - y') ^ 7)) := by
  have e : (a + a') * (x - y) = a' * (x - x') + c' * (y - y') := by
    linear_combination h1 - y * h0
  have h2 : N * w (x - y) ≤ max (w a' * w (x - x')) (w c' * w (y - y')) := by
    rw [← hs, ← map_mul, e, ← map_mul, ← map_mul]
    exact w.map_add _ _
  simp only [map_mul, map_pow]
  rcases le_max_iff.mp h2 with h | h
  · exact le_max_of_le_left (mul_le_of_scaled_product_le hN ha' hc h)
  · rw [mul_comm (w a) (w c)]
    exact le_max_of_le_right (mul_le_of_scaled_product_le hN hc' ha h)

theorem log_deriv_coordinate_product {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (hs : NondegenerateSolution D u) (i j : Fin 4) :
    pp D w u i j = w (u i * u j * (D (u i) / u i - D (u j) / u j) ^ 7) / maxCoordValuation w u ^ 2 := by
  have hi := hs.ne i
  have hj := hs.ne j
  have e : logDeriv2 D (u i / u j) = D (u i) / u i - D (u j) / u j := by
    unfold logDeriv2
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  unfold pp
  rw [e]

theorem log_deriv_pair_product {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (hs : NondegenerateSolution D u) (h : w (u 0 + u 1) = maxCoordValuation w u) :
    pairValuationSup D w u ≤ pairValuationMax D w u := by
  have hle : ∀ i, w (u i) ≤ maxCoordValuation w u := fun i =>
    Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ i)
  have hN : 0 < maxCoordValuation w u :=
    (zero_lt_iff.mpr (w.ne_zero_iff.mpr (hs.ne 0))).trans_le (hle 0)
  have h0 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hs.eq
    rwa [Fin.sum_univ_four] at this
  have hl : ∀ i, u i * (D (u i) / u i) = D (u i) := fun i => mul_div_cancel₀ _ (hs.ne i)
  have h1 : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, h0, map_zero]
  have hSumZero : ∀ a a' c c' : Fin 4, u a + u a' + u c + u c' = 0 →
      D (u a) + D (u a') + D (u c) + D (u c') = 0 → w (u a + u a') = maxCoordValuation w u →
      pp D w u a c ≤ max (pp D w u a a') (pp D w u c c') := by
    intro a a' c c' e0 e1 e2
    have k := valuation_cross_product_bound w (x := D (u a) / u a) (x' := D (u a') / u a')
      (y := D (u c) / u c) (y' := D (u c') / u c') hN (hle a) (hle a') (hle c) (hle c') e0
      (by rw [hl, hl, hl, hl]; exact e1) e2
    rw [log_deriv_coordinate_product D u w hs, log_deriv_coordinate_product D u w hs, log_deriv_coordinate_product D u w hs]
    rcases le_max_iff.mp k with k | k
    · exact le_max_of_le_left (div_le_div_of_nonneg_right k zero_le)
    · exact le_max_of_le_right (div_le_div_of_nonneg_right k zero_le)
  have h' : w (u 1 + u 0) = maxCoordValuation w u := by rwa [add_comm]
  have hPP01 : pp D w u 0 1 ≤ pairValuationMax D w u := le_max_left _ _
  have hPP23 : pp D w u 2 3 ≤ pairValuationMax D w u := le_max_right _ _
  have hPP10 : pp D w u 1 0 ≤ pairValuationMax D w u := log_deriv_inv_valuation D w u 0 1 ▸ hPP01
  have hPP32 : pp D w u 3 2 ≤ pairValuationMax D w u := log_deriv_inv_valuation D w u 2 3 ▸ hPP23
  have hPP02 : pp D w u 0 2 ≤ pairValuationMax D w u := (hSumZero 0 1 2 3 h0 h1 h).trans (max_le hPP01 hPP23)
  have hPP03 : pp D w u 0 3 ≤ pairValuationMax D w u :=
    (hSumZero 0 1 3 2 (by linear_combination h0) (by linear_combination h1) h).trans
      (max_le hPP01 hPP32)
  have hPP12 : pp D w u 1 2 ≤ pairValuationMax D w u :=
    (hSumZero 1 0 2 3 (by linear_combination h0) (by linear_combination h1) h').trans
      (max_le hPP10 hPP23)
  have hPP13 : pp D w u 1 3 ≤ pairValuationMax D w u :=
    (hSumZero 1 0 3 2 (by linear_combination h0) (by linear_combination h1) h').trans
      (max_le hPP10 hPP32)
  have hPP20Le : pp D w u 2 0 ≤ pairValuationMax D w u := log_deriv_inv_valuation D w u 0 2 ▸ hPP02
  have hPP30Le : pp D w u 3 0 ≤ pairValuationMax D w u := log_deriv_inv_valuation D w u 0 3 ▸ hPP03
  have hPP21Le : pp D w u 2 1 ≤ pairValuationMax D w u := log_deriv_inv_valuation D w u 1 2 ▸ hPP12
  have hPP31Le : pp D w u 3 1 ≤ pairValuationMax D w u := log_deriv_inv_valuation D w u 1 3 ▸ hPP13
  have pd : ∀ i, pp D w u i i ≤ pairValuationMax D w u := fun i => by
    rw [log_deriv_coordinate_product D u w hs]
    simp
  unfold pairValuationSup
  refine Finset.sup_le fun c _ => ?_
  obtain ⟨i, j⟩ := c
  fin_cases i <;> fin_cases j
  exacts [pd 0, hPP01, hPP02, hPP03, hPP10, pd 1, hPP12, hPP13, hPP20Le, hPP21Le, pd 2, hPP23, hPP30Le, hPP31Le, hPP32, pd 3]

theorem log_deriv_coordinate_ratio2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (hs : NondegenerateSolution D u) (hz : pairValuationMax D w u < pairValuationSup D w u)
    (h1 : ∀ i j, i ≠ j → w (u i) < maxCoordValuation w u → w (u j) = maxCoordValuation w u) : ∀ i, w (u i) = maxCoordValuation w u := by
  intro i
  by_contra hiBound3
  have hi : w (u i) < maxCoordValuation w u :=
    lt_of_le_of_ne (Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ i)) hiBound3
  refine hz.not_ge (log_deriv_pair_product D u w hs ?_)
  have h0 : u 0 + u 1 = -(u 2 + u 3) := by
    have := hs.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have key : ∀ a b : Fin 4, a ≠ b → w (u a) < maxCoordValuation w u → w (u a + u b) = maxCoordValuation w u := by
    intro a b hab ha
    have hb := h1 a b hab ha
    rw [← hb] at ha ⊢
    exact w.map_add_eq_of_lt_right ha
  fin_cases i
  · exact key 0 1 (by decide) hi
  · rw [add_comm]
    exact key 1 0 (by decide) hi
  · rw [h0, Valuation.map_neg]
    exact key 2 3 (by decide) hi
  · rw [h0, Valuation.map_neg, add_comm]
    exact key 3 2 (by decide) hi

theorem log_deriv_mul5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : logDeriv2 D (g / h) = logDeriv2 D g - logDeriv2 D h := by
  unfold logDeriv2
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem log_deriv_product_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (hs : NondegenerateSolution D u) (hz : pairValuationMax D w u < pairValuationSup D w u)
    (hu : ∀ i, w (u i) = maxCoordValuation w u) : LocalConfiguration D w u := by
  have hN : 0 < maxCoordValuation w u := by
    rw [← hu 0]
    exact zero_lt_iff.mpr (w.ne_zero_iff.mpr (hs.ne 0))
  have hpp : ∀ i j, pp D w u i j = w (logDeriv2 D (u i) - logDeriv2 D (u j)) ^ 7 := fun i j => by
    unfold pp
    rw [log_deriv_mul5 D (hs.ne i) (hs.ne j), map_mul, map_mul, map_pow, hu i, hu j, ← pow_two,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hN.ne')]
  suffices h : w (u 0 + u 1) < maxCoordValuation w u from ⟨hz, by rwa [hu 1], by rwa [hu 3]⟩
  by_contra hNotLt14
  rw [not_lt] at hNotLt14
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hs.eq
    rwa [Fin.sum_univ_four] at this
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hsum, map_zero]
  have hL : ∀ i, u i * logDeriv2 D (u i) = D (u i) := fun i => by
    unfold logDeriv2
    exact mul_div_cancel₀ _ (hs.ne i)
  have key : (u 0 + u 1) * (logDeriv2 D (u 1) - logDeriv2 D (u 3)) =
      -(u 0 * (logDeriv2 D (u 0) - logDeriv2 D (u 1)) + u 2 * (logDeriv2 D (u 2) - logDeriv2 D (u 3))) := by
    linear_combination hD - logDeriv2 D (u 3) * hsum + hL 0 + hL 1 + hL 2 + hL 3
  obtain ⟨M, hM⟩ : ∃ M, M = max (w (logDeriv2 D (u 0) - logDeriv2 D (u 1))) (w (logDeriv2 D (u 2) - logDeriv2 D (u 3))) :=
    ⟨_, rfl⟩
  have hFirstPair4 : w (logDeriv2 D (u 0) - logDeriv2 D (u 1)) ≤ M := hM ▸ le_max_left _ _
  have h23 : w (logDeriv2 D (u 2) - logDeriv2 D (u 3)) ≤ M := hM ▸ le_max_right _ _
  have h13 : w (logDeriv2 D (u 1) - logDeriv2 D (u 3)) ≤ M := by
    have h1 : w ((u 0 + u 1) * (logDeriv2 D (u 1) - logDeriv2 D (u 3))) ≤ maxCoordValuation w u * M := by
      rw [key, Valuation.map_neg]
      refine w.map_add_le ?_ ?_
      · rw [map_mul, hu 0]
        exact mul_le_mul_of_nonneg_left hFirstPair4 hN.le
      · rw [map_mul, hu 2]
        exact mul_le_mul_of_nonneg_left h23 hN.le
    rw [map_mul] at h1
    exact le_of_mul_le_mul_left
      ((mul_le_mul_of_nonneg_right hNotLt14 zero_le).trans h1) hN
  have h3 : ∀ i, w (logDeriv2 D (u i) - logDeriv2 D (u 3)) ≤ M := fun i => by
    fin_cases i
    · have e : logDeriv2 D (u 0) - logDeriv2 D (u 3) =
          (logDeriv2 D (u 0) - logDeriv2 D (u 1)) + (logDeriv2 D (u 1) - logDeriv2 D (u 3)) := by ring
      show w (logDeriv2 D (u 0) - logDeriv2 D (u 3)) ≤ M
      rw [e]
      exact w.map_add_le hFirstPair4 h13
    · exact h13
    · exact h23
    · show w (logDeriv2 D (u 3) - logDeriv2 D (u 3)) ≤ M
      rw [sub_self, map_zero]
      exact zero_le
  have hSurjective8 : ∀ i j, w (logDeriv2 D (u i) - logDeriv2 D (u j)) ≤ M := fun i j => by
    have e : logDeriv2 D (u i) - logDeriv2 D (u j) =
        (logDeriv2 D (u i) - logDeriv2 D (u 3)) - (logDeriv2 D (u j) - logDeriv2 D (u 3)) := by ring
    rw [e]
    exact w.map_sub_le (h3 i) (h3 j)
  have hM7Le : M ^ 7 ≤ pairValuationMax D w u := by
    unfold pairValuationMax
    rw [hpp, hpp, hM]
    rcases le_total (w (logDeriv2 D (u 0) - logDeriv2 D (u 1))) (w (logDeriv2 D (u 2) - logDeriv2 D (u 3))) with h | h
    · rw [max_eq_right h]
      exact le_max_right _ _
    · rw [max_eq_left h]
      exact le_max_left _ _
  refine absurd hz (not_lt.mpr ?_)
  unfold pairValuationSup
  refine Finset.sup_le fun c _ => ?_
  rw [hpp]
  exact (pow_le_pow_left₀ zero_le (hSurjective8 _ _) 7).trans hM7Le

theorem order_antitone_of_dim_eq2 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : size2 a = size2 b) (h : a ≤ b) :
    secondaryOrder b ≤ secondaryOrder a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨_, h⟩
  · exact absurd hl (ne_of_lt h)
  · exact neg_le_neg h

theorem valuation_order_div7 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : secondaryOrder (a / b) = secondaryOrder a - secondaryOrder b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_div]
  simp only [secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_div, ofLex_sub,
    Prod.snd_sub]
  ring

theorem binary_step_order_comparison {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (u : Fin 4 → F) (hu : ∀ i, S.projectedUnitValuation (u i) = maxCoordValuation S.projectedUnitValuation u) (hM : HasNonconstantReduction u S) :
    (Function.support fun d => secondaryOrder (maxCoordValuation (S.w d) u)).Finite ∧ ∑ᶠ d, secondaryOrder (maxCoordValuation (S.w d) u) < 0 := by
  obtain ⟨i, j, d0, hi, hjSpec⟩ := binary_square_step_order S u hM
  have huiNeZero : u i ≠ 0 := by
    intro h
    simp [h, secondaryOrder] at hjSpec
  have u0 : ∀ k, u k ≠ 0 := fun k =>
    (S.projectedUnitValuation).ne_zero_iff.mp (by rw [hu k, ← hu i]; exact (S.projectedUnitValuation).ne_zero_iff.mpr huiNeZero)
  have projectedUnitValuation : ∀ d k, S.w d (u k) ≠ 0 := fun d k => (S.w d).ne_zero_iff.mpr (u0 k)
  have hex : ∀ d, ∃ k, maxCoordValuation (S.w d) u = S.w d (u k) := fun d => by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k => S.w d (u k))
    exact ⟨k, hk⟩
  have hle : ∀ d k, secondaryOrder (maxCoordValuation (S.w d) u) ≤ secondaryOrder (S.w d (u k)) := fun d k => by
    have h1 : S.w d (u k) ≤ maxCoordValuation (S.w d) u :=
      Finset.le_sup (f := fun k => S.w d (u k)) (Finset.mem_univ k)
    obtain ⟨l, hl⟩ := hex d
    rw [hl] at h1 ⊢
    refine order_antitone_of_dim_eq2 (projectedUnitValuation d k) (projectedUnitValuation d l) ?_ h1
    rw [S.size, S.size, hu k, hu l]
  have hU : (⋃ k, {d | secondaryOrder (S.w d (u k)) ≠ 0}).Finite :=
    Set.finite_iUnion fun k => S.fin (u k)
  have hsub : (Function.support fun d => secondaryOrder (maxCoordValuation (S.w d) u)) ⊆
      ⋃ k, {d | secondaryOrder (S.w d (u k)) ≠ 0} := by
    intro d hd
    obtain ⟨l, hl⟩ := hex d
    refine Set.mem_iUnion.mpr ⟨l, ?_⟩
    rw [Function.mem_support, hl] at hd
    exact hd
  refine ⟨hU.subset hsub, ?_⟩
  have hlt : secondaryOrder (maxCoordValuation (S.w d0) u) < secondaryOrder (S.w d0 (u j)) := by
    rw [map_div₀, valuation_order_div7 (projectedUnitValuation d0 j) (projectedUnitValuation d0 i)] at hjSpec
    have := hle d0 i
    omega
  have hT : (insert d0 (⋃ k, {d | secondaryOrder (S.w d (u k)) ≠ 0})).Finite := hU.insert d0
  have h1 : (Function.support fun d => secondaryOrder (maxCoordValuation (S.w d) u)) ⊆ hT.toFinset := by
    rw [hT.coe_toFinset]
    exact hsub.trans (Set.subset_insert _ _)
  have h2 : (Function.support fun d => secondaryOrder (S.w d (u j))) ⊆ hT.toFinset := by
    rw [hT.coe_toFinset]
    intro d hd
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨j, hd⟩)
  rw [← S.sum (u j), finsum_eq_sum_of_support_subset _ h1, finsum_eq_sum_of_support_subset _ h2]
  exact Finset.sum_lt_sum (fun d _ => hle d j)
    ⟨d0, hT.mem_toFinset.mpr (Set.mem_insert _ _), hlt⟩

theorem flat_order_comparison {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0)
    (hh : h ≠ 0) :
    S.projectedUnitValuation (halfSymbol D (S.δ d) g h - halfSymbol D S.δ0 g h) ≤ max (S.projectedUnitValuation (logDeriv2 D g)) (S.projectedUnitValuation (logDeriv2 D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have h2 : (2 : F) ≠ 0 := by
    have : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [this]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have key : ∀ x : F, x ≠ 0 → S.projectedUnitValuation ((S.δ d x - S.δ0 x - φ * D x) / (2 * x)) ≤ 1 := by
    intro x hx
    have hx2 : S.projectedUnitValuation (2 * x) ≠ 0 := (S.projectedUnitValuation).ne_zero_iff.mpr (mul_ne_zero h2 hx)
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr hx2), map_mul]
    simpa using hφ x
  have e : halfSymbol D (S.δ d) g h - halfSymbol D S.δ0 g h =
      (S.δ d g - S.δ0 g - φ * D g) / (2 * g) * logDeriv2 D h -
        (S.δ d h - S.δ0 h - φ * D h) / (2 * h) * logDeriv2 D g := by
    unfold halfSymbol symbol logDeriv2
    field_simp
    ring
  rw [e]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    exact le_trans (mul_le_of_le_one_left' (key g hg)) (le_max_right _ _)
  · rw [map_mul]
    exact le_trans (mul_le_of_le_one_left' (key h hh)) (le_max_left _ _)

theorem derivative_valuation_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) {g h k : F}
    (hg : g ≠ 0) (hh : h ≠ 0) (hk : k ≠ 0) :
    w (halfSymbol D δ (g * h) k - halfSymbol D δ g k - halfSymbol D δ h k) ≤ w (logDeriv2 D k) := by
  have hm := hA.mul g h
  have e : halfSymbol D δ (g * h) k - halfSymbol D δ g k - halfSymbol D δ h k =
      (δ (g * h) - g * δ h - h * δ g) * logDeriv2 D k / (2 * (g * h)) := by
    unfold halfSymbol symbol logDeriv2
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have hp : 0 < w (2 * (g * h)) :=
    zero_lt_iff.mpr (w.ne_zero_iff.mpr (mul_ne_zero h2 (mul_ne_zero hg hh)))
  rw [e, map_div₀, div_le_iff₀ hp, map_mul, mul_comm (w (logDeriv2 D k)), map_mul, map_mul]
  exact mul_le_mul_left (by simpa using hm) _

theorem valuation_order_mul16 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : secondaryOrder (a * b) = secondaryOrder a + secondaryOrder b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem valuation_order_pow10 {a : Γ} (ha : a ≠ 0) (n : ℕ) : secondaryOrder (a ^ n) = n * secondaryOrder a := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one]
    simp [secondaryOrder]
    rfl
  | succ n ih =>
    rw [pow_succ, valuation_order_mul16 (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

theorem dim_lt_of_lt_order_eq2 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ho : secondaryOrder a = secondaryOrder b) (h : a < b) :
    size2 a < size2 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.mp h
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at ho ⊢
  rcases (Prod.Lex.lt_iff).mp hxy with h | ⟨_, h⟩
  · exact h
  · exact absurd ho h.ne

theorem lt_of_dim_lt_of_ne_zero3 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : size2 a < size2 b) : a < b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [size2, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  refine WithZero.coe_lt_coe.mpr ?_
  show Multiplicative.toAdd x < Multiplicative.toAdd y
  exact (Prod.Lex.lt_iff).mpr (Or.inl h)

theorem binary_step_dim_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) {x y : F} (h : S.projectedUnitValuation x < S.projectedUnitValuation y) (d : S.Dir) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  by_cases hx : x = 0
  · rw [hx, map_zero]
    exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hy)
  refine lt_of_dim_lt_of_ne_zero3 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) ?_
  rw [S.size, S.size]
  exact dim_lt_of_lt_order_eq2 ((S.projectedUnitValuation).ne_zero_iff.mpr hx) ((S.projectedUnitValuation).ne_zero_iff.mpr hy)
    (by rw [S.real2, S.real2]) h

theorem binary_step_strict_dim_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) {x y : F} (h : S.projectedUnitValuation (x - y) < S.projectedUnitValuation y)
    (d : S.Dir) : S.w d x = S.w d y := by
  have h' := binary_step_dim_bound S h d
  calc S.w d x = S.w d ((x - y) + y) := by rw [sub_add_cancel]
    _ = S.w d y := (S.w d).map_add_eq_of_lt_right h'

theorem derivative_bound_dim_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, w (u i) = maxCoordValuation w u)
    (hMaxNeZero4 : maxCoordValuation w u ≠ 0) (i j : Fin 4) : pp D w u i j = w (logDeriv2 D (u i / u j)) ^ 7 := by
  unfold pp
  rw [map_mul, map_mul, map_pow]
  simp only [hu]
  rw [← pow_two, mul_div_cancel_left₀ _ (pow_ne_zero 2 hMaxNeZero4)]

theorem binary_step_order_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) {u : Fin 4 → F} (hNonzero : ∀ i, u i ≠ 0)
    (hN : LocalConfiguration D S.projectedUnitValuation u) (d : S.Dir) : LocalConfiguration D (S.w d) u := by
  obtain ⟨hz, h1, h3⟩ := hN
  refine ⟨?_, binary_step_dim_bound S h1 d, binary_step_dim_bound S h3 d⟩
  have hpos : ∀ w : Valuation F Γ, 0 < maxCoordValuation w u ^ 2 := fun w => by
    refine pow_pos ((zero_lt_iff.mpr (w.ne_zero_iff.mpr (hNonzero 0))).trans_le ?_) 2
    exact Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ 0)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => pp D S.projectedUnitValuation u c.1 c.2)
  have hep : pairValuationSup D S.projectedUnitValuation u = pp D S.projectedUnitValuation u c.1 c.2 := hc
  have step : ∀ i j, pp D S.projectedUnitValuation u i j ≤ pairValuationMax D S.projectedUnitValuation u →
      pp D (S.w d) u i j < pp D (S.w d) u c.1 c.2 := by
    intro i j hij
    have h0 : pp D S.projectedUnitValuation u i j < pp D S.projectedUnitValuation u c.1 c.2 := by
      rw [← hep]
      exact hij.trans_lt hz
    unfold pp at h0 ⊢
    rw [div_lt_div_iff_of_pos_right (hpos _)] at h0 ⊢
    exact binary_step_dim_bound S h0 d
  have hd : pp D (S.w d) u c.1 c.2 ≤ pairValuationSup D (S.w d) u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ c)
  exact (max_lt (step 0 1 (le_max_left _ _)) (step 2 3 (le_max_right _ _))).trans_le hd

theorem symmetric_flat_order_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : LocalSetup u S q0 q I)
    (hz : pairValuationMax D S.projectedUnitValuation u < pairValuationSup D S.projectedUnitValuation u) (hu : ∀ i, S.projectedUnitValuation (u i) = maxCoordValuation S.projectedUnitValuation u)
    (hN : LocalConfiguration D S.projectedUnitValuation u) : symbolOrMinorSize D S.projectedUnitValuation S.δ0 u ^ 14 < pairingGrowth D S.projectedUnitValuation S.δ0 u := by
  obtain ⟨L, hs, hb, hCorrectionBounds, hf, hT, hM, -⟩ := hS
  obtain ⟨-, hIndexPermInvariance, hSelectionNondegeneracy, -, -, -⟩ := L
  have hNonzero := hs.ne
  have hFirstPair4 : u 0 + u 1 ≠ 0 := hs.off 0 1 (by decide)
  have hMaxNeZero4 : maxCoordValuation S.projectedUnitValuation u ≠ 0 := by
    rw [← hu 0]
    exact (S.projectedUnitValuation).ne_zero_iff.mpr (hNonzero 0)
  have hTwoSmall4 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hLocalTwo3 : ∀ d, S.w d 2 < 1 := fun d => by
    have := binary_step_dim_bound S (x := 2) (y := 1) (by rwa [map_one]) d
    rwa [map_one] at this
  obtain ⟨sumWitness2, -, hRadiusEq7⟩ := hIndexPermInvariance K F D u hs S.projectedUnitValuation S.δ0 q0 hTwoSmall4 S.generatorPencil2 hCorrectionBounds
  have hRadiusSwap := hRadiusEq7 hz
  have hSize14Le : symbolOrMinorSize D S.projectedUnitValuation S.δ0 u ^ 14 ≤ localValuationBound D S.projectedUnitValuation S.δ0 u := by
    unfold localValuationBound
    exact le_max_of_le_right (le_max_right _ _)
  by_contra hlt
  have hle : pairingGrowth D S.projectedUnitValuation S.δ0 u ≤ symbolOrMinorSize D S.projectedUnitValuation S.δ0 u ^ 14 := not_lt.mp hlt
  have hSize14Eq : symbolOrMinorSize D S.projectedUnitValuation S.δ0 u ^ 14 = pairingGrowth D S.projectedUnitValuation S.δ0 u := le_antisymm (hSize14Le.trans_eq hRadiusSwap.symm) hle
  have hSizeNeZero2 : symbolOrMinorSize D S.projectedUnitValuation S.δ0 u ≠ 0 := by
    have hSize14Ne : symbolOrMinorSize D S.projectedUnitValuation S.δ0 u ^ 14 ≠ 0 := hSize14Eq ▸ sumWitness2
    exact fun h => hSize14Ne (by rw [h]; norm_num)
  have hScaleEq34 : pairMaxRatio S.projectedUnitValuation u = 1 := by
    unfold pairMaxRatio
    rw [hu 0, hu 1, hu 2, hu 3, max_self, min_self, div_self hMaxNeZero4]
  have hProdLeSq : pairValuationSup D S.projectedUnitValuation u * pairValuationMax D S.projectedUnitValuation u ≤ symbolOrMinorSize D S.projectedUnitValuation S.δ0 u ^ 2 := by
    have hPairProductBound : (pairValuationSup D S.projectedUnitValuation u * pairValuationMax D S.projectedUnitValuation u) ^ 7 ≤ localValuationBound D S.projectedUnitValuation S.δ0 u := by
      unfold localValuationBound
      exact le_max_of_le_left (le_max_left _ _)
    have h : (pairValuationSup D S.projectedUnitValuation u * pairValuationMax D S.projectedUnitValuation u) ^ 7 ≤ (symbolOrMinorSize D S.projectedUnitValuation S.δ0 u ^ 2) ^ 7 := by
      rw [← pow_mul]
      exact hPairProductBound.trans (hRadiusSwap.symm.le.trans hle)
    exact le_of_pow_le_pow_left₀ (by norm_num) zero_le h
  have hRatioLe : (S.projectedUnitValuation (u 0 + u 1) / maxCoordValuation S.projectedUnitValuation u) ^ 7 * pairValuationSup D S.projectedUnitValuation u ^ 2 ≤ symbolOrMinorSize D S.projectedUnitValuation S.δ0 u ^ 2 := by
    have hz2 : ((S.projectedUnitValuation (u 0 + u 1) / maxCoordValuation S.projectedUnitValuation u) ^ 7 * pairValuationSup D S.projectedUnitValuation u ^ 2 / pairMaxRatio S.projectedUnitValuation u ^ 5) ^ 7 ≤
        localValuationBound D S.projectedUnitValuation S.δ0 u := by
      unfold localValuationBound
      exact le_max_of_le_left (le_max_right _ _)
    rw [hScaleEq34, one_pow, div_one] at hz2
    have h : ((S.projectedUnitValuation (u 0 + u 1) / maxCoordValuation S.projectedUnitValuation u) ^ 7 * pairValuationSup D S.projectedUnitValuation u ^ 2) ^ 7 ≤
        (symbolOrMinorSize D S.projectedUnitValuation S.δ0 u ^ 2) ^ 7 := by
      rw [← pow_mul]
      exact hz2.trans (hRadiusSwap.symm.le.trans hle)
    exact le_of_pow_le_pow_left₀ (by norm_num) zero_le h
  have hBaseAdmissible : pairValuationSup D S.projectedUnitValuation u ≠ 0 := (zero_le.trans_lt hz).ne'
  have hB1 : S.projectedUnitValuation (u 0 + u 1) / maxCoordValuation S.projectedUnitValuation u < 1 := by
    rw [div_lt_one₀ (zero_lt_iff.mpr hMaxNeZero4), ← hu 1]
    exact hN.2.1
  have hB0 : S.projectedUnitValuation (u 0 + u 1) / maxCoordValuation S.projectedUnitValuation u ≠ 0 := div_ne_zero ((S.projectedUnitValuation).ne_zero_iff.mpr hFirstPair4) hMaxNeZero4
  have hc1 : (S.projectedUnitValuation (u 0 + u 1) / maxCoordValuation S.projectedUnitValuation u) ^ 7 * pairValuationSup D S.projectedUnitValuation u < symbolOrMinorSize D S.projectedUnitValuation S.δ0 u := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le ?_
    have hp : 0 < (S.projectedUnitValuation (u 0 + u 1) / maxCoordValuation S.projectedUnitValuation u) ^ 7 * pairValuationSup D S.projectedUnitValuation u ^ 2 :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ hB0) (pow_ne_zero _ hBaseAdmissible))
    calc ((S.projectedUnitValuation (u 0 + u 1) / maxCoordValuation S.projectedUnitValuation u) ^ 7 * pairValuationSup D S.projectedUnitValuation u) ^ 2
        = (S.projectedUnitValuation (u 0 + u 1) / maxCoordValuation S.projectedUnitValuation u) ^ 7 *
          ((S.projectedUnitValuation (u 0 + u 1) / maxCoordValuation S.projectedUnitValuation u) ^ 7 * pairValuationSup D S.projectedUnitValuation u ^ 2) := by
          rw [mul_pow, pow_two ((S.projectedUnitValuation (u 0 + u 1) / maxCoordValuation S.projectedUnitValuation u) ^ 7), mul_assoc]
      _ < (S.projectedUnitValuation (u 0 + u 1) / maxCoordValuation S.projectedUnitValuation u) ^ 7 * pairValuationSup D S.projectedUnitValuation u ^ 2 :=
          mul_lt_of_lt_one_left hp (pow_lt_one₀ zero_le hB1 (by norm_num))
      _ ≤ symbolOrMinorSize D S.projectedUnitValuation S.δ0 u ^ 2 := hRatioLe
  have hPairLt : pairValuationMax D S.projectedUnitValuation u < symbolOrMinorSize D S.projectedUnitValuation S.δ0 u := by
    rcases eq_or_ne (pairValuationMax D S.projectedUnitValuation u) 0 with h | h
    · rw [h]
      exact zero_lt_iff.mpr hSizeNeZero2
    · refine lt_of_pow_lt_pow_left₀ 2 zero_le ?_
      calc pairValuationMax D S.projectedUnitValuation u ^ 2 = pairValuationMax D S.projectedUnitValuation u * pairValuationMax D S.projectedUnitValuation u := pow_two _
        _ < pairValuationSup D S.projectedUnitValuation u * pairValuationMax D S.projectedUnitValuation u := mul_lt_mul_of_pos_right hz (zero_lt_iff.mpr h)
        _ ≤ symbolOrMinorSize D S.projectedUnitValuation S.δ0 u ^ 2 := hProdLeSq
  have hP : S.projectedUnitValuation (∏ i, u i) = maxCoordValuation S.projectedUnitValuation u ^ 4 := by
    rw [map_prod, Fin.prod_univ_four, hu, hu, hu, hu]
    simp only [pow_succ, pow_zero, one_mul]
  have hSizeEq : symbolOrMinorSize D S.projectedUnitValuation S.δ0 u = S.projectedUnitValuation ((∏ i, u i) * scaledPairSumHalfSymbol D S.δ0 u ^ 7) * maxCoordValuation S.projectedUnitValuation u ^ 3 := by
    unfold symbolOrMinorSize
    rw [if_pos hN]
  have hIndexJ : symbolOrMinorSize D S.projectedUnitValuation S.δ0 u = S.projectedUnitValuation (u 3 * scaledPairSumHalfSymbol D S.δ0 u) ^ 7 := by
    rw [hSizeEq, map_mul, map_pow, hP, map_mul, mul_pow, hu 3, mul_right_comm, ← pow_add]
  have hPPLe2 : ∀ i j, pp D S.projectedUnitValuation u i j ≤ pairValuationSup D S.projectedUnitValuation u := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.projectedUnitValuation u c.1 c.2) (Finset.mem_univ (i, j))
  have hErrorEstimate7 : S.projectedUnitValuation ((u 0 + u 1) / u 1) * S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) <
      S.projectedUnitValuation (u 3 * scaledPairSumHalfSymbol D S.δ0 u) := by
    refine lt_of_pow_lt_pow_left₀ 7 zero_le ?_
    rw [← hIndexJ, mul_pow, map_div₀, hu 1, ← derivative_bound_dim_comparison D S.projectedUnitValuation u hu hMaxNeZero4 1 3]
    exact (mul_le_mul_right (hPPLe2 1 3) _).trans_lt hc1
  have hBlockEq : (u 0 + u 1) / u 1 * logDeriv2 D ((u 0 + u 1) / u 3) = -(u 2 / u 1) * logDeriv2 D (u 2 / u 3) := by
    have h1 := hNonzero 1
    have h2 := hNonzero 2
    have h3 := hNonzero 3
    have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
      have := hs.eq
      rwa [Fin.sum_univ_four] at this
    have hDEq : D ((u 0 + u 1) / u 3) = -D (u 2 / u 3) := by
      have e : (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 := by
        field_simp
        linear_combination hsum
      rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    unfold logDeriv2
    rw [hDEq]
    field_simp
  have hTermBound26 : S.projectedUnitValuation ((u 0 + u 1) / u 1) * S.projectedUnitValuation (logDeriv2 D ((u 0 + u 1) / u 3)) <
      S.projectedUnitValuation (u 3 * scaledPairSumHalfSymbol D S.δ0 u) := by
    refine lt_of_pow_lt_pow_left₀ 7 zero_le ?_
    rw [← hIndexJ, ← map_mul, hBlockEq, map_mul, Valuation.map_neg, map_div₀, hu 1, hu 2, div_self hMaxNeZero4,
      one_mul, ← derivative_bound_dim_comparison D S.projectedUnitValuation u hu hMaxNeZero4 2 3]
    exact (le_max_right _ _ : pp D S.projectedUnitValuation u 2 3 ≤ pairValuationMax D S.projectedUnitValuation u).trans_lt hPairLt
  have hValueUnchanged : ∀ δ : F → F, u 3 * scaledPairSumHalfSymbol D δ u =
      (u 0 + u 1) / u 1 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3) := by
    intro δ
    have h1 := hNonzero 1
    have h3 := hNonzero 3
    unfold scaledPairSumHalfSymbol
    field_simp
  rw [hValueUnchanged] at hErrorEstimate7 hTermBound26
  have hBlockIdentity3 : ∀ d, S.w d (scaledPairSumHalfSymbol D (S.δ d) u) = S.w d (scaledPairSumHalfSymbol D S.δ0 u) := by
    intro d
    have hd := binary_step_strict_dim_bound S (x := u 3 * scaledPairSumHalfSymbol D (S.δ d) u) (y := u 3 * scaledPairSumHalfSymbol D S.δ0 u) ?_ d
    · rw [map_mul, map_mul] at hd
      exact mul_left_cancel₀ ((S.w d).ne_zero_iff.mpr (hNonzero 3)) hd
    · rw [hValueUnchanged, hValueUnchanged, ← mul_sub, map_mul]
      rcases le_max_iff.mp (flat_order_comparison S d (div_ne_zero (hNonzero 1) (hNonzero 3)) (div_ne_zero hFirstPair4 (hNonzero 3)))
        with h | h
      · exact (mul_le_mul_right h _).trans_lt hErrorEstimate7
      · exact (mul_le_mul_right h _).trans_lt hTermBound26
  have hg : (∏ i, u i) * scaledPairSumHalfSymbol D S.δ0 u ^ 7 ≠ 0 := by
    intro h
    apply hSizeNeZero2
    rw [hSizeEq, h, map_zero, zero_mul]
  have hSurjective8 : ∀ d, 0 ≤ secondaryOrder (S.w d ((∏ i, u i) * scaledPairSumHalfSymbol D S.δ0 u ^ 7)) + 3 * secondaryOrder (maxCoordValuation (S.w d) u) := by
    intro d
    have hBound := binary_step_order_bound S hNonzero hN d
    obtain ⟨sumWitness, -, hSumSpec⟩ := hIndexPermInvariance K F D u hs (S.w d) (S.δ d) (q d) (hLocalTwo3 d) (S.ap d) (hf d)
    have hLocalRadiusNeZero := hSumSpec hBound.1
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k => S.w d (u k))
    have hnA : maxCoordValuation (S.w d) u = S.w d (u k) := hk
    have hSizeEqD : symbolOrMinorSize D (S.w d) (S.δ d) u =
        S.w d ((∏ i, u i) * scaledPairSumHalfSymbol D S.δ0 u ^ 7) * maxCoordValuation (S.w d) u ^ 3 := by
      unfold symbolOrMinorSize
      rw [if_pos hBound]
      simp only [map_mul, map_pow, hBlockIdentity3 d]
    have hG : (∏ i, u i) * scaledPairSumHalfSymbol D S.δ0 u ^ 7 * u k ^ 3 ≠ 0 := mul_ne_zero hg (pow_ne_zero _ (hNonzero k))
    have hExtProductFormula : symbolOrMinorSize D (S.w d) (S.δ d) u = S.w d ((∏ i, u i) * scaledPairSumHalfSymbol D S.δ0 u ^ 7 * u k ^ 3) := by
      rw [hSizeEqD, hnA, map_mul (S.w d) _ (u k ^ 3), map_pow]
    have hSizeEqK : symbolOrMinorSize D S.projectedUnitValuation S.δ0 u = S.projectedUnitValuation ((∏ i, u i) * scaledPairSumHalfSymbol D S.δ0 u ^ 7 * u k ^ 3) := by
      rw [hSizeEq, map_mul S.projectedUnitValuation _ (u k ^ 3), map_pow, hu k]
    have hlg : size2 (symbolOrMinorSize D (S.w d) (S.δ d) u ^ 14) = size2 (pairingGrowth D (S.w d) (S.δ d) u) := by
      rw [hSelectionNondegeneracy K F D u hs S q0 q hb hCorrectionBounds hf d, hExtProductFormula, ← map_pow, S.size, map_pow, ← hSizeEqK, hSize14Eq]
    have hPowFourteenLe : symbolOrMinorSize D (S.w d) (S.δ d) u ^ 14 ≤ pairingGrowth D (S.w d) (S.δ d) u := by
      rw [hLocalRadiusNeZero]
      unfold localValuationBound
      exact le_max_of_le_right (le_max_right _ _)
    have hSizeNe : symbolOrMinorSize D (S.w d) (S.δ d) u ≠ 0 := by
      rw [hExtProductFormula]
      exact (S.w d).ne_zero_iff.mpr hG
    have hOrderZero24 := order_antitone_of_dim_eq2 (pow_ne_zero 14 hSizeNe) sumWitness hlg hPowFourteenLe
    have hfl : secondaryOrder (pairingGrowth D (S.w d) (S.δ d) u) = 0 := hT.1 d
    have hgd : S.w d ((∏ i, u i) * scaledPairSumHalfSymbol D S.δ0 u ^ 7) ≠ 0 := (S.w d).ne_zero_iff.mpr hg
    have hnd : maxCoordValuation (S.w d) u ≠ 0 := by
      rw [hnA]
      exact (S.w d).ne_zero_iff.mpr (hNonzero k)
    rw [hfl, valuation_order_pow10 hSizeNe, hSizeEqD, valuation_order_mul16 hgd (pow_ne_zero 3 hnd),
      valuation_order_pow10 hnd] at hOrderZero24
    push_cast at hOrderZero24
    omega
  obtain ⟨hOrderLe, hOrderSpec⟩ := binary_step_order_comparison S u hu hM
  have h3 : (Function.support fun d => 3 * secondaryOrder (maxCoordValuation (S.w d) u)).Finite := by
    refine hOrderLe.subset fun d hd => ?_
    simp only [Function.mem_support] at hd ⊢
    intro h
    exact hd (by rw [h, mul_zero])
  have hFinsumEq : ∑ᶠ d, (secondaryOrder (S.w d ((∏ i, u i) * scaledPairSumHalfSymbol D S.δ0 u ^ 7)) + 3 * secondaryOrder (maxCoordValuation (S.w d) u)) =
      3 * ∑ᶠ d, secondaryOrder (maxCoordValuation (S.w d) u) := by
    rw [finsum_add_distrib (S.fin _) h3, S.sum, zero_add, mul_finsum]
  have hnn := finsum_nonneg hSurjective8
  rw [hFinsumEq] at hnn
  omega

theorem log_deriv_div8 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    logDeriv2 D (g * h) = logDeriv2 D g + logDeriv2 D h := by
  unfold logDeriv2
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem log_deriv_neg5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : logDeriv2 D (-g) = logDeriv2 D g := by
  unfold logDeriv2
  rw [map_neg, neg_div_neg_eq]

theorem max_sq_pow_fortynine_lt {R x y : Γ} (hx : (x ^ 2) ^ 49 < R) (hy : (y ^ 2) ^ 49 < R) :
    (max x y ^ 2) ^ 49 < R := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]
    exact hy
  · rw [max_eq_left h]
    exact hx

theorem path_approx_neg_one_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : IsApproximateDerivation2 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have := hA.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (w.zero_iff).mp (le_antisymm this zero_le)
  have h1 : w (δ 1) ≤ w 2 := by
    have := hA.mul 1 1
    simp only [mul_one, one_mul, map_one, Nat.cast_ofNat] at this
    rw [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at this
    exact this
  have h2 := hA.add 1 (-1)
  rw [add_neg_cancel, Valuation.map_neg, max_self, map_one, mul_one, h0] at h2
  simp only [Nat.cast_ofNat] at h2
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w (by rw [Valuation.map_neg]; exact h2) h1

theorem coordinate_sup_eq_of_values_eq {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (hvw : ∀ i, w (v i) = w (v 3)) : maxCoordValuation w v = w (v 3) :=
  le_antisymm (Finset.sup_le fun i _ => (hvw i).le)
    (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))

theorem nu_eq_of_coordinate_values_eq {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (hWitness : ∀ i, v i ≠ 0) (hvw : ∀ i, w (v i) = w (v 3)) (E : F) :
    nu2 w v E = w (v 3 * E) ^ 49 := by
  have hN : w (v 3) ≠ 0 := w.ne_zero_iff.mpr (hWitness 3)
  have hC : w (v 0 / v 3 * (v 1 / v 3) ^ 2 * (v 2 / v 3) ^ 2) = 1 := by
    simp only [map_mul, map_div₀, map_pow, hvw, div_self hN, one_pow, mul_one]
  have e : (∏ i, v i) ^ 2 * E ^ 7 / v 0 =
      (v 3 * E) ^ 7 * (v 0 / v 3 * (v 1 / v 3) ^ 2 * (v 2 / v 3) ^ 2) := by
    rw [Fin.prod_univ_four]
    have := hWitness 0
    have := hWitness 1
    have := hWitness 2
    have := hWitness 3
    field_simp
  unfold nu2
  rw [e, Valuation.map_mul, Valuation.map_pow, hC, mul_one, ← pow_mul]

theorem log_deriv_pair_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (hWitness : ∀ i, v i ≠ 0)
    (hvw : ∀ i, w (v i) = w (v 3)) (hN : LocalConfiguration D w v) :
    symbolOrMinorSize D w δ v = w ((v 0 + v 1) / v 3 * halfSymbol D δ (v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 7 := by
  have hV3Ne : w (v 3) ≠ 0 := w.ne_zero_iff.mpr (hWitness 3)
  have hC : w (v 0 / v 1 * (v 2 / v 1) * (v 3 / v 1) ^ 4) = 1 := by
    simp only [map_mul, map_div₀, map_pow, hvw, div_self hV3Ne, one_pow, mul_one]
  have e : (∏ i, v i) * ((v 0 + v 1) * halfSymbol D δ (v 1 / v 3) ((v 0 + v 1) / v 3) / (v 1 * v 3)) ^ 7 *
      v 3 ^ 3 = ((v 0 + v 1) / v 3 * halfSymbol D δ (v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 7 *
      (v 0 / v 1 * (v 2 / v 1) * (v 3 / v 1) ^ 4) := by
    rw [Fin.prod_univ_four]
    have := hWitness 0
    have := hWitness 1
    have := hWitness 2
    have := hWitness 3
    field_simp
  unfold symbolOrMinorSize scaledPairSumHalfSymbol
  rw [if_pos hN, coordinate_sup_eq_of_values_eq w v hvw, ← Valuation.map_pow w (v 3) 3, ← Valuation.map_mul w, e,
    Valuation.map_mul, Valuation.map_pow, hC, mul_one]

theorem path_derivative_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : IsApproximateDerivation2 2 w δ)
    (h2 : (2 : F) ≠ 0) {b : F} (hb : b ≠ 0) : w (b * halfSymbol D δ (-1) b) ≤ w (D b) := by
  have e : b * halfSymbol D δ (-1) b = -(δ (-1) / 2) * D b := by
    unfold halfSymbol symbol
    rw [map_neg, Derivation.map_one_eq_zero]
    field_simp
    ring
  have hTwoPos : 0 < w 2 := zero_lt_iff.mpr (w.ne_zero_iff.mpr h2)
  rw [e, Valuation.map_mul, Valuation.map_neg]
  refine mul_le_of_le_one_left' ?_
  rw [map_div₀, div_le_one₀ hTwoPos]
  exact path_approx_neg_one_bound w δ hA

theorem path_log_deriv_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) {U V b : F} (hU : U ≠ 0) (hV : V ≠ 0) :
    (b ^ 2 * quadraticSymbol D δ q (U * V) b + b * logDeriv2 D (U * V) * (logDeriv2 D b - logDeriv2 D (U * V))) -
      (b ^ 2 * quadraticSymbol D δ q U b + b * logDeriv2 D U * (logDeriv2 D b - logDeriv2 D U)) =
    b ^ 2 * (quadraticSymbol D δ q (U * V) b - quadraticSymbol D δ q U b - quadraticSymbol D δ q V b) + b ^ 2 * quadraticSymbol D δ q V b +
      logDeriv2 D V * (b * logDeriv2 D b - 2 * b * logDeriv2 D U - b * logDeriv2 D V) := by
  rw [log_deriv_div8 D hU hV]
  ring

theorem mul_max_three_le {a p q r M : Γ} (hp : a * p ≤ M) (hq : a * q ≤ M)
    (hr : a * r ≤ M) : a * max p (max q r) ≤ M := by
  rcases le_total p (max q r) with h | h
  · rw [max_eq_right h]
    rcases le_total q r with h' | h'
    · rw [max_eq_right h']
      exact hr
    · rw [max_eq_left h']
      exact hq
  · rw [max_eq_left h]
    exact hp

theorem derivative_max_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (R : Γ)
    (hNonzero : ∀ i, u i ≠ 0) (hu : ∀ i, w (u i) = w (u 3)) (hoff : u 0 + u 1 ≠ 0)
    (hsum : u 0 + u 1 + u 2 + u 3 = 0) (hTwoLtOne5 : w 2 < 1) (hA : IsApproximateDerivation2 2 w δ) (hF : QuadraticCorrectionBounds w δ q)
    (h2 : (2 : F) ≠ 0)
    (hTripleFormMulBound : ∀ g h g', g ≠ 0 → h ≠ 0 → g' ≠ 0 → w (quadraticSymbol D δ q (g * g') h - quadraticSymbol D δ q g h -
      quadraticSymbol D δ q g' h) ≤ w 2 * max (size D w δ g h) (size D w δ g' h) ^ 2)
    (hb : w (u 0 + u 1) < w (u 3)) (hR : R ≠ 0)
    (hm : (max (w (logDeriv2 D (u 0 / u 1))) (w (logDeriv2 D (u 2 / u 3))) ^ 2) ^ 49 < R)
    (hJ1 : (w ((u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2) ^ 49 < R)
    (hSizeNeZero2 : (w ((u 0 + u 1) / u 3 * halfSymbol D δ (u 0 / u 3) ((u 0 + u 1) / u 3)) ^ 2) ^ 49 < R)
    (hX : w (u 3 * (hAConditions D δ q (u ∘ swap 0 1) / u 1)) ^ 49 ≤ R) :
    w (u 3 * (hAConditions D δ q u / u 0 + hAConditions D δ q (u ∘ swap 0 1) / u 1)) ^ 49 < R := by
  obtain ⟨b, hbDef⟩ : ∃ b, b = (u 0 + u 1) / u 3 := ⟨_, rfl⟩
  obtain ⟨U, hUDef⟩ : ∃ U, U = -u 1 / u 3 := ⟨_, rfl⟩
  obtain ⟨V, hVDef⟩ : ∃ V, V = u 0 / u 1 := ⟨_, rfl⟩
  obtain ⟨x, hxDef⟩ : ∃ x, x = u 1 / u 3 := ⟨_, rfl⟩
  have hne0 := hNonzero 0
  have hne1 := hNonzero 1
  have hne2 := hNonzero 2
  have hne3 := hNonzero 3
  have hbNeZero22 : b ≠ 0 := by rw [hbDef]; exact div_ne_zero hoff hne3
  have hUNeZero2 : U ≠ 0 := by rw [hUDef]; exact div_ne_zero (neg_ne_zero.mpr hne1) hne3
  have hV0 : V ≠ 0 := by rw [hVDef]; exact div_ne_zero hne0 hne1
  have hx0 : x ≠ 0 := by rw [hxDef]; exact div_ne_zero hne1 hne3
  have hN : w (u 3) ≠ 0 := w.ne_zero_iff.mpr hne3
  have unit : ∀ i j, w (u i / u j) = 1 := fun i j => by rw [map_div₀, hu i, hu j, div_self hN]
  have hwb : w b < 1 := by
    rw [hbDef, map_div₀, div_lt_one₀ (zero_lt_iff.mpr hN)]
    exact hb
  have hValBLeOne : w b ≤ 1 := hwb.le
  have hTwoLe : w 2 ≤ 1 := hTwoLtOne5.le
  have hbu : u 0 = b * u 3 - u 1 := by rw [hbDef]; field_simp; ring
  have h1b : 1 + b = -(u 2 / u 3) := by
    rw [hbDef]
    field_simp
    linear_combination hsum
  have hOnePlusB : w (1 + b) = 1 := by rw [h1b, Valuation.map_neg, unit]
  have hOneAddB : 1 + b ≠ 0 := by
    intro h
    rw [h, map_zero] at hOnePlusB
    exact zero_ne_one hOnePlusB
  obtain ⟨xPowUnit, hXDef⟩ : ∃ X, X = b ^ 2 * quadraticSymbol D δ q U b + b * logDeriv2 D U * (logDeriv2 D b - logDeriv2 D U) :=
    ⟨_, rfl⟩
  obtain ⟨adjSyl, hAdjDef⟩ : ∃ X, X = b ^ 2 * quadraticSymbol D δ q (U * V) b +
      b * logDeriv2 D (U * V) * (logDeriv2 D b - logDeriv2 D (U * V)) := ⟨_, rfl⟩
  have hFormEq : hAConditions D δ q u = xPowUnit / (1 + b) ^ 2 := by
    rw [hXDef, hbDef, hUDef]
    rfl
  have e0 : (u ∘ swap (0 : Fin 4) 1) 0 = u 1 := by simp [swap_apply_left]
  have e1 : (u ∘ swap (0 : Fin 4) 1) 1 = u 0 := by simp [swap_apply_right]
  have hValueUnchanged : (u ∘ swap (0 : Fin 4) 1) 3 = u 3 := by
    simp [swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 0 by decide)
      (show (3 : Fin 4) ≠ 1 by decide)]
  have hFormSwapEq : hAConditions D δ q (u ∘ swap 0 1) = adjSyl / (1 + b) ^ 2 := by
    have hUV : U * V = -u 0 / u 3 := by rw [hUDef, hVDef]; field_simp
    rw [hAdjDef, hUV, hbDef]
    simp only [hAConditions, e0, e1, hValueUnchanged, add_comm (u 1) (u 0)]
  have hsplit : u 3 * (hAConditions D δ q u / u 0 + hAConditions D δ q (u ∘ swap 0 1) / u 1) =
      u 3 / u 0 * (u 3 / u 1) * (u 1 / u 3 * (xPowUnit - adjSyl) + b * adjSyl) / (1 + b) ^ 2 := by
    rw [hFormEq, hFormSwapEq]
    field_simp
    rw [hbu]
    ring
  have hAdjBound : w adjSyl ^ 49 ≤ R := by
    have e : u 3 * (hAConditions D δ q (u ∘ swap 0 1) / u 1) = u 3 / u 1 * adjSyl / (1 + b) ^ 2 := by
      rw [hFormSwapEq]
      field_simp
    rw [e, map_div₀, Valuation.map_mul, unit, one_mul, Valuation.map_pow, hOnePlusB, one_pow,
      div_one] at hX
    exact hX
  obtain ⟨m, hmDef⟩ : ∃ m, m = max (w (logDeriv2 D (u 0 / u 1))) (w (logDeriv2 D (u 2 / u 3))) := ⟨_, rfl⟩
  rw [← hmDef] at hm
  have hwa : w (logDeriv2 D V) ≤ m := by rw [hmDef, hVDef]; exact le_max_left _ _
  have hDb : D b = -(u 2 / u 3) * logDeriv2 D (u 2 / u 3) := by
    have hb' : b = -1 - u 2 / u 3 := by linear_combination h1b
    have h23 : u 2 / u 3 ≠ 0 := div_ne_zero hne2 hne3
    rw [hb', map_sub, map_neg, Derivation.map_one_eq_zero, neg_zero, zero_sub]
    unfold logDeriv2
    field_simp
  have hDbLe : w (D b) ≤ m := by
    rw [hDb, Valuation.map_mul, Valuation.map_neg, unit, one_mul, hmDef]
    exact le_max_right _ _
  have hBMulBlock : b * logDeriv2 D b = D b := by
    unfold logDeriv2
    field_simp
  have hUx : U = -x := by rw [hUDef, hxDef, neg_div]
  have hBlockIdentity3 : b * logDeriv2 D x = -(u 0 / u 3 * logDeriv2 D (u 0 / u 1) + u 2 / u 3 * logDeriv2 D (u 2 / u 3)) := by
    have hu2 : u 2 = -(u 0 + u 1 + u 3) := by linear_combination hsum
    have hD : D (u 2) = -(D (u 0) + D (u 1) + D (u 3)) := by
      conv_lhs => rw [hu2]
      rw [map_neg, map_add, map_add]
    have h2' : u 0 + u 1 + u 3 ≠ 0 := by
      intro h
      apply hne2
      rw [hu2, h, neg_zero]
    rw [hbDef, hxDef]
    unfold logDeriv2
    simp only [Derivation.leibniz_div, smul_eq_mul]
    rw [hD, hu2]
    field_simp
    ring
  have hbe : w b * w (logDeriv2 D U) ≤ m := by
    rw [hUx, log_deriv_neg5, ← Valuation.map_mul, hBlockIdentity3, Valuation.map_neg]
    apply Valuation.map_add_le
    · rw [Valuation.map_mul, unit, one_mul, hmDef]
      exact le_max_left _ _
    · rw [Valuation.map_mul, unit, one_mul, hmDef]
      exact le_max_right _ _
  rw [← hbDef, ← hxDef] at hJ1
  rw [← hbDef] at hSizeNeZero2
  obtain ⟨M, hMDef⟩ : ∃ M, M = max (max (w (b * halfSymbol D δ x b)) (w (b * halfSymbol D δ (u 0 / u 3) b))) m :=
    ⟨_, rfl⟩
  have hM : (M ^ 2) ^ 49 < R := by
    rw [hMDef]
    exact max_sq_pow_fortynine_lt (max_sq_pow_fortynine_lt hJ1 hSizeNeZero2) hm
  have hmM : m ≤ M := by rw [hMDef]; exact le_max_right _ _
  have hxJetLe : w (b * halfSymbol D δ x b) ≤ M := by
    rw [hMDef]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hU0JetLe : w (b * halfSymbol D δ (u 0 / u 3) b) ≤ M := by
    rw [hMDef]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hDerivBLe : w (D b) ≤ M := le_trans hDbLe hmM
  have hProductBound38 : ∀ g, w (b * g) ≤ w b * w (logDeriv2 D b) → w (b * g) ≤ M := fun g h => by
    refine le_trans h ?_
    rw [← Valuation.map_mul, hBMulBlock]
    exact hDerivBLe
  have hUJetLe : w (b * halfSymbol D δ U b) ≤ M := by
    have em := derivative_valuation_comparison D w δ hA h2 (neg_ne_zero.mpr one_ne_zero) hx0 hbNeZero22
    have hUJetSplit : b * halfSymbol D δ U b = b * halfSymbol D δ (-1) b + b * halfSymbol D δ x b +
        b * (halfSymbol D δ (-1 * x) b - halfSymbol D δ (-1) b - halfSymbol D δ x b) := by
      rw [hUx, show -x = -1 * x by ring]
      ring
    rw [hUJetSplit]
    refine Valuation.map_add_le w (Valuation.map_add_le w ?_ hxJetLe) ?_
    · exact le_trans (path_derivative_bound D w δ hA h2 hbNeZero22) hDerivBLe
    · refine hProductBound38 _ ?_
      rw [Valuation.map_mul]
      exact mul_le_mul' le_rfl em
  have hVJetLe : w (b * halfSymbol D δ V b) ≤ M := by
    have em := derivative_valuation_comparison D w δ hA h2 hV0 hx0 hbNeZero22
    have hVx : u 0 / u 3 = V * x := by rw [hVDef, hxDef]; field_simp
    have hVJetSplit : b * halfSymbol D δ V b = b * halfSymbol D δ (u 0 / u 3) b - b * halfSymbol D δ x b -
        b * (halfSymbol D δ (V * x) b - halfSymbol D δ V b - halfSymbol D δ x b) := by
      rw [hVx]
      ring
    rw [hVJetSplit]
    refine Valuation.map_sub_le w (Valuation.map_sub_le w hU0JetLe hxJetLe) ?_
    refine hProductBound38 _ ?_
    rw [Valuation.map_mul]
    exact mul_le_mul' le_rfl em
  have hBlockProductLe : w b * w (logDeriv2 D b) ≤ M := by rw [← Valuation.map_mul, hBMulBlock]; exact hDerivBLe
  have hErrorEstimate7 : w (b ^ 2 * (quadraticSymbol D δ q (U * V) b - quadraticSymbol D δ q U b - quadraticSymbol D δ q V b)) ≤ M ^ 2 := by
    have hl := hTripleFormMulBound U b V hUNeZero2 hbNeZero22 hV0
    have hsU : w b * size D w δ U b ≤ M := by
      unfold size
      refine mul_max_three_le ?_ ?_ hBlockProductLe
      · rw [← Valuation.map_mul]; exact hUJetLe
      · exact le_trans hbe hmM
    have hSizeLe : w b * size D w δ V b ≤ M := by
      unfold size
      refine mul_max_three_le ?_ ?_ hBlockProductLe
      · rw [← Valuation.map_mul]; exact hVJetLe
      · exact le_trans (mul_le_of_le_one_left' hValBLeOne) (le_trans hwa hmM)
    have hmax : w b * max (size D w δ U b) (size D w δ V b) ≤ M := by
      rcases le_total (size D w δ U b) (size D w δ V b) with h | h
      · rw [max_eq_right h]; exact hSizeLe
      · rw [max_eq_left h]; exact hsU
    rw [Valuation.map_mul, Valuation.map_pow]
    calc w b ^ 2 * w (quadraticSymbol D δ q (U * V) b - quadraticSymbol D δ q U b - quadraticSymbol D δ q V b)
        ≤ w b ^ 2 * (w 2 * max (size D w δ U b) (size D w δ V b) ^ 2) := mul_le_mul' le_rfl hl
      _ ≤ w b ^ 2 * max (size D w δ U b) (size D w δ V b) ^ 2 :=
          mul_le_mul' le_rfl (mul_le_of_le_one_left' hTwoLe)
      _ = (w b * max (size D w δ U b) (size D w δ V b)) ^ 2 := by rw [mul_pow]
      _ ≤ M ^ 2 := pow_le_pow_left' hmax 2
  have hTermBound26 : w (b ^ 2 * quadraticSymbol D δ q V b) ≤ M ^ 2 := by
    have hTripleExpand : b ^ 2 * quadraticSymbol D δ q V b = (b * halfSymbol D δ V b) ^ 2 + q V / V ^ 2 * (b * logDeriv2 D b) ^ 2 +
        q b * logDeriv2 D V ^ 2 + b * logDeriv2 D V * (b * logDeriv2 D b) := by
      unfold quadraticSymbol
      field_simp
    have hqV : w (q V / V ^ 2) ≤ 1 := by
      rw [map_div₀, Valuation.map_pow,
        div_le_one₀ (pow_pos (zero_lt_iff.mpr (w.ne_zero_iff.mpr hV0)) 2)]
      exact hF.bound V
    have hqb : w (q b) ≤ 1 := le_trans (hF.bound b) (pow_le_one' hValBLeOne 2)
    rw [hTripleExpand, hBMulBlock]
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
    · rw [Valuation.map_pow]; exact pow_le_pow_left' hVJetLe 2
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact le_trans (mul_le_of_le_one_left' hqV) (pow_le_pow_left' hDerivBLe 2)
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact le_trans (mul_le_of_le_one_left' hqb) (pow_le_pow_left' (le_trans hwa hmM) 2)
    · rw [Valuation.map_mul, Valuation.map_mul, pow_two]
      exact mul_le_mul' (le_trans (mul_le_of_le_one_left' hValBLeOne) (le_trans hwa hmM)) hDerivBLe
  have hProductEstimate9 : w (logDeriv2 D V * (b * logDeriv2 D b - 2 * b * logDeriv2 D U - b * logDeriv2 D V)) ≤ M ^ 2 := by
    rw [Valuation.map_mul, pow_two]
    refine mul_le_mul' (le_trans hwa hmM) ?_
    rw [hBMulBlock]
    refine Valuation.map_sub_le w (Valuation.map_sub_le w hDerivBLe ?_) ?_
    · rw [mul_assoc, Valuation.map_mul, Valuation.map_mul]
      exact le_trans (mul_le_of_le_one_left' hTwoLe) (le_trans hbe hmM)
    · rw [Valuation.map_mul]
      exact le_trans (mul_le_of_le_one_left' hValBLeOne) (le_trans hwa hmM)
  have hdiff : w (adjSyl - xPowUnit) ≤ M ^ 2 := by
    rw [hAdjDef, hXDef, path_log_deriv_identity D δ q hUNeZero2 hV0]
    exact Valuation.map_add_le w (Valuation.map_add_le w hErrorEstimate7 hTermBound26) hProductEstimate9
  have hbound : w (u 3 * (hAConditions D δ q u / u 0 + hAConditions D δ q (u ∘ swap 0 1) / u 1)) ≤
      max (M ^ 2) (w b * w adjSyl) := by
    rw [hsplit, map_div₀, Valuation.map_mul, Valuation.map_mul, unit, unit, one_mul, one_mul,
      Valuation.map_pow, hOnePlusB, one_pow, div_one]
    apply Valuation.map_add_le
    · rw [Valuation.map_mul, unit, one_mul, ← Valuation.map_neg, neg_sub]
      exact le_trans hdiff (le_max_left _ _)
    · rw [Valuation.map_mul]
      exact le_max_right _ _
  refine lt_of_le_of_lt (pow_le_pow_left' hbound 49) ?_
  rcases le_total (M ^ 2) (w b * w adjSyl) with h | h
  · rw [max_eq_right h, mul_pow]
    calc w b ^ 49 * w adjSyl ^ 49 ≤ w b ^ 49 * R := mul_le_mul' le_rfl hAdjBound
      _ < R := mul_lt_of_lt_one_left (zero_lt_iff.mpr hR) (pow_lt_one₀ zero_le hwb (by norm_num))
  · rw [max_eq_left h]
    exact hM


theorem flat_path_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : LocalSetup u S q0 q I)
    (hz : pairValuationMax D S.projectedUnitValuation u < pairValuationSup D S.projectedUnitValuation u) (hu : ∀ i, S.projectedUnitValuation (u i) = maxCoordValuation S.projectedUnitValuation u)
    (hN : LocalConfiguration D S.projectedUnitValuation u) (hIndexJ : symbolOrMinorSize D S.projectedUnitValuation S.δ0 u ^ 14 < pairingGrowth D S.projectedUnitValuation S.δ0 u)
    (hJ' : symbolOrMinorSize D S.projectedUnitValuation S.δ0 (u ∘ swap 0 1) ^ 14 < pairingGrowth D S.projectedUnitValuation S.δ0 u) :
    nu2 S.projectedUnitValuation u (hAConditions D S.δ0 q0 u / u 0 + hAConditions D S.δ0 q0 (u ∘ swap 0 1) / u 1) <
      pairingGrowth D S.projectedUnitValuation S.δ0 u := by
  have hs : NondegenerateSolution D u := hS.2.1
  have hS' := symmetric_flat_nu_bound hS (swap 0 1)
  have hs' : NondegenerateSolution D (u ∘ swap 0 1) := hS'.2.1
  have hF : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0 := hS.2.2.2.1
  have hsy := hS.1.2.1 K F D u hs S.projectedUnitValuation S.δ0 q0 S.small S.generatorPencil2 hF
  have hTripleFormMulBound := hS.1.1.2.1 K F D u hs S.projectedUnitValuation S.δ0 q0 S.small S.generatorPencil2 hF
  have hnl := hS.1.2.2.2.1 K F D (u ∘ swap 0 1) hs' S.projectedUnitValuation S.δ0 q0 S.small S.generatorPencil2 hF
  have hRadiusNeZero3 : pairingGrowth D S.projectedUnitValuation S.δ0 u ≠ 0 := hsy.1
  have hRadiusEq7 : pairingGrowth D S.projectedUnitValuation S.δ0 u = localValuationBound D S.projectedUnitValuation S.δ0 u := hsy.2.2 hz
  have hRadiusSwap2 : pairingGrowth D S.projectedUnitValuation S.δ0 (u ∘ swap 0 1) = pairingGrowth D S.projectedUnitValuation S.δ0 u := hsy.2.1 (swap 0 1)
  have h2 : (2 : F) ≠ 0 := by
    have : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [this]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have hu3 : ∀ i, S.projectedUnitValuation (u i) = S.projectedUnitValuation (u 3) := fun i => (hu i).trans (hu 3).symm
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hs.eq
    rwa [Fin.sum_univ_four] at this
  have hz' : pairValuationMax D S.projectedUnitValuation (u ∘ swap 0 1) < pairValuationSup D S.projectedUnitValuation (u ∘ swap 0 1) := by
    rw [log_deriv_product_bound, product_compatibility_comp_perm]
    exact hz
  have hu' : ∀ i, S.projectedUnitValuation ((u ∘ swap 0 1) i) = maxCoordValuation S.projectedUnitValuation (u ∘ swap 0 1) := fun i => by
    rw [maxValuation_comp_perm]
    exact hu _
  have hN' : LocalConfiguration D S.projectedUnitValuation (u ∘ swap 0 1) := log_deriv_product_identity D _ S.projectedUnitValuation hs' hz' hu'
  have hSwapVal : ∀ i, S.projectedUnitValuation ((u ∘ swap 0 1) i) = S.projectedUnitValuation ((u ∘ swap 0 1) 3) := fun i =>
    (hu' i).trans (hu' 3).symm
  have e : ∀ y : Γ, (y ^ 2) ^ 49 = (y ^ 7) ^ 14 := fun y => by rw [← pow_mul, ← pow_mul]
  have hProdPowLe : (pairValuationSup D S.projectedUnitValuation u * pairValuationMax D S.projectedUnitValuation u) ^ 7 ≤ pairingGrowth D S.projectedUnitValuation S.δ0 u := by
    rw [hRadiusEq7]
    unfold localValuationBound
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hm : (max (S.projectedUnitValuation (logDeriv2 D (u 0 / u 1))) (S.projectedUnitValuation (logDeriv2 D (u 2 / u 3))) ^ 2) ^ 49 <
      pairingGrowth D S.projectedUnitValuation S.δ0 u := by
    have hMaxNeZero4 : maxCoordValuation S.projectedUnitValuation u ≠ 0 := by
      rw [← hu 0]
      exact S.projectedUnitValuation.ne_zero_iff.mpr (hs.ne 0)
    have hpp : ∀ i j, pp D S.projectedUnitValuation u i j = S.projectedUnitValuation (logDeriv2 D (u i / u j)) ^ 7 := fun i j => by
      unfold pp
      rw [map_mul, map_mul, map_pow, hu i, hu j, ← pow_two,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 hMaxNeZero4)]
    have hle : max (S.projectedUnitValuation (logDeriv2 D (u 0 / u 1))) (S.projectedUnitValuation (logDeriv2 D (u 2 / u 3))) ^ 7 ≤ pairValuationMax D S.projectedUnitValuation u := by
      unfold pairValuationMax
      rw [hpp, hpp]
      rcases le_total (S.projectedUnitValuation (logDeriv2 D (u 0 / u 1))) (S.projectedUnitValuation (logDeriv2 D (u 2 / u 3))) with h | h
      · rw [max_eq_right h]
        exact le_max_right _ _
      · rw [max_eq_left h]
        exact le_max_left _ _
    rw [e]
    refine lt_of_le_of_lt (pow_le_pow_left' hle 14) ?_
    by_cases h0 : pairValuationMax D S.projectedUnitValuation u = 0
    · rw [h0, zero_pow (by norm_num)]
      exact zero_lt_iff.mpr hRadiusNeZero3
    · have hlt : pairValuationMax D S.projectedUnitValuation u * pairValuationMax D S.projectedUnitValuation u < pairValuationSup D S.projectedUnitValuation u * pairValuationMax D S.projectedUnitValuation u :=
        mul_lt_mul_of_pos_right hz (zero_lt_iff.mpr h0)
      have e2 : pairValuationMax D S.projectedUnitValuation u ^ 14 = (pairValuationMax D S.projectedUnitValuation u * pairValuationMax D S.projectedUnitValuation u) ^ 7 := by
        rw [← pow_two, ← pow_mul]
      rw [e2]
      exact lt_of_lt_of_le (pow_lt_pow_left₀ hlt zero_le (by norm_num)) hProdPowLe
  have hJ1 : (S.projectedUnitValuation ((u 0 + u 1) / u 3 * halfSymbol D S.δ0 (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2) ^ 49 <
      pairingGrowth D S.projectedUnitValuation S.δ0 u := by
    rw [log_deriv_pair_valuation_bound D S.projectedUnitValuation S.δ0 u hs.ne hu3 hN] at hIndexJ
    rw [e]
    exact hIndexJ
  have e0 : (u ∘ swap (0 : Fin 4) 1) 0 = u 1 := by simp [swap_apply_left]
  have e1 : (u ∘ swap (0 : Fin 4) 1) 1 = u 0 := by simp [swap_apply_right]
  have hValueUnchanged : (u ∘ swap (0 : Fin 4) 1) 3 = u 3 := by
    simp [swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 0 by decide)
      (show (3 : Fin 4) ≠ 1 by decide)]
  have hSizeNeZero2 : (S.projectedUnitValuation ((u 0 + u 1) / u 3 * halfSymbol D S.δ0 (u 0 / u 3) ((u 0 + u 1) / u 3)) ^ 2) ^ 49 <
      pairingGrowth D S.projectedUnitValuation S.δ0 u := by
    rw [log_deriv_pair_valuation_bound D S.projectedUnitValuation S.δ0 (u ∘ swap 0 1) hs'.ne hSwapVal hN', e0, e1, hValueUnchanged,
      add_comm (u 1) (u 0)] at hJ'
    rw [e]
    exact hJ'
  have hSwapAdmissible : IsAdmissibleAuxiliaryValue D S.projectedUnitValuation S.δ0 q0 (u ∘ swap 0 1) (hAConditions D S.δ0 q0 (u ∘ swap 0 1) / u 1) :=
    Or.inl ⟨hN', rfl⟩
  have hX := (hnl.2 _ hSwapAdmissible).1
  rw [nu_eq_of_coordinate_values_eq S.projectedUnitValuation _ hs'.ne hSwapVal, hRadiusSwap2, hValueUnchanged] at hX
  rw [nu_eq_of_coordinate_values_eq S.projectedUnitValuation u hs.ne hu3]
  exact derivative_max_bound D S.projectedUnitValuation S.δ0 q0 u _ hs.ne hu3 (hs.off 0 1 (by decide)) hsum S.small
    S.generatorPencil2 hF h2 (fun g h g' hg hh hg' => (hTripleFormMulBound g h g' hg hh hg').1) hN.2.2 hRadiusNeZero3 hm hJ1 hSizeNeZero2 hX

theorem nu_pair_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (firstSummand secondSummand2 : F) (R : Γ)
    (hFirstPair4 : w (u 0) = w (u 1)) (h0 : nu2 w u firstSummand = R) (hs : nu2 w u (firstSummand + secondSummand2) < R) :
    nu2 w (u ∘ swap 0 1) secondSummand2 = R := by
  have key : ∀ (v : Fin 4 → F) (E : F),
      nu2 w v E = (w (∏ i, v i) ^ 2 * w E ^ 7 / w (v 0)) ^ 7 := by
    intro v E
    rw [nu2, map_div₀, map_mul, map_pow, map_pow]
  have hlt : w (firstSummand + secondSummand2) < w firstSummand := by
    by_contra hNotLt14
    have hle : w firstSummand ≤ w (firstSummand + secondSummand2) := not_lt.mp hNotLt14
    refine absurd hs (not_lt.mpr ?_)
    rw [← h0, key, key, div_eq_mul_inv, div_eq_mul_inv]
    exact pow_le_pow_left' (mul_le_mul_left
      (mul_le_mul_right (pow_le_pow_left' hle 7) _) _) 7
  have hE : w secondSummand2 = w firstSummand := by
    have h1 : w (secondSummand2 - -firstSummand) < w (-firstSummand) := by
      rw [sub_neg_eq_add, add_comm, w.map_neg]
      exact hlt
    rw [w.map_eq_of_sub_lt h1, w.map_neg]
  have hp : ∏ i, (u ∘ swap 0 1) i = ∏ i, u i := Equiv.prod_comp (swap 0 1) u
  have hSwap0 : (u ∘ swap (0 : Fin 4) 1) 0 = u 1 := by
    rw [Function.comp_apply, swap_apply_left]
  rw [← h0, key, key, hp, hSwap0, hE, hFirstPair4]


theorem symmetric_flat_path_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : LocalSetup u S q0 q I)
    (hz : pairValuationMax D S.projectedUnitValuation u < pairValuationSup D S.projectedUnitValuation u) (h0 : 0 ∈ I) : 1 ∈ I := by
  have hs : NondegenerateSolution D u := hS.2.1
  have hu := log_deriv_coordinate_ratio2 D u S.projectedUnitValuation hs hz (flat_index_strict_dim_bound hS)
  have hN := log_deriv_product_identity D u S.projectedUnitValuation hs hz hu
  have hS' := symmetric_flat_nu_bound hS (swap 0 1)
  have hz' : pairValuationMax D S.projectedUnitValuation (u ∘ swap 0 1) < pairValuationSup D S.projectedUnitValuation (u ∘ swap 0 1) := by
    rw [log_deriv_product_bound, product_compatibility_comp_perm]
    exact hz
  have hs' : NondegenerateSolution D (u ∘ swap 0 1) := hS'.2.1
  have hu' := log_deriv_coordinate_ratio2 D _ S.projectedUnitValuation hs' hz' (flat_index_strict_dim_bound hS')
  have hN' := log_deriv_product_identity D _ S.projectedUnitValuation hs' hz' hu'
  have hIndexJ := symmetric_flat_order_bound hS hz hu hN
  have hsy := hS.1.2.1 K F D u hs S.projectedUnitValuation S.δ0 q0 S.small S.generatorPencil2 hS.2.2.2.1
  have hRadiusSwap : pairingGrowth D S.projectedUnitValuation S.δ0 (u ∘ swap 0 1) = pairingGrowth D S.projectedUnitValuation S.δ0 u := hsy.2.1 (swap 0 1)
  have hJ' : symbolOrMinorSize D S.projectedUnitValuation S.δ0 (u ∘ swap 0 1) ^ 14 < pairingGrowth D S.projectedUnitValuation S.δ0 u := by
    rw [← hRadiusSwap]
    exact symmetric_flat_order_bound hS' hz' hu' hN'
  have hP := flat_path_bound hS hz hu hN hIndexJ hJ'
  have hBaseAdmissible : IsAdmissibleAuxiliaryValue D S.projectedUnitValuation S.δ0 q0 (u ∘ ⇑(1 : Perm (Fin 4))) (hAConditions D S.δ0 q0 u / u 0) :=
    Or.inl ⟨hN, rfl⟩
  have n0 : nu2 S.projectedUnitValuation u (hAConditions D S.δ0 q0 u / u 0) = pairingGrowth D S.projectedUnitValuation S.δ0 u :=
    (flat_index_dim_bound hS 1 _ hBaseAdmissible).1 (by simpa using h0)
  have hSwapAdmissible : IsAdmissibleAuxiliaryValue D S.projectedUnitValuation S.δ0 q0 (u ∘ ⇑(swap (0 : Fin 4) 1))
      (hAConditions D S.δ0 q0 (u ∘ swap 0 1) / u 1) := Or.inl ⟨hN', rfl⟩
  have n1 := nu_pair_bound S.projectedUnitValuation u _ _ _ ((hu 0).trans (hu 1).symm) n0 hP
  by_contra h1
  have := (flat_index_dim_bound hS (swap 0 1) _ hSwapAdmissible).2 (by simpa using h1)
  exact (ne_of_lt this) n1


def maxBlockEnd {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
    (δ : F → F) (u : Fin 4 → F) : Γ :=
  Finset.univ.sup fun k : Fin 4 => normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k)

theorem value_eq_of_dim_order_eq {γ γ' : Γ} (h0 : γ ≠ 0) (hGammaPrimeNeZero : γ' ≠ 0) (hl : size2 γ = size2 γ')
    (ho : secondaryOrder γ = secondaryOrder γ') : γ = γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hGammaPrimeNeZero
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho

theorem value_lt_of_dim_lt2 {γ γ' : Γ} (hGammaPrimeNeZero : γ' ≠ 0) (hl : size2 γ < size2 γ') : γ < γ' := by
  by_cases h0 : γ = 0
  · rw [h0]
    exact zero_lt_iff.mpr hGammaPrimeNeZero
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hGammaPrimeNeZero
  simp only [size2, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl
  refine WithZero.coe_lt_coe.mpr ?_
  show Multiplicative.toAdd x < Multiplicative.toAdd y
  exact Prod.Lex.lt_iff.mpr (Or.inl hl)

theorem dim_lt_of_lt_same_order {γ γ' : Γ} (h0 : γ ≠ 0) (h : γ < γ') (ho : secondaryOrder γ = secondaryOrder γ') :
    size2 γ < size2 γ' := by
  have hGammaPrimeNeZero : γ' ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hGammaPrimeNeZero
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at ho ⊢
  have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.mp h
  rcases Prod.Lex.lt_iff.mp hxy with h1 | ⟨_, h1⟩
  · exact h1
  · exact absurd ho (ne_of_lt h1)

theorem eq_of_seventh_pow_eq {a b : Γ} (h : a ^ 7 = b ^ 7) : a = b := by
  exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp h

theorem seventh_pow_ratio_contraction {A N a b t : Γ} (hA : A ≠ 0) (hN : N ≠ 0) (hb : b ≠ 0)
    (ht : t < 1) (h : (A * a ^ 7 / N) ^ 7 ≤ t ^ 49 * (A * b ^ 7 / N) ^ 7) : a < b := by
  by_contra hab
  rw [not_lt] at hab
  have hX : (A * b ^ 7 / N) ^ 7 ≠ 0 :=
    pow_ne_zero _ (div_ne_zero (mul_ne_zero hA (pow_ne_zero _ hb)) hN)
  have h1 : (A * b ^ 7 / N) ^ 7 ≤ (A * a ^ 7 / N) ^ 7 := by
    gcongr
    exact zero_le
  have h2 : t ^ 49 * (A * b ^ 7 / N) ^ 7 < (A * b ^ 7 / N) ^ 7 := by
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr hX) (pow_lt_one₀ zero_le ht (by norm_num))
  exact lt_irrefl _ (lt_of_le_of_lt h1 (lt_of_le_of_lt h h2))

theorem flat_seventh_power_comparison {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : LocalSetup u S q0 q I)
    (σ : Perm (Fin 4)) (E : F) (hE : IsAdmissibleAuxiliaryValue D S.projectedUnitValuation S.δ0 q0 (u ∘ σ) E) (hk : σ 0 ∈ I) :
    (∀ d, secondaryOrder (S.w d ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0))) = 0) ∧
      ∃ c : K, S.projectedUnitValuation ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0) - algebraMap K F c) <
        S.projectedUnitValuation ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) := by
  have hA := symmetric_flat_nu_bound hS σ
  have hB := (flat_index_dim_bound hS σ E hE).1 hk
  obtain ⟨hL, hs, hb, hCorrectionBounds, hf, hT, -, -⟩ := hS
  have hMatchedSigma2 : NondegenerateSolution D (u ∘ σ) := hA.2.1
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hL21 := hL.2.1 K F D u hs S.projectedUnitValuation S.δ0 q0 h2 S.generatorPencil2 hCorrectionBounds
  have hRadiusNeZero3 : pairingGrowth D S.projectedUnitValuation S.δ0 u ≠ 0 := hL21.1
  have hProdPerm : ∀ ρ : Perm (Fin 4), ∏ i, (u ∘ ρ) i = ∏ i, u i := fun ρ => Equiv.prod_comp ρ u
  set f := (∏ i, u i) ^ 2 * E ^ 7 / u (σ 0) with hfDef
  have hBf : S.projectedUnitValuation f ^ 7 = pairingGrowth D S.projectedUnitValuation S.δ0 u := by
    rw [← hB]
    unfold nu2
    rw [hProdPerm]
    rfl
  have hfNe : S.projectedUnitValuation f ≠ 0 := fun h => hRadiusNeZero3 (by rw [← hBf, h, zero_pow (by norm_num)])
  have hu : ∀ i, u i ≠ 0 := hs.ne
  have hENe : E ≠ 0 := by
    rintro rfl
    exact hfNe (by simp [f])
  have key : ∀ d, S.w d f = S.projectedUnitValuation f := by
    intro d
    have hWitness := (hT.2 (σ 0) d).1 hk
    have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
        IsAdmissibleAuxiliaryValue D (S.w d) (S.δ d) (q d) (u ∘ c.1) c.2 := by
      by_contra hNonzero
      unfold to_absolute_value_apply at hWitness
      rw [dif_neg hNonzero] at hWitness
      exact hRadiusNeZero3 hWitness.symm
    unfold to_absolute_value_apply at hWitness
    rw [dif_pos hex] at hWitness
    obtain ⟨hc0, hChoiceSpec⟩ := hex.choose_spec
    set π := hex.choose.1 with hπ
    set E' := hex.choose.2 with hAdmissibleBound2
    have hv' : S.w d ((∏ i, u i) ^ 2 * E' ^ 7 / u (σ 0)) ^ 7 = pairingGrowth D S.projectedUnitValuation S.δ0 u := by
      rw [← hWitness]
      unfold nu2
      rw [hProdPerm, Function.comp_apply, hc0]
    have hρ : (σ⁻¹ * π) 0 = 0 := by
      simp [Perm.mul_apply, hc0]
    have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * π) = u ∘ π := by
      ext i
      simp
    have hPermComparison := hL.2.2.2.2.1 K F D (u ∘ σ) hMatchedSigma2 S q0 q hb hCorrectionBounds hf d (σ⁻¹ * π) E E' hρ hE
      (by rw [hcomp]; exact hChoiceSpec)
    rw [hL21.2.1 σ, ← hBf] at hPermComparison
    unfold nu2 at hPermComparison
    rw [hProdPerm, Function.comp_apply] at hPermComparison
    have hValuationEq2 : S.w d E' = S.w d E := by
      by_cases hEEq6 : E = E'
      · rw [hEEq6]
      have hDiffLtE : S.projectedUnitValuation (E - E') < S.projectedUnitValuation E := by
        refine seventh_pow_ratio_contraction (A := S.projectedUnitValuation ((∏ i, u i) ^ 2)) (N := S.projectedUnitValuation (u (σ 0)))
          (t := S.projectedUnitValuation 2) ?_ ?_ ?_ h2 ?_
        · exact (S.projectedUnitValuation.ne_zero_iff).mpr (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr
            fun i _ => hu i))
        · exact (S.projectedUnitValuation.ne_zero_iff).mpr (hu _)
        · exact (S.projectedUnitValuation.ne_zero_iff).mpr hENe
        · simpa only [f, map_div₀, map_mul, map_pow] using hPermComparison
      have hl : size2 (S.w d (E - E')) < size2 (S.w d E) := by
        rw [S.size, S.size]
        exact dim_lt_of_lt_same_order ((S.projectedUnitValuation.ne_zero_iff).mpr (sub_ne_zero.mpr hEEq6)) hDiffLtE
          (by rw [S.real2, S.real2])
      have hlt := value_lt_of_dim_lt2 ((S.w d).ne_zero_iff.mpr hENe) hl
      exact Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
    have h1 : S.w d f = S.w d ((∏ i, u i) ^ 2 * E' ^ 7 / u (σ 0)) := by
      simp only [f, map_div₀, map_mul, map_pow, hValuationEq2]
    rw [h1]
    exact eq_of_seventh_pow_eq (hv'.trans hBf.symm)
  have hOrderZero24 : ∀ d, secondaryOrder (S.w d f) = 0 := fun d => by rw [key d, S.real2]
  refine ⟨hOrderZero24, ?_⟩
  obtain ⟨ρ, hρ⟩ := S.scale f
  have hFixesZero : algebraMap K F ρ ≠ 0 := fun h => hfNe (by rw [hρ, h, map_zero])
  have hg : ∀ d, S.w d (f / algebraMap K F ρ) ≤ 1 := by
    intro d
    have hd : S.w d (algebraMap K F ρ) = S.w d f := by
      rw [key d]
      refine value_eq_of_dim_order_eq ((S.w d).ne_zero_iff.mpr hFixesZero) hfNe ?_ ?_
      · rw [S.size, hρ]
      · rw [S.const, S.real2]
    rw [map_div₀, hd, div_self (by rw [key d]; exact hfNe)]
  obtain ⟨c, hc⟩ := S.regular _ hg
  refine ⟨ρ * c, ?_⟩
  have he : f - algebraMap K F (ρ * c) =
      algebraMap K F ρ * (f / algebraMap K F ρ - algebraMap K F c) := by
    rw [map_mul]
    field_simp
  rw [he, map_mul, ← hρ]
  have := mul_lt_mul_of_pos_left hc (zero_lt_iff.mpr hfNe)
  simpa using this

theorem order_le_of_le_dim_eq2 {γ γ' : Γ} (h0 : γ ≠ 0) (h : γ ≤ γ') (hl : size2 γ = size2 γ') :
    secondaryOrder γ' ≤ secondaryOrder γ := by
  have hGammaPrimeNeZero : γ' ≠ 0 := fun e => h0 (le_zero_iff.mp (e ▸ h))
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hGammaPrimeNeZero
  have hx : x ≤ y := WithZero.coe_le_coe.mp h
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := hx
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨_, h⟩
  · exact absurd hl (ne_of_lt h)
  · exact neg_le_neg h

theorem square_step_order_comparison {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (d : S.Dir) :
    ∃ a, maxCoordValuation (S.w d) u = S.w d (u a) ∧ maxCoordValuation S.projectedUnitValuation u = S.projectedUnitValuation (u a) := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.w d (u k))
  refine ⟨a, ha, le_antisymm (Finset.sup_le fun k _ => ?_)
    (Finset.le_sup (f := fun k => S.projectedUnitValuation (u k)) (Finset.mem_univ a))⟩
  have hk : u k / u a ≠ 0 := div_ne_zero (hu k) (hu a)
  have h1 : S.w d (u k / u a) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr (hu a))), ← ha]
    exact Finset.le_sup (f := fun k => S.w d (u k)) (Finset.mem_univ k)
  have h2 := dim_nonpos_of_le_one2 ((S.w d).ne_zero_iff.mpr hk) h1
  rw [S.size] at h2
  have h3 := le_one_of_dim_nonpos_order_zero2 (S.projectedUnitValuation.ne_zero_iff.mpr hk) h2 (S.real2 _)
  rwa [map_div₀, div_le_one₀ (zero_lt_iff.mpr (S.projectedUnitValuation.ne_zero_iff.mpr (hu a)))] at h3

theorem flat_index_order_comparison {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : LocalSetup u S q0 q I)
    (i j : Fin 4) (h : pp D S.projectedUnitValuation u i j = pairValuationSup D S.projectedUnitValuation u) (d : S.Dir) :
    0 ≤ secondaryOrder (pp D (S.w d) u i j) := by
  have hs : NondegenerateSolution D u := hS.2.1
  have hE : pairValuationSup D (S.w d) u ≤ pairValuationSup D S.projectedUnitValuation u := hS.2.2.2.2.2.2.2 d
  have hle : pp D (S.w d) u i j ≤ pp D S.projectedUnitValuation u i j := by
    rw [h]
    exact le_trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ (i, j))) hE
  obtain ⟨a, ha, ha0⟩ := square_step_order_comparison S u hs.ne d
  have e1 : pp D (S.w d) u i j = S.w d (u i * u j * logDeriv2 D (u i / u j) ^ 7 / u a ^ 2) := by
    rw [pp, ha, map_div₀, map_pow (S.w d) (u a)]
  have e0 : pp D S.projectedUnitValuation u i j = S.projectedUnitValuation (u i * u j * logDeriv2 D (u i / u j) ^ 7 / u a ^ 2) := by
    rw [pp, ha0, map_div₀, map_pow S.projectedUnitValuation (u a)]
  by_cases hz : pp D (S.w d) u i j = 0
  · rw [hz]
    simp [secondaryOrder]
  · have := order_le_of_le_dim_eq2 hz hle (by rw [e1, e0, S.size])
    rwa [e0, S.real2] at this

theorem scaled_square_seventh_pow_bound {N a t M R x : Γ} (hN : N ≠ 0) (hx : x ≤ t * (N * M) ^ 2)
    (hM : a * M ^ 7 / N ≤ R) :
    ((N * N * a * N) ^ 2 * (x / (N * N ^ 2)) ^ 7 / N) ^ 7 ≤ t ^ 49 * R ^ 14 := by
  have e : ((N * N * a * N) ^ 2 * (t * (N * M) ^ 2 / (N * N ^ 2)) ^ 7 / N) ^ 7 =
      t ^ 49 * (a * M ^ 7 / N) ^ 14 := by
    field_simp
  refine le_trans ?_ (le_trans e.le (mul_le_mul_right (pow_le_pow_left' hM 14) _))
  simp only [div_eq_mul_inv]
  exact pow_le_pow_left' (mul_le_mul_left (mul_le_mul_right
    (pow_le_pow_left' (mul_le_mul_left hx _) 7) _) _) 7

theorem scaled_max_seventh_pow_div_le {N a R x y : Γ} (hx : a * x ^ 7 / N ≤ R) (hy : a * y ^ 7 / N ≤ R) :
    a * max x y ^ 7 / N ≤ R := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem exists_pairing_of_perm (f : Fin 4 → Fin 4 → Γ) (hf : ∀ i j, f i j = f j i) (τ : Perm (Fin 4)) :
    ∃ j : Fin 3, max (f (τ 0) (τ 1)) (f (τ 2) (τ 3)) =
      max (f (swap 1 j.succ 0) (swap 1 j.succ 1)) (f (swap 1 j.succ 2) (swap 1 j.succ 3)) := by
  have key : ∀ a b c d : Fin 4, [a, b, c, d].Nodup → ∃ j : Fin 3,
      (s(a, b) = s(swap 1 j.succ 0, swap 1 j.succ 1) ∧
        s(c, d) = s(swap 1 j.succ 2, swap 1 j.succ 3)) ∨
      (s(c, d) = s(swap 1 j.succ 0, swap 1 j.succ 1) ∧
        s(a, b) = s(swap 1 j.succ 2, swap 1 j.succ 3)) := by
    decide
  have hs : ∀ a b c d : Fin 4, s(a, b) = s(c, d) → f a b = f c d := by
    intro a b c d h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact hf _ _
  have hn : [τ 0, τ 1, τ 2, τ 3].Nodup :=
    List.Nodup.map τ.injective (show [(0 : Fin 4), 1, 2, 3].Nodup by decide)
  obtain ⟨j, h | h⟩ := key (τ 0) (τ 1) (τ 2) (τ 3) hn
  · exact ⟨j, by rw [hs _ _ _ _ h.1, hs _ _ _ _ h.2]⟩
  · exact ⟨j, by rw [hs _ _ _ _ h.1, hs _ _ _ _ h.2, max_comm]⟩

theorem permuted_pair_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (h : HasSubmaximalPairing D w (u ∘ σ)) :
    HasSubmaximalPairing D w u := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := exists_pairing_of_perm (pp D w u) (log_deriv_inv_valuation D w u) (σ * swap 1 i.succ)
  refine ⟨j, ?_⟩
  have e1 : permutePairing i (u ∘ σ) = u ∘ ⇑(σ * swap 1 i.succ) := rfl
  have e2 : permutePairing j u = u ∘ ⇑(swap 1 j.succ) := rfl
  rw [e1, product_compatibility_comp_perm, pairValuationMax, product_compatibility_bound, product_compatibility_bound, hj] at hi
  rw [e2, pairValuationMax, product_compatibility_bound, product_compatibility_bound]
  exact hi

theorem permuted_derivative_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hWitness : ∀ i, v i ≠ 0)
    (h0 : w (v 0) = maxCoordValuation w v) (h1 : w (v 1) = maxCoordValuation w v) (h3 : w (v 3) = maxCoordValuation w v)
    (hk : w (v 1 ^ 2 * auxiliaryExpression D δ q v + v 0 ^ 2 * auxiliaryExpression D δ q (v ∘ swap 0 1) -
        v 0 * v 1 * logDeriv2 D (v 2 / v 3) * sumLogDerivRatios D v) ≤
      w 2 * max (max (w (v 1) * size D w δ (v 1 / v 3) (v 2 / v 3))
        (w (v 0) * size D w δ (v 0 / v 3) (v 2 / v 3))) (w (v 3 * logDeriv2 D (v 2 / v 3))) ^ 2) :
    w ((∏ i, v i) ^ 2 * (auxiliaryExpression D δ q v / v 0 + v 0 * auxiliaryExpression D δ q (v ∘ swap 0 1) / v 1 ^ 2 -
      logDeriv2 D (v 2 / v 3) * sumLogDerivRatios D v / v 1) ^ 7 / v 0) ^ 7 ≤
      w 2 ^ 49 * max (pairValuationSup D w v) (maxBlockEnd D w δ v) ^ 14 := by
  have hN : maxCoordValuation w v ≠ 0 := h0 ▸ w.ne_zero_iff.mpr (hWitness 0)
  have ha : w (v 2) ≤ maxCoordValuation w v := Finset.le_sup (f := fun k => w (v k)) (Finset.mem_univ 2)
  have hP : w (∏ i, v i) = maxCoordValuation w v * maxCoordValuation w v * w (v 2) * maxCoordValuation w v := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h0, h1, h3]
  have hpp : ∀ i j, pp D w v i j ≤ max (pairValuationSup D w v) (maxBlockEnd D w δ v) := fun i j =>
    le_max_of_le_left (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
      (Finset.mem_univ (i, j)))
  have hjk : ∀ k, normalizedRankWeight D w δ (v ∘ swap 0 k) ≤ max (pairValuationSup D w v) (maxBlockEnd D w δ v) := fun k =>
    le_max_of_le_right (Finset.le_sup (f := fun k : Fin 4 => normalizedRankWeight D w δ (v ∘ Equiv.swap 0 k))
      (Finset.mem_univ k))
  have hom : ∀ i, w (v 2) ≤ w (v i) →
      w (v 2) * w (logDeriv2 D (v i / v 3)) ^ 7 / maxCoordValuation w v ≤ max (pairValuationSup D w v) (maxBlockEnd D w δ v) := by
    intro i hi
    refine le_trans ?_ (hpp i 3)
    have e : pp D w v i 3 = w (v i) * w (logDeriv2 D (v i / v 3)) ^ 7 / maxCoordValuation w v := by
      rw [pp, map_mul, map_mul, map_pow, h3]
      field_simp
    rw [e, div_eq_mul_inv _ (maxCoordValuation w v), div_eq_mul_inv _ (maxCoordValuation w v)]
    exact mul_le_mul_left (mul_le_mul_left hi _) _
  have hSwapStep : ∀ (k : Fin 4) (g : F), (v ∘ swap 0 k) 1 = g → (v ∘ swap 0 k) 2 = v 2 →
      (v ∘ swap 0 k) 3 = v 3 → w (v 2) * w (halfSymbol D δ (g / v 3) (v 2 / v 3)) ^ 7 / maxCoordValuation w v ≤
        max (pairValuationSup D w v) (maxBlockEnd D w δ v) := by
    intro k g e1 e2 hValueUnchanged
    refine le_trans (le_of_eq ?_) (hjk k)
    have hp : ∏ i, (v ∘ swap 0 k) i = ∏ i, v i := Equiv.prod_comp (swap 0 k) v
    rw [normalizedRankWeight, maxValuation_comp_perm, hp, e1, e2, hValueUnchanged, map_mul, map_pow, hP]
    field_simp
  have hHom0 := hom 0 (h0 ▸ ha)
  have hHom1 := hom 1 (h1 ▸ ha)
  have hHom2 := hom 2 le_rfl
  have hJ0 := hSwapStep 0 (v 1) rfl rfl rfl
  have hJ1_2 := hSwapStep 1 (v 0) rfl rfl rfl
  have hM := scaled_max_seventh_pow_div_le (scaled_max_seventh_pow_div_le (scaled_max_seventh_pow_div_le hJ0 (scaled_max_seventh_pow_div_le hHom1 hHom2))
    (scaled_max_seventh_pow_div_le hJ1_2 (scaled_max_seventh_pow_div_le hHom0 hHom2))) hHom2
  rw [map_mul, h0, h1, h3, ← mul_max, ← mul_max] at hk
  have e : auxiliaryExpression D δ q v / v 0 + v 0 * auxiliaryExpression D δ q (v ∘ swap 0 1) / v 1 ^ 2 -
      logDeriv2 D (v 2 / v 3) * sumLogDerivRatios D v / v 1 =
      (v 1 ^ 2 * auxiliaryExpression D δ q v + v 0 ^ 2 * auxiliaryExpression D δ q (v ∘ swap 0 1) -
        v 0 * v 1 * logDeriv2 D (v 2 / v 3) * sumLogDerivRatios D v) / (v 0 * v 1 ^ 2) := by
    have := hWitness 0
    have := hWitness 1
    field_simp
  rw [e, map_div₀, map_mul, map_pow, map_pow, map_div₀, map_mul, map_pow, hP, h0, h1]
  exact scaled_square_seventh_pow_bound hN hk hM

theorem flat_pairing_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : LocalSetup u S q0 q I)
    (hz : ¬ HasSubmaximalPairing D S.projectedUnitValuation u) (σ : Perm (Fin 4))
    (h0 : S.projectedUnitValuation (u (σ 0)) = maxCoordValuation S.projectedUnitValuation u) (h1 : S.projectedUnitValuation (u (σ 1)) = maxCoordValuation S.projectedUnitValuation u)
    (h3 : S.projectedUnitValuation (u (σ 3)) = maxCoordValuation S.projectedUnitValuation u) :
    S.projectedUnitValuation ((∏ i, u i) ^ 2 * (auxiliaryExpression D S.δ0 q0 (u ∘ σ) / u (σ 0) +
      u (σ 0) * auxiliaryExpression D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1) ^ 2 -
      logDeriv2 D (u (σ 2) / u (σ 3)) * sumLogDerivRatios D (u ∘ σ) / u (σ 1)) ^ 7 / u (σ 0)) ^ 7 ≤
      S.projectedUnitValuation 2 ^ 49 * pairingGrowth D S.projectedUnitValuation S.δ0 u := by
  have hs : NondegenerateSolution D u := hS.2.1
  have hs' : NondegenerateSolution D (u ∘ σ) := by
    obtain ⟨i, j, hij⟩ := hs.exists_nondegenerate_index
    exact ⟨(Equiv.sum_comp σ u).trans hs.eq, fun i => hs.ne _,
      fun i j h => hs.off _ _ (σ.injective.ne h), σ.symm i, σ.symm j, by simpa using hij⟩
  have hN := (maxValuation_comp_perm S.projectedUnitValuation u σ).symm
  have hsy := hS.1.2.1 K F D u hs S.projectedUnitValuation S.δ0 q0 S.small S.generatorPencil2 hS.2.2.2.1
  have hBlockIdentity3 : WeightedSymbolSumBounds := hS.1.1.2.2.1
  have hk := (hBlockIdentity3 K F D (u ∘ σ) hs' S.projectedUnitValuation S.δ0 q0 S.small S.generatorPencil2 hS.2.2.2.1 (h3.trans hN)).2
  have hb := permuted_derivative_bound D S.projectedUnitValuation S.δ0 q0 (u ∘ σ) hs'.ne (h0.trans hN) (h1.trans hN)
    (h3.trans hN) hk
  have hR : pairingGrowth D S.projectedUnitValuation S.δ0 u =
      max (pairValuationSup D S.projectedUnitValuation (u ∘ σ)) (maxBlockEnd D S.projectedUnitValuation S.δ0 (u ∘ σ)) ^ 14 := by
    rw [← hsy.2.1 σ, pairingGrowth, dite_eq_right fun h => hz (permuted_pair_bound D S.projectedUnitValuation u σ h)]
    rfl
  have hp : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
  rw [hR, ← hp]
  exact hb

def AdmissibleIndexChoice {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (S : DirectionalValuationSystem 2 K F D) (q0 : F → F) (I : Set (Fin 4)) : Prop :=
  ¬ HasSubmaximalPairing D S.projectedUnitValuation u ∧
  (∀ (σ : Perm (Fin 4)) E, IsAdmissibleAuxiliaryValue D S.projectedUnitValuation S.δ0 q0 (u ∘ σ) E →
    (σ 0 ∈ I → nu2 S.projectedUnitValuation (u ∘ σ) E = pairingGrowth D S.projectedUnitValuation S.δ0 u) ∧
      (σ 0 ∉ I → nu2 S.projectedUnitValuation (u ∘ σ) E < pairingGrowth D S.projectedUnitValuation S.δ0 u)) ∧
  (∀ (σ : Perm (Fin 4)) E, IsAdmissibleAuxiliaryValue D S.projectedUnitValuation S.δ0 q0 (u ∘ σ) E → σ 0 ∈ I →
    (∀ d, secondaryOrder (S.w d ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0))) = 0) ∧
      ∃ c : K, S.projectedUnitValuation ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0) - algebraMap K F c) <
        S.projectedUnitValuation ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0))) ∧
  (∀ i j, pp D S.projectedUnitValuation u i j = pairValuationSup D S.projectedUnitValuation u → ∀ d, 0 ≤ secondaryOrder (pp D (S.w d) u i j)) ∧
  (∀ σ : Perm (Fin 4), S.projectedUnitValuation (u (σ 0)) = maxCoordValuation S.projectedUnitValuation u → S.projectedUnitValuation (u (σ 1)) = maxCoordValuation S.projectedUnitValuation u →
    S.projectedUnitValuation (u (σ 3)) = maxCoordValuation S.projectedUnitValuation u →
    S.projectedUnitValuation ((∏ i, u i) ^ 2 * (auxiliaryExpression D S.δ0 q0 (u ∘ σ) / u (σ 0) +
      u (σ 0) * auxiliaryExpression D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1) ^ 2 -
      logDeriv2 D (u (σ 2) / u (σ 3)) * sumLogDerivRatios D (u ∘ σ) / u (σ 1)) ^ 7 / u (σ 0)) ^ 7 ≤
      S.projectedUnitValuation 2 ^ 49 * pairingGrowth D S.projectedUnitValuation S.δ0 u) ∧
  maxBlockEnd D S.projectedUnitValuation S.δ0 u ≤ pairValuationSup D S.projectedUnitValuation u

structure Choice {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (S : DirectionalValuationSystem 2 K F D) (q0 : F → F) (I : Set (Fin 4)) where
  σ : Fin 4 → Perm (Fin 4)
  E : Fin 4 → F
  c : Fin 4 → K
  fix : ∀ k, σ k 0 = k
  hAdmissiblePerm : ∀ k, IsAdmissibleAuxiliaryValue D S.projectedUnitValuation S.δ0 q0 (u ∘ σ k) (E k)
  constants5 : ∀ k ∈ I, S.projectedUnitValuation ((∏ i, u i) ^ 2 * E k ^ 7 / u k - algebraMap K F (c k)) <
    S.projectedUnitValuation ((∏ i, u i) ^ 2 * E k ^ 7 / u k)

def combinedScale2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) : Γ :=
  pairValuationSup D w u ^ 4 * maxCoordValuation w u ^ 16
theorem exists_flat_index_choice {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : LocalSetup u S q0 q I)
    (hM : AdmissibleIndexChoice u S q0 I) : Nonempty (Choice u S q0 I) := by
  have hN := (hS.1.2.2.2.1 K F D u hS.2.1 S.projectedUnitValuation S.δ0 q0 S.small S.generatorPencil2 hS.2.2.2.1).1
  choose σ E hfix hNuLeRadius using hN
  have hc : ∀ k, ∃ c : K, k ∈ I →
      S.projectedUnitValuation ((∏ i, u i) ^ 2 * E k ^ 7 / u k - algebraMap K F c) <
        S.projectedUnitValuation ((∏ i, u i) ^ 2 * E k ^ 7 / u k) := by
    intro k
    by_cases hk : k ∈ I
    · obtain ⟨c, hc⟩ := (hM.2.2.1 (σ k) (E k) (hNuLeRadius k) (by rw [hfix k]; exact hk)).2
      rw [hfix k] at hc
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose c hc using hc
  exact ⟨⟨σ, E, c, hfix, hNuLeRadius, hc⟩⟩

def ScaledSeventhBound {F : Type} [Field F] (W : Valuation F Γ) (c T : Γ) (x : F) : Prop :=
  W x ^ 7 * c ≤ T

theorem scaled_seventh_bound_add {F : Type} [Field F] {W : Valuation F Γ} {c T : Γ} {x y : F}
    (hx : ScaledSeventhBound W c T x) (hy : ScaledSeventhBound W c T y) :
    ScaledSeventhBound W c T (x + y) := by
  unfold ScaledSeventhBound at *
  rcases le_total (W x) (W y) with h | h
  · exact le_trans (mul_le_mul' (pow_le_pow_left₀ zero_le
      ((W.map_add x y).trans (max_le h le_rfl)) 7) le_rfl) hy
  · exact le_trans (mul_le_mul' (pow_le_pow_left₀ zero_le
      ((W.map_add x y).trans (max_le le_rfl h)) 7) le_rfl) hx

theorem scaled_seventh_bound_neg {F : Type} [Field F] {W : Valuation F Γ} {c T : Γ} {x : F}
    (hx : ScaledSeventhBound W c T x) : ScaledSeventhBound W c T (-x) := by
  unfold ScaledSeventhBound at *
  rwa [Valuation.map_neg]

theorem scaled_seventh_bound_sub {F : Type} [Field F] {W : Valuation F Γ} {c T : Γ} {x y : F}
    (hx : ScaledSeventhBound W c T x) (hy : ScaledSeventhBound W c T y) :
    ScaledSeventhBound W c T (x - y) := by
  rw [sub_eq_add_neg]
  exact scaled_seventh_bound_add hx (scaled_seventh_bound_neg hy)

theorem scaled_seventh_lt_of_contraction {F : Type} [Field F] {W : Valuation F Γ} {c t T : Γ} {x : F}
    (ht : t < 1) (hT : T ≠ 0) (h : ScaledSeventhBound W c (t ^ 7 * T) x) : W x ^ 7 * c < T :=
  lt_of_le_of_lt h (mul_lt_of_lt_one_left (zero_lt_iff.mpr hT)
    (pow_lt_one₀ zero_le ht (by norm_num)))

theorem scaled_seventh_add_lt {F : Type} [Field F] {W : Valuation F Γ} {c T : Γ} {x y : F}
    (hx : W x ^ 7 * c < T) (hy : W y ^ 7 * c < T) : W (x + y) ^ 7 * c < T := by
  rcases le_total (W x) (W y) with h | h
  · exact lt_of_le_of_lt (mul_le_mul' (pow_le_pow_left₀ zero_le
      ((W.map_add x y).trans (max_le h le_rfl)) 7) le_rfl) hy
  · exact lt_of_le_of_lt (mul_le_mul' (pow_le_pow_left₀ zero_le
      ((W.map_add x y).trans (max_le le_rfl h)) 7) le_rfl) hx

theorem scaled_seventh_sub_lt {F : Type} [Field F] {W : Valuation F Γ} {c T : Γ} {x y : F}
    (hx : W x ^ 7 * c < T) (hy : W y ^ 7 * c < T) : W (x - y) ^ 7 * c < T := by
  rw [sub_eq_add_neg]
  exact scaled_seventh_add_lt hx (by rwa [Valuation.map_neg])

theorem weighted_product_strict_bound {F : Type} [Field F] (W : Valuation F Γ) {P Z uk ul : F} {N t e : Γ}
    (hN : N ≠ 0) (hQuot2 : W uk = N) (hul : W ul ≤ N)
    (h : W (P ^ 2 * Z ^ 7 / uk) ^ 7 ≤ t ^ 49 * e ^ 14) :
    ScaledSeventhBound W (W P ^ 2) (t ^ 7 * (e ^ 2 * N ^ 8)) (ul * Z) := by
  have h1 : W P ^ 2 * W Z ^ 7 / N ≤ t ^ 7 * e ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 7) (by norm_num) zero_le ?_
    have hPow49 : (t ^ 7 * e ^ 2) ^ 7 = t ^ 49 * e ^ 14 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [hPow49]
    rwa [map_div₀, map_mul, map_pow, map_pow, hQuot2] at h
  have h2 : W P ^ 2 * W Z ^ 7 ≤ t ^ 7 * e ^ 2 * N :=
    (div_le_iff₀ (zero_lt_iff.mpr hN)).mp h1
  unfold ScaledSeventhBound
  calc W (ul * Z) ^ 7 * W P ^ 2 = W ul ^ 7 * (W P ^ 2 * W Z ^ 7) := by
        rw [map_mul, mul_pow, mul_assoc, mul_comm (W Z ^ 7)]
    _ ≤ N ^ 7 * (t ^ 7 * e ^ 2 * N) :=
        mul_le_mul' (pow_le_pow_left₀ zero_le hul 7) h2
    _ = t ^ 7 * (e ^ 2 * N ^ 8) := by rw [pow_succ N 7]; ac_rfl

theorem weighted_product_bound {F : Type} [Field F] (W : Valuation F Γ) {P Z uk ul : F} {N e : Γ}
    (hN : N ≠ 0) (he : e ≠ 0) (hQuot2 : W uk = N) (hul : W ul < N)
    (h : W (P ^ 2 * Z ^ 7 / uk) ^ 7 ≤ e ^ 14) :
    W (ul * Z) ^ 7 * W P ^ 2 < e ^ 2 * N ^ 8 := by
  have h1 : W P ^ 2 * W Z ^ 7 / N ≤ e ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 7) (by norm_num) zero_le ?_
    rw [← pow_mul]
    rwa [map_div₀, map_mul, map_pow, map_pow, hQuot2] at h
  have h2 : W P ^ 2 * W Z ^ 7 ≤ e ^ 2 * N := (div_le_iff₀ (zero_lt_iff.mpr hN)).mp h1
  calc W (ul * Z) ^ 7 * W P ^ 2 = W ul ^ 7 * (W P ^ 2 * W Z ^ 7) := by
        rw [map_mul, mul_pow, mul_assoc, mul_comm (W Z ^ 7)]
    _ ≤ W ul ^ 7 * (e ^ 2 * N) := mul_le_mul' le_rfl h2
    _ < N ^ 7 * (e ^ 2 * N) := mul_lt_mul_of_pos_right
        (pow_lt_pow_left₀ hul zero_le (by norm_num))
        (zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ he) hN))
    _ = e ^ 2 * N ^ 8 := by rw [pow_succ N 7]; ac_rfl

theorem combine_weighted_seventh_bounds {t e N prodWeight a b ua ub : Γ} (ha : ua * a ^ 7 ≤ e * N)
    (hb : ub * b ^ 7 ≤ e * N) (hPa : prodWeight ≤ N ^ 3 * ua) (hPb : prodWeight ≤ N ^ 3 * ub) :
    (t * a * b) ^ 7 * prodWeight ^ 2 ≤ t ^ 7 * (e ^ 2 * N ^ 8) := by
  calc (t * a * b) ^ 7 * prodWeight ^ 2 = t ^ 7 * (a ^ 7 * b ^ 7 * (prodWeight * prodWeight)) := by
        rw [mul_pow, mul_pow, pow_two]; ac_rfl
    _ ≤ t ^ 7 * (a ^ 7 * b ^ 7 * (N ^ 3 * ua * (N ^ 3 * ub))) := by gcongr
    _ = t ^ 7 * (N ^ 3 * N ^ 3 * ((ua * a ^ 7) * (ub * b ^ 7))) := by ac_rfl
    _ ≤ t ^ 7 * (N ^ 3 * N ^ 3 * ((e * N) * (e * N))) := by gcongr
    _ = t ^ 7 * (e ^ 2 * N ^ 8) := by
        rw [pow_two, show N ^ 8 = N ^ 3 * N ^ 3 * N * N by
          rw [← pow_add, ← pow_succ, ← pow_succ]]
        ac_rfl

theorem log_deriv_quotient_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    logDeriv2 D (x / y) = logDeriv2 D x - logDeriv2 D y := by
  unfold logDeriv2
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem weighted_log_deriv_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (W : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a : Fin 4)
    (ha : W (u a) = maxCoordValuation W u) :
    ∃ A : Fin 4 → F, (∀ i j, logDeriv2 D (u i / u j) = A i - A j) ∧
      ∀ i, W (u i) * W (A i) ^ 7 ≤ pairValuationSup D W u * maxCoordValuation W u := by
  refine ⟨fun i => logDeriv2 D (u i / u a), fun i j => ?_, fun i => ?_⟩
  · simp only [log_deriv_quotient_identity D (hu _) (hu _)]
    ring
  · have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D W u c.1 c.2)
      (Finset.mem_univ (i, a))
    change pp D W u i a ≤ pairValuationSup D W u at h
    have hN : maxCoordValuation W u ≠ 0 := ha ▸ W.ne_zero_iff.mpr (hu a)
    rw [ArithmeticCore.DiophantineExamples.pp, map_mul, map_mul, map_pow, ha,
      div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 hN))] at h
    have h' : (W (u i) * W (logDeriv2 D (u i / u a)) ^ 7) * maxCoordValuation W u ≤
        (pairValuationSup D W u * maxCoordValuation W u) * maxCoordValuation W u := by
      calc _ = W (u i) * maxCoordValuation W u * W (logDeriv2 D (u i / u a)) ^ 7 := by ac_rfl
        _ ≤ pairValuationSup D W u * maxCoordValuation W u ^ 2 := h
        _ = _ := by rw [pow_two]; ac_rfl
    exact le_of_mul_le_mul_right h' (zero_lt_iff.mpr hN)

theorem valuation_product_coordinate_bound {F : Type} [Field F] (W : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    W (∏ k, u k) ≤ maxCoordValuation W u ^ 3 * W (u i) := by
  have hle : ∀ k, W (u k) ≤ maxCoordValuation W u := fun k =>
    Finset.le_sup (f := fun k => W (u k)) (Finset.mem_univ k)
  rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ i), map_mul, map_prod, mul_comm]
  refine mul_le_mul' ?_ le_rfl
  calc _ ≤ maxCoordValuation W u ^ (Finset.univ.erase i).card :=
        Finset.prod_le_pow_card _ _ _ fun k _ => hle k
    _ = _ := by rw [Finset.card_erase_of_mem (Finset.mem_univ i)]; simp

theorem flat_coordinate_product_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F} {I : Set (Fin 4)}
    (hM : AdmissibleIndexChoice u S q0 I) : pairingGrowth D S.projectedUnitValuation S.δ0 u = pairValuationSup D S.projectedUnitValuation u ^ 14 := by
  rw [ArithmeticCore.DiophantineExamples.pairingGrowth, dite_eq_right_iff.mpr fun h => absurd h hM.1]
  exact congrArg (· ^ 14) (max_eq_left hM.2.2.2.2.2)

theorem valuation_product_bound_of_flat {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {u : Fin 4 → F} (hz : ¬ HasSubmaximalPairing D w u)
    (σ : Perm (Fin 4)) (i : Fin 3) : ¬ LocalConfiguration D w (permutePairing i (u ∘ σ)) := by
  intro hN
  apply hz
  apply permuted_pair_bound D w u (σ * swap 1 i.succ)
  refine ⟨0, ?_⟩
  have e : permutePairing 0 (u ∘ ⇑(σ * swap 1 i.succ)) = permutePairing i (u ∘ σ) := by
    funext j
    simp [permutePairing]
  rw [e, product_compatibility_comp_perm]
  have h := hN.1
  rwa [show permutePairing i (u ∘ σ) = u ∘ ⇑(σ * swap 1 i.succ) from rfl, product_compatibility_comp_perm] at h

theorem flat_weighted_seventh_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : LocalSetup u S q0 q I)
    (hz : ¬ HasSubmaximalPairing D S.projectedUnitValuation u) (C : Choice u S q0 I) (σ : Perm (Fin 4)) (k : Fin 4)
    (hk : σ 0 = k) (hb : S.projectedUnitValuation (u k) = maxCoordValuation S.projectedUnitValuation u) :
    S.projectedUnitValuation ((∏ i, u i) ^ 2 * (C.E k - auxiliaryExpression D S.δ0 q0 (u ∘ σ) / u k) ^ 7 / u k) ^ 7 ≤
      S.projectedUnitValuation 2 ^ 49 * pairingGrowth D S.projectedUnitValuation S.δ0 u := by
  have hs : NondegenerateSolution D u := hS.2.1
  have hMatchedPerm : NondegenerateSolution D (u ∘ C.σ k) := by
    obtain ⟨i, j, hij⟩ := hs.exists_nondegenerate_index
    exact ⟨(Equiv.sum_comp (C.σ k) u).trans hs.eq, fun i => hs.ne _,
      fun i j h => hs.off _ _ ((C.σ k).injective.ne h), (C.σ k).symm i, (C.σ k).symm j,
      by simpa using hij⟩
  have hN := (hS.1.2.2.2.1 K F D (u ∘ C.σ k) hMatchedPerm S.projectedUnitValuation S.δ0 q0 S.small S.generatorPencil2
    hS.2.2.2.1).2 (C.E k) (C.hAdmissiblePerm k)
  have hρ : ((C.σ k)⁻¹ * σ) 0 = 0 := by
    rw [Perm.mul_apply, hk, Perm.inv_eq_iff_eq]
    exact (C.fix k).symm
  have hWitness : (u ∘ C.σ k) ∘ ⇑((C.σ k)⁻¹ * σ) = u ∘ σ := by
    funext i
    simp
  have hE : IsAdmissibleAuxiliaryValue D S.projectedUnitValuation S.δ0 q0 ((u ∘ C.σ k) ∘ ⇑((C.σ k)⁻¹ * σ))
      (auxiliaryExpression D S.δ0 q0 (u ∘ σ) / u k) := by
    rw [hWitness]
    refine Or.inr ⟨valuation_product_bound_of_flat hz σ, Or.inl ⟨?_, ?_⟩⟩
    · rw [maxValuation_comp_perm]
      simpa [hk] using hb
    · simp [hk]
  have h := hN.2 _ _ hρ hE
  have hsy := hS.1.2.1 K F D u hs S.projectedUnitValuation S.δ0 q0 S.small S.generatorPencil2 hS.2.2.2.1
  rw [hsy.2.1 (C.σ k)] at h
  unfold ArithmeticCore.DiophantineExamples.nu2 at h
  simpa only [Function.comp_apply, Equiv.prod_comp, C.fix k] using h

theorem symmetric_coordinate_product_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F}
    {I : Set (Fin 4)} (hM : AdmissibleIndexChoice u S q0 I) (C : Choice u S q0 I) (k : Fin 4) :
    S.projectedUnitValuation ((∏ i, u i) ^ 2 * C.E k ^ 7 / u k) ^ 7 ≤ pairValuationSup D S.projectedUnitValuation u ^ 14 := by
  have h := hM.2.1 (C.σ k) (C.E k) (C.hAdmissiblePerm k)
  have h' : nu2 S.projectedUnitValuation (u ∘ C.σ k) (C.E k) ≤ pairingGrowth D S.projectedUnitValuation S.δ0 u := by
    by_cases hk : C.σ k 0 ∈ I
    · exact (h.1 hk).le
    · exact (h.2 hk).le
  rw [flat_coordinate_product_bound hM] at h'
  unfold ArithmeticCore.DiophantineExamples.nu2 at h'
  simpa only [Function.comp_apply, Equiv.prod_comp, C.fix k] using h'

theorem flat_choice_weighted_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : LocalSetup u S q0 q I)
    (hM : AdmissibleIndexChoice u S q0 I) (C : Choice u S q0 I) {A : Fin 4 → F}
    (hA : ∀ i j, logDeriv2 D (u i / u j) = A i - A j) (σ : Perm (Fin 4)) (k l m j : Fin 4)
    (h0 : σ 0 = k) (h1 : σ 1 = l) (h2 : σ 2 = m) (h3 : σ 3 = j)
    (hkMax2 : S.projectedUnitValuation (u k) = maxCoordValuation S.projectedUnitValuation u) (hlMax3 : S.projectedUnitValuation (u l) = maxCoordValuation S.projectedUnitValuation u)
    (hjMax2 : S.projectedUnitValuation (u j) = maxCoordValuation S.projectedUnitValuation u) :
    ScaledSeventhBound S.projectedUnitValuation (S.projectedUnitValuation (∏ i, u i) ^ 2)
      (S.projectedUnitValuation 2 ^ 7 * (pairValuationSup D S.projectedUnitValuation u ^ 2 * maxCoordValuation S.projectedUnitValuation u ^ 8))
      (u l * C.E k + u k * C.E l - (A m - A j) * (A k - A l + A m - A j)) := by
  have hs : NondegenerateSolution D u := hS.2.1
  have hN : maxCoordValuation S.projectedUnitValuation u ≠ 0 := hkMax2 ▸ S.projectedUnitValuation.ne_zero_iff.mpr (hs.ne k)
  have hR := flat_coordinate_product_bound hM
  have hle : ∀ i, S.projectedUnitValuation (u i) ≤ maxCoordValuation S.projectedUnitValuation u := fun i =>
    Finset.le_sup (f := fun i => S.projectedUnitValuation (u i)) (Finset.mem_univ i)
  have hY := hM.2.2.2.2.1 σ (by rw [h0]; exact hkMax2) (by rw [h1]; exact hlMax3)
    (by rw [h3]; exact hjMax2)
  have d1 := flat_weighted_seventh_bound hS hM.1 C σ k h0 hkMax2
  have d2 := flat_weighted_seventh_bound hS hM.1 C (σ * swap 0 1) l
    (by rw [Perm.mul_apply, swap_apply_left, h1]) hlMax3
  have hc : auxiliaryExpression D S.δ0 q0 (u ∘ ⇑(σ * swap 0 1 : Perm (Fin 4))) =
      auxiliaryExpression D S.δ0 q0 (u ∘ σ ∘ swap 0 1) := rfl
  rw [hR] at hY d1 d2
  rw [hc] at d2
  rw [h0, h1, h2, h3] at hY
  have hg : sumLogDerivRatios D (u ∘ σ) = A k - A l + (A m - A j) := by
    simp only [sumLogDerivRatios, Function.comp_apply, h0, h1, h2, h3, hA]
  have e : u l * C.E k + u k * C.E l - (A m - A j) * (A k - A l + A m - A j) =
      u l * (auxiliaryExpression D S.δ0 q0 (u ∘ σ) / u k + u k * auxiliaryExpression D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l ^ 2 -
        logDeriv2 D (u m / u j) * sumLogDerivRatios D (u ∘ σ) / u l) +
      u l * (C.E k - auxiliaryExpression D S.δ0 q0 (u ∘ σ) / u k) +
      u k * (C.E l - auxiliaryExpression D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l) := by
    rw [hg, hA m j]
    have := hs.ne k
    have := hs.ne l
    field_simp
    ring
  rw [e]
  exact scaled_seventh_bound_add (scaled_seventh_bound_add
    (weighted_product_strict_bound S.projectedUnitValuation hN hkMax2 (hle l) hY) (weighted_product_strict_bound S.projectedUnitValuation hN hkMax2 (hle l) d1))
    (weighted_product_strict_bound S.projectedUnitValuation hN hlMax3 (hle k) d2)

theorem weighted_derivative_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (W : Valuation F Γ) (u : Fin 4 → F) {x : F}
    (h : W x ^ 7 * W (∏ i, u i) ^ 2 < pairValuationSup D W u ^ 2 * maxCoordValuation W u ^ 8) :
    W x ^ 14 * W (∏ i, u i) ^ 4 < combinedScale2 D W u := by
  have e1 : W x ^ 14 * W (∏ i, u i) ^ 4 = (W x ^ 7 * W (∏ i, u i) ^ 2) ^ 2 := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
  have e2 : combinedScale2 D W u = (pairValuationSup D W u ^ 2 * maxCoordValuation W u ^ 8) ^ 2 := by
    rw [combinedScale2, mul_pow, ← pow_mul, ← pow_mul]
  rw [e1, e2]
  exact pow_lt_pow_left₀ h zero_le (by norm_num)

theorem flat_choice_derivative_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : LocalSetup u S q0 q I)
    (hM : AdmissibleIndexChoice u S q0 I) (C : Choice u S q0 I) :
    S.projectedUnitValuation (sumLogDerivRatios D u ^ 2 + ∑ k ∈ Finset.univ.filter (fun k => S.projectedUnitValuation (u k) = maxCoordValuation S.projectedUnitValuation u),
      u k * C.E k) ^ 14 * S.projectedUnitValuation (∏ i, u i) ^ 4 < combinedScale2 D S.projectedUnitValuation u := by
  have hs : NondegenerateSolution D u := hS.2.1
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.projectedUnitValuation (u k))
  have ha' : S.projectedUnitValuation (u a) = maxCoordValuation S.projectedUnitValuation u := ha.symm
  obtain ⟨A, hA, hBound2⟩ := weighted_log_deriv_bound D S.projectedUnitValuation u hs.ne a ha'
  have hN : maxCoordValuation S.projectedUnitValuation u ≠ 0 := ha' ▸ S.projectedUnitValuation.ne_zero_iff.mpr (hs.ne a)
  have hle : ∀ i, S.projectedUnitValuation (u i) ≤ maxCoordValuation S.projectedUnitValuation u := fun i =>
    Finset.le_sup (f := fun i => S.projectedUnitValuation (u i)) (Finset.mem_univ i)
  have he : pairValuationSup D S.projectedUnitValuation u ≠ 0 := by
    obtain ⟨i, j, hij⟩ := hs.exists_nondegenerate_index
    have hom : logDeriv2 D (u i / u j) ≠ 0 := div_ne_zero hij (div_ne_zero (hs.ne i) (hs.ne j))
    have hpp : pp D S.projectedUnitValuation u i j ≠ 0 := by
      rw [ArithmeticCore.DiophantineExamples.pp]
      exact div_ne_zero (S.projectedUnitValuation.ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero (hs.ne i) (hs.ne j))
        (pow_ne_zero _ hom))) (pow_ne_zero _ hN)
    intro h0
    apply hpp
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.projectedUnitValuation u c.1 c.2)
      (Finset.mem_univ (i, j))
    change pp D S.projectedUnitValuation u i j ≤ pairValuationSup D S.projectedUnitValuation u at h
    rw [h0] at h
    exact le_antisymm h zero_le
  have hT : pairValuationSup D S.projectedUnitValuation u ^ 2 * maxCoordValuation S.projectedUnitValuation u ^ 8 ≠ 0 := mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ hN)
  have ht : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hQ : ∀ i j, ScaledSeventhBound S.projectedUnitValuation (S.projectedUnitValuation (∏ i, u i) ^ 2)
      (S.projectedUnitValuation 2 ^ 7 * (pairValuationSup D S.projectedUnitValuation u ^ 2 * maxCoordValuation S.projectedUnitValuation u ^ 8)) (2 * A i * A j) := fun i j => by
    unfold ScaledSeventhBound
    rw [map_mul, map_mul]
    exact combine_weighted_seventh_bounds (hBound2 i) (hBound2 j) (valuation_product_coordinate_bound _ _ i) (valuation_product_coordinate_bound _ _ j)
  have hTorusIdentity : sumLogDerivRatios D u = A 0 - A 1 + (A 2 - A 3) := by
    simp only [sumLogDerivRatios, hA]
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hs.eq
    rwa [Fin.sum_univ_four] at this
  apply weighted_derivative_comparison
  rw [hTorusIdentity]
  by_cases h4 : ∀ i, S.projectedUnitValuation (u i) = maxCoordValuation S.projectedUnitValuation u
  · rw [Finset.filter_true_of_mem (fun i _ => h4 i), Fin.sum_univ_four]
    have p1 := flat_choice_weighted_bound hS hM C hA 1 0 1 2 3 rfl rfl rfl rfl (h4 0) (h4 1) (h4 3)
    have p2 := flat_choice_weighted_bound hS hM C hA (swap 1 2) 0 2 1 3 (by decide) (by decide)
      (by decide) (by decide) (h4 0) (h4 2) (h4 3)
    have hWeightedBound4 := flat_choice_weighted_bound hS hM C hA (swap 1 3 * swap 2 3) 0 3 1 2 (by decide)
      (by decide) (by decide) (by decide) (h4 0) (h4 3) (h4 2)
    have hFlat1 := flat_choice_weighted_bound hS hM C hA (swap 0 1 * swap 1 2) 1 2 0 3 (by decide)
      (by decide) (by decide) (by decide) (h4 1) (h4 2) (h4 3)
    have hFlat2 := flat_choice_weighted_bound hS hM C hA (swap 0 1 * swap 1 3 * swap 2 3) 1 3 0 2
      (by decide) (by decide) (by decide) (by decide) (h4 1) (h4 3) (h4 2)
    have hFlat3 := flat_choice_weighted_bound hS hM C hA (swap 0 2 * swap 1 3) 2 3 0 1 (by decide)
      (by decide) (by decide) (by decide) (h4 2) (h4 3) (h4 1)
    have key : (A 0 - A 1 + (A 2 - A 3)) ^ 2 +
        (u 0 * C.E 0 + u 1 * C.E 1 + u 2 * C.E 2 + u 3 * C.E 3) =
        (-(2 * A 0 * A 0) - 2 * A 0 * A 1 - 2 * A 0 * A 1 + 2 * A 0 * A 2 + 2 * A 0 * A 2
         + 2 * A 0 * A 3 + 2 * A 0 * A 3 - 2 * A 1 * A 1 + 2 * A 1 * A 2 + 2 * A 1 * A 2
         + 2 * A 1 * A 3 + 2 * A 1 * A 3 - 2 * A 2 * A 2 - 2 * A 2 * A 3 - 2 * A 2 * A 3
         - 2 * A 3 * A 3) - (
        (u 1 * C.E 0 + u 0 * C.E 1
          - (A 2 - A 3) * (A 0 - A 1 + A 2 - A 3)) +
        (u 2 * C.E 0 + u 0 * C.E 2
          - (A 1 - A 3) * (A 0 - A 2 + A 1 - A 3)) +
        (u 3 * C.E 0 + u 0 * C.E 3
          - (A 1 - A 2) * (A 0 - A 3 + A 1 - A 2)) +
        (u 2 * C.E 1 + u 1 * C.E 2
          - (A 0 - A 3) * (A 1 - A 2 + A 0 - A 3)) +
        (u 3 * C.E 1 + u 1 * C.E 3
          - (A 0 - A 2) * (A 1 - A 3 + A 0 - A 2)) +
        (u 3 * C.E 2 + u 2 * C.E 3
          - (A 0 - A 1) * (A 2 - A 3 + A 0 - A 1))) := by
      linear_combination (C.E 0 + C.E 1 + C.E 2 + C.E 3) * hsum
    rw [key]
    refine scaled_seventh_lt_of_contraction ht hT ?_
    repeat' (with_reducible (first
      | exact hQ _ _
      | assumption
      | apply scaled_seventh_bound_add
      | apply scaled_seventh_bound_sub
      | apply scaled_seventh_bound_neg))
  · push Not at h4
    obtain ⟨m, hm⟩ := h4
    have hm' : S.projectedUnitValuation (u m) < maxCoordValuation S.projectedUnitValuation u := lt_of_le_of_ne (hle m) hm
    set ρ : Perm (Fin 4) := swap 3 m with hRhoDef
    have hRho3 : ρ 3 = m := swap_apply_left 3 m
    have hRhoMax : ∀ i, i ≠ 3 → S.projectedUnitValuation (u (ρ i)) = maxCoordValuation S.projectedUnitValuation u := fun i hi =>
      flat_index_strict_dim_bound hS m (ρ i) (fun h => hi (ρ.injective (h ▸ hRho3).symm)) hm'
    have hSwapZeroEq := hRhoMax 0 (by decide)
    have valuation_second_log_deriv_diff_eq_one := hRhoMax 1 (by decide)
    have hSwapFix := hRhoMax 2 (by decide)
    have hRho3Lt : S.projectedUnitValuation (u (ρ 3)) < maxCoordValuation S.projectedUnitValuation u := hRho3 ▸ hm'
    have hf : ∑ k ∈ Finset.univ.filter (fun k => S.projectedUnitValuation (u k) = maxCoordValuation S.projectedUnitValuation u), u k * C.E k =
        u (ρ 0) * C.E (ρ 0) + u (ρ 1) * C.E (ρ 1) + u (ρ 2) * C.E (ρ 2) := by
      rw [Finset.sum_filter, ← Equiv.sum_comp ρ, Fin.sum_univ_four]
      simp only [hSwapZeroEq, valuation_second_log_deriv_diff_eq_one, hSwapFix, ite_true, hRho3Lt.ne, ite_false, add_zero]
    rw [hf]
    have hsr : u (ρ 0) + u (ρ 1) + u (ρ 2) + u (ρ 3) = 0 := by
      have := Equiv.sum_comp ρ u
      rw [hs.eq] at this
      simpa only [Fin.sum_univ_four] using this
    have hG : A 0 ^ 2 + A 1 ^ 2 + A 2 ^ 2 + A 3 ^ 2 =
        A (ρ 0) ^ 2 + A (ρ 1) ^ 2 + A (ρ 2) ^ 2 + A (ρ 3) ^ 2 := by
      have := Equiv.sum_comp ρ (fun i => A i ^ 2)
      simp only [Fin.sum_univ_four] at this
      exact this.symm
    have p1 := flat_choice_weighted_bound hS hM C hA (ρ * swap 2 3) (ρ 0) (ρ 1) (ρ 3) (ρ 2)
      (congrArg ρ (by decide : (swap 2 3 : Perm (Fin 4)) 0 = 0))
      (congrArg ρ (by decide : (swap 2 3 : Perm (Fin 4)) 1 = 1))
      (congrArg ρ (by decide : (swap 2 3 : Perm (Fin 4)) 2 = 3))
      (congrArg ρ (by decide : (swap 2 3 : Perm (Fin 4)) 3 = 2))
      hSwapZeroEq valuation_second_log_deriv_diff_eq_one hSwapFix
    have p2 := flat_choice_weighted_bound hS hM C hA (ρ * (swap 1 2 * swap 2 3)) (ρ 0) (ρ 2) (ρ 3)
      (ρ 1)
      (congrArg ρ (by decide : (swap 1 2 * swap 2 3 : Perm (Fin 4)) 0 = 0))
      (congrArg ρ (by decide : (swap 1 2 * swap 2 3 : Perm (Fin 4)) 1 = 2))
      (congrArg ρ (by decide : (swap 1 2 * swap 2 3 : Perm (Fin 4)) 2 = 3))
      (congrArg ρ (by decide : (swap 1 2 * swap 2 3 : Perm (Fin 4)) 3 = 1))
      hSwapZeroEq hSwapFix valuation_second_log_deriv_diff_eq_one
    have hWeightedBound4 := flat_choice_weighted_bound hS hM C hA (ρ * (swap 0 1 * swap 1 2 * swap 2 3)) (ρ 1)
      (ρ 2) (ρ 3) (ρ 0)
      (congrArg ρ (by decide : (swap 0 1 * swap 1 2 * swap 2 3 : Perm (Fin 4)) 0 = 1))
      (congrArg ρ (by decide : (swap 0 1 * swap 1 2 * swap 2 3 : Perm (Fin 4)) 1 = 2))
      (congrArg ρ (by decide : (swap 0 1 * swap 1 2 * swap 2 3 : Perm (Fin 4)) 2 = 3))
      (congrArg ρ (by decide : (swap 0 1 * swap 1 2 * swap 2 3 : Perm (Fin 4)) 3 = 0))
      valuation_second_log_deriv_diff_eq_one hSwapFix hSwapZeroEq
    have key : (A 0 - A 1 + (A 2 - A 3)) ^ 2 +
        (u (ρ 0) * C.E (ρ 0) + u (ρ 1) * C.E (ρ 1) + u (ρ 2) * C.E (ρ 2)) =
        ((-(2 * A 0 * A 1) + 2 * A 0 * A 2 - 2 * A 0 * A 3 - 2 * A 1 * A 2 + 2 * A 1 * A 3
          - 2 * A 2 * A 3) +
        (2 * A (ρ 0) * A (ρ 1) - 2 * A (ρ 1) * A (ρ 2) + 2 * A (ρ 1) * A (ρ 3)
          + 2 * A (ρ 2) * A (ρ 3)
         + 2 * A (ρ 2) * A (ρ 3) - 2 * A (ρ 3) * A (ρ 3)) - (
        (u (ρ 1) * C.E (ρ 0) + u (ρ 0) * C.E (ρ 1)
          - (A (ρ 3) - A (ρ 2)) * (A (ρ 0) - A (ρ 1) + A (ρ 3) - A (ρ 2))) +
        (u (ρ 2) * C.E (ρ 0) + u (ρ 0) * C.E (ρ 2)
          - (A (ρ 3) - A (ρ 1)) * (A (ρ 0) - A (ρ 2) + A (ρ 3) - A (ρ 1))) +
        (u (ρ 2) * C.E (ρ 1) + u (ρ 1) * C.E (ρ 2)
          - (A (ρ 3) - A (ρ 0)) * (A (ρ 1) - A (ρ 2) + A (ρ 3) - A (ρ 0))))) -
        (u (ρ 3) * C.E (ρ 0) + u (ρ 3) * C.E (ρ 1) + u (ρ 3) * C.E (ρ 2)) := by
      linear_combination hG + (C.E (ρ 0) + C.E (ρ 1) + C.E (ρ 2)) * hsr
    rw [key]
    refine scaled_seventh_sub_lt (scaled_seventh_lt_of_contraction ht hT ?_) ?_
    · repeat' (with_reducible (first
        | exact hQ _ _
        | assumption
        | apply scaled_seventh_bound_add
        | apply scaled_seventh_bound_sub
        | apply scaled_seventh_bound_neg))
    · exact scaled_seventh_add_lt (scaled_seventh_add_lt
        (weighted_product_bound S.projectedUnitValuation hN he hSwapZeroEq hRho3Lt (symmetric_coordinate_product_bound hM C _))
        (weighted_product_bound S.projectedUnitValuation hN he valuation_second_log_deriv_diff_eq_one hRho3Lt (symmetric_coordinate_product_bound hM C _)))
        (weighted_product_bound S.projectedUnitValuation hN he hSwapFix hRho3Lt (symmetric_coordinate_product_bound hM C _))

theorem dim_mul4 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : size2 (a * b) = size2 a + size2 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [size2, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem order_mul_of_ne_zero2 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : secondaryOrder (a * b) = secondaryOrder a + secondaryOrder b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add, neg_add]

theorem dim_pow9 {a : Γ} (ha : a ≠ 0) (n : ℕ) : size2 (a ^ n) = n * size2 a := by
  induction n with
  | zero =>
    simp [size2]
    rfl
  | succ n ih =>
    rw [pow_succ, dim_mul4 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem order_pow_of_ne_zero2 {a : Γ} (ha : a ≠ 0) (n : ℕ) : secondaryOrder (a ^ n) = n * secondaryOrder a := by
  induction n with
  | zero =>
    simp [secondaryOrder]
    rfl
  | succ n ih =>
    rw [pow_succ, order_mul_of_ne_zero2 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem dim_div10 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : size2 (a / b) = size2 a - size2 b := by
  have h := dim_mul4 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith

theorem dim_mono_of_ne_zero3 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : size2 a ≤ size2 b := by
  have hb : b ≠ 0 := fun e => ha (le_antisymm (e ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [size2, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem dim_lt_of_same_order_lt {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ho : secondaryOrder a = secondaryOrder b) (h : a < b) :
    size2 a < size2 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at ho ⊢
  have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.mp h
  rcases (Prod.Lex.lt_iff).mp hxy with h | ⟨_, h⟩
  · exact h
  · exact absurd ho (ne_of_lt h)

theorem lt_of_strict_dim_bound {a b : Γ} (hb : b ≠ 0) (h : size2 a < size2 b) : a < b := by
  rcases lt_or_ge a b with h' | h'
  · exact h'
  · exact absurd (dim_mono_of_ne_zero3 hb h') (not_le.mpr h)

theorem square_step_dim_bound2 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) {x y : F} (h : S.projectedUnitValuation (x - y) < S.projectedUnitValuation x)
    (d : S.Dir) : S.w d x = S.w d y := by
  by_cases hxy : x - y = 0
  · rw [sub_eq_zero.mp hxy]
  have hx : x ≠ 0 := by
    rintro rfl
    simp at h
  have hl := dim_lt_of_same_order_lt ((S.projectedUnitValuation).ne_zero_iff.mpr hxy) ((S.projectedUnitValuation).ne_zero_iff.mpr hx)
    (by rw [S.real2, S.real2]) h
  rw [← S.size d, ← S.size d] at hl
  have hlt : S.w d (x - y) < S.w d x := by
    rcases lt_or_ge (S.w d (x - y)) (S.w d x) with h' | h'
    · exact h'
    · exact absurd (dim_mono_of_ne_zero3 ((S.w d).ne_zero_iff.mpr hx) h') (not_le.mpr hl)
  have e : y = x - (x - y) := by ring
  rw [e, Valuation.map_sub_eq_of_lt_left _ hlt]

theorem fin_four_distinct_cases : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    c ≠ d →
      ((((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ∧ ((c = 2 ∧ d = 3) ∨ (c = 3 ∧ d = 2))) ∨
        (((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) ∧ ((c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0)))) ∨
      ((((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) ∧ ((c = 1 ∧ d = 3) ∨ (c = 3 ∧ d = 1))) ∨
        (((a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) ∧ ((c = 0 ∧ d = 2) ∨ (c = 2 ∧ d = 0)))) ∨
      ((((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) ∧ ((c = 2 ∧ d = 1) ∨ (c = 1 ∧ d = 2))) ∨
        (((a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)) ∧ ((c = 0 ∧ d = 3) ∨ (c = 3 ∧ d = 0)))) := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

theorem exists_index_outside_three (k l m : Fin 4) : ∃ n : Fin 4, n ≠ k ∧ n ≠ l ∧ n ≠ m := by
  have h : (({k, l, m} : Finset (Fin 4))ᶜ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl]
    have := Finset.card_le_three (a := k) (b := l) (c := m)
    simp only [Fintype.card_fin]
    omega
  obtain ⟨n, hn⟩ := h
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  exact ⟨n, hn⟩

theorem exists_perm_of_distinct_triple (k l m : Fin 4) (hklNe3 : k ≠ l) (hkmNe : k ≠ m) (hlm : l ≠ m) :
    ∃ σ : Perm (Fin 4), σ 0 = k ∧ σ 1 = l ∧ σ 3 = m := by
  obtain ⟨n, hnk, hnl, hnm⟩ := exists_index_outside_three k l m
  have hf : Function.Injective (![k, l, n, m] : Fin 4 → Fin 4) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hf), rfl, rfl, rfl⟩

theorem derivative_bound_reindex {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) :
    ∃ i : Fin 3, pairValuationMax D w (u ∘ τ) = pairValuationMax D w (permutePairing i u) := by
  have t0 : permutePairing 0 u = u := by
    funext x
    simp [permutePairing]
  have t1 : ∀ j, permutePairing 1 u j = u ((swap (1 : Fin 4) 2) j) := fun j => rfl
  have t2 : ∀ j, permutePairing 2 u j = u ((swap (1 : Fin 4) 3) j) := fun j => rfl
  have e : ∀ v : Fin 4 → F, pairValuationMax D w v = max (pp D w v 0 1) (pp D w v 2 3) := fun v => rfl
  have hτ : ∀ i j, i ≠ j → τ i ≠ τ j := fun i j h e => h (τ.injective e)
  have h := fin_four_distinct_cases (τ 0) (τ 1) (τ 2) (τ 3) (hτ 0 1 (by decide)) (hτ 0 2 (by decide))
    (hτ 0 3 (by decide)) (hτ 1 2 (by decide)) (hτ 1 3 (by decide)) (hτ 2 3 (by decide))
  have s1 : (swap (1 : Fin 4) 2) 0 = 0 ∧ (swap (1 : Fin 4) 2) 1 = 2 ∧ (swap (1 : Fin 4) 2) 2 = 1 ∧
      (swap (1 : Fin 4) 2) 3 = 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [swap_apply_def]
  have s2 : (swap (1 : Fin 4) 3) 0 = 0 ∧ (swap (1 : Fin 4) 3) 1 = 3 ∧ (swap (1 : Fin 4) 3) 2 = 2 ∧
      (swap (1 : Fin 4) 3) 3 = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [swap_apply_def]
  have hPairSym : ∀ v : Fin 4 → F, ∀ a b c d : Fin 4, ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
      pp D w v a b = pp D w v c d := by
    rintro v a b c d (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact log_deriv_inv_valuation D w v _ _
  have n1 : pairValuationMax D w (permutePairing 1 u) = max (pp D w u 0 2) (pp D w u 1 3) := by
    rw [e, show permutePairing 1 u = u ∘ swap (1 : Fin 4) 2 from rfl, product_compatibility_bound, product_compatibility_bound, s1.1, s1.2.1,
      s1.2.2.1, s1.2.2.2]
  have hSecondPairMax : pairValuationMax D w (permutePairing 2 u) = max (pp D w u 0 3) (pp D w u 2 1) := by
    rw [e, show permutePairing 2 u = u ∘ swap (1 : Fin 4) 3 from rfl, product_compatibility_bound, product_compatibility_bound, s2.1, s2.2.1,
      s2.2.2.1, s2.2.2.2]
  have n0 : pairValuationMax D w (permutePairing 0 u) = max (pp D w u 0 1) (pp D w u 2 3) := by
    rw [t0]
    rfl
  have hSizePerm : pairValuationMax D w (u ∘ τ) = max (pp D w u (τ 0) (τ 1)) (pp D w u (τ 2) (τ 3)) := by
    rw [e, product_compatibility_bound, product_compatibility_bound]
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact ⟨0, by rw [hSizePerm, n0, hPairSym u _ _ _ _ h1, hPairSym u _ _ _ _ h2]⟩
  · exact ⟨0, by rw [hSizePerm, n0, hPairSym u _ _ _ _ h1, hPairSym u _ _ _ _ h2, max_comm]⟩
  · exact ⟨1, by rw [hSizePerm, n1, hPairSym u _ _ _ _ h1, hPairSym u _ _ _ _ h2]⟩
  · exact ⟨1, by rw [hSizePerm, n1, hPairSym u _ _ _ _ h1, hPairSym u _ _ _ _ h2, max_comm]⟩
  · exact ⟨2, by rw [hSizePerm, hSecondPairMax, hPairSym u _ _ _ _ h1, hPairSym u _ _ _ _ h2]⟩
  · exact ⟨2, by rw [hSizePerm, hSecondPairMax, hPairSym u _ _ _ _ h1, hPairSym u _ _ _ _ h2, max_comm]⟩

theorem pair_bound_reindex {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hz : ¬ HasSubmaximalPairing D w u)
    (τ : Perm (Fin 4)) : ¬ LocalConfiguration D w (u ∘ τ) := by
  rintro ⟨h, -⟩
  obtain ⟨i, hi⟩ := derivative_bound_reindex D w u τ
  rw [hi, product_compatibility_comp_perm] at h
  exact hz ⟨i, h⟩

theorem index_bound_reindex {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hz : ¬ HasSubmaximalPairing D w u)
    (τ : Perm (Fin 4)) (i : Fin 3) : ¬ LocalConfiguration D w (permutePairing i (u ∘ τ)) :=
  pair_bound_reindex D w u hz (τ * swap 1 i.succ)

theorem square_step_reindex_bound {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) {x y z t P o g e N : F}
    (hP : P = x * y * z * t) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (ht : t ≠ 0) (he : e ≠ 0)
    (hN : N ≠ 0) (hom : S.projectedUnitValuation (x * y * o ^ 7) ≤ S.projectedUnitValuation e * S.projectedUnitValuation N ^ 2)
    (hg : S.projectedUnitValuation g ^ 28 * S.projectedUnitValuation P ^ 4 < S.projectedUnitValuation e ^ 4 * S.projectedUnitValuation N ^ 16) (hzEqN : S.projectedUnitValuation z = S.projectedUnitValuation N) :
    S.projectedUnitValuation (P ^ 2 * (o * g / z) ^ 7 / t) < S.projectedUnitValuation (e ^ 2) := by
  have hpos : 0 < S.projectedUnitValuation (e ^ 2) := zero_lt_iff.mpr ((S.projectedUnitValuation).ne_zero_iff.mpr (pow_ne_zero _ he))
  by_cases ho : o = 0
  · simpa [ho] using hpos
  by_cases hg0 : g = 0
  · simpa [hg0] using hpos
  have hP0 : P ≠ 0 := by
    rw [hP]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hx hy) hz) ht
  have hxNe : S.projectedUnitValuation x ≠ 0 := (S.projectedUnitValuation).ne_zero_iff.mpr hx
  have hyNe : S.projectedUnitValuation y ≠ 0 := (S.projectedUnitValuation).ne_zero_iff.mpr hy
  have wz : S.projectedUnitValuation z ≠ 0 := (S.projectedUnitValuation).ne_zero_iff.mpr hz
  have wt : S.projectedUnitValuation t ≠ 0 := (S.projectedUnitValuation).ne_zero_iff.mpr ht
  have hValENeZero : S.projectedUnitValuation e ≠ 0 := (S.projectedUnitValuation).ne_zero_iff.mpr he
  have hValNNeZero2 : S.projectedUnitValuation N ≠ 0 := (S.projectedUnitValuation).ne_zero_iff.mpr hN
  have wo : S.projectedUnitValuation o ≠ 0 := (S.projectedUnitValuation).ne_zero_iff.mpr ho
  have hgNe : S.projectedUnitValuation g ≠ 0 := (S.projectedUnitValuation).ne_zero_iff.mpr hg0
  have hValPNeZero3 : S.projectedUnitValuation P ≠ 0 := (S.projectedUnitValuation).ne_zero_iff.mpr hP0
  have h1 := dim_mono_of_ne_zero3 (by simp [hxNe, hyNe, wo]) hom
  have h2 := dim_lt_of_same_order_lt (by simp [hgNe, hValPNeZero3]) (by simp [hValENeZero, hValNNeZero2])
    (by rw [← map_pow, ← map_pow, ← map_mul, ← map_pow, ← map_pow, ← map_mul, S.real2, S.real2]) hg
  have h3 : size2 (S.projectedUnitValuation P) = size2 (S.projectedUnitValuation x) + size2 (S.projectedUnitValuation y) + size2 (S.projectedUnitValuation z) + size2 (S.projectedUnitValuation t) := by
    rw [hP, map_mul, map_mul, map_mul, dim_mul4 (by simp [hxNe, hyNe, wz]) wt,
      dim_mul4 (by simp [hxNe, hyNe]) wz, dim_mul4 hxNe hyNe]
  apply lt_of_strict_dim_bound (by simp [hValENeZero])
  simp only [map_mul, map_div₀, map_pow] at h1 ⊢
  rw [hzEqN] at h3 ⊢
  simp (disch := simp [*]) only [dim_mul4, dim_pow9, dim_div10]
    at h1 h2 h3 ⊢
  push_cast at h1 h2 h3 ⊢
  linarith

theorem square_step_reindex_comparison {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) {u : Fin 4 → F} (hs : NondegenerateSolution D u) :
    ∃ e : F, e ≠ 0 ∧ pairValuationSup D S.projectedUnitValuation u = S.projectedUnitValuation e ∧ ∃ a, maxCoordValuation S.projectedUnitValuation u = S.projectedUnitValuation (u a) := by
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.projectedUnitValuation (u k))
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D S.projectedUnitValuation u c.1 c.2)
  have hna : maxCoordValuation S.projectedUnitValuation u = S.projectedUnitValuation (u a) := ha
  have hep : pairValuationSup D S.projectedUnitValuation u = S.projectedUnitValuation (u c.1 * u c.2 * logDeriv2 D (u c.1 / u c.2) ^ 7 / u a ^ 2) := by
    have e1 : pairValuationSup D S.projectedUnitValuation u = pp D S.projectedUnitValuation u c.1 c.2 := hc
    rw [e1, pp, hna, map_div₀, map_pow]
  refine ⟨_, ?_, hep, a, hna⟩
  intro h0
  obtain ⟨i, j, hij⟩ := hs.exists_nondegenerate_index
  have hle : pp D S.projectedUnitValuation u i j ≤ pairValuationSup D S.projectedUnitValuation u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.projectedUnitValuation u c.1 c.2) (Finset.mem_univ (i, j))
  rw [hep, h0, map_zero, le_zero_iff, pp, div_eq_zero_iff] at hle
  have hq : u i / u j ≠ 0 := div_ne_zero (hs.ne i) (hs.ne j)
  rcases hle with h | h
  · rw [(S.projectedUnitValuation).zero_iff] at h
    simp [logDeriv2, hs.ne, hij, hq] at h
  · rw [hna, pow_eq_zero_iff (by norm_num), (S.projectedUnitValuation).zero_iff] at h
    exact hs.ne a h

theorem log_deriv_reindex_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a b : Fin 4) :
    w (u a * u b * logDeriv2 D (u a / u b) ^ 7) ≤ pairValuationSup D w u * maxCoordValuation w u ^ 2 := by
  have hle : pp D w u a b ≤ pairValuationSup D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (a, b))
  have hN : 0 < maxCoordValuation w u ^ 2 := by
    refine pow_pos (lt_of_lt_of_le (zero_lt_iff.mpr (w.ne_zero_iff.mpr (hu a))) ?_) 2
    exact Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ a)
  rw [pp, div_le_iff₀ hN] at hle
  exact hle

theorem log_deriv_ratio {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : logDeriv2 D (x / y) = logDeriv2 D x - logDeriv2 D y := by
  unfold logDeriv2
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem log_deriv_four_product {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (σ : Perm (Fin 4)) :
    sumLogDerivRatios D (u ∘ σ) = sumLogDerivRatios D u + 2 * logDeriv2 D (u (σ 0) / u 0) + 2 * logDeriv2 D (u (σ 2) / u 2) := by
  have hsum : ∑ i, logDeriv2 D (u (σ i)) = ∑ i, logDeriv2 D (u i) := Equiv.sum_comp σ (fun i => logDeriv2 D (u i))
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at hsum
  simp only [sumLogDerivRatios, Function.comp_apply]
  rw [log_deriv_ratio D (hu _) (hu _), log_deriv_ratio D (hu _) (hu _),
    log_deriv_ratio D (hu _) (hu _), log_deriv_ratio D (hu _) (hu _),
    log_deriv_ratio D (hu _) (hu _), log_deriv_ratio D (hu _) (hu _)]
  linear_combination (-1 : F) * hsum

theorem square_step_product_bound {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) {a b c d o e N P : F}
    (hP : P = a * b * c * d) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hN : N ≠ 0) (hom : S.projectedUnitValuation (a * b * o ^ 7) ≤ S.projectedUnitValuation e * S.projectedUnitValuation N ^ 2) (hcLeN : S.projectedUnitValuation c ≤ S.projectedUnitValuation N)
    (hdLeN2 : S.projectedUnitValuation d ≤ S.projectedUnitValuation N) (h2 : S.projectedUnitValuation 2 < 1) :
    S.projectedUnitValuation (2 * o) ^ 28 * S.projectedUnitValuation P ^ 4 < S.projectedUnitValuation (e ^ 4 * N ^ 16) := by
  have hpos : 0 < S.projectedUnitValuation (e ^ 4 * N ^ 16) :=
    zero_lt_iff.mpr ((S.projectedUnitValuation).ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ hN)))
  by_cases ho : 2 * o = 0
  · rw [ho, map_zero, zero_pow (by norm_num), zero_mul]
    exact hpos
  have hTwoSmall4 : (2 : F) ≠ 0 := left_ne_zero_of_mul ho
  have ho' : o ≠ 0 := right_ne_zero_of_mul ho
  have hP0 : P ≠ 0 := by
    rw [hP]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd
  have haNe : S.projectedUnitValuation a ≠ 0 := (S.projectedUnitValuation).ne_zero_iff.mpr ha
  have hbNe : S.projectedUnitValuation b ≠ 0 := (S.projectedUnitValuation).ne_zero_iff.mpr hb
  have hcNe : S.projectedUnitValuation c ≠ 0 := (S.projectedUnitValuation).ne_zero_iff.mpr hc
  have wd : S.projectedUnitValuation d ≠ 0 := (S.projectedUnitValuation).ne_zero_iff.mpr hd
  have hValENeZero : S.projectedUnitValuation e ≠ 0 := (S.projectedUnitValuation).ne_zero_iff.mpr he
  have hValNNeZero2 : S.projectedUnitValuation N ≠ 0 := (S.projectedUnitValuation).ne_zero_iff.mpr hN
  have wo : S.projectedUnitValuation o ≠ 0 := (S.projectedUnitValuation).ne_zero_iff.mpr ho'
  have hTwoNe : S.projectedUnitValuation 2 ≠ 0 := (S.projectedUnitValuation).ne_zero_iff.mpr hTwoSmall4
  have hValPNeZero3 : S.projectedUnitValuation P ≠ 0 := (S.projectedUnitValuation).ne_zero_iff.mpr hP0
  have h1 := dim_mono_of_ne_zero3 (by simp [haNe, hbNe, wo]) hom
  have hc1 := dim_mono_of_ne_zero3 hcNe hcLeN
  have hDimLt2 := dim_mono_of_ne_zero3 wd hdLeN2
  have h21 : size2 (S.projectedUnitValuation 2) < 0 := by
    have := dim_lt_of_same_order_lt hTwoNe one_ne_zero (by rw [S.real2, ← map_one S.projectedUnitValuation, S.real2]) h2
    have l1 : size2 (1 : Γ) = 0 := by
      simp [size2]
      rfl
    rwa [l1] at this
  have h3 : size2 (S.projectedUnitValuation P) = size2 (S.projectedUnitValuation a) + size2 (S.projectedUnitValuation b) + size2 (S.projectedUnitValuation c) + size2 (S.projectedUnitValuation d) := by
    rw [hP, map_mul, map_mul, map_mul, dim_mul4 (by simp [haNe, hbNe, hcNe]) wd,
      dim_mul4 (by simp [haNe, hbNe]) hcNe, dim_mul4 haNe hbNe]
  apply lt_of_strict_dim_bound (by simp [hValENeZero, hValNNeZero2])
  simp only [map_mul, map_pow] at h1 ⊢
  simp (disch := simp [*]) only [dim_mul4, dim_pow9] at h1 ⊢
  push_cast at h1 ⊢
  nlinarith

theorem scaled_pow_twenty_eight_add_lt {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {c s : Γ}
    (hx : w x ^ 28 * c < s) (hy : w y ^ 28 * c < s) : w (x + y) ^ 28 * c < s := by
  rcases le_max_iff.mp (w.map_add x y) with h | h
  · exact lt_of_le_of_lt (mul_le_mul' (pow_le_pow_left' h 28) le_rfl) hx
  · exact lt_of_le_of_lt (mul_le_mul' (pow_le_pow_left' h 28) le_rfl) hy

theorem derivative_pow_twenty_eight_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hz : ¬ HasSubmaximalPairing D w u) :
    pairValuationSup D w u ^ 14 ≤ pairingGrowth D w δ u := by
  unfold pairingGrowth
  simp only [hz, ↓reduceDIte]
  exact pow_le_pow_left' (le_max_left _ _) 14

theorem flat_reindex_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : LocalSetup u S q0 q I)
    (hg : S.projectedUnitValuation (sumLogDerivRatios D u) ^ 28 * S.projectedUnitValuation (∏ i, u i) ^ 4 < combinedScale2 D S.projectedUnitValuation u ∨ sumLogDerivRatios D u = 0)
    (σ : Perm (Fin 4)) : S.projectedUnitValuation (sumLogDerivRatios D (u ∘ σ)) ^ 28 * S.projectedUnitValuation (∏ i, u i) ^ 4 < combinedScale2 D S.projectedUnitValuation u := by
  have hs := hS.2.1
  have hu := hs.ne
  obtain ⟨e, he, hep, a, hna⟩ := square_step_reindex_comparison S hs
  have hFourthScaleEq : combinedScale2 D S.projectedUnitValuation u = S.projectedUnitValuation (e ^ 4 * u a ^ 16) := by
    rw [combinedScale2, hep, hna, map_mul, map_pow, map_pow]
  have hpos : 0 < S.projectedUnitValuation (e ^ 4 * u a ^ 16) :=
    zero_lt_iff.mpr ((S.projectedUnitValuation).ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ (hu a))))
  have h2 : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
  have le : ∀ k, S.projectedUnitValuation (u k) ≤ S.projectedUnitValuation (u a) := fun k =>
    hna ▸ Finset.le_sup (f := fun k => S.projectedUnitValuation (u k)) (Finset.mem_univ k)
  have two : ∀ b c : Fin 4,
      S.projectedUnitValuation (2 * logDeriv2 D (u b / u c)) ^ 28 * S.projectedUnitValuation (∏ i, u i) ^ 4 < combinedScale2 D S.projectedUnitValuation u := by
    intro b c
    rw [hFourthScaleEq]
    by_cases hbc : b = c
    · subst hbc
      rw [div_self (hu b)]
      have : logDeriv2 D (1 : F) = 0 := by simp [logDeriv2]
      rw [this, mul_zero, map_zero, zero_pow (by norm_num), zero_mul]
      exact hpos
    obtain ⟨m, hmb, hmNeC, -⟩ := exists_index_outside_three b c b
    obtain ⟨τ, h0, h1, -⟩ := exists_perm_of_distinct_triple b c m hbc (Ne.symm hmb) (Ne.symm hmNeC)
    have hP : ∏ i, u i = u b * u c * u (τ 2) * u (τ 3) := by
      rw [← Equiv.prod_comp τ u, Fin.prod_univ_four, h0, h1]
    have hom := log_deriv_reindex_bound D S.projectedUnitValuation u hu b c
    rw [hep, hna] at hom
    exact square_step_product_bound S hP (hu _) (hu _) (hu _) (hu _) he (hu a) hom (le _) (le _) h2
  rw [log_deriv_four_product D u hu σ]
  refine scaled_pow_twenty_eight_add_lt S.projectedUnitValuation (scaled_pow_twenty_eight_add_lt S.projectedUnitValuation ?_ (two _ _)) (two _ _)
  rcases hg with hg | hg
  · exact hg
  · rw [hg, map_zero, zero_pow (by norm_num), zero_mul, hFourthScaleEq]
    exact hpos

theorem flat_reindex_strict_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : LocalSetup u S q0 q I) (hM : AdmissibleIndexChoice u S q0 I)
    (hAuxEstimate15 : ∀ σ : Perm (Fin 4),
      S.projectedUnitValuation (sumLogDerivRatios D (u ∘ σ)) ^ 28 * S.projectedUnitValuation (∏ i, u i) ^ 4 < combinedScale2 D S.projectedUnitValuation u)
    {k l : Fin 4} (hk : k ∈ I) (hkMax3 : S.projectedUnitValuation (u k) = maxCoordValuation S.projectedUnitValuation u) (hlMax2 : S.projectedUnitValuation (u l) = maxCoordValuation S.projectedUnitValuation u)
    (hklNe3 : k ≠ l) : l ∈ I ∧ ∀ d, secondaryOrder (S.w d (u k / u l)) = 0 := by
  have hs := hS.2.1
  have hu := hs.ne
  obtain ⟨hz, hB, hR, -, hK, -⟩ := hM
  obtain ⟨e, he, hep, a, hna⟩ := square_step_reindex_comparison S hs
  have le : ∀ j, S.projectedUnitValuation (u j) ≤ maxCoordValuation S.projectedUnitValuation u := fun j =>
    Finset.le_sup (f := fun k => S.projectedUnitValuation (u k)) (Finset.mem_univ j)
  obtain ⟨m, hmNeK, hml, hmN⟩ : ∃ m, m ≠ k ∧ m ≠ l ∧ S.projectedUnitValuation (u m) = maxCoordValuation S.projectedUnitValuation u := by
    obtain ⟨a, hak, haNeL, -⟩ := exists_index_outside_three k l k
    obtain ⟨b, hbNeK, hbl, hba⟩ := exists_index_outside_three k l a
    by_cases ha : S.projectedUnitValuation (u a) = maxCoordValuation S.projectedUnitValuation u
    · exact ⟨a, hak, haNeL, ha⟩
    · exact ⟨b, hbNeK, hbl, flat_index_strict_dim_bound hS a b (Ne.symm hba) (lt_of_le_of_ne (le a) ha)⟩
  obtain ⟨σ, h0, h1, h3⟩ := exists_perm_of_distinct_triple k l m hklNe3 (Ne.symm hmNeK) (Ne.symm hml)
  set σ' : Perm (Fin 4) := σ * swap 0 1 with hσ'
  have hSigmaPrimeComp : u ∘ ⇑σ' = u ∘ σ ∘ swap 0 1 := by
    rw [hσ', Perm.coe_mul]
  have hGammaPrimeNeZero : σ' 0 = l := by
    rw [hσ', Perm.mul_apply, swap_apply_left, h1]
  set P := ∏ i, u i with hPEq
  have hPermProdEq : ∀ τ : Perm (Fin 4), ∏ i, (u ∘ τ) i = P := fun τ => Equiv.prod_comp τ u
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  set quotK := auxiliaryExpression D S.δ0 q0 (u ∘ σ) / u k with hEq5
  set quotL := auxiliaryExpression D S.δ0 q0 (u ∘ ⇑σ') / u l with hLocalRadiusOrderZero
  have hAdmissibleValue : IsAdmissibleAuxiliaryValue D S.projectedUnitValuation S.δ0 q0 (u ∘ σ) quotK := Or.inr ⟨index_bound_reindex D S.projectedUnitValuation u hz σ,
    Or.inl ⟨by rw [Function.comp_apply, h0, maxValuation_comp_perm, hkMax3], by rw [hEq5, Function.comp_apply, h0]⟩⟩
  have separates2 : IsAdmissibleAuxiliaryValue D S.projectedUnitValuation S.δ0 q0 (u ∘ ⇑σ') quotL :=
    Or.inr ⟨index_bound_reindex D S.projectedUnitValuation u hz _,
      Or.inl ⟨by rw [Function.comp_apply, hGammaPrimeNeZero, maxValuation_comp_perm, hlMax2],
        by rw [hLocalRadiusOrderZero, Function.comp_apply, hGammaPrimeNeZero]⟩⟩
  set c := S.projectedUnitValuation (P ^ 2 / u k) with hc
  have hΦ : ∀ x : F, S.projectedUnitValuation (P ^ 2 * x ^ 7 / u k) = S.projectedUnitValuation x ^ 7 * c := by
    intro x
    rw [hc, ← map_pow, ← map_mul]
    congr 1
    ring
  have hSeventhPowEq : (S.projectedUnitValuation quotK ^ 7 * c) ^ 7 = pairingGrowth D S.projectedUnitValuation S.δ0 u := by
    have := (hB σ quotK hAdmissibleValue).1 (by rw [h0]; exact hk)
    rw [nu2, hPermProdEq, Function.comp_apply, h0, hΦ] at this
    exact this
  have hRadiusSwap := derivative_pow_twenty_eight_bound D S.projectedUnitValuation S.δ0 u hz
  have hRadiusNeZero4 : pairingGrowth D S.projectedUnitValuation S.δ0 u ≠ 0 := by
    intro h0
    rw [h0, le_zero_iff, hep, ← map_pow, (S.projectedUnitValuation).zero_iff] at hRadiusSwap
    exact he (pow_eq_zero_iff (by norm_num) |>.mp hRadiusSwap)
  have hKEstimate2 := hK σ (by rw [h0, hkMax3]) (by rw [h1, hlMax2]) (by rw [h3, hmN])
  rw [h0, h1, h3] at hKEstimate2
  set Y := logDeriv2 D (u (σ 2) / u m) * sumLogDerivRatios D (u ∘ σ) / u l with hY
  set X := auxiliaryExpression D S.δ0 q0 (u ∘ σ) / u k + u k * auxiliaryExpression D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l ^ 2 - Y
    with hX
  have hXBound : (S.projectedUnitValuation X ^ 7 * c) ^ 7 < pairingGrowth D S.projectedUnitValuation S.δ0 u := by
    rw [← hΦ]
    refine lt_of_le_of_lt hKEstimate2 ?_
    have h2 : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr hRadiusNeZero4)
      (pow_lt_one₀ zero_le h2 (by norm_num))
  have hYBound : (S.projectedUnitValuation Y ^ 7 * c) ^ 7 < pairingGrowth D S.projectedUnitValuation S.δ0 u := by
    rw [← hΦ]
    have hPx : P = u (σ 2) * u m * u l * u k := by
      rw [← hPermProdEq σ, Fin.prod_univ_four]
      simp only [Function.comp_apply, h0, h1, h3]
      ring
    have hom := log_deriv_reindex_bound D S.projectedUnitValuation u hu (σ 2) m
    rw [hep, hna] at hom
    have hg := hAuxEstimate15 σ
    rw [combinedScale2, hep, hna] at hg
    have hb := square_step_reindex_bound S (o := logDeriv2 D (u (σ 2) / u m)) (g := sumLogDerivRatios D (u ∘ σ)) hPx
      (hu _) (hu _) (hu _) (hu _) he (hu a) hom hg (by rw [hlMax2, hna])
    refine lt_of_lt_of_le (pow_lt_pow_left₀ hb zero_le (by norm_num)) ?_
    rw [map_pow, ← pow_mul, ← hep]
    exact hRadiusSwap
  have hDataZ : quotK + u k / u l * quotL = X + Y := by
    rw [hX, hEq5, hLocalRadiusOrderZero, hSigmaPrimeComp]
    field_simp
    ring
  have hmono : ∀ x y : F, S.projectedUnitValuation x ≤ S.projectedUnitValuation y → (S.projectedUnitValuation x ^ 7 * c) ^ 7 ≤ (S.projectedUnitValuation y ^ 7 * c) ^ 7 :=
    fun x y h => pow_le_pow_left' (mul_le_mul' (pow_le_pow_left' h 7) le_rfl) 7
  have hSumBound : (S.projectedUnitValuation (quotK + u k / u l * quotL) ^ 7 * c) ^ 7 < pairingGrowth D S.projectedUnitValuation S.δ0 u := by
    rw [hDataZ]
    rcases le_max_iff.mp ((S.projectedUnitValuation).map_add X Y) with h | h
    · exact lt_of_le_of_lt (hmono _ _ h) hXBound
    · exact lt_of_le_of_lt (hmono _ _ h) hYBound
  have hlt : S.projectedUnitValuation (quotK + u k / u l * quotL) < S.projectedUnitValuation quotK := by
    by_contra hNotLt14
    rw [not_lt] at hNotLt14
    exact absurd (lt_of_le_of_lt (hmono _ _ hNotLt14) hSumBound) (by rw [hSeventhPowEq]; exact lt_irrefl _)
  have hAuxValueNeZero : quotK ≠ 0 := by
    intro h
    rw [h, map_zero, zero_pow (by norm_num), zero_mul, zero_pow (by norm_num)] at hSeventhPowEq
    exact hRadiusNeZero4 hSeventhPowEq.symm
  have hr1 : S.projectedUnitValuation (u k / u l) = 1 := by
    rw [map_div₀, hkMax3, hlMax2, div_self]
    rw [← hkMax3]
    exact (S.projectedUnitValuation).ne_zero_iff.mpr (hu k)
  have hValEq2 : S.projectedUnitValuation (u k / u l * quotL) = S.projectedUnitValuation quotK := by
    have e1 : u k / u l * quotL = (quotK + u k / u l * quotL) - quotK := by ring
    rw [e1, Valuation.map_sub_eq_of_lt_right _ hlt]
  have hAuxValsEq : S.projectedUnitValuation quotL = S.projectedUnitValuation quotK := by
    rw [← hValEq2, map_mul, hr1, one_mul]
  have hlMem4 : l ∈ I := by
    by_contra hl
    have := (hB _ quotL separates2).2 (by rw [hGammaPrimeNeZero]; exact hl)
    rw [nu2, hPermProdEq, Function.comp_apply, hGammaPrimeNeZero] at this
    have e2 : S.projectedUnitValuation (P ^ 2 * quotL ^ 7 / u l) = S.projectedUnitValuation quotL ^ 7 * c := by
      rw [← hΦ, map_div₀, map_div₀, hlMax2, hkMax3]
    rw [e2, hAuxValsEq, hSeventhPowEq] at this
    exact lt_irrefl _ this
  refine ⟨hlMem4, fun d => ?_⟩
  have hPermEstimate := ((hR σ quotK hAdmissibleValue (by rw [h0]; exact hk)).1 d)
  have order_sup_bounds_of_valuation := ((hR _ quotL separates2 (by rw [hGammaPrimeNeZero]; exact hlMem4)).1 d)
  rw [h0] at hPermEstimate
  rw [hGammaPrimeNeZero] at order_sup_bounds_of_valuation
  have hLocalValueEq : S.w d quotK = S.w d (-(u k / u l * quotL)) := by
    refine square_step_dim_bound2 S ?_ d
    rw [sub_neg_eq_add]
    exact hlt
  have hOtherValueNeZero : quotL ≠ 0 := by
    intro h
    rw [h, map_zero] at hAuxValsEq
    exact hAuxValueNeZero ((S.projectedUnitValuation).zero_iff.mp hAuxValsEq.symm)
  have hr0 : u k / u l ≠ 0 := div_ne_zero (hu k) (hu l)
  have hValueUnchanged : S.w d (P ^ 2 * quotK ^ 7 / u k) =
      S.w d (u k / u l) ^ 6 * S.w d (P ^ 2 * quotL ^ 7 / u l) := by
    have hSquareRewrite : S.w d (P ^ 2 * quotK ^ 7 / u k) = S.w d (P ^ 2 * (-(u k / u l * quotL)) ^ 7 / u k) := by
      rw [map_div₀, map_mul, map_pow (S.w d) quotK, hLocalValueEq, ← map_pow, ← map_mul, ← map_div₀]
    have hNegPow : P ^ 2 * (-(u k / u l * quotL)) ^ 7 / u k =
        -((u k / u l) ^ 6 * (P ^ 2 * quotL ^ 7 / u l)) := by
      field_simp
    rw [hSquareRewrite, hNegPow, Valuation.map_neg, map_mul, map_pow]
  have hQ : S.w d (P ^ 2 * quotL ^ 7 / u l) ≠ 0 :=
    (S.w d).ne_zero_iff.mpr (div_ne_zero (mul_ne_zero (pow_ne_zero _ hP0) (pow_ne_zero _ hOtherValueNeZero))
      (hu l))
  have hrd : S.w d (u k / u l) ≠ 0 := (S.w d).ne_zero_iff.mpr hr0
  rw [hValueUnchanged, order_mul_of_ne_zero2 (pow_ne_zero _ hrd) hQ, order_pow_of_ne_zero2 hrd, order_sup_bounds_of_valuation] at hPermEstimate
  push_cast at hPermEstimate
  linarith

theorem flat_triple_comparison {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : LocalSetup u S q0 q I) (hM : AdmissibleIndexChoice u S q0 I)
    (C : Choice u S q0 I)
    (hAuxEstimate15 : ∀ σ : Perm (Fin 4),
      S.projectedUnitValuation (sumLogDerivRatios D (u ∘ σ)) ^ 28 * S.projectedUnitValuation (∏ i, u i) ^ 4 < combinedScale2 D S.projectedUnitValuation u)
    {m : Fin 4} (hm : m ∈ I) (hmN : S.projectedUnitValuation (u m) < maxCoordValuation S.projectedUnitValuation u) : False := by
  have hs := hS.2.1
  have hu := hs.ne
  obtain ⟨hz, hB, -, -, -, -⟩ := hM
  obtain ⟨e, he, hep, a, hna⟩ := square_step_reindex_comparison S hs
  set σ := C.σ m with hσ
  have h0 : σ 0 = m := C.fix m
  have hE : IsAdmissibleAuxiliaryValue D S.projectedUnitValuation S.δ0 q0 (u ∘ σ) (C.E m) := C.hAdmissiblePerm m
  have hNuLeRadius := (hB σ (C.E m) hE).1 (by rw [h0]; exact hm)
  set P := ∏ i, u i with hPEq
  have hPermProdEq : ∀ τ : Perm (Fin 4), ∏ i, (u ∘ τ) i = P := fun τ => Equiv.prod_comp τ u
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have hRadiusSwap := derivative_pow_twenty_eight_bound D S.projectedUnitValuation S.δ0 u hz
  have hRadiusNeZero4 : pairingGrowth D S.projectedUnitValuation S.δ0 u ≠ 0 := by
    intro h0
    rw [h0, le_zero_iff, hep, ← map_pow, (S.projectedUnitValuation).zero_iff] at hRadiusSwap
    exact he (pow_eq_zero_iff (by norm_num) |>.mp hRadiusSwap)
  rcases hE with ⟨hNoControlledPerm, -⟩ | ⟨-, ⟨hMaxEq17, -⟩ | ⟨-, h2, h3, hValuationEq2⟩⟩
  · exact pair_bound_reindex D S.projectedUnitValuation u hz σ hNoControlledPerm
  · rw [Function.comp_apply, h0, maxValuation_comp_perm] at hMaxEq17
    exact absurd hMaxEq17 (ne_of_lt hmN)
  simp only [Function.comp_apply, maxValuation_comp_perm, h0] at h2 h3 hValuationEq2
  have hSigmaOneNeM : σ 1 ≠ m := fun h => absurd (σ.injective (h.trans h0.symm)) (by decide)
  have h1 : S.projectedUnitValuation (u (σ 1)) = maxCoordValuation S.projectedUnitValuation u := flat_index_strict_dim_bound hS m (σ 1) (Ne.symm hSigmaOneNeM) hmN
  set σ' : Perm (Fin 4) := σ * swap 0 2 with hσ'
  have hSigmaPrimeComp : u ∘ ⇑σ' = u ∘ σ ∘ swap 0 2 := by
    rw [hσ', Perm.coe_mul]
  have hGammaPrimeNeZero : σ' 0 = σ 2 := by
    rw [hσ', Perm.mul_apply, swap_apply_left]
  set E' := auxiliaryExpression D S.δ0 q0 (u ∘ ⇑σ') / u (σ 2) with hAdmissibleBound2
  have is' : IsAdmissibleAuxiliaryValue D S.projectedUnitValuation S.δ0 q0 (u ∘ ⇑σ') E' := Or.inr ⟨index_bound_reindex D S.projectedUnitValuation u hz σ',
    Or.inl ⟨by rw [Function.comp_apply, hGammaPrimeNeZero, maxValuation_comp_perm, h2], by rw [hAdmissibleBound2, Function.comp_apply, hGammaPrimeNeZero]⟩⟩
  have hNuPermLeTotalRadius : nu2 S.projectedUnitValuation (u ∘ ⇑σ') E' ≤ pairingGrowth D S.projectedUnitValuation S.δ0 u := by
    by_cases hI' : σ' 0 ∈ I
    · exact le_of_eq ((hB σ' E' is').1 hI')
    · exact le_of_lt ((hB σ' E' is').2 hI')
  rw [nu2, hPermProdEq, Function.comp_apply, hGammaPrimeNeZero] at hNuPermLeTotalRadius
  rw [nu2, hPermProdEq, Function.comp_apply, h0] at hNuLeRadius
  set c := S.projectedUnitValuation (P ^ 2 / u m) with hc
  have hΦ : ∀ x : F, S.projectedUnitValuation (P ^ 2 * x ^ 7 / u m) = S.projectedUnitValuation x ^ 7 * c := by
    intro x
    rw [hc, ← map_pow, ← map_mul]
    congr 1
    ring
  have hmono : ∀ x y : F, S.projectedUnitValuation x ≤ S.projectedUnitValuation y → (S.projectedUnitValuation x ^ 7 * c) ^ 7 ≤ (S.projectedUnitValuation y ^ 7 * c) ^ 7 :=
    fun x y h => pow_le_pow_left' (mul_le_mul' (pow_le_pow_left' h 7) le_rfl) 7
  have hu2 : u (σ 2) ≠ 0 := hu _
  have hum : u m ≠ 0 := hu m
  set T1 := u m / u (σ 2) * E' with hErrorEstimate7
  set scaledBlockConjugate := logDeriv2 D (u (σ 1) / u (σ 3)) * sumLogDerivRatios D (u ∘ σ) / u (σ 2) with hTermBound26
  have hEmEqSum : C.E m = T1 + scaledBlockConjugate := by
    have hCompSwapEq : (u ∘ ⇑σ) ∘ ⇑(swap (0 : Fin 4) 2) = u ∘ ⇑σ' := by
      rw [hσ', Perm.coe_mul]
      rfl
    rw [hValuationEq2, hErrorEstimate7, hTermBound26, hAdmissibleBound2, hCompSwapEq]
    field_simp
  have hr : S.projectedUnitValuation (u m / u (σ 2)) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr ((S.projectedUnitValuation).ne_zero_iff.mpr (hu _))), h2]
    exact hmN
  have hFirstTermLtTotalRadius : (S.projectedUnitValuation T1 ^ 7 * c) ^ 7 < pairingGrowth D S.projectedUnitValuation S.δ0 u := by
    rw [← hΦ]
    have e1 : P ^ 2 * T1 ^ 7 / u m = (u m / u (σ 2)) ^ 6 * (P ^ 2 * E' ^ 7 / u (σ 2)) := by
      rw [hErrorEstimate7]
      field_simp
    rw [e1, map_mul, mul_pow, map_pow, ← pow_mul]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl hNuPermLeTotalRadius) ?_
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr hRadiusNeZero4) (pow_lt_one₀ zero_le hr (by norm_num))
  have hSecondTermLtTotalRadius : (S.projectedUnitValuation scaledBlockConjugate ^ 7 * c) ^ 7 < pairingGrowth D S.projectedUnitValuation S.δ0 u := by
    rw [← hΦ]
    have hPx : P = u (σ 1) * u (σ 3) * u (σ 2) * u m := by
      rw [← hPermProdEq σ, Fin.prod_univ_four]
      simp only [Function.comp_apply, h0]
      ring
    have hom := log_deriv_reindex_bound D S.projectedUnitValuation u hu (σ 1) (σ 3)
    rw [hep, hna] at hom
    have hg := hAuxEstimate15 σ
    rw [combinedScale2, hep, hna] at hg
    have hb := square_step_reindex_bound S (o := logDeriv2 D (u (σ 1) / u (σ 3))) (g := sumLogDerivRatios D (u ∘ σ)) hPx
      (hu _) (hu _) (hu _) (hu _) he (hu a) hom hg (by rw [h2, hna])
    refine lt_of_lt_of_le (pow_lt_pow_left₀ hb zero_le (by norm_num)) ?_
    rw [map_pow, ← pow_mul, ← hep]
    exact hRadiusSwap
  have hSeventhBound2 : (S.projectedUnitValuation (C.E m) ^ 7 * c) ^ 7 < pairingGrowth D S.projectedUnitValuation S.δ0 u := by
    rw [hEmEqSum]
    rcases le_max_iff.mp ((S.projectedUnitValuation).map_add T1 scaledBlockConjugate) with h | h
    · exact lt_of_le_of_lt (hmono _ _ h) hFirstTermLtTotalRadius
    · exact lt_of_le_of_lt (hmono _ _ h) hSecondTermLtTotalRadius
  rw [hΦ] at hNuLeRadius
  rw [hNuLeRadius] at hSeventhBound2
  exact lt_irrefl _ hSeventhBound2

theorem flat_triple_reduction {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : LocalSetup u S q0 q I)
    (hI : I.Nonempty) (hM : AdmissibleIndexChoice u S q0 I) (C : Choice u S q0 I)
    (hg : S.projectedUnitValuation (sumLogDerivRatios D u) ^ 28 * S.projectedUnitValuation (∏ i, u i) ^ 4 < combinedScale2 D S.projectedUnitValuation u ∨ sumLogDerivRatios D u = 0) :
    False := by
  have hu := hS.2.1.ne
  have hAuxEstimate15 := flat_reindex_bound hS hg
  have le : ∀ j, S.projectedUnitValuation (u j) ≤ maxCoordValuation S.projectedUnitValuation u := fun j =>
    Finset.le_sup (f := fun k => S.projectedUnitValuation (u k)) (Finset.mem_univ j)
  by_cases hA : ∃ k ∈ I, S.projectedUnitValuation (u k) = maxCoordValuation S.projectedUnitValuation u
  · obtain ⟨maxIndex7, hMaxIndex, hACondition3⟩ := hA
    have allI : ∀ l, S.projectedUnitValuation (u l) = maxCoordValuation S.projectedUnitValuation u → l ∈ I := fun l hl => by
      by_cases h : maxIndex7 = l
      · exact h ▸ hMaxIndex
      · exact (flat_reindex_strict_bound hS hM hAuxEstimate15 hMaxIndex hACondition3 hl h).1
    obtain ⟨i, j, hi, hc⟩ := hS.2.2.2.2.2.2.1
    have hpos : 0 < S.projectedUnitValuation (u i) := zero_lt_iff.mpr ((S.projectedUnitValuation).ne_zero_iff.mpr (hu i))
    by_cases hji : j = i
    · apply hc 1
      rw [hji, div_self (hu i), map_one, sub_self, map_zero]
      exact zero_lt_one
    by_cases hj : S.projectedUnitValuation (u j) = maxCoordValuation S.projectedUnitValuation u
    · have hr := (flat_reindex_strict_bound hS hM hAuxEstimate15 (allI j hj) hj hi hji).2
      have h1 : S.projectedUnitValuation (u j / u i) = 1 := by
        rw [map_div₀, hj, ← hi, div_self hpos.ne']
      have hNonzero : u j / u i ≠ 0 := div_ne_zero (hu j) (hu i)
      have hl : ∀ d, size2 (S.w d (u j / u i)) ≤ 0 := fun d => by
        rw [S.size, h1]
        simp [size2]
        rfl
      obtain ⟨c, hc'⟩ := S.regular (u j / u i) fun d =>
        le_one_of_dim_nonpos_order_zero2 ((S.w d).ne_zero_iff.mpr hNonzero) (hl d) (hr d)
      exact hc c hc'
    · apply hc 0
      rw [map_zero, sub_zero, map_div₀, div_lt_one₀ hpos, hi]
      exact lt_of_le_of_ne (le j) hj
  · push Not at hA
    obtain ⟨m, hm⟩ := hI
    exact flat_triple_comparison hS hM C hAuxEstimate15 hm (lt_of_le_of_ne (le m) (hA m hm))

theorem dim_le_of_value_le {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : size2 a ≤ size2 b := by
  have hb : b ≠ 0 := fun e => ha (le_antisymm (e ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [size2, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem order_le_of_le_dim_ge {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) (hl : size2 b ≤ size2 a) : secondaryOrder b ≤ secondaryOrder a := by
  have hb : b ≠ 0 := fun e => ha (le_antisymm (e ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨_, h⟩
  · exact absurd h (not_lt.mpr hl)
  · exact neg_le_neg h

theorem order_mul13 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : secondaryOrder (a * b) = secondaryOrder a + secondaryOrder b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add, neg_add]

theorem finite_support_sum_comparison {ι : Type} (f g : ι → ℤ) (m : ℤ) (hf : {d | f d ≠ 0}.Finite)
    (hg : {d | g d ≠ 0}.Finite) (sf : ∑ᶠ d, f d = 0) (sg : ∑ᶠ d, g d = 0)
    (h : ∀ d, f d ≤ m * g d) (d : ι) : f d = m * g d := by
  set s : Finset ι := insert d (hf.toFinset ∪ hg.toFinset) with hs
  rw [finsum_eq_sum_of_support_subset f (s := s) (fun e he => by
    have : f e ≠ 0 := he
    simp [hs, this])] at sf
  rw [finsum_eq_sum_of_support_subset g (s := s) (fun e he => by
    have : g e ≠ 0 := he
    simp [hs, this])] at sg
  have hz : ∑ e ∈ s, (f e - m * g e) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sf, sg]
    simp
  have := (Finset.sum_eq_zero_iff_of_nonpos (fun e _ => sub_nonpos.mpr (h e))).mp hz d
    (Finset.mem_insert_self _ _)
  exact sub_eq_zero.mp this

theorem binary_step_order_sum {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (u : Fin 4 → F) (hu : ∀ k, u k ≠ 0) {i : Fin 4}
    (hi : S.projectedUnitValuation (u i) = maxCoordValuation S.projectedUnitValuation u) (d : S.Dir) : secondaryOrder (maxCoordValuation (S.w d) u) ≤ secondaryOrder (S.w d (u i)) := by
  refine order_le_of_le_dim_ge ((S.w d).ne_zero_iff.mpr (hu i))
    (Finset.le_sup (f := fun k => S.w d (u k)) (Finset.mem_univ i)) ?_
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.w d (u k))
  have hk' : maxCoordValuation (S.w d) u = S.w d (u k) := hk
  rw [hk', S.size, S.size, hi]
  exact dim_le_of_value_le (S.projectedUnitValuation.ne_zero_iff.mpr (hu k))
    (Finset.le_sup (f := fun k => S.projectedUnitValuation (u k)) (Finset.mem_univ k))

theorem flat_order_sum_comparison {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : LocalSetup u S q0 q I)
    {x : F} (_hx : x ≠ 0) (m : ℕ) (hm : 0 < m) :
    ∃ d, (m : ℤ) * secondaryOrder (maxCoordValuation (S.w d) u) < secondaryOrder (S.w d x) := by
  have hu : ∀ k, u k ≠ 0 := hS.2.1.ne
  obtain ⟨i, j, hi, hc⟩ := hS.2.2.2.2.2.2.1
  have hpos : 0 < S.projectedUnitValuation (u i) := zero_lt_iff.mpr (S.projectedUnitValuation.ne_zero_iff.mpr (hu i))
  have hji : S.projectedUnitValuation (u j) ≤ maxCoordValuation S.projectedUnitValuation u :=
    Finset.le_sup (f := fun k => S.projectedUnitValuation (u k)) (Finset.mem_univ j)
  have hle : S.projectedUnitValuation (u j / u i) ≤ 1 := by
    rw [map_div₀, div_le_one₀ hpos, hi]
    exact hji
  have hj : S.projectedUnitValuation (u j) = maxCoordValuation S.projectedUnitValuation u := by
    refine le_antisymm hji ?_
    have h0 := hc 0
    rw [map_zero, sub_zero, map_div₀, div_lt_one₀ hpos, not_lt, hi] at h0
    exact h0
  obtain ⟨d, hd⟩ := square_step_order_at_base S hle hc
  by_contra hNonzero
  simp only [not_exists, not_lt] at hNonzero
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have key : ∀ k, S.projectedUnitValuation (u k) = maxCoordValuation S.projectedUnitValuation u → secondaryOrder (S.w d x) = m * secondaryOrder (S.w d (u k)) := fun k hk =>
    finite_support_sum_comparison (fun e => secondaryOrder (S.w e x)) (fun e => secondaryOrder (S.w e (u k))) m (S.fin x)
      (S.fin (u k)) (S.sum x) (S.sum (u k))
      (fun e => (hNonzero e).trans (mul_le_mul_of_nonneg_left (binary_step_order_sum S u hu hk e) hm'.le)) d
  have hij : secondaryOrder (S.w d (u i)) = secondaryOrder (S.w d (u j)) :=
    mul_left_cancel₀ hm'.ne' ((key i hi).symm.trans (key j hj))
  have hmul := order_mul13 ((S.w d).ne_zero_iff.mpr (div_ne_zero (hu j) (hu i)))
    ((S.w d).ne_zero_iff.mpr (hu i))
  rw [← map_mul, div_mul_cancel₀ _ (hu i)] at hmul
  omega

theorem value_lt_of_dim_lt_nonzero {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : size2 a < size2 b) : a < b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [size2, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  refine WithZero.coe_lt_coe.mpr ?_
  show Multiplicative.toAdd x < Multiplicative.toAdd y
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem lt_of_dim_eq_order_gt {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : size2 a = size2 b)
    (h : secondaryOrder b < secondaryOrder a) : a < b :=
  lt_of_not_ge fun hba => (order_antitone_of_dim_eq2 hb ha hl.symm hba).not_gt h

theorem dim_lt_of_value_lt_order_eq {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ho : secondaryOrder a = secondaryOrder b)
    (h : a < b) : size2 a < size2 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.mp h
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at ho ⊢
  rcases Prod.Lex.lt_iff.mp hxy with h | ⟨_, h⟩
  · exact h
  · exact absurd ho (ne_of_lt h)

theorem binary_step_strict_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {x y : F} (h : S.projectedUnitValuation x < S.projectedUnitValuation y) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact absurd h (not_lt.mpr zero_le)
  by_cases hx : x = 0
  · rw [hx, map_zero]
    exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hy)
  refine value_lt_of_dim_lt_nonzero ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) ?_
  rw [S.size, S.size]
  exact dim_lt_of_value_lt_order_eq (S.projectedUnitValuation.ne_zero_iff.mpr hx) (S.projectedUnitValuation.ne_zero_iff.mpr hy)
    (by rw [S.real2, S.real2]) h

theorem order_pow9 {a : Γ} (ha : a ≠ 0) (n : ℕ) : secondaryOrder (a ^ n) = n * secondaryOrder a := by
  induction n with
  | zero =>
    have h := order_mul13 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
    rw [one_mul] at h
    simp only [pow_zero, CharP.cast_eq_zero, zero_mul]
    omega
  | succ n ih =>
    rw [pow_succ, order_mul13 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem seventh_pow_injective {a b : Γ} (h : a ^ 7 = b ^ 7) : a = b :=
  le_antisymm ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h.le)
    ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h.ge)

theorem eq_of_mul_eq_sq_of_le {x y e : Γ} (hx : x ≤ e) (hy : y ≤ e) (h : x * y = e ^ 2) :
    x = e := by
  by_contra hNonzero
  have hlt : x < e := lt_of_le_of_ne hx hNonzero
  rcases eq_or_ne y 0 with h0 | h0
  · rw [h0, mul_zero] at h
    have he : e = 0 := (pow_eq_zero_iff (by norm_num)).mp h.symm
    rw [he] at hx hNonzero
    exact hNonzero (le_antisymm hx zero_le)
  · have h1 := (mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr h0)).trans_le (mul_le_mul_right hy e)
    rw [h, sq] at h1
    exact lt_irrefl _ h1

theorem valuation_pair_product_bound3 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    {i j : Fin 4} (hij : i ≠ j) : w (∏ k, u k) ≤ w (u i) * w (u j) * maxCoordValuation w u ^ 2 := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) u hj, map_mul, map_mul, map_prod,
    ← mul_assoc]
  refine mul_le_mul_right ?_ _
  have hc : ((Finset.univ.erase i).erase j).card = 2 := by
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  rw [← hc]
  exact Finset.prod_le_pow_card _ _ _ fun k _ =>
    Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ k)

theorem exists_complementary_pair : ∀ k l : Fin 4, k ≠ l →
    ∃ a b, k ≠ a ∧ k ≠ b ∧ l ≠ a ∧ l ≠ b ∧ a ≠ b := by
  decide

theorem fin_four_exhaust_of_distinct {k l a b : Fin 4} (h1 : k ≠ l) (h2 : k ≠ a) (h3 : k ≠ b)
    (h4 : l ≠ a) (h5 : l ≠ b) (hPowBound44 : a ≠ b) :
    ∃ σ : Perm (Fin 4), σ 0 = k ∧ σ 1 = l ∧ σ 2 = a ∧ σ 3 = b := by
  have hinj : Function.Injective ![k, l, a, b] := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj), rfl, rfl, rfl, rfl⟩

theorem flat_pair_product_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {u : Fin 4 → F} (hz : ¬ HasSubmaximalPairing D w u)
    (ρ : Perm (Fin 4)) : ¬ LocalConfiguration D w (u ∘ ρ) := by
  intro h
  refine hz (permuted_pair_bound D w u ρ ⟨0, ?_⟩)
  have e : permutePairing 0 (u ∘ ρ) = u ∘ ρ := by
    funext x
    simp [permutePairing]
  rw [e]
  exact h.1

theorem pair_product_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (w : Valuation F Γ) {u : Fin 4 → F} (hs : NondegenerateSolution D u) :
    pairValuationSup D w u ≠ 0 := by
  obtain ⟨i, j, hij⟩ := hs.exists_nondegenerate_index
  have hN : maxCoordValuation w u ≠ 0 := by
    intro h
    have hle : w (u i) ≤ maxCoordValuation w u := Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ i)
    rw [h] at hle
    exact (w.ne_zero_iff.mpr (hs.ne i)) (le_antisymm hle zero_le)
  have hq : u i / u j ≠ 0 := div_ne_zero (hs.ne i) (hs.ne j)
  have ho : logDeriv2 D (u i / u j) ≠ 0 := div_ne_zero hij hq
  have hp : pp D w u i j ≠ 0 := by
    rw [pp]
    refine div_ne_zero ?_ (pow_ne_zero _ hN)
    exact w.ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero (hs.ne i) (hs.ne j)) (pow_ne_zero _ ho))
  have hle : pp D w u i j ≤ pairValuationSup D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  intro h
  rw [h] at hle
  exact hp (le_antisymm hle zero_le)

theorem flat_complementary_pair_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : LocalSetup u S q0 q I)
    (hM : AdmissibleIndexChoice u S q0 I) (C : Choice u S q0 I)
    (hg : ¬ S.projectedUnitValuation (sumLogDerivRatios D u) ^ 28 * S.projectedUnitValuation (∏ i, u i) ^ 4 < combinedScale2 D S.projectedUnitValuation u)
    (hsq : S.projectedUnitValuation (sumLogDerivRatios D u ^ 2 + ∑ k ∈ Finset.univ.filter (fun k => S.projectedUnitValuation (u k) = maxCoordValuation S.projectedUnitValuation u),
      u k * C.E k) ^ 14 * S.projectedUnitValuation (∏ i, u i) ^ 4 < combinedScale2 D S.projectedUnitValuation u)
    (d : S.Dir) (hd : 4 * secondaryOrder (maxCoordValuation (S.w d) u) < secondaryOrder (S.w d ((∏ i, u i) * sumLogDerivRatios D u ^ 7))) :
    ∀ k ∈ I, S.projectedUnitValuation (u k) = maxCoordValuation S.projectedUnitValuation u → secondaryOrder (S.w d (u k)) = secondaryOrder (maxCoordValuation (S.w d) u) := by
  intro k hk hkMax3
  by_contra hNonzero
  have hs : NondegenerateSolution D u := hS.2.1
  have hu : ∀ i, u i ≠ 0 := hs.ne
  obtain ⟨hz, hB, hR, hP, hK, hIndexJ⟩ := hM
  have hMaxNeZero4 : maxCoordValuation S.projectedUnitValuation u ≠ 0 := by rw [← hkMax3]; exact S.projectedUnitValuation.ne_zero_iff.mpr (hu k)
  have hMaxPos : 0 < maxCoordValuation S.projectedUnitValuation u := zero_lt_iff.mpr hMaxNeZero4
  have he0 : pairValuationSup D S.projectedUnitValuation u ≠ 0 := pair_product_valuation_bound S.projectedUnitValuation hs
  have hP0 : (∏ i, u i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have hTwoLtOne : S.projectedUnitValuation 2 < 1 := by
    have := S.small
    simpa using this
  have hRadiusSwap : pairingGrowth D S.projectedUnitValuation S.δ0 u = pairValuationSup D S.projectedUnitValuation u ^ 14 := by
    rw [pairingGrowth, dite_eq_right hz]
    exact congrArg (· ^ 14) (max_eq_left hIndexJ)
  have hConjugateNeZero2 : sumLogDerivRatios D u ≠ 0 := by
    intro h0
    apply hg
    rw [h0, map_zero, zero_pow (by norm_num), zero_mul, combinedScale2]
    exact zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ he0) (pow_ne_zero _ hMaxNeZero4))
  have hScaledMaxLeProdVal : pairValuationSup D S.projectedUnitValuation u * maxCoordValuation S.projectedUnitValuation u ^ 4 ≤ S.projectedUnitValuation ((∏ i, u i) * sumLogDerivRatios D u ^ 7) := by
    have h := not_lt.mp hg
    rw [combinedScale2] at h
    refine (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (4 : ℕ) ≠ 0)).mp ?_
    rw [map_mul, map_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
      mul_comm (S.projectedUnitValuation (∏ i, u i) ^ 4)]
    exact h
  have hProdValLeScaledMax : S.projectedUnitValuation ((∏ i, u i) * sumLogDerivRatios D u ^ 7) ≤ pairValuationSup D S.projectedUnitValuation u * maxCoordValuation S.projectedUnitValuation u ^ 4 := by
    by_contra hgt
    rw [not_le] at hgt
    have hMaxIndexSpec : ∀ k' ∈ Finset.univ.filter (fun k => S.projectedUnitValuation (u k) = maxCoordValuation S.projectedUnitValuation u),
        S.projectedUnitValuation (u k' * C.E k') < S.projectedUnitValuation (sumLogDerivRatios D u ^ 2) := by
      intro k' hk'
      rw [Finset.mem_filter] at hk'
      have hNuLeRadius : nu2 S.projectedUnitValuation (u ∘ C.σ k') (C.E k') ≤ pairingGrowth D S.projectedUnitValuation S.δ0 u := by
        by_cases h : C.σ k' 0 ∈ I
        · exact ((hB _ _ (C.hAdmissiblePerm k')).1 h).le
        · exact ((hB _ _ (C.hAdmissiblePerm k')).2 h).le
      simp only [nu2, Function.comp_apply, C.fix, Equiv.prod_comp] at hNuLeRadius
      rw [hRadiusSwap] at hNuLeRadius
      have hDataZ : S.projectedUnitValuation ((∏ i, u i) ^ 2 * C.E k' ^ 7 / u k') ≤ pairValuationSup D S.projectedUnitValuation u ^ 2 := by
        refine (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (7 : ℕ) ≠ 0)).mp ?_
        rw [← pow_mul]
        exact hNuLeRadius
      have e1 : (u k' * C.E k') ^ 7 * (∏ i, u i) ^ 2 =
          u k' ^ 8 * ((∏ i, u i) ^ 2 * C.E k' ^ 7 / u k') := by
        field_simp [hu k']
      have e2 : ((∏ i, u i) * sumLogDerivRatios D u ^ 7) ^ 2 = (sumLogDerivRatios D u ^ 2) ^ 7 * (∏ i, u i) ^ 2 := by ring
      have h1 : S.projectedUnitValuation ((u k' * C.E k') ^ 7 * (∏ i, u i) ^ 2) <
          S.projectedUnitValuation ((sumLogDerivRatios D u ^ 2) ^ 7 * (∏ i, u i) ^ 2) := by
        rw [e1, ← e2, map_mul, map_pow S.projectedUnitValuation (u k') 8, map_pow S.projectedUnitValuation _ 2, hk'.2]
        calc maxCoordValuation S.projectedUnitValuation u ^ 8 * S.projectedUnitValuation ((∏ i, u i) ^ 2 * C.E k' ^ 7 / u k')
            ≤ maxCoordValuation S.projectedUnitValuation u ^ 8 * pairValuationSup D S.projectedUnitValuation u ^ 2 := mul_le_mul_right hDataZ _
          _ = (pairValuationSup D S.projectedUnitValuation u * maxCoordValuation S.projectedUnitValuation u ^ 4) ^ 2 := by
            rw [mul_pow, ← pow_mul]
            exact mul_comm _ _
          _ < _ := pow_lt_pow_left₀ hgt zero_le (by norm_num)
      rw [map_mul, map_mul] at h1
      have h2 := lt_of_mul_lt_mul_right' h1
      rw [map_pow S.projectedUnitValuation (u k' * C.E k') 7, map_pow S.projectedUnitValuation (sumLogDerivRatios D u ^ 2) 7] at h2
      exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h2
    have hsum := S.projectedUnitValuation.map_sum_lt (S.projectedUnitValuation.ne_zero_iff.mpr (pow_ne_zero 2 hConjugateNeZero2)) hMaxIndexSpec
    have hSumValEq := S.projectedUnitValuation.map_add_eq_of_lt_left hsum
    rw [hSumValEq, map_pow S.projectedUnitValuation (sumLogDerivRatios D u) 2, ← pow_mul] at hsq
    exact hg hsq
  have hom : ∀ i j, S.projectedUnitValuation (logDeriv2 D (u i / u j)) ≤ S.projectedUnitValuation (sumLogDerivRatios D u) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [div_self (hu i)]
      simp [logDeriv2]
    by_contra hlt
    rw [not_le] at hlt
    have hpp : pp D S.projectedUnitValuation u i j ≤ pairValuationSup D S.projectedUnitValuation u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.projectedUnitValuation u c.1 c.2) (Finset.mem_univ (i, j))
    rw [pp, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 hMaxNeZero4))] at hpp
    have hPairBound := valuation_pair_product_bound3 S.projectedUnitValuation u hij
    have hc : S.projectedUnitValuation (u i) * S.projectedUnitValuation (u j) * maxCoordValuation S.projectedUnitValuation u ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (S.projectedUnitValuation.ne_zero_iff.mpr (hu i)) (S.projectedUnitValuation.ne_zero_iff.mpr (hu j)))
        (pow_ne_zero 2 hMaxNeZero4)
    have key : S.projectedUnitValuation (u i) * S.projectedUnitValuation (u j) * maxCoordValuation S.projectedUnitValuation u ^ 2 * S.projectedUnitValuation (logDeriv2 D (u i / u j)) ^ 7 <
        S.projectedUnitValuation (u i) * S.projectedUnitValuation (u j) * maxCoordValuation S.projectedUnitValuation u ^ 2 * S.projectedUnitValuation (logDeriv2 D (u i / u j)) ^ 7 := by
      calc _ = S.projectedUnitValuation (u i * u j * logDeriv2 D (u i / u j) ^ 7) * maxCoordValuation S.projectedUnitValuation u ^ 2 := by
              rw [map_mul, map_mul, map_pow]
              ac_rfl
        _ ≤ pairValuationSup D S.projectedUnitValuation u * maxCoordValuation S.projectedUnitValuation u ^ 2 * maxCoordValuation S.projectedUnitValuation u ^ 2 := mul_le_mul_left hpp _
        _ = pairValuationSup D S.projectedUnitValuation u * maxCoordValuation S.projectedUnitValuation u ^ 4 := by
              rw [mul_assoc, ← pow_add]
        _ ≤ S.projectedUnitValuation ((∏ i, u i) * sumLogDerivRatios D u ^ 7) := hScaledMaxLeProdVal
        _ = S.projectedUnitValuation (∏ i, u i) * S.projectedUnitValuation (sumLogDerivRatios D u) ^ 7 := by rw [map_mul, map_pow]
        _ ≤ S.projectedUnitValuation (u i) * S.projectedUnitValuation (u j) * maxCoordValuation S.projectedUnitValuation u ^ 2 * S.projectedUnitValuation (sumLogDerivRatios D u) ^ 7 :=
              mul_le_mul_left hPairBound _
        _ < _ := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt zero_le (by norm_num))
              (zero_lt_iff.mpr hc)
    exact lt_irrefl _ key
  obtain ⟨l, hIndexSpec, hLowerBound⟩ := square_step_order_comparison S u hu d
  have hlt : secondaryOrder (S.w d (u l)) < secondaryOrder (S.w d (u k)) := by
    rw [← hIndexSpec]
    exact lt_of_le_of_ne (binary_step_order_sum S u hu hkMax3 d) (Ne.symm hNonzero)
  have hklNe3 : k ≠ l := by
    rintro rfl
    exact lt_irrefl _ hlt
  obtain ⟨a, b, hka, hkb, hla, hlb, hab, hRemainingPairSpec⟩ : ∃ a b, k ≠ a ∧ k ≠ b ∧ l ≠ a ∧ l ≠ b ∧
      a ≠ b ∧ S.projectedUnitValuation (u b) = maxCoordValuation S.projectedUnitValuation u := by
    obtain ⟨a', b', h1, h2, h3, h4, h5⟩ := exists_complementary_pair k l hklNe3
    by_cases h : S.projectedUnitValuation (u a') = maxCoordValuation S.projectedUnitValuation u
    · exact ⟨b', a', h2, h1, h4, h3, Ne.symm h5, h⟩
    · exact ⟨a', b', h1, h2, h3, h4, h5, flat_index_strict_dim_bound hS a' b' h5
        (lt_of_le_of_ne (Finset.le_sup (f := fun k => S.projectedUnitValuation (u k)) (Finset.mem_univ a')) h)⟩
  obtain ⟨σ, h0, h1, h2, h3⟩ := fin_four_exhaust_of_distinct hklNe3 hka hkb hla hlb hab
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), τ = σ * swap (0 : Fin 4) 1 := ⟨_, rfl⟩
  have hFirstPairEq2 : τ 0 = l := by rw [hτ, Perm.mul_apply, swap_apply_left, h1]
  have hA : IsAdmissibleAuxiliaryValue D S.projectedUnitValuation S.δ0 q0 (u ∘ σ) (auxiliaryExpression D S.δ0 q0 (u ∘ σ) / u k) := by
    refine Or.inr ⟨fun i => flat_pair_product_comparison hz (σ * swap 1 i.succ), Or.inl ⟨?_, ?_⟩⟩
    · rw [Function.comp_apply, h0, maxValuation_comp_perm]
      exact hkMax3
    · rw [Function.comp_apply, h0]
  have hB' : IsAdmissibleAuxiliaryValue D S.projectedUnitValuation S.δ0 q0 (u ∘ ⇑τ)
      (auxiliaryExpression D S.δ0 q0 (u ∘ ⇑τ) / u l) := by
    refine Or.inr ⟨fun i => flat_pair_product_comparison hz (τ * swap 1 i.succ),
      Or.inl ⟨?_, ?_⟩⟩
    · rw [Function.comp_apply, hFirstPairEq2, maxValuation_comp_perm]
      exact hLowerBound.symm
    · rw [Function.comp_apply, hFirstPairEq2]
  have hNuSigmaBound := (hB σ _ hA).1 (by rw [h0]; exact hk)
  simp only [nu2, Function.comp_apply, h0, Equiv.prod_comp] at hNuSigmaBound
  rw [hRadiusSwap] at hNuSigmaBound
  have hHeightQuotientValEq : S.projectedUnitValuation ((∏ i, u i) ^ 2 * (auxiliaryExpression D S.δ0 q0 (u ∘ σ) / u k) ^ 7 / u k) =
      pairValuationSup D S.projectedUnitValuation u ^ 2 := by
    refine seventh_pow_injective ?_
    rw [hNuSigmaBound, ← pow_mul]
  have hOrderKZero : secondaryOrder (S.w d ((∏ i, u i) ^ 2 * (auxiliaryExpression D S.δ0 q0 (u ∘ σ) / u k) ^ 7 / u k)) = 0 := by
    have := (hR σ _ hA (by rw [h0]; exact hk)).1 d
    simpa only [h0] using this
  have hNuTauLe : nu2 S.projectedUnitValuation (u ∘ ⇑τ) (auxiliaryExpression D S.δ0 q0 (u ∘ ⇑τ) / u l) ≤
      pairingGrowth D S.projectedUnitValuation S.δ0 u := by
    by_cases h : τ 0 ∈ I
    · exact ((hB _ _ hB').1 h).le
    · exact ((hB _ _ hB').2 h).le
  simp only [nu2, Function.comp_apply, hFirstPairEq2, Equiv.prod_comp] at hNuTauLe
  rw [hRadiusSwap] at hNuTauLe
  have hZ2 : S.projectedUnitValuation ((∏ i, u i) ^ 2 * (auxiliaryExpression D S.δ0 q0 (u ∘ ⇑τ) / u l) ^ 7 / u l) ≤
      pairValuationSup D S.projectedUnitValuation u ^ 2 := by
    refine (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (7 : ℕ) ≠ 0)).mp ?_
    rw [← pow_mul]
    exact hNuTauLe
  have hBaseValLEq : S.projectedUnitValuation ((∏ i, u i) ^ 2 * (auxiliaryExpression D S.δ0 q0 (u ∘ ⇑τ) / u l) ^ 7 / u l) =
      pairValuationSup D S.projectedUnitValuation u ^ 2 → l ∈ I := by
    intro heq
    by_contra hlMem4
    have := (hB _ _ hB').2 (by rw [hFirstPairEq2]; exact hlMem4)
    simp only [nu2, Function.comp_apply, hFirstPairEq2, Equiv.prod_comp] at this
    rw [heq, hRadiusSwap, ← pow_mul] at this
    exact lt_irrefl _ this
  have hOrderLZero2 : l ∈ I →
      secondaryOrder (S.w d ((∏ i, u i) ^ 2 * (auxiliaryExpression D S.δ0 q0 (u ∘ ⇑τ) / u l) ^ 7 / u l)) = 0 := by
    intro hlMem4
    have := (hR _ _ hB' (by rw [hFirstPairEq2]; exact hlMem4)).1 d
    simpa only [hFirstPairEq2] using this
  have hKEstimate2 := hK σ (by rw [h0]; exact hkMax3) (by rw [h1]; exact hLowerBound.symm) (by rw [h3]; exact hRemainingPairSpec)
  have eB : auxiliaryExpression D S.δ0 q0 (u ∘ ⇑σ ∘ ⇑(swap (0 : Fin 4) 1)) =
      auxiliaryExpression D S.δ0 q0 (u ∘ ⇑τ) := by rw [hτ]; rfl
  rw [h0, h1, h2, h3, hRadiusSwap, eB] at hKEstimate2
  have hQuot2 := hu k
  have hul := hu l
  have hua := hu a
  have hub := hu b
  set P := ∏ i, u i with hPEq
  set f1 := auxiliaryExpression D S.δ0 q0 (u ∘ σ) with hf1
  set f2 := auxiliaryExpression D S.δ0 q0 (u ∘ ⇑τ) with hf2
  set γ := sumLogDerivRatios D u with hGammaDef2
  set permutedConjugate := sumLogDerivRatios D (u ∘ σ) with hPiecewiseDef
  set O := logDeriv2 D (u a / u b) with hODef
  have hCombinedValLe : S.projectedUnitValuation (P ^ 2 * (f1 / u k + u k * f2 / u l ^ 2 - O * permutedConjugate / u l) ^ 7 / u k) ≤
      S.projectedUnitValuation 2 ^ 7 * pairValuationSup D S.projectedUnitValuation u ^ 2 := by
    refine (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (7 : ℕ) ≠ 0)).mp ?_
    rw [mul_pow, ← pow_mul, ← pow_mul]
    exact hKEstimate2
  have hCombinedValLt : S.projectedUnitValuation (P ^ 2 * (f1 / u k + u k * f2 / u l ^ 2 - O * permutedConjugate / u l) ^ 7 / u k) <
      S.projectedUnitValuation (P ^ 2 * (f1 / u k) ^ 7 / u k) := by
    rw [hHeightQuotientValEq]
    exact hCombinedValLe.trans_lt (mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero 2 he0))
      (pow_lt_one₀ zero_le hTwoLtOne (by norm_num)))
  simp only [mul_div_right_comm _ _ (u k)] at hCombinedValLt
  rw [map_mul, map_mul] at hCombinedValLt
  have hX := lt_of_mul_lt_mul_left' hCombinedValLt
  rw [map_pow S.projectedUnitValuation _ 7, map_pow S.projectedUnitValuation _ 7] at hX
  replace hX := (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hX
  have hErrorBound24 : S.projectedUnitValuation (u l * (f1 / u k + u k * f2 / u l ^ 2 - O * permutedConjugate / u l)) <
      S.projectedUnitValuation (u l * (f1 / u k)) := by
    rw [map_mul, map_mul]
    exact mul_lt_mul_of_pos_left hX (zero_lt_iff.mpr (S.projectedUnitValuation.ne_zero_iff.mpr hul))
  have hOrderYNonnegOfEq := binary_step_strict_comparison S d hErrorBound24
  have eT : u l * (f1 / u k) = u l * (f1 / u k + u k * f2 / u l ^ 2 - O * permutedConjugate / u l) +
      -(u k * (f2 / u l)) + O * permutedConjugate := by
    field_simp
    ring
  have hBlockSumEq : logDeriv2 D (u k) + logDeriv2 D (u l) + logDeriv2 D (u a) + logDeriv2 D (u b) =
      logDeriv2 D (u 0) + logDeriv2 D (u 1) + logDeriv2 D (u 2) + logDeriv2 D (u 3) := by
    have := Equiv.sum_comp σ (fun i => logDeriv2 D (u i))
    rw [Fin.sum_univ_four, Fin.sum_univ_four, h0, h1, h2, h3] at this
    exact this
  have hγs : permutedConjugate - γ = 2 * (logDeriv2 D (u k / u 0) + logDeriv2 D (u a / u 2)) := by
    rw [hPiecewiseDef, hGammaDef2]
    simp only [sumLogDerivRatios, Function.comp_apply, h0, h1, h2, h3]
    rw [log_deriv_mul5 D hQuot2 hul, log_deriv_mul5 D hua hub,
      log_deriv_mul5 D (hu 0) (hu 1), log_deriv_mul5 D (hu 2) (hu 3),
      log_deriv_mul5 D hQuot2 (hu 0), log_deriv_mul5 D hua (hu 2)]
    linear_combination (-1 : F) * hBlockSumEq
  have hGammaPrimeValEq : S.w d permutedConjugate = S.w d γ := by
    have hGammaPrimeNeZero : S.projectedUnitValuation (permutedConjugate - γ) < S.projectedUnitValuation γ := by
      rw [hγs, map_mul]
      calc S.projectedUnitValuation 2 * S.projectedUnitValuation (logDeriv2 D (u k / u 0) + logDeriv2 D (u a / u 2)) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation γ :=
            mul_le_mul_right (S.projectedUnitValuation.map_add_le (hom k 0) (hom a 2)) _
        _ < S.projectedUnitValuation γ := mul_lt_of_lt_one_left (zero_lt_iff.mpr (S.projectedUnitValuation.ne_zero_iff.mpr hConjugateNeZero2)) hTwoLtOne
    exact (S.w d).map_eq_of_sub_lt (binary_step_strict_comparison S d hGammaPrimeNeZero)
  have hPExpand : P = u k * u l * u a * u b := by
    rw [hPEq, ← Equiv.prod_comp σ u, Fin.prod_univ_four, h0, h1, h2, h3]
  have hFirstTermFactor : (u l * (f1 / u k)) ^ 7 * (P ^ 2 / (u k * u l ^ 7)) =
      P ^ 2 * (f1 / u k) ^ 7 / u k := by
    field_simp
  have hSecondTermFactor : (u k * (f2 / u l)) ^ 7 * (P ^ 2 / (u k * u l ^ 7)) =
      (u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l) := by
    field_simp
  have hGammaTermFactor : (O * γ) ^ 7 * (P ^ 2 / (u k * u l ^ 7)) =
      u a * u b * O ^ 7 / u l ^ 2 * (P * γ ^ 7 / u l ^ 4) := by
    rw [hPExpand]
    field_simp
  have hZne : P ^ 2 * (f1 / u k) ^ 7 / u k ≠ 0 := by
    intro hGammaPrimeNeZero
    rw [hGammaPrimeNeZero, map_zero] at hHeightQuotientValEq
    exact pow_ne_zero 2 he0 hHeightQuotientValEq.symm
  have hGammaQuotientLe : S.projectedUnitValuation (P * γ ^ 7 / u l ^ 4) ≤ pairValuationSup D S.projectedUnitValuation u := by
    rw [map_div₀, map_pow, ← hLowerBound, div_le_iff₀ (pow_pos hMaxPos 4)]
    exact hProdValLeScaledMax
  have hBasePairValEq : S.projectedUnitValuation (u a * u b * O ^ 7 / u l ^ 2) = pp D S.projectedUnitValuation u a b := by
    rw [pp, hLowerBound, map_div₀, map_pow S.projectedUnitValuation (u l) 2]
  have hDirPairValEq : S.w d (u a * u b * O ^ 7 / u l ^ 2) = pp D (S.w d) u a b := by
    rw [pp, hIndexSpec, map_div₀, map_pow (S.w d) (u l) 2]
  have hPairLe : pp D S.projectedUnitValuation u a b ≤ pairValuationSup D S.projectedUnitValuation u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.projectedUnitValuation u c.1 c.2) (Finset.mem_univ (a, b))
  have hPairGammaValLeSq : S.projectedUnitValuation (u a * u b * O ^ 7 / u l ^ 2 * (P * γ ^ 7 / u l ^ 4)) ≤ pairValuationSup D S.projectedUnitValuation u ^ 2 := by
    rw [map_mul, hBasePairValEq, sq]
    exact mul_le_mul' hPairLe hGammaQuotientLe
  have hQ : S.w d (u a * u b * O ^ 7 / u l ^ 2 * (P * γ ^ 7 / u l ^ 4)) <
      S.w d (P ^ 2 * (f1 / u k) ^ 7 / u k) := by
    rcases lt_or_eq_of_le hPairGammaValLeSq with hlt' | heq
    · rw [← hHeightQuotientValEq] at hlt'
      exact binary_step_strict_comparison S d hlt'
    · have hPairGammaNeZero : u a * u b * O ^ 7 / u l ^ 2 * (P * γ ^ 7 / u l ^ 4) ≠ 0 := by
        intro hGammaPrimeNeZero
        rw [hGammaPrimeNeZero, map_zero] at heq
        exact pow_ne_zero 2 he0 heq.symm
      obtain ⟨hLeftNeZero2, hRightNeZero2⟩ := mul_ne_zero_iff.mp hPairGammaNeZero
      have hPPEq : pp D S.projectedUnitValuation u a b = pairValuationSup D S.projectedUnitValuation u := by
        rw [map_mul, hBasePairValEq] at heq
        exact eq_of_mul_eq_sq_of_le hPairLe hGammaQuotientLe heq
      have hpd := hP a b hPPEq d
      have hProdGammaPowNeZero : P * γ ^ 7 ≠ 0 := mul_ne_zero hP0 (pow_ne_zero 7 hConjugateNeZero2)
      have hGammaQuotientOrder : secondaryOrder (S.w d (P * γ ^ 7 / u l ^ 4)) =
          secondaryOrder (S.w d (P * γ ^ 7)) - 4 * secondaryOrder (S.w d (u l)) := by
        rw [map_div₀, valuation_order_div7 ((S.w d).ne_zero_iff.mpr hProdGammaPowNeZero)
          ((S.w d).ne_zero_iff.mpr (pow_ne_zero 4 hul)), map_pow,
          order_pow9 ((S.w d).ne_zero_iff.mpr hul)]
        omega
      have hProductOrderPos : 0 < secondaryOrder (S.w d (u a * u b * O ^ 7 / u l ^ 2 * (P * γ ^ 7 / u l ^ 4))) := by
        rw [map_mul, order_mul13 ((S.w d).ne_zero_iff.mpr hLeftNeZero2)
          ((S.w d).ne_zero_iff.mpr hRightNeZero2), hDirPairValEq, hGammaQuotientOrder]
        rw [hIndexSpec] at hd
        omega
      refine lt_of_dim_eq_order_gt ((S.w d).ne_zero_iff.mpr hPairGammaNeZero)
        ((S.w d).ne_zero_iff.mpr hZne) ?_ (by rw [hOrderKZero]; exact hProductOrderPos)
      rw [S.size, S.size, heq, hHeightQuotientValEq]
  have hProductEstimate9 : S.w d (O * permutedConjugate) < S.w d (u l * (f1 / u k)) := by
    have h7 : S.w d (O * permutedConjugate) ^ 7 * S.w d (P ^ 2 / (u k * u l ^ 7)) <
        S.w d (u l * (f1 / u k)) ^ 7 * S.w d (P ^ 2 / (u k * u l ^ 7)) := by
      have hValueUnchanged : S.w d (O * permutedConjugate) = S.w d (O * γ) := by rw [map_mul, map_mul, hGammaPrimeValEq]
      rw [hValueUnchanged, ← map_pow, ← map_pow, ← map_mul, ← map_mul, hGammaTermFactor, hFirstTermFactor]
      exact hQ
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp (lt_of_mul_lt_mul_right' h7)
  have hTermBound26 : S.w d (u l * (f1 / u k)) ≤ S.w d (u k * (f2 / u l)) := by
    by_contra hc
    rw [not_le] at hc
    have h3 := (S.w d).map_add_lt ((S.w d).map_add_lt hOrderYNonnegOfEq
      (by rw [Valuation.map_neg]; exact hc)) hProductEstimate9
    rw [← eT] at h3
    exact lt_irrefl _ h3
  have hFirstValLeScaledSecond : S.w d (P ^ 2 * (f1 / u k) ^ 7 / u k) ≤
      S.w d ((u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l)) := by
    rw [← hFirstTermFactor, ← hSecondTermFactor, map_mul, map_mul, map_pow, map_pow]
    exact mul_le_mul_left (pow_le_pow_left₀ zero_le hTermBound26 7) _
  have hScaledSecondValEq : S.projectedUnitValuation ((u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l)) =
      S.projectedUnitValuation (P ^ 2 * (f2 / u l) ^ 7 / u l) := by
    rw [map_mul, map_pow S.projectedUnitValuation (u k / u l) 6, map_div₀ S.projectedUnitValuation (u k) (u l), hkMax3, ← hLowerBound,
      div_self hMaxNeZero4, one_pow, one_mul]
  have hScaledProductLe : S.projectedUnitValuation ((u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l)) ≤ pairValuationSup D S.projectedUnitValuation u ^ 2 := by
    rw [hScaledSecondValEq]
    exact hZ2
  rcases lt_or_eq_of_le hScaledProductLe with hlt' | heq
  · rw [← hHeightQuotientValEq] at hlt'
    exact absurd hFirstValLeScaledSecond (not_le.mpr (binary_step_strict_comparison S d hlt'))
  · have hSecondValEqSq : S.projectedUnitValuation (P ^ 2 * (f2 / u l) ^ 7 / u l) = pairValuationSup D S.projectedUnitValuation u ^ 2 := by
      rw [← hScaledSecondValEq]
      exact heq
    have hlMem4 := hBaseValLEq hSecondValEqSq
    have hProductQuotNeZero : P ^ 2 * (f2 / u l) ^ 7 / u l ≠ 0 := by
      intro hGammaPrimeNeZero
      rw [hGammaPrimeNeZero, map_zero] at hSecondValEqSq
      exact pow_ne_zero 2 he0 hSecondValEqSq.symm
    have hRatioNeZero : u k / u l ≠ 0 := div_ne_zero hQuot2 hul
    have hScaledSecondNeZero : (u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 6 hRatioNeZero) hProductQuotNeZero
    have hScaledOrderPos : 0 < secondaryOrder (S.w d ((u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l))) := by
      rw [map_mul, order_mul13 ((S.w d).ne_zero_iff.mpr (pow_ne_zero 6 hRatioNeZero))
        ((S.w d).ne_zero_iff.mpr hProductQuotNeZero), hOrderLZero2 hlMem4, map_pow,
        order_pow9 ((S.w d).ne_zero_iff.mpr hRatioNeZero), map_div₀,
        valuation_order_div7 ((S.w d).ne_zero_iff.mpr hQuot2) ((S.w d).ne_zero_iff.mpr hul)]
      omega
    exact absurd hFirstValLeScaledSecond (not_le.mpr (lt_of_dim_eq_order_gt ((S.w d).ne_zero_iff.mpr hScaledSecondNeZero)
      ((S.w d).ne_zero_iff.mpr hZne) (by rw [S.size, S.size, heq, hHeightQuotientValEq])
      (by rw [hOrderKZero]; exact hScaledOrderPos)))

theorem lt_iff_dim_lt_or_order_gt2 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a < b ↔ size2 a < size2 b ∨ (size2 a = size2 b ∧ secondaryOrder b < secondaryOrder a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, WithZero.coe_lt_coe,
    neg_lt_neg_iff]
  exact Prod.Lex.lt_iff

theorem eq_of_dim_and_order_eq3 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : size2 a = size2 b)
    (ho : secondaryOrder a = secondaryOrder b) : a = b := by
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · rcases (lt_iff_dim_lt_or_order_gt2 ha hb).mp h with h | h
    · exact absurd hl (ne_of_lt h)
    · omega
  · rcases (lt_iff_dim_lt_or_order_gt2 hb ha).mp h with h | h
    · exact absurd hl.symm (ne_of_lt h)
    · omega

theorem dim_mul_of_ne_zero3 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : size2 (a * b) = size2 a + size2 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [size2, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem one_dim_and_order : size2 (1 : Γ) = 0 ∧ secondaryOrder (1 : Γ) = 0 := by
  have e : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [e]
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_one]
  exact ⟨rfl, by simp [ofLex_zero]⟩

theorem dim_div_of_ne_zero2 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : size2 (a / b) = size2 a - size2 b := by
  have h := dim_mul_of_ne_zero3 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith

theorem dim_pow_of_ne_zero5 {a : Γ} (ha : a ≠ 0) (n : ℕ) : size2 (a ^ n) = n * size2 a := by
  induction n with
  | zero => simp [one_dim_and_order.1]
  | succ n ih =>
    rw [pow_succ, dim_mul_of_ne_zero3 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem valuation_order_pow_nonzero {a : Γ} (ha : a ≠ 0) (n : ℕ) : secondaryOrder (a ^ n) = n * secondaryOrder a := by
  induction n with
  | zero => simp [one_dim_and_order.2]
  | succ n ih =>
    rw [pow_succ, order_mul13 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

def orderScale2 (m : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), -m)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem order_scale_spec (m : ℤ) :
    orderScale2 m ≠ 0 ∧ size2 (orderScale2 m) = 0 ∧ secondaryOrder (orderScale2 m) = m := by
  refine ⟨WithZero.coe_ne_zero, ?_, ?_⟩ <;>
    simp [orderScale2, size2, secondaryOrder]

theorem order_scale_strict_anti {m m' : ℤ} (h : m < m') : orderScale2 m' < orderScale2 m := by
  obtain ⟨a0, a1, a2⟩ := order_scale_spec m
  obtain ⟨hSwapZeroEq, valuation_second_log_deriv_diff_eq_one, hSwapFix⟩ := order_scale_spec m'
  exact (lt_iff_dim_lt_or_order_gt2 hSwapZeroEq a0).mpr (Or.inr ⟨by rw [a1, valuation_second_log_deriv_diff_eq_one], by rw [a2, hSwapFix]; exact h⟩)

theorem order_scale_zero : orderScale2 0 = 1 := by
  obtain ⟨a0, a1, a2⟩ := order_scale_spec 0
  exact eq_of_dim_and_order_eq3 a0 one_ne_zero (by rw [a1, one_dim_and_order.1])
    (by rw [a2, one_dim_and_order.2])

theorem order_scale_pow (m : ℤ) (n : ℕ) :
    orderScale2 m ^ n = orderScale2 (n * m) := by
  obtain ⟨a0, a1, a2⟩ := order_scale_spec m
  obtain ⟨hSwapZeroEq, valuation_second_log_deriv_diff_eq_one, hSwapFix⟩ := order_scale_spec (n * m)
  exact eq_of_dim_and_order_eq3 (pow_ne_zero _ a0) hSwapZeroEq
    (by rw [dim_pow_of_ne_zero5 a0, a1, valuation_second_log_deriv_diff_eq_one, mul_zero])
    (by rw [valuation_order_pow_nonzero a0, a2, hSwapFix])

theorem le_order_scale_of_dim_zero {a : Γ} (ha : a ≠ 0) (hl : size2 a = 0) {m : ℤ} (ho : m ≤ secondaryOrder a) :
    a ≤ orderScale2 m := by
  obtain ⟨hSwapZeroEq, valuation_second_log_deriv_diff_eq_one, hSwapFix⟩ := order_scale_spec m
  rcases ho.lt_or_eq with h | h
  · exact le_of_lt ((lt_iff_dim_lt_or_order_gt2 ha hSwapZeroEq).mpr (Or.inr ⟨by rw [hl, valuation_second_log_deriv_diff_eq_one], by rw [hSwapFix]; exact h⟩))
  · exact le_of_eq (eq_of_dim_and_order_eq3 ha hSwapZeroEq (by rw [hl, valuation_second_log_deriv_diff_eq_one]) (by rw [hSwapFix, h]))

def ZeroOrNegDim (a : Γ) : Prop := a = 0 ∨ size2 a < 0

theorem ZeroOrNegDim.lt_order_scale {a : Γ} (h : ZeroOrNegDim a) (m : ℤ) :
    a < orderScale2 m := by
  obtain ⟨hSwapZeroEq, valuation_second_log_deriv_diff_eq_one, -⟩ := order_scale_spec m
  rcases h with h | h
  · rw [h]
    exact zero_lt_iff.mpr hSwapZeroEq
  · by_cases ha : a = 0
    · rw [ha]
      exact zero_lt_iff.mpr hSwapZeroEq
    · exact (lt_iff_dim_lt_or_order_gt2 ha hSwapZeroEq).mpr (Or.inl (by rw [valuation_second_log_deriv_diff_eq_one]; exact h))

theorem ZeroOrNegDim.of_le4 {a b : Γ} (h : ZeroOrNegDim b) (hab : a ≤ b) :
    ZeroOrNegDim a := by
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  rcases h with h | h
  · exact absurd (le_antisymm (h ▸ hab) zero_le) ha
  · exact lt_of_le_of_lt (dim_le_of_value_le ha hab) h

theorem ZeroOrNegDim.max2 {a b : Γ} (ha : ZeroOrNegDim a)
    (hb : ZeroOrNegDim b) :
    ZeroOrNegDim (max a b) := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem ZeroOrNegDim.lt_one2 {a : Γ} (h : ZeroOrNegDim a) : a < 1 := by
  have := h.lt_order_scale 0
  rwa [order_scale_zero] at this

theorem ZeroOrNegDim.mul_of_le_one {a b : Γ} (ha : ZeroOrNegDim a) (hb : b ≤ 1) :
    ZeroOrNegDim (a * b) :=
  ha.of_le4 (mul_le_of_le_one_right' hb)

theorem ZeroOrNegDim.pow_of_ne_zero2 {a : Γ} (ha : ZeroOrNegDim a) {n : ℕ}
    (hn : n ≠ 0) :
    ZeroOrNegDim (a ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ]
  exact (ha.mul_of_le_one (pow_le_one' ha.lt_one2.le k)).of_le4
    (le_of_eq (mul_comm _ _))

theorem square_step_order_scale_bound {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) (d : S.Dir) {x y : F} (hy : y ≠ 0)
    (h : S.projectedUnitValuation x < S.projectedUnitValuation y) : ZeroOrNegDim (S.w d (x / y)) := by
  by_cases hx : x = 0
  · left
    simp [hx]
  right
  have hxy : x / y ≠ 0 := div_ne_zero hx hy
  rw [S.size]
  have h1 : S.projectedUnitValuation (x / y) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (S.projectedUnitValuation.ne_zero_iff.mpr hy))]
    exact h
  rcases (lt_iff_dim_lt_or_order_gt2 (S.projectedUnitValuation.ne_zero_iff.mpr hxy) one_ne_zero).mp h1 with h | h
  · rwa [one_dim_and_order.1] at h
  · rw [S.real2, one_dim_and_order.2] at h
    exact absurd h.2 (lt_irrefl 0)

theorem square_step_neg_dim_bound {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) (d : S.Dir) (c : K)
    (h : S.w d (algebraMap K F c) < 1) : ZeroOrNegDim (S.w d (algebraMap K F c)) := by
  by_cases hc : S.w d (algebraMap K F c) = 0
  · exact Or.inl hc
  right
  rcases (lt_iff_dim_lt_or_order_gt2 hc one_ne_zero).mp h with h | h
  · rwa [one_dim_and_order.1] at h
  · rw [S.const, one_dim_and_order.2] at h
    exact absurd h.2 (lt_irrefl 0)

theorem lt_of_seventh_pow_mul_lt {a b c : Γ} (_hc : c ≠ 0) (h : a ^ 7 * c < b ^ 7 * c) : a < b := by
  have h1 : a ^ 7 < b ^ 7 := by
    by_contra h2
    exact absurd h (not_lt.mpr (mul_le_mul_of_nonneg_right (not_lt.mp h2) zero_le))
  exact lt_of_pow_lt_pow_left₀ 7 zero_le h1

theorem le_of_seventh_pow_mul_le {a b c : Γ} (hc : c ≠ 0) (h : a ^ 7 * c ≤ b ^ 7 * c) : a ≤ b := by
  by_contra h1
  exact absurd h (not_le.mpr (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (not_le.mp h1) zero_le
    (by norm_num)) (zero_lt_iff.mpr hc)))

theorem flat_order_scale_comparison {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : LocalSetup u S q0 q I) (hM : AdmissibleIndexChoice u S q0 I) :
    pairingGrowth D S.projectedUnitValuation S.δ0 u = pairValuationSup D S.projectedUnitValuation u ^ 14 ∧ pairValuationSup D S.projectedUnitValuation u ≠ 0 := by
  have hs : NondegenerateSolution D u := hS.2.1
  have hsy := hS.1.2.1 K F D u hs S.projectedUnitValuation S.δ0 q0 S.small S.generatorPencil2 hS.2.2.2.1
  have e : pairingGrowth D S.projectedUnitValuation S.δ0 u = pairValuationSup D S.projectedUnitValuation u ^ 14 := by
    rw [pairingGrowth, dif_neg hM.1]
    show max (pairValuationSup D S.projectedUnitValuation u) (maxBlockEnd D S.projectedUnitValuation S.δ0 u) ^ 14 = _
    rw [max_eq_left hM.2.2.2.2.2]
  refine ⟨e, fun h0 => hsy.1 ?_⟩
  rw [e, h0, zero_pow (by norm_num)]

theorem flat_neg_dim_comparison {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : LocalSetup u S q0 q I) (hM : AdmissibleIndexChoice u S q0 I)
    (C : Choice u S q0 I) (k : Fin 4) :
    (k ∈ I → S.projectedUnitValuation ((∏ i, u i) ^ 2 * C.E k ^ 7 / u k) = pairValuationSup D S.projectedUnitValuation u ^ 2) ∧
      (k ∉ I → S.projectedUnitValuation ((∏ i, u i) ^ 2 * C.E k ^ 7 / u k) < pairValuationSup D S.projectedUnitValuation u ^ 2) := by
  have hB := hM.2.1 (C.σ k) (C.E k) (C.hAdmissiblePerm k)
  have hp : ∏ i, (u ∘ C.σ k) i = ∏ i, u i := Equiv.prod_comp (C.σ k) u
  have e : nu2 S.projectedUnitValuation (u ∘ C.σ k) (C.E k) = S.projectedUnitValuation ((∏ i, u i) ^ 2 * C.E k ^ 7 / u k) ^ 7 := by
    rw [nu2, hp]
    simp [C.fix k]
  have e2 : pairValuationSup D S.projectedUnitValuation u ^ 14 = (pairValuationSup D S.projectedUnitValuation u ^ 2) ^ 7 := by rw [← pow_mul]
  rw [e, (flat_order_scale_comparison hS hM).1, e2] at hB
  rw [C.fix k] at hB
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp (hB.1 hk)
  · exact lt_of_pow_lt_pow_left₀ 7 zero_le (hB.2 hk)

theorem flat_strict_order_scale_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : LocalSetup u S q0 q I) (hM : AdmissibleIndexChoice u S q0 I)
    (C : Choice u S q0 I)
    (hg : ¬ S.projectedUnitValuation (sumLogDerivRatios D u) ^ 28 * S.projectedUnitValuation (∏ i, u i) ^ 4 < combinedScale2 D S.projectedUnitValuation u)
    (hsq : S.projectedUnitValuation (sumLogDerivRatios D u ^ 2 + ∑ k ∈ Finset.univ.filter (fun k => S.projectedUnitValuation (u k) = maxCoordValuation S.projectedUnitValuation u),
      u k * C.E k) ^ 14 * S.projectedUnitValuation (∏ i, u i) ^ 4 < combinedScale2 D S.projectedUnitValuation u) :
    ∃ maxIndex7 ∈ I, S.projectedUnitValuation (u maxIndex7) = maxCoordValuation S.projectedUnitValuation u ∧
      S.projectedUnitValuation (sumLogDerivRatios D u ^ 2) = S.projectedUnitValuation (u maxIndex7 * C.E maxIndex7) ∧
      S.projectedUnitValuation (sumLogDerivRatios D u ^ 2 + ∑ k ∈ Finset.univ.filter (fun k => S.projectedUnitValuation (u k) = maxCoordValuation S.projectedUnitValuation u),
        u k * C.E k) < S.projectedUnitValuation (u maxIndex7 * C.E maxIndex7) ∧
      (∀ k, S.projectedUnitValuation (u k) = maxCoordValuation S.projectedUnitValuation u → k ∉ I → S.projectedUnitValuation (u k * C.E k) < S.projectedUnitValuation (u maxIndex7 * C.E maxIndex7)) ∧
      (∀ k ∈ I, S.projectedUnitValuation (u k) = maxCoordValuation S.projectedUnitValuation u → S.projectedUnitValuation (u k * C.E k) = S.projectedUnitValuation (u maxIndex7 * C.E maxIndex7)) ∧
      S.projectedUnitValuation (u maxIndex7 * C.E maxIndex7) ^ 7 * S.projectedUnitValuation (∏ i, u i) ^ 2 = maxCoordValuation S.projectedUnitValuation u ^ 8 * pairValuationSup D S.projectedUnitValuation u ^ 2 := by
  have hs : NondegenerateSolution D u := hS.2.1
  set P := ∏ i, u i with hP
  set N := maxCoordValuation S.projectedUnitValuation u with hN
  set e := pairValuationSup D S.projectedUnitValuation u with he
  set L := Finset.univ.filter (fun k => S.projectedUnitValuation (u k) = N) with hL
  set err := sumLogDerivRatios D u ^ 2 + ∑ k ∈ L, u k * C.E k with hProductBound38
  have hP0 : S.projectedUnitValuation P ≠ 0 := S.projectedUnitValuation.ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hs.ne i)
  have hP2 : S.projectedUnitValuation P ^ 2 ≠ 0 := pow_ne_zero _ hP0
  have hMaxNeZero4 : N ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (S.projectedUnitValuation.ne_zero_iff.mpr (hs.ne 0)))
    (Finset.le_sup (f := fun k => S.projectedUnitValuation (u k)) (Finset.mem_univ 0)))
  have hWeightedPowerEq : ∀ k, S.projectedUnitValuation (u k) = N → S.projectedUnitValuation (u k * C.E k) ^ 7 * S.projectedUnitValuation P ^ 2 =
      N ^ 8 * S.projectedUnitValuation (P ^ 2 * C.E k ^ 7 / u k) := by
    intro k hk
    have e1 : (u k * C.E k) ^ 7 * P ^ 2 = u k ^ 8 * (P ^ 2 * C.E k ^ 7 / u k) := by
      have := hs.ne k
      field_simp
    rw [← map_pow, ← map_pow, ← map_mul, e1, map_mul, map_pow, hk]
  have hX := flat_neg_dim_comparison hS hM C
  have hScaleEq34 : combinedScale2 D S.projectedUnitValuation u = (N ^ 8 * e ^ 2) ^ 2 := by
    show e ^ 4 * N ^ 16 = (N ^ 8 * e ^ 2) ^ 2
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm]
  have hScaledErrLt : S.projectedUnitValuation err ^ 7 * S.projectedUnitValuation P ^ 2 < N ^ 8 * e ^ 2 := by
    have h := hsq
    rw [hScaleEq34] at h
    have hValueUnchanged : S.projectedUnitValuation err ^ 14 * S.projectedUnitValuation P ^ 4 = (S.projectedUnitValuation err ^ 7 * S.projectedUnitValuation P ^ 2) ^ 2 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [hValueUnchanged] at h
    exact lt_of_pow_lt_pow_left₀ 2 zero_le h
  have hTorusIdentity : N ^ 8 * e ^ 2 ≤ S.projectedUnitValuation (sumLogDerivRatios D u ^ 2) ^ 7 * S.projectedUnitValuation P ^ 2 := by
    by_contra h
    apply hg
    rw [hScaleEq34]
    have hValueUnchanged : S.projectedUnitValuation (sumLogDerivRatios D u) ^ 28 * S.projectedUnitValuation P ^ 4 = (S.projectedUnitValuation (sumLogDerivRatios D u ^ 2) ^ 7 * S.projectedUnitValuation P ^ 2) ^ 2 := by
      rw [map_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    rw [hValueUnchanged]
    exact pow_lt_pow_left₀ (not_le.mp h) zero_le (by norm_num)
  have hMaxIndexScaledEq : ∀ k ∈ I, S.projectedUnitValuation (u k) = N → S.projectedUnitValuation (u k * C.E k) ^ 7 * S.projectedUnitValuation P ^ 2 = N ^ 8 * e ^ 2 :=
    fun k hk hk' => by rw [hWeightedPowerEq k hk', (hX k).1 hk]
  have hNotMemLt : ∀ k, S.projectedUnitValuation (u k) = N → k ∉ I →
      S.projectedUnitValuation (u k * C.E k) ^ 7 * S.projectedUnitValuation P ^ 2 < N ^ 8 * e ^ 2 := fun k hk' hk => by
    rw [hWeightedPowerEq k hk']
    exact mul_lt_mul_of_pos_left ((hX k).2 hk) (zero_lt_iff.mpr (pow_ne_zero _ hMaxNeZero4))
  have hSquareRewrite : sumLogDerivRatios D u ^ 2 = err - ∑ k ∈ L, u k * C.E k := by rw [hProductBound38]; ring
  have hex : ∃ maxIndex7 ∈ I, S.projectedUnitValuation (u maxIndex7) = N := by
    by_contra hno
    push Not at hno
    have hlt : ∀ k ∈ L, S.projectedUnitValuation (u k * C.E k) < S.projectedUnitValuation (sumLogDerivRatios D u ^ 2) := by
      intro k hk
      have hk' : S.projectedUnitValuation (u k) = N := (Finset.mem_filter.mp hk).2
      exact lt_of_seventh_pow_mul_lt hP2 (lt_of_lt_of_le (hNotMemLt k hk' fun h => hno k h hk') hTorusIdentity)
    have hErrLtConjugateSq : S.projectedUnitValuation err < S.projectedUnitValuation (sumLogDerivRatios D u ^ 2) :=
      lt_of_seventh_pow_mul_lt hP2 (lt_of_lt_of_le hScaledErrLt hTorusIdentity)
    have hsum : S.projectedUnitValuation (∑ k ∈ L, u k * C.E k) < S.projectedUnitValuation (sumLogDerivRatios D u ^ 2) :=
      Valuation.map_sum_lt _ (ne_of_gt (lt_of_le_of_lt zero_le hErrLtConjugateSq)) hlt
    have h5 := S.projectedUnitValuation.map_sub err (∑ k ∈ L, u k * C.E k)
    rw [← hSquareRewrite] at h5
    exact absurd (lt_of_le_of_lt h5 (max_lt hErrLtConjugateSq hsum)) (lt_irrefl _)
  obtain ⟨maxIndex7, hkMem6, hMaxIndex⟩ := hex
  have hA := hMaxIndexScaledEq maxIndex7 hkMem6 hMaxIndex
  have hAI : ∀ k ∈ I, S.projectedUnitValuation (u k) = N → S.projectedUnitValuation (u k * C.E k) = S.projectedUnitValuation (u maxIndex7 * C.E maxIndex7) :=
    fun k hk hk' => le_antisymm (le_of_seventh_pow_mul_le hP2 (by rw [hMaxIndexScaledEq k hk hk', hA]))
      (le_of_seventh_pow_mul_le hP2 (by rw [hMaxIndexScaledEq k hk hk', hA]))
  have hAn : ∀ k, S.projectedUnitValuation (u k) = N → k ∉ I → S.projectedUnitValuation (u k * C.E k) < S.projectedUnitValuation (u maxIndex7 * C.E maxIndex7) :=
    fun k hk' hk => lt_of_seventh_pow_mul_lt hP2 (by rw [hA]; exact hNotMemLt k hk' hk)
  have hErrLt2 : S.projectedUnitValuation err < S.projectedUnitValuation (u maxIndex7 * C.E maxIndex7) :=
    lt_of_seventh_pow_mul_lt hP2 (by rw [hA]; exact hScaledErrLt)
  refine ⟨maxIndex7, hkMem6, hMaxIndex, le_antisymm ?_ (le_of_seventh_pow_mul_le hP2 (by rw [hA]; exact hTorusIdentity)),
    hErrLt2, hAn, hAI, hA⟩
  rw [hSquareRewrite]
  refine S.projectedUnitValuation.map_sub_le hErrLt2.le (Valuation.map_sum_le _ fun k hk => ?_)
  have hk' : S.projectedUnitValuation (u k) = N := (Finset.mem_filter.mp hk).2
  by_cases hkMem : k ∈ I
  · exact (hAI k hkMem hk').le
  · exact (hAn k hk' hkMem).le

theorem derivative_order_scale_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hz : ¬ HasSubmaximalPairing D w u) (ρ : Perm (Fin 4)) :
    ¬ LocalConfiguration D w (u ∘ ρ) := by
  intro h
  apply hz
  apply permuted_pair_bound D w u ρ
  refine ⟨0, ?_⟩
  have e : permutePairing 0 (u ∘ ρ) = u ∘ ρ := by
    funext x
    simp [permutePairing]
  rw [e]
  exact h.1

theorem derivative_neg_dim_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (hz : ¬ HasSubmaximalPairing D w u) (ρ : Perm (Fin 4))
    (h0 : w (u (ρ 0)) = maxCoordValuation w u) (E : F) :
    IsAdmissibleAuxiliaryValue D w δ q (u ∘ ρ) E ↔ E = auxiliaryExpression D δ q (u ∘ ρ) / u (ρ 0) := by
  have hN : ∀ i : Fin 3, ¬ LocalConfiguration D w (permutePairing i (u ∘ ρ)) := fun i =>
    derivative_order_scale_bound D w u hz (ρ * swap 1 i.succ)
  have hGammaPrimeNeZero : w ((u ∘ ρ) 0) = maxCoordValuation w (u ∘ ρ) := by rw [maxValuation_comp_perm]; exact h0
  constructor
  · rintro (⟨hn, -⟩ | ⟨-, ⟨-, hE⟩ | ⟨hlt, -⟩⟩)
    · exact absurd hn (derivative_order_scale_bound D w u hz ρ)
    · exact hE
    · exact absurd hGammaPrimeNeZero (ne_of_lt hlt)
  · intro hE
    exact Or.inr ⟨hN, Or.inl ⟨hGammaPrimeNeZero, hE⟩⟩

theorem flat_coordinate_neg_dim {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hs : NondegenerateSolution D u) (σ : Perm (Fin 4)) : NondegenerateSolution D (u ∘ σ) := by
  obtain ⟨i, j, hij⟩ := hs.exists_nondegenerate_index
  exact ⟨(Equiv.sum_comp σ u).trans hs.eq, fun i => hs.ne _,
    fun i j h => hs.off _ _ (σ.injective.ne h), σ.symm i, σ.symm j, by simpa using hij⟩

theorem flat_index_neg_dim_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : LocalSetup u S q0 q I) (hM : AdmissibleIndexChoice u S q0 I)
    (ρ ρ' : Perm (Fin 4)) (hρ : ρ' 0 = ρ 0) (h0 : S.projectedUnitValuation (u (ρ 0)) = maxCoordValuation S.projectedUnitValuation u) :
    S.projectedUnitValuation ((∏ i, u i) ^ 2 * (auxiliaryExpression D S.δ0 q0 (u ∘ ρ) / u (ρ 0) -
      auxiliaryExpression D S.δ0 q0 (u ∘ ρ') / u (ρ 0)) ^ 7 / u (ρ 0)) ^ 7 ≤
      S.projectedUnitValuation 2 ^ 49 * pairingGrowth D S.projectedUnitValuation S.δ0 u := by
  have hs : NondegenerateSolution D u := hS.2.1
  have hMatchedPerm := flat_coordinate_neg_dim hs ρ
  have hPermutedSpec := hS.1.2.2.2.1 K F D (u ∘ ρ) hMatchedPerm S.projectedUnitValuation S.δ0 q0 S.small S.generatorPencil2 hS.2.2.2.1
  have hsy := hS.1.2.1 K F D u hs S.projectedUnitValuation S.δ0 q0 S.small S.generatorPencil2 hS.2.2.2.1
  have hE := (derivative_neg_dim_bound D S.projectedUnitValuation S.δ0 q0 u hM.1 ρ h0 _).mpr rfl
  have hGammaPrimeNeZero : S.projectedUnitValuation (u (ρ' 0)) = maxCoordValuation S.projectedUnitValuation u := by rw [hρ]; exact h0
  have hAdmissibleBound2 := (derivative_neg_dim_bound D S.projectedUnitValuation S.δ0 q0 u hM.1 ρ' hGammaPrimeNeZero _).mpr rfl
  have e : (u ∘ ρ) ∘ ⇑(ρ⁻¹ * ρ') = u ∘ ρ' := by
    funext x
    simp
  have hτ : (ρ⁻¹ * ρ') 0 = 0 := by
    simp [Perm.mul_apply, hρ]
  have h2 := (hPermutedSpec.2 _ hE).2 (ρ⁻¹ * ρ') _ hτ (by rw [e]; exact hAdmissibleBound2)
  rw [hsy.2.1 ρ, hρ] at h2
  have hp : ∏ i, (u ∘ ρ) i = ∏ i, u i := Equiv.prod_comp ρ u
  rw [nu2, hp] at h2
  exact h2

theorem flat_pair_neg_dim_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : LocalSetup u S q0 q I) {k l : Fin 4} (hklNe3 : k ≠ l) :
    ∃ σ : Perm (Fin 4), σ 0 = k ∧ σ 1 = l ∧ S.projectedUnitValuation (u (σ 3)) = maxCoordValuation S.projectedUnitValuation u := by
  have key : ∀ k l : Fin 4, k ≠ l →
      (swap 0 k * swap 1 (swap 0 k l)) 0 = k ∧ (swap 0 k * swap 1 (swap 0 k l)) 1 = l := by
    decide
  obtain ⟨a0, a1⟩ := key k l hklNe3
  set σ := swap 0 k * swap 1 (swap 0 k l)
  by_cases h3 : S.projectedUnitValuation (u (σ 3)) = maxCoordValuation S.projectedUnitValuation u
  · exact ⟨σ, a0, a1, h3⟩
  · have s0 : (swap (2 : Fin 4) 3) 0 = 0 := by decide
    have s1 : (swap (2 : Fin 4) 3) 1 = 1 := by decide
    have hSwapZeroEq : (σ * swap (2 : Fin 4) 3) 0 = k := by rw [Perm.mul_apply, s0]; exact a0
    have valuation_second_log_deriv_diff_eq_one : (σ * swap (2 : Fin 4) 3) 1 = l := by rw [Perm.mul_apply, s1]; exact a1
    refine ⟨σ * swap 2 3, hSwapZeroEq, valuation_second_log_deriv_diff_eq_one, ?_⟩
    have hlt : S.projectedUnitValuation (u (σ 3)) < maxCoordValuation S.projectedUnitValuation u :=
      lt_of_le_of_ne (Finset.le_sup (f := fun k => S.projectedUnitValuation (u k)) (Finset.mem_univ _)) h3
    have := flat_index_strict_dim_bound hS (σ 3) (σ 2) (σ.injective.ne (by decide)) hlt
    simpa using this

theorem coordinate_log_deriv_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (σ : Perm (Fin 4)) :
    sumLogDerivRatios D (u ∘ σ) = sumLogDerivRatios D u + 2 * (logDeriv2 D (u (σ 0) / u 0) + logDeriv2 D (u (σ 2) / u 2)) := by
  have hsum : ∑ m, logDeriv2 D (u (σ m)) = ∑ m, logDeriv2 D (u m) := Equiv.sum_comp σ (fun m => logDeriv2 D (u m))
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at hsum
  simp only [sumLogDerivRatios, Function.comp_apply]
  rw [log_deriv_mul5 D (hu (σ 0)) (hu (σ 1)), log_deriv_mul5 D (hu (σ 2)) (hu (σ 3)),
    log_deriv_mul5 D (hu 0) (hu 1), log_deriv_mul5 D (hu 2) (hu 3),
    log_deriv_mul5 D (hu (σ 0)) (hu 0), log_deriv_mul5 D (hu (σ 2)) (hu 2)]
  linear_combination (-1 : F) * hsum

theorem flat_log_deriv_comparison {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : LocalSetup u S q0 q I) (σ : Perm (Fin 4))
    (h0 : S.projectedUnitValuation (u (σ 0)) = maxCoordValuation S.projectedUnitValuation u) (h1 : S.projectedUnitValuation (u (σ 1)) = maxCoordValuation S.projectedUnitValuation u) {a b : Fin 4}
    (hab : a ≠ b) : S.projectedUnitValuation (u (σ 2)) * S.projectedUnitValuation (u (σ 3)) ≤ S.projectedUnitValuation (u a) * S.projectedUnitValuation (u b) := by
  have hle : ∀ m, S.projectedUnitValuation (u m) ≤ maxCoordValuation S.projectedUnitValuation u := fun m =>
    Finset.le_sup (f := fun k => S.projectedUnitValuation (u k)) (Finset.mem_univ m)
  have key : ∀ a b : Fin 4, a ≠ b → S.projectedUnitValuation (u b) < maxCoordValuation S.projectedUnitValuation u →
      S.projectedUnitValuation (u (σ 2)) * S.projectedUnitValuation (u (σ 3)) ≤ S.projectedUnitValuation (u a) * S.projectedUnitValuation (u b) := by
    intro a b hab hb
    have ha : S.projectedUnitValuation (u a) = maxCoordValuation S.projectedUnitValuation u := flat_index_strict_dim_bound hS b a (Ne.symm hab) hb
    obtain ⟨m, rfl⟩ : ∃ m, σ m = b := ⟨σ.symm b, by simp⟩
    have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
    rcases hm with rfl | rfl | rfl | rfl
    · exact absurd h0 (ne_of_lt hb)
    · exact absurd h1 (ne_of_lt hb)
    · have h3 : S.projectedUnitValuation (u (σ 3)) = maxCoordValuation S.projectedUnitValuation u :=
        flat_index_strict_dim_bound hS (σ 2) (σ 3) (σ.injective.ne (by decide)) hb
      rw [h3, ha, mul_comm]
    · have h2 : S.projectedUnitValuation (u (σ 2)) = maxCoordValuation S.projectedUnitValuation u :=
        flat_index_strict_dim_bound hS (σ 3) (σ 2) (σ.injective.ne (by decide)) hb
      rw [h2, ha]
  by_cases hb : S.projectedUnitValuation (u b) = maxCoordValuation S.projectedUnitValuation u
  · by_cases ha : S.projectedUnitValuation (u a) = maxCoordValuation S.projectedUnitValuation u
    · rw [ha, hb]
      exact mul_le_mul' (hle _) (hle _)
    · have := key b a (Ne.symm hab) (lt_of_le_of_ne (hle a) ha)
      rwa [mul_comm (S.projectedUnitValuation (u b))] at this
  · exact key a b hab (lt_of_le_of_ne (hle b) hb)

theorem valuation_ratio_product_bound {F : Type} [Field F] (w : Valuation F Γ) {P x y z : F} (hy : y ≠ 0)
    {N : Γ} (hyEqN : w y = N) (hzEqN : w z = N) :
    w (z * x) ^ 7 * w P ^ 2 = N ^ 8 * w (P ^ 2 * x ^ 7 / y) := by
  have e : (z * x) ^ 7 * P ^ 2 = z ^ 7 * y * (P ^ 2 * x ^ 7 / y) := by
    field_simp
  rw [← map_pow, ← map_pow, ← map_mul, e, map_mul, map_mul, map_pow, hyEqN, hzEqN, ← pow_succ]

theorem le_of_seventh_pow_le_pow_product {a t e : Γ} (h : a ^ 7 ≤ t ^ 49 * e ^ 14) : a ≤ t ^ 7 * e ^ 2 := by
  have h2 : t ^ 49 * e ^ 14 = (t ^ 7 * e ^ 2) ^ 7 := by rw [mul_pow, ← pow_mul, ← pow_mul]
  rw [h2] at h
  exact le_of_pow_le_pow_left₀ (by norm_num) zero_le h

theorem scaled_seventh_pow_add_le {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {c B : Γ}
    (hx : w x ^ 7 * c ≤ B) (hy : w y ^ 7 * c ≤ B) : w (x + y) ^ 7 * c ≤ B := by
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le (w.map_add x y) 7)
    zero_le) ?_
  rcases le_total (w x) (w y) with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem flat_scaled_seventh_pow_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : LocalSetup u S q0 q I) (σ : Perm (Fin 4))
    (h0 : S.projectedUnitValuation (u (σ 0)) = maxCoordValuation S.projectedUnitValuation u) (h1 : S.projectedUnitValuation (u (σ 1)) = maxCoordValuation S.projectedUnitValuation u) (a b : Fin 4) :
    S.projectedUnitValuation (logDeriv2 D (u (σ 2) / u (σ 3)) * logDeriv2 D (u a / u b)) ^ 7 * S.projectedUnitValuation (∏ m, u m) ^ 2 ≤
      maxCoordValuation S.projectedUnitValuation u ^ 8 * pairValuationSup D S.projectedUnitValuation u ^ 2 := by
  have hs : NondegenerateSolution D u := hS.2.1
  have hu := hs.ne
  by_cases hab : a = b
  · subst hab
    rw [div_self (hu a)]
    simp [logDeriv2]
  set N := maxCoordValuation S.projectedUnitValuation u
  set e := pairValuationSup D S.projectedUnitValuation u
  have hMaxNeZero4 : N ≠ 0 := by
    rw [← h0]
    exact S.projectedUnitValuation.ne_zero_iff.mpr (hu _)
  have hpp : ∀ i j, S.projectedUnitValuation (u i) * S.projectedUnitValuation (u j) * S.projectedUnitValuation (logDeriv2 D (u i / u j)) ^ 7 ≤ e * N ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.projectedUnitValuation u c.1 c.2)
      (Finset.mem_univ (i, j))
    change pp D S.projectedUnitValuation u i j ≤ e at h
    rw [pp, map_mul, map_mul, map_pow, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hMaxNeZero4))] at h
    exact h
  have hP : S.projectedUnitValuation (∏ m, u m) = N * N * (S.projectedUnitValuation (u (σ 2)) * S.projectedUnitValuation (u (σ 3))) := by
    rw [← Equiv.prod_comp σ u, Fin.prod_univ_four, map_mul, map_mul, map_mul, h0, h1, mul_assoc]
  have hq := flat_log_deriv_comparison hS σ h0 h1 hab
  set a1 := S.projectedUnitValuation (u (σ 2)) * S.projectedUnitValuation (u (σ 3))
  set a2 := S.projectedUnitValuation (u a) * S.projectedUnitValuation (u b)
  have hA1 : a1 * S.projectedUnitValuation (logDeriv2 D (u (σ 2) / u (σ 3))) ^ 7 ≤ e * N ^ 2 := hpp (σ 2) (σ 3)
  have hA2 : a2 * S.projectedUnitValuation (logDeriv2 D (u a / u b)) ^ 7 ≤ e * N ^ 2 := hpp a b
  have e1 : S.projectedUnitValuation (logDeriv2 D (u (σ 2) / u (σ 3)) * logDeriv2 D (u a / u b)) ^ 7 * S.projectedUnitValuation (∏ m, u m) ^ 2 =
      (a1 * S.projectedUnitValuation (logDeriv2 D (u (σ 2) / u (σ 3))) ^ 7) * (a1 * S.projectedUnitValuation (logDeriv2 D (u a / u b)) ^ 7) *
        (N ^ 2 * N ^ 2) := by
    rw [map_mul, mul_pow, hP]
    simp only [pow_two]
    ac_rfl
  rw [e1]
  calc (a1 * S.projectedUnitValuation (logDeriv2 D (u (σ 2) / u (σ 3))) ^ 7) * (a1 * S.projectedUnitValuation (logDeriv2 D (u a / u b)) ^ 7) *
        (N ^ 2 * N ^ 2) ≤ (a1 * S.projectedUnitValuation (logDeriv2 D (u (σ 2) / u (σ 3))) ^ 7) *
        (a2 * S.projectedUnitValuation (logDeriv2 D (u a / u b)) ^ 7) * (N ^ 2 * N ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hq zero_le) zero_le) zero_le
    _ ≤ (e * N ^ 2) * (e * N ^ 2) * (N ^ 2 * N ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul' hA1 hA2) zero_le
    _ = N ^ 8 * e ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl

theorem flat_scaled_seventh_pow_strict_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : LocalSetup u S q0 q I) (hM : AdmissibleIndexChoice u S q0 I)
    (C : Choice u S q0 I) {k l : Fin 4} (hklNe3 : k ≠ l) (hk : S.projectedUnitValuation (u k) = maxCoordValuation S.projectedUnitValuation u)
    (hl : S.projectedUnitValuation (u l) = maxCoordValuation S.projectedUnitValuation u) :
    ∃ i j : Fin 4, (∏ m, u m) = u k * u l * u i * u j ∧
      (pp D S.projectedUnitValuation u i j = pairValuationSup D S.projectedUnitValuation u → ∀ d, 0 ≤ secondaryOrder (pp D (S.w d) u i j)) ∧
      S.projectedUnitValuation (u l * C.E k + u k * C.E l - logDeriv2 D (u i / u j) * sumLogDerivRatios D u) ^ 7 *
        S.projectedUnitValuation (∏ m, u m) ^ 2 ≤ S.projectedUnitValuation 2 ^ 7 * (maxCoordValuation S.projectedUnitValuation u ^ 8 * pairValuationSup D S.projectedUnitValuation u ^ 2) := by
  have hs : NondegenerateSolution D u := hS.2.1
  have hu := hs.ne
  obtain ⟨σ, h0, h1, h3⟩ := flat_pair_neg_dim_bound hS hklNe3
  have hR := (flat_order_scale_comparison hS hM).1
  have hGammaPrimeNeZero : S.projectedUnitValuation (u (σ 0)) = maxCoordValuation S.projectedUnitValuation u := by rw [h0]; exact hk
  have hSigmaOneMax : S.projectedUnitValuation (u (σ 1)) = maxCoordValuation S.projectedUnitValuation u := by rw [h1]; exact hl
  refine ⟨σ 2, σ 3, ?_, hM.2.2.2.1 _ _, ?_⟩
  · rw [← Equiv.prod_comp σ u, Fin.prod_univ_four, h0, h1]
  set N := maxCoordValuation S.projectedUnitValuation u
  set e := pairValuationSup D S.projectedUnitValuation u
  set P := ∏ m, u m
  have hEkEqHeightDiv : C.E k = auxiliaryExpression D S.δ0 q0 (u ∘ C.σ k) / u k := by
    have := (derivative_neg_dim_bound D S.projectedUnitValuation S.δ0 q0 u hM.1 (C.σ k) (by rw [C.fix k]; exact hk)
      _).mp (C.hAdmissiblePerm k)
    rwa [C.fix k] at this
  have hElEqHeightDiv : C.E l = auxiliaryExpression D S.δ0 q0 (u ∘ C.σ l) / u l := by
    have := (derivative_neg_dim_bound D S.projectedUnitValuation S.δ0 q0 u hM.1 (C.σ l) (by rw [C.fix l]; exact hl)
      _).mp (C.hAdmissiblePerm l)
    rwa [C.fix l] at this
  have hPermComparison2 := flat_index_neg_dim_bound hS hM (C.σ k) σ (by rw [h0, C.fix k])
    (by rw [C.fix k]; exact hk)
  rw [C.fix k, ← hEkEqHeightDiv, hR] at hPermComparison2
  have al := flat_index_neg_dim_bound hS hM (C.σ l) (σ * swap 0 1) (by simp [h1, C.fix l])
    (by rw [C.fix l]; exact hl)
  have hSwapHeightEq : auxiliaryExpression D S.δ0 q0 (u ∘ ⇑(σ * swap (0 : Fin 4) 1)) = auxiliaryExpression D S.δ0 q0 (u ∘ σ ∘ swap 0 1) := rfl
  rw [C.fix l, ← hElEqHeightDiv, hR, hSwapHeightEq] at al
  have hK : S.projectedUnitValuation (P ^ 2 * (auxiliaryExpression D S.δ0 q0 (u ∘ σ) / u k +
          u k * auxiliaryExpression D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l ^ 2 -
          logDeriv2 D (u (σ 2) / u (σ 3)) * sumLogDerivRatios D (u ∘ σ) / u l) ^ 7 / u k) ^ 7 ≤
        S.projectedUnitValuation 2 ^ 49 * e ^ 14 := by
    have := hM.2.2.2.2.1 σ hGammaPrimeNeZero hSigmaOneMax h3
    rwa [h0, h1, hR] at this
  have fin : ∀ {x y z : F}, y ≠ 0 → S.projectedUnitValuation y = N → S.projectedUnitValuation z = N →
      S.projectedUnitValuation (P ^ 2 * x ^ 7 / y) ^ 7 ≤ S.projectedUnitValuation 2 ^ 49 * e ^ 14 →
      S.projectedUnitValuation (z * x) ^ 7 * S.projectedUnitValuation P ^ 2 ≤ S.projectedUnitValuation 2 ^ 7 * (N ^ 8 * e ^ 2) := by
    intro x y z hy hyEqN hzEqN h
    rw [valuation_ratio_product_bound S.projectedUnitValuation hy hyEqN hzEqN, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (le_of_seventh_pow_le_pow_product h) zero_le
  have valuation_second_log_deriv_diff_eq_one := fin (hu k) hk hl hK
  have hSwapFix := fin (hu k) hk hl hPermComparison2
  have hSwap6 := fin (hu l) hl hk al
  have two : ∀ a b : Fin 4, S.projectedUnitValuation (2 * (logDeriv2 D (u (σ 2) / u (σ 3)) * logDeriv2 D (u a / u b))) ^ 7 *
      S.projectedUnitValuation P ^ 2 ≤ S.projectedUnitValuation 2 ^ 7 * (N ^ 8 * e ^ 2) := by
    intro a b
    rw [map_mul, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (flat_scaled_seventh_pow_bound hS σ hGammaPrimeNeZero hSigmaOneMax a b) zero_le
  have hPairComparison := scaled_seventh_pow_add_le S.projectedUnitValuation (two (σ 0) 0) (two (σ 2) 2)
  have ident : u l * C.E k + u k * C.E l - logDeriv2 D (u (σ 2) / u (σ 3)) * sumLogDerivRatios D u =
      u l * (auxiliaryExpression D S.δ0 q0 (u ∘ σ) / u k +
          u k * auxiliaryExpression D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l ^ 2 -
          logDeriv2 D (u (σ 2) / u (σ 3)) * sumLogDerivRatios D (u ∘ σ) / u l) +
        u l * (C.E k - auxiliaryExpression D S.δ0 q0 (u ∘ σ) / u k) +
        u k * (C.E l - auxiliaryExpression D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l) +
        (2 * (logDeriv2 D (u (σ 2) / u (σ 3)) * logDeriv2 D (u (σ 0) / u 0)) +
          2 * (logDeriv2 D (u (σ 2) / u (σ 3)) * logDeriv2 D (u (σ 2) / u 2))) := by
    rw [coordinate_log_deriv_identity D u hu σ]
    have := hu k
    have := hu l
    field_simp
    ring
  rw [ident]
  exact scaled_seventh_pow_add_le S.projectedUnitValuation
    (scaled_seventh_pow_add_le S.projectedUnitValuation (scaled_seventh_pow_add_le S.projectedUnitValuation valuation_second_log_deriv_diff_eq_one hSwapFix) hSwap6) hPairComparison

theorem valuation_add_seventh_pow_le {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {B : Γ}
    (hx : w x ^ 7 ≤ B) (hy : w y ^ 7 ≤ B) : w (x + y) ^ 7 ≤ B := by
  refine le_trans (pow_le_pow_left₀ zero_le (w.map_add x y) 7) ?_
  rcases le_total (w x) (w y) with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem valuation_sub_seventh_pow_le {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {B : Γ}
    (hx : w x ^ 7 ≤ B) (hy : w y ^ 7 ≤ B) : w (x - y) ^ 7 ≤ B := by
  rw [sub_eq_add_neg]
  exact valuation_add_seventh_pow_le w hx (by rwa [Valuation.map_neg])

theorem valuation_sum_seventh_pow_le {F ι : Type} [Field F] (w : Valuation F Γ) (s : Finset ι) (f : ι → F)
    {B : Γ} (h : ∀ i ∈ s, w (f i) ^ 7 ≤ B) : w (∑ i ∈ s, f i) ^ 7 ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact valuation_add_seventh_pow_le w (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem zero_or_neg_dim_valuation_sum {F ι : Type} [Field F] (w : Valuation F Γ) (s : Finset ι)
    (f : ι → F) (h : ∀ i ∈ s, ZeroOrNegDim (w (f i))) :
    ZeroOrNegDim (w (∑ i ∈ s, f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ZeroOrNegDim]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((h a (Finset.mem_insert_self a s)).max2
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).of_le4 (w.map_add _ _)

theorem zero_or_neg_dim_valuation_add {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (hx : ZeroOrNegDim (w x)) (hy : ZeroOrNegDim (w y)) :
    ZeroOrNegDim (w (x + y)) := (hx.max2 hy).of_le4 (w.map_add _ _)

theorem zero_or_neg_dim_valuation_sub {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (hx : ZeroOrNegDim (w x)) (hy : ZeroOrNegDim (w y)) :
    ZeroOrNegDim (w (x - y)) := (hx.max2 hy).of_le4 (w.map_sub _ _)

theorem valuation_nat_cast_le_one9 {F : Type} [Field F] (w : Valuation F Γ) (m : ℕ) : w (m : F) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    exact w.map_add_le ih (by rw [map_one])

theorem square_step_sum_bound {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) (d : S.Dir) (h2 : ZeroOrNegDim (S.w d 2))
    {a y ratioError : F} {c : K} {n : ℤ} (hn : 0 < n) (ha : S.w d a = 1)
    (hc : S.w d (algebraMap K F c) = 1) (hδ : ZeroOrNegDim (S.w d ratioError))
    (hy : y ^ 7 = a * (algebraMap K F c + ratioError))
    (hay : S.w d (a + y) ^ 7 ≤ orderScale2 n) :
    ∃ (κ : K) (η g r : F), a * y = algebraMap K F κ + η ^ 8 * g + r ∧ S.w d g ≤ 1 ∧
      S.w d η ^ 14 ≤ orderScale2 n ∧ ZeroOrNegDim (S.w d r) := by
  set v := S.w d
  set C := algebraMap K F c with hC
  have hCNeZero : C ≠ 0 := by
    intro h
    rw [h, map_zero] at hc
    exact zero_ne_one hc
  have hThresholdLtOne : orderScale2 n < 1 := by
    rw [← order_scale_zero]
    exact order_scale_strict_anti hn
  have hv1 : v (C + ratioError) = 1 := by
    rw [add_comm, v.map_add_eq_of_lt_right (by rw [hc]; exact hδ.lt_one2), hc]
  have hy1 : v y = 1 := by
    have h7 : v y ^ 7 = 1 ^ 7 := by rw [← map_pow, hy, map_mul, ha, hv1, one_pow, one_mul]
    exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp h7
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, map_zero] at hy1
    exact zero_ne_one hy1
  have hSixthPowAddCEq : y ^ 6 + C = (C * (a + y) + a * ratioError) / y := by
    field_simp
    linear_combination hy
  have hPowBound44 : v (y ^ 6 + C) ^ 7 ≤ orderScale2 n := by
    rw [hSixthPowAddCEq, map_div₀, hy1, div_one]
    refine valuation_add_seventh_pow_le v ?_ ?_
    · rw [map_mul, hc, one_mul]
      exact hay
    · rw [map_mul, ha, one_mul]
      exact (hδ.pow_of_ne_zero2 (by norm_num)).lt_order_scale n |>.le
  obtain ⟨c', hc'⟩ := S.value d y (le_of_eq hy1)
  set cc := algebraMap K F c' with hcc
  set η := y - cc with hη
  have hEtaLtOne : v η < 1 := hc'
  have hCcValOne : v cc = 1 := by
    have : v (cc - y) < v y := by rw [v.map_sub_swap, hy1]; exact hEtaLtOne
    rw [v.map_eq_of_sub_lt this, hy1]
  have hCcValLeOne : v cc ≤ 1 := le_of_eq hCcValOne
  have hEtaValLeOne : v η ≤ 1 := le_of_lt hEtaLtOne
  have hyc : y = cc + η := by rw [hη]; ring
  have hQ : ∀ (m : ℕ) (i j : ℕ), v ((m : F) * cc ^ i * η ^ j) ≤ 1 := by
    intro m i j
    rw [map_mul, map_mul, map_pow, map_pow]
    exact mul_le_one' (mul_le_one' (valuation_nat_cast_le_one9 v m) (pow_le_one' hCcValLeOne i))
      (pow_le_one' hEtaValLeOne j)
  set T := cc ^ 4 * η ^ 2 + (cc ^ 2 * η ^ 4 + η ^ 6) with hT
  set Q := ((3 : ℕ) : F) * cc ^ 5 * η ^ 1 + ((7 : ℕ) : F) * cc ^ 4 * η ^ 2 +
    ((10 : ℕ) : F) * cc ^ 3 * η ^ 3 + ((7 : ℕ) : F) * cc ^ 2 * η ^ 4 +
    ((3 : ℕ) : F) * cc ^ 1 * η ^ 5 with hQDef
  have hQValLeOne : v Q ≤ 1 := by
    refine v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le ?_ ?_) ?_) ?_) ?_ <;>
      exact hQ _ _ _
  have hSixthPowExpansion : y ^ 6 + C = (cc ^ 6 + C) + T + 2 * Q := by
    rw [hyc, hT, hQDef]
    push_cast
    ring
  have hTermBound26 : v T = v η ^ 2 := by
    by_cases hEtaZero3 : η = 0
    · rw [hT, hEtaZero3]
      simp
    have hpos : 0 < v η := zero_lt_iff.mpr (v.ne_zero_iff.mpr hEtaZero3)
    have hlt : v (cc ^ 2 * η ^ 4 + η ^ 6) < v (cc ^ 4 * η ^ 2) := by
      rw [map_mul, map_pow, map_pow, hCcValOne, one_pow, one_mul]
      have hEtaTermsLeFourth : v (cc ^ 2 * η ^ 4 + η ^ 6) ≤ v η ^ 4 :=
        v.map_add_le (by rw [map_mul, map_pow, map_pow, hCcValOne, one_pow, one_mul])
          (by rw [map_pow]; exact pow_le_pow_right_of_le_one' hEtaValLeOne (by norm_num))
      exact lt_of_le_of_lt hEtaTermsLeFourth (pow_lt_pow_right_of_lt_one₀ hpos hEtaLtOne (by norm_num))
    rw [hT, v.map_add_eq_of_lt_left hlt, map_mul, map_pow, map_pow, hCcValOne, one_pow, one_mul]
  have hTwoQZeroOrNegDim : ZeroOrNegDim (v (2 * Q)) := by
    rw [map_mul]
    exact h2.mul_of_le_one hQValLeOne
  have hMappedSumZeroOrNegDim : ZeroOrNegDim (v (algebraMap K F (c' ^ 6 + c))) := by
    apply square_step_neg_dim_bound S d
    have e1 : algebraMap K F (c' ^ 6 + c) = (y ^ 6 + C) - T - 2 * Q := by
      rw [hSixthPowExpansion, map_add, map_pow]
      ring
    rw [e1]
    refine lt_of_le_of_lt (v.map_sub _ _) (max_lt (lt_of_le_of_lt (v.map_sub _ _)
      (max_lt ?_ ?_)) hTwoQZeroOrNegDim.lt_one2)
    · exact lt_of_pow_lt_pow_left₀ 7 zero_le (by rw [one_pow]; exact lt_of_le_of_lt hPowBound44 hThresholdLtOne)
    · rw [hTermBound26]
      exact pow_lt_one₀ zero_le hEtaLtOne (by norm_num)
  have hEtaPowLeOrderScale : v η ^ 14 ≤ orderScale2 n := by
    have e1 : T = (y ^ 6 + C) - algebraMap K F (c' ^ 6 + c) - 2 * Q := by
      rw [hSixthPowExpansion, map_add, map_pow]
      ring
    have : v T ^ 7 ≤ orderScale2 n := by
      rw [e1]
      exact valuation_sub_seventh_pow_le v (valuation_sub_seventh_pow_le v hPowBound44
        ((hMappedSumZeroOrNegDim.pow_of_ne_zero2 (by norm_num)).lt_order_scale n).le)
        ((hTwoQZeroOrNegDim.pow_of_ne_zero2 (by norm_num)).lt_order_scale n).le
    rw [hTermBound26, ← pow_mul] at this
    exact this
  set etaPoly := ((4 : ℕ) : F) * cc ^ 7 * η ^ 1 + ((14 : ℕ) : F) * cc ^ 6 * η ^ 2 +
    ((28 : ℕ) : F) * cc ^ 5 * η ^ 3 + ((35 : ℕ) : F) * cc ^ 4 * η ^ 4 +
    ((28 : ℕ) : F) * cc ^ 3 * η ^ 5 + ((14 : ℕ) : F) * cc ^ 2 * η ^ 6 +
    ((4 : ℕ) : F) * cc ^ 1 * η ^ 7 with hSubstitution
  have hValSumLeOne : v etaPoly ≤ 1 := by
    refine v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le
      (v.map_add_le ?_ ?_) ?_) ?_) ?_) ?_) ?_ <;> exact hQ _ _ _
  refine ⟨c' ^ 8 / c, η, C⁻¹, (2 * etaPoly - a * ratioError * y) / C, ?_, ?_, hEtaPowLeOrderScale, ?_⟩
  · have hEighthPowExpansion : y ^ 8 = cc ^ 8 + η ^ 8 + 2 * etaPoly := by
      rw [hyc, hSubstitution]
      push_cast
      ring
    have hayEq : a * y = (y ^ 8 - a * ratioError * y) / C := by
      rw [eq_div_iff hCNeZero]
      linear_combination (-y) * hy
    rw [map_div₀, map_pow, hayEq, hEighthPowExpansion]
    ring
  · rw [map_inv₀, hc, inv_one]
  · rw [map_div₀, hc, div_one]
    refine zero_or_neg_dim_valuation_sub v (by rw [map_mul]; exact h2.mul_of_le_one hValSumLeOne) ?_
    rw [map_mul, map_mul, ha, hy1, one_mul, mul_one]
    exact hδ

theorem square_step_difference_bound {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (d : S.Dir)
    {k : Fin 4} (hk : S.projectedUnitValuation (u k) = maxCoordValuation S.projectedUnitValuation u) (ho : secondaryOrder (S.w d (u k)) = secondaryOrder (maxCoordValuation (S.w d) u)) :
    S.w d (u k) = maxCoordValuation (S.w d) u := by
  obtain ⟨a, ha, ha0⟩ := square_step_order_comparison S u hu d
  rw [ha] at ho ⊢
  refine eq_of_dim_and_order_eq3 ((S.w d).ne_zero_iff.mpr (hu k)) ((S.w d).ne_zero_iff.mpr (hu a))
    ?_ ho
  rw [S.size, S.size, hk, ha0]

theorem square_step_seventh_pow_bound {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) (d : S.Dir) (c : K)
    (h : S.projectedUnitValuation (algebraMap K F c) = 1) : S.w d (algebraMap K F c) = 1 := by
  have h0 : algebraMap K F c ≠ 0 := by
    intro h'
    rw [h', map_zero] at h
    exact zero_ne_one h
  refine eq_of_dim_and_order_eq3 ((S.w d).ne_zero_iff.mpr h0) one_ne_zero ?_ ?_
  · rw [S.size, h]
  · rw [S.const, one_dim_and_order.2]

theorem square_step_sum_neg_dim {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) (d : S.Dir) {G U X : F} {e N : Γ} {n : ℤ}
    (he : e ≠ 0) (hN : N ≠ 0) (hG : S.projectedUnitValuation G = e * N ^ 4) (hU : S.projectedUnitValuation U = N) (hX : S.projectedUnitValuation X = e ^ 2)
    (hOrderGEq : secondaryOrder (S.w d G) = 4 * secondaryOrder (S.w d U) + n) (hOrderXZero : secondaryOrder (S.w d X) = 0) :
    S.w d (G ^ 2 / (U ^ 8 * X)) = orderScale2 (2 * n) := by
  have hProductValue : G ≠ 0 := fun h => by
    rw [h, map_zero] at hG
    exact mul_ne_zero he (pow_ne_zero _ hN) hG.symm
  have hUNeZero2 : U ≠ 0 := fun h => by rw [h, map_zero] at hU; exact hN hU.symm
  have hXNeZero9 : X ≠ 0 := fun h => by rw [h, map_zero] at hX; exact pow_ne_zero _ he hX.symm
  have hDataZ : G ^ 2 / (U ^ 8 * X) ≠ 0 := div_ne_zero (pow_ne_zero _ hProductValue)
    (mul_ne_zero (pow_ne_zero _ hUNeZero2) hXNeZero9)
  obtain ⟨t0, t1, t2⟩ := order_scale_spec (2 * n)
  have hValYHBQuot : S.projectedUnitValuation (G ^ 2 / (U ^ 8 * X)) = 1 := by
    rw [map_div₀, map_mul, map_pow, map_pow, hG, hU, hX,
      div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero _ hN) (pow_ne_zero _ he)), mul_pow, ← pow_mul,
      mul_comm]
  have hWitness : ∀ x : F, x ≠ 0 → S.w d x ≠ 0 := fun x hx => (S.w d).ne_zero_iff.mpr hx
  refine eq_of_dim_and_order_eq3 (hWitness _ hDataZ) t0 ?_ ?_
  · rw [S.size, hValYHBQuot, one_dim_and_order.1, t1]
  · rw [t2, map_div₀, valuation_order_div7 (hWitness _ (pow_ne_zero _ hProductValue))
      (hWitness _ (mul_ne_zero (pow_ne_zero _ hUNeZero2) hXNeZero9)), map_mul,
      order_mul13 (hWitness _ (pow_ne_zero _ hUNeZero2)) (hWitness _ hXNeZero9), map_pow, map_pow,
      valuation_order_pow_nonzero (hWitness _ hProductValue), valuation_order_pow_nonzero (hWitness _ hUNeZero2), hOrderGEq, hOrderXZero]
    push_cast
    ring

theorem square_step_difference_neg_dim {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) (d : S.Dir) {Y H B X : F} {e : Γ} {n : ℤ}
    (he : e ≠ 0) (hY : S.projectedUnitValuation Y ≤ e) (hOrderYNonnegOfEq : S.projectedUnitValuation Y = e → 0 ≤ secondaryOrder (S.w d Y)) (hH : S.projectedUnitValuation H = e)
    (hOrderHEq : secondaryOrder (S.w d H) = n) (hB : S.projectedUnitValuation B = 1) (hValBOne : S.w d B = 1) (hX : S.projectedUnitValuation X = e ^ 2)
    (hOrderXZero : secondaryOrder (S.w d X) = 0) : S.w d (Y * H * B / X) ≤ orderScale2 n := by
  by_cases hErrorBound24 : Y = 0
  · rw [hErrorBound24, zero_mul, zero_mul, zero_div, map_zero]
    exact zero_le
  have hHNeZero : H ≠ 0 := fun h => by rw [h, map_zero] at hH; exact he hH.symm
  have hB0 : B ≠ 0 := fun h => by rw [h, map_zero] at hB; exact zero_ne_one hB
  have hXNeZero9 : X ≠ 0 := fun h => by rw [h, map_zero] at hX; exact pow_ne_zero _ he hX.symm
  have hWitness : ∀ x : F, x ≠ 0 → S.w d x ≠ 0 := fun x hx => (S.w d).ne_zero_iff.mpr hx
  have hDataZ : Y * H * B / X ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hErrorBound24 hHNeZero) hB0) hXNeZero9
  have hValYHBQuot : S.projectedUnitValuation (Y * H * B / X) = S.projectedUnitValuation Y * e / e ^ 2 := by
    rw [map_div₀, map_mul, map_mul, hH, hB, hX, mul_one]
  have hle : S.projectedUnitValuation (Y * H * B / X) ≤ 1 := by
    rw [hValYHBQuot, div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero _ he)), pow_two]
    exact mul_le_mul_of_nonneg_right hY zero_le
  rcases hle.lt_or_eq with hlt | heq
  · have := square_step_order_scale_bound S d one_ne_zero (x := Y * H * B / X) (by rwa [map_one])
    rw [div_one] at this
    exact (this.lt_order_scale n).le
  · have hYValEqE : S.projectedUnitValuation Y = e := by
      rw [hValYHBQuot, div_eq_one_iff_eq (pow_ne_zero _ he), pow_two] at heq
      exact mul_right_cancel₀ he heq
    refine le_order_scale_of_dim_zero (hWitness _ hDataZ) (by rw [S.size, heq, one_dim_and_order.1]) ?_
    rw [map_div₀, valuation_order_div7 (hWitness _ (mul_ne_zero (mul_ne_zero hErrorBound24 hHNeZero) hB0)) (hWitness _ hXNeZero9),
      map_mul, map_mul, order_mul13 (mul_ne_zero (hWitness _ hErrorBound24) (hWitness _ hHNeZero)) (hWitness _ hB0),
      order_mul13 (hWitness _ hErrorBound24) (hWitness _ hHNeZero), hValBOne, one_dim_and_order.2, hOrderHEq, hOrderXZero]
    have := hOrderYNonnegOfEq hYValEqE
    omega

theorem coordinate_ratio_identity {F : Type} [Field F] (ul uk el2 ek P cl ck : F) (h1 : ul ≠ 0)
    (h2 : uk ≠ 0) (h4 : ek ≠ 0) (h5 : P ≠ 0) (h7 : ck ≠ 0) :
    (el2 / ek) ^ 7 = ul / uk * (cl / ck + ((P ^ 2 * el2 ^ 7 / ul - cl) * ck -
      (P ^ 2 * ek ^ 7 / uk - ck) * cl) / ((P ^ 2 * ek ^ 7 / uk) * ck)) := by
  field_simp
  ring

theorem flat_coordinate_ratio_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : LocalSetup u S q0 q I) (hM : AdmissibleIndexChoice u S q0 I)
    (C : Choice u S q0 I) (d : S.Dir) {maxIndex7 l : Fin 4} (hkMem6 : maxIndex7 ∈ I)
    (hMaxIndex : S.projectedUnitValuation (u maxIndex7) = maxCoordValuation S.projectedUnitValuation u) (hlMem4 : l ∈ I) (hlMax2 : S.projectedUnitValuation (u l) = maxCoordValuation S.projectedUnitValuation u) (hklNe3 : maxIndex7 ≠ l)
    (hWeightedPowerEq : S.projectedUnitValuation (u maxIndex7 * C.E maxIndex7) ^ 7 * S.projectedUnitValuation (∏ i, u i) ^ 2 = maxCoordValuation S.projectedUnitValuation u ^ 8 * pairValuationSup D S.projectedUnitValuation u ^ 2)
    (hProductValue : S.projectedUnitValuation ((∏ i, u i) * sumLogDerivRatios D u ^ 7) = pairValuationSup D S.projectedUnitValuation u * maxCoordValuation S.projectedUnitValuation u ^ 4)
    (hLocalMaxIndex : S.w d (u maxIndex7) = maxCoordValuation (S.w d) u) {n : ℤ} (hn : 0 < n)
    (hnd : secondaryOrder (S.w d ((∏ i, u i) * sumLogDerivRatios D u ^ 7)) = 4 * secondaryOrder (maxCoordValuation (S.w d) u) + n)
    (hlMax : S.w d (u l) = maxCoordValuation (S.w d) u) :
    ∃ (κ : K) (η g r : F), u l * C.E l / (u maxIndex7 * C.E maxIndex7) = algebraMap K F κ + η ^ 8 * g + r ∧
      S.w d g ≤ 1 ∧ S.w d η ^ 14 ≤ orderScale2 n ∧ ZeroOrNegDim (S.w d r) := by
  have hs : NondegenerateSolution D u := hS.2.1
  have hu := hs.ne
  obtain ⟨hR, he0⟩ := flat_order_scale_comparison hS hM
  have hX := flat_neg_dim_comparison hS hM C
  set P := ∏ i, u i with hPEq
  set N := maxCoordValuation S.projectedUnitValuation u with hNSpec
  set e := pairValuationSup D S.projectedUnitValuation u with heDef
  set localMax := maxCoordValuation (S.w d) u with hMaxDef3
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have hMaxNeZero4 : N ≠ 0 := by rw [← hMaxIndex]; exact S.projectedUnitValuation.ne_zero_iff.mpr (hu maxIndex7)
  have hDirValNeZero : localMax ≠ 0 := by rw [← hLocalMaxIndex]; exact (S.w d).ne_zero_iff.mpr (hu maxIndex7)
  have hBaseAdmissible : ∀ k ∈ I, C.E k ≠ 0 := by
    intro k hk h
    have := (hX k).1 hk
    rw [h, zero_pow (by norm_num), mul_zero, zero_div, map_zero] at this
    exact pow_ne_zero 2 he0 this.symm
  have hScaledENeZero : ∀ k ∈ I, P ^ 2 * C.E k ^ 7 / u k ≠ 0 := fun k hk =>
    div_ne_zero (mul_ne_zero (pow_ne_zero _ hP0) (pow_ne_zero _ (hBaseAdmissible k hk))) (hu k)
  set A := u maxIndex7 * C.E maxIndex7 with hADef
  have hANeZero9 : A ≠ 0 := mul_ne_zero (hu maxIndex7) (hBaseAdmissible maxIndex7 hkMem6)
  have hAValNeZero : S.projectedUnitValuation A ≠ 0 := S.projectedUnitValuation.ne_zero_iff.mpr hANeZero9
  have hOrderXZero : ∀ k ∈ I, secondaryOrder (S.w d (P ^ 2 * C.E k ^ 7 / u k)) = 0 := fun k hk => by
    have := (hM.2.2.1 (C.σ k) (C.E k) (C.hAdmissiblePerm k) (by rw [C.fix k]; exact hk)).1 d
    rwa [C.fix k] at this
  have hConjugateNeZero : sumLogDerivRatios D u ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num), mul_zero, map_zero] at hProductValue
    exact mul_ne_zero he0 (pow_ne_zero _ hMaxNeZero4) hProductValue.symm
  have h2s : S.projectedUnitValuation (2 : F) < 1 := by
    have := S.small
    simpa using this
  have h2 : ZeroOrNegDim (S.w d 2) := by
    have := square_step_order_scale_bound S d one_ne_zero (x := (2 : F)) (by rwa [map_one])
    rwa [div_one] at this
  obtain ⟨i, j, hProdPerm, hpp, hb⟩ := flat_scaled_seventh_pow_strict_bound hS hM C hklNe3 hMaxIndex hlMax2
  set B := u l * C.E maxIndex7 + u maxIndex7 * C.E l with hBDef
  have hBlockApproxLtA : S.projectedUnitValuation (B - logDeriv2 D (u i / u j) * sumLogDerivRatios D u) < S.projectedUnitValuation A := by
    have h1 : S.projectedUnitValuation (B - logDeriv2 D (u i / u j) * sumLogDerivRatios D u) ^ 7 * S.projectedUnitValuation P ^ 2 ≤
        (S.projectedUnitValuation 2 * S.projectedUnitValuation A) ^ 7 * S.projectedUnitValuation P ^ 2 := by
      rw [mul_pow, mul_assoc, hWeightedPowerEq]
      exact hb
    exact lt_of_le_of_lt (le_of_seventh_pow_mul_le (pow_ne_zero _ (S.projectedUnitValuation.ne_zero_iff.mpr hP0)) h1)
      (mul_lt_of_lt_one_left (zero_lt_iff.mpr hAValNeZero) h2s)
  have t1 := square_step_order_scale_bound S d hANeZero9 hBlockApproxLtA
  have hom : S.w d (logDeriv2 D (u i / u j) * sumLogDerivRatios D u / A) ^ 7 ≤ orderScale2 n := by
    have hBlockRatioPowEq : (logDeriv2 D (u i / u j) * sumLogDerivRatios D u / A) ^ 7 =
        (u i * u j * logDeriv2 D (u i / u j) ^ 7 / u maxIndex7 ^ 2) * (P * sumLogDerivRatios D u ^ 7 / u maxIndex7 ^ 4) *
          (u l / u maxIndex7) / (P ^ 2 * C.E maxIndex7 ^ 7 / u maxIndex7) := by
      rw [hADef, hPEq, hProdPerm]
      have := hu i
      have := hu j
      have := hu l
      have := hu maxIndex7
      have := hBaseAdmissible maxIndex7 hkMem6
      field_simp
    rw [← map_pow, hBlockRatioPowEq]
    refine square_step_difference_neg_dim S d he0 ?_ ?_ ?_ ?_ ?_ ?_ ((hX maxIndex7).1 hkMem6) (hOrderXZero maxIndex7 hkMem6)
    · have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.projectedUnitValuation u c.1 c.2)
        (Finset.mem_univ (i, j))
      change pp D S.projectedUnitValuation u i j ≤ e at h
      rw [pp] at h
      rw [map_div₀, map_pow, hMaxIndex]
      exact h
    · intro h
      have h' : pp D S.projectedUnitValuation u i j = e := by
        rw [pp]
        rw [map_div₀, map_pow, hMaxIndex] at h
        exact h
      have := hpp h' d
      rw [pp] at this
      rw [map_div₀, map_pow, hLocalMaxIndex]
      exact this
    · rw [map_div₀, map_pow, hProductValue, hMaxIndex, mul_div_cancel_right₀ _ (pow_ne_zero _ hMaxNeZero4)]
    · rw [map_div₀, map_pow (S.w d) (u maxIndex7), valuation_order_div7 ((S.w d).ne_zero_iff.mpr (mul_ne_zero hP0
        (pow_ne_zero _ hConjugateNeZero))) (pow_ne_zero _ ((S.w d).ne_zero_iff.mpr (hu maxIndex7))),
        valuation_order_pow_nonzero ((S.w d).ne_zero_iff.mpr (hu maxIndex7)), hnd, hLocalMaxIndex]
      push_cast
      ring
    · rw [map_div₀, hlMax2, hMaxIndex, div_self hMaxNeZero4]
    · rw [map_div₀, hlMax, hLocalMaxIndex, div_self hDirValNeZero]
  have hBA : S.w d (B / A) ^ 7 ≤ orderScale2 n := by
    have e1 : B / A = (B - logDeriv2 D (u i / u j) * sumLogDerivRatios D u) / A + logDeriv2 D (u i / u j) * sumLogDerivRatios D u / A := by
      ring
    rw [e1]
    exact valuation_add_seventh_pow_le _ ((t1.pow_of_ne_zero2 (by norm_num)).lt_order_scale n).le hom
  have hConstantValue : ∀ k ∈ I, S.projectedUnitValuation (algebraMap K F (C.c k)) = e ^ 2 := fun k hk => by
    rw [← (hX k).1 hk]
    refine S.projectedUnitValuation.map_eq_of_sub_lt ?_
    rw [S.projectedUnitValuation.map_sub_swap]
    exact C.constants5 k hk
  have hc1 : S.projectedUnitValuation (algebraMap K F (C.c l / C.c maxIndex7)) = 1 := by
    rw [map_div₀, map_div₀, hConstantValue l hlMem4, hConstantValue maxIndex7 hkMem6, div_self (pow_ne_zero _ he0)]
  have hcd := square_step_seventh_pow_bound S d _ hc1
  have hc0 : ∀ k ∈ I, algebraMap K F (C.c k) ≠ 0 := fun k hk h => by
    have := hConstantValue k hk
    rw [h, map_zero] at this
    exact pow_ne_zero 2 he0 this.symm
  set scaledEl := P ^ 2 * C.E l ^ 7 / u l with hPointMap2
  set scaledEk := P ^ 2 * C.E maxIndex7 ^ 7 / u maxIndex7 with hPairMap2
  set cl := algebraMap K F (C.c l)
  set ck := algebraMap K F (C.c maxIndex7)
  have hδ : ZeroOrNegDim (S.w d (((scaledEl - cl) * ck - (scaledEk - ck) * cl) / (scaledEk * ck))) := by
    refine square_step_order_scale_bound S d (mul_ne_zero (hScaledENeZero maxIndex7 hkMem6) (hc0 maxIndex7 hkMem6)) ?_
    rw [map_mul, (hX maxIndex7).1 hkMem6, hConstantValue maxIndex7 hkMem6]
    refine lt_of_le_of_lt (S.projectedUnitValuation.map_sub _ _) (max_lt ?_ ?_)
    · rw [map_mul, hConstantValue maxIndex7 hkMem6]
      refine mul_lt_mul_of_pos_right ?_ (zero_lt_iff.mpr (pow_ne_zero _ he0))
      rw [← (hX l).1 hlMem4]
      exact C.constants5 l hlMem4
    · rw [map_mul, hConstantValue l hlMem4]
      refine mul_lt_mul_of_pos_right ?_ (zero_lt_iff.mpr (pow_ne_zero _ he0))
      rw [← (hX maxIndex7).1 hkMem6]
      exact C.constants5 maxIndex7 hkMem6
  have hXl := hScaledENeZero l hlMem4
  have hXk := hScaledENeZero maxIndex7 hkMem6
  have hScaledElNeZero := hc0 l hlMem4
  have hScaledEkNeZero := hc0 maxIndex7 hkMem6
  have hElNonneg := hBaseAdmissible l hlMem4
  have hEkNonneg := hBaseAdmissible maxIndex7 hkMem6
  have hul := hu l
  have hQuot2 := hu maxIndex7
  obtain ⟨κ, η, g, r, hr, hg1, hη, hLocalValueEq⟩ := square_step_sum_bound S d h2 (a := u l / u maxIndex7)
    (y := C.E l / C.E maxIndex7) (ratioError := ((scaledEl - cl) * ck - (scaledEk - ck) * cl) / (scaledEk * ck))
    (c := C.c l / C.c maxIndex7) hn (by rw [map_div₀, hlMax, hLocalMaxIndex, div_self hDirValNeZero]) hcd hδ
    (by
      rw [map_div₀]
      exact coordinate_ratio_identity _ _ _ _ _ _ _ hul hQuot2 hEkNonneg hP0 hScaledEkNeZero)
    (by
      have e1 : u l / u maxIndex7 + C.E l / C.E maxIndex7 = B / A := by
        rw [hBDef, hADef]
        field_simp
      rw [e1]
      exact hBA)
  refine ⟨κ, η, g, r, ?_, hg1, hη, hLocalValueEq⟩
  rw [← hr, hADef]
  field_simp

theorem square_quotient_identity {F : Type} [Field F] (g U E P : F) (hU : U ≠ 0) (hE : E ≠ 0)
    (hP : P ≠ 0) : (g ^ 2 / (U * E)) ^ 7 = (P * g ^ 7) ^ 2 / (U ^ 8 * (P ^ 2 * E ^ 7 / U)) := by
  field_simp

theorem flat_square_quotient_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : LocalSetup u S q0 q I)
    (hM : AdmissibleIndexChoice u S q0 I) (C : Choice u S q0 I)
    (hg : ¬ S.projectedUnitValuation (sumLogDerivRatios D u) ^ 28 * S.projectedUnitValuation (∏ i, u i) ^ 4 < combinedScale2 D S.projectedUnitValuation u)
    (hsq : S.projectedUnitValuation (sumLogDerivRatios D u ^ 2 + ∑ k ∈ Finset.univ.filter (fun k => S.projectedUnitValuation (u k) = maxCoordValuation S.projectedUnitValuation u),
      u k * C.E k) ^ 14 * S.projectedUnitValuation (∏ i, u i) ^ 4 < combinedScale2 D S.projectedUnitValuation u)
    (d : S.Dir) (hd : 4 * secondaryOrder (maxCoordValuation (S.w d) u) < secondaryOrder (S.w d ((∏ i, u i) * sumLogDerivRatios D u ^ 7)))
    (hat : ∀ k ∈ I, S.projectedUnitValuation (u k) = maxCoordValuation S.projectedUnitValuation u → secondaryOrder (S.w d (u k)) = secondaryOrder (maxCoordValuation (S.w d) u)) :
    False := by
  have hs : NondegenerateSolution D u := hS.2.1
  have hu := hs.ne
  obtain ⟨maxIndex7, hkMem6, hMaxIndex, hgA, hErrLt2, hAn, -, hWeightedPowerEq⟩ := flat_strict_order_scale_bound hS hM C hg hsq
  obtain ⟨-, he0⟩ := flat_order_scale_comparison hS hM
  have hX := flat_neg_dim_comparison hS hM C
  set P := ∏ i, u i with hPEq
  set N := maxCoordValuation S.projectedUnitValuation u with hNSpec
  set e := pairValuationSup D S.projectedUnitValuation u with heDef
  set localMax := maxCoordValuation (S.w d) u with hMaxDef3
  set L := Finset.univ.filter (fun k => S.projectedUnitValuation (u k) = N) with hLDef
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have hMaxNeZero4 : N ≠ 0 := by rw [← hMaxIndex]; exact S.projectedUnitValuation.ne_zero_iff.mpr (hu maxIndex7)
  have hBaseAdmissible : C.E maxIndex7 ≠ 0 := by
    intro h
    have := (hX maxIndex7).1 hkMem6
    rw [h, zero_pow (by norm_num), mul_zero, zero_div, map_zero] at this
    exact pow_ne_zero 2 he0 this.symm
  set A := u maxIndex7 * C.E maxIndex7 with hADef
  have hANeZero9 : A ≠ 0 := mul_ne_zero (hu maxIndex7) hBaseAdmissible
  have hProductValue : S.projectedUnitValuation (P * sumLogDerivRatios D u ^ 7) = e * N ^ 4 := by
    have h1 : S.projectedUnitValuation (sumLogDerivRatios D u) ^ 14 * S.projectedUnitValuation P ^ 2 = N ^ 8 * e ^ 2 := by
      rw [← hWeightedPowerEq, ← hgA, map_pow, ← pow_mul]
    have h2 : S.projectedUnitValuation (P * sumLogDerivRatios D u ^ 7) ^ 2 = (e * N ^ 4) ^ 2 := by
      rw [map_mul, map_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
        show (7 : ℕ) * 2 = 14 from rfl, show (4 : ℕ) * 2 = 8 from rfl, mul_comm (S.projectedUnitValuation P ^ 2), h1,
        mul_comm]
    exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp h2
  have hLocalMaxIndex : S.w d (u maxIndex7) = localMax := square_step_difference_bound S u hu d hMaxIndex (hat maxIndex7 hkMem6 hMaxIndex)
  have hunit : ∀ l ∈ I, S.projectedUnitValuation (u l) = N → S.w d (u l) = localMax := fun l hl hlMax2 =>
    square_step_difference_bound S u hu d hlMax2 (hat l hl hlMax2)
  set n := secondaryOrder (S.w d (P * sumLogDerivRatios D u ^ 7)) - 4 * secondaryOrder localMax with hnEq2
  have hn : 0 < n := by omega
  have hnd : secondaryOrder (S.w d (P * sumLogDerivRatios D u ^ 7)) = 4 * secondaryOrder localMax + n := by omega
  have hScaledEkOrderZero : secondaryOrder (S.w d (P ^ 2 * C.E maxIndex7 ^ 7 / u maxIndex7)) = 0 := by
    have := (hM.2.2.1 (C.σ maxIndex7) (C.E maxIndex7) (C.hAdmissiblePerm maxIndex7) (by rw [C.fix maxIndex7]; exact hkMem6)).1 d
    rwa [C.fix maxIndex7] at this
  have hRatioPow4 : S.w d (sumLogDerivRatios D u ^ 2 / A) ^ 7 = orderScale2 (2 * n) := by
    rw [← map_pow, hADef, square_quotient_identity _ _ _ _ (hu maxIndex7) hBaseAdmissible hP0]
    exact square_step_sum_neg_dim S d he0 hMaxNeZero4 hProductValue hMaxIndex ((hX maxIndex7).1 hkMem6) (by rw [hLocalMaxIndex]; exact hnd) hScaledEkOrderZero
  have hLocalWitnesses : ∀ l, ∃ (κ : K) (η g r : F), l ∈ I → S.projectedUnitValuation (u l) = N →
      u l * C.E l / A = algebraMap K F κ + η ^ 8 * g + r ∧ S.w d g ≤ 1 ∧
        S.w d η ^ 14 ≤ orderScale2 n ∧ ZeroOrNegDim (S.w d r) := by
    intro l
    by_cases hklNe3 : maxIndex7 = l
    · refine ⟨1, 0, 0, 0, fun _ _ => ⟨?_, by simp, ?_, Or.inl (by simp)⟩⟩
      · rw [← hklNe3, div_self hANeZero9]
        simp
      · rw [map_zero, zero_pow (by norm_num)]
        exact zero_le
    · by_cases hl : l ∈ I ∧ S.projectedUnitValuation (u l) = N
      · obtain ⟨κ, η, g, r, h⟩ := flat_coordinate_ratio_bound hS hM C d hkMem6 hMaxIndex hl.1 hl.2 hklNe3 hWeightedPowerEq hProductValue
          hLocalMaxIndex hn hnd (hunit l hl.1 hl.2)
        exact ⟨κ, η, g, r, fun _ _ => h⟩
      · exact ⟨0, 0, 0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ hl⟩
  choose κ η g r hLocalWitnesses using hLocalWitnesses
  set J := L.filter (fun k => k ∈ I) with hJDef2
  set J' := L.filter (fun k => k ∉ I) with hJPrimeDef
  have hsplit : ∑ k ∈ L, u k * C.E k = ∑ k ∈ J, u k * C.E k + ∑ k ∈ J', u k * C.E k :=
    (Finset.sum_filter_add_sum_filter_not L _ _).symm
  have hIndexJ : ∀ k ∈ J, k ∈ I ∧ S.projectedUnitValuation (u k) = N := fun k hk => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hk
    exact ⟨h2, (Finset.mem_filter.mp h1).2⟩
  have hJ' : ∀ k ∈ J', k ∉ I ∧ S.projectedUnitValuation (u k) = N := fun k hk => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hk
    exact ⟨h2, (Finset.mem_filter.mp h1).2⟩
  set err := sumLogDerivRatios D u ^ 2 + ∑ k ∈ L, u k * C.E k with hScaleDef
  have hErrSmall2 : ZeroOrNegDim (S.w d (err / A)) := square_step_order_scale_bound S d hANeZero9 hErrLt2
  have hSumSmall : ZeroOrNegDim (S.w d ((∑ k ∈ J', u k * C.E k) / A)) := by
    rw [Finset.sum_div]
    exact zero_or_neg_dim_valuation_sum _ _ _ fun k hk =>
      square_step_order_scale_bound S d hANeZero9 (hAn k (hJ' k hk).2 (hJ' k hk).1)
  have hRemainderSumZeroOrNegDim : ZeroOrNegDim (S.w d (∑ k ∈ J, r k)) :=
    zero_or_neg_dim_valuation_sum _ _ _ fun k hk => (hLocalWitnesses k (hIndexJ k hk).1 (hIndexJ k hk).2).2.2.2
  set normalizedErrRemainder := err / A - (∑ k ∈ J', u k * C.E k) / A - ∑ k ∈ J, r k with hSumEq25
  have hWeightedSmall : ZeroOrNegDim (S.w d normalizedErrRemainder) :=
    zero_or_neg_dim_valuation_sub _ (zero_or_neg_dim_valuation_sub _ hErrSmall2 hSumSmall) hRemainderSumZeroOrNegDim
  set etaPowerSum := ∑ k ∈ J, η k ^ 8 * g k with hTDef3
  have hValueUnchanged : orderScale2 n ^ 4 = orderScale2 (4 * n) := by
    rw [order_scale_pow]
    norm_num
  have hHs : S.w d etaPowerSum ^ 7 ≤ orderScale2 (4 * n) := by
    refine valuation_sum_seventh_pow_le _ _ _ fun k hk => ?_
    obtain ⟨-, hg1, hη, -⟩ := hLocalWitnesses k (hIndexJ k hk).1 (hIndexJ k hk).2
    have e1 : S.w d (η k ^ 8 * g k) ^ 7 = S.w d (η k) ^ 56 * S.w d (g k) ^ 7 := by
      rw [map_mul, map_pow, mul_pow, ← pow_mul]
    have e2 : S.w d (η k) ^ 56 = (S.w d (η k) ^ 14) ^ 4 := by rw [← pow_mul]
    calc S.w d (η k ^ 8 * g k) ^ 7 = S.w d (η k) ^ 56 * S.w d (g k) ^ 7 := e1
      _ ≤ S.w d (η k) ^ 56 := mul_le_of_le_one_right' (pow_le_one' hg1 7)
      _ = (S.w d (η k) ^ 14) ^ 4 := e2
      _ ≤ orderScale2 n ^ 4 := pow_le_pow_left₀ zero_le hη 4
      _ = orderScale2 (4 * n) := hValueUnchanged
  have hsum : ∑ k ∈ J, u k * C.E k / A = algebraMap K F (∑ k ∈ J, κ k) + etaPowerSum + ∑ k ∈ J, r k := by
    rw [map_sum, hTDef3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk => (hLocalWitnesses k (hIndexJ k hk).1 (hIndexJ k hk).2).1
  have key : sumLogDerivRatios D u ^ 2 / A = normalizedErrRemainder - algebraMap K F (∑ k ∈ J, κ k) - etaPowerSum := by
    have h0 : sumLogDerivRatios D u ^ 2 = err - (∑ k ∈ J, u k * C.E k) - ∑ k ∈ J', u k * C.E k := by
      rw [hScaleDef, hsplit]
      ring
    have h1 : sumLogDerivRatios D u ^ 2 / A = err / A - (∑ k ∈ J', u k * C.E k) / A -
        ∑ k ∈ J, u k * C.E k / A := by
      rw [← Finset.sum_div, h0]
      ring
    rw [h1, hsum, hSumEq25]
    ring
  have hκ : ZeroOrNegDim (S.w d (algebraMap K F (∑ k ∈ J, κ k))) := by
    apply square_step_neg_dim_bound S d
    have hSquareRewrite : algebraMap K F (∑ k ∈ J, κ k) = normalizedErrRemainder - etaPowerSum - sumLogDerivRatios D u ^ 2 / A := by
      rw [key]
      ring
    rw [hSquareRewrite]
    have h5 : S.w d (sumLogDerivRatios D u ^ 2 / A) < 1 := by
      have : S.w d (sumLogDerivRatios D u ^ 2 / A) ^ 7 < 1 ^ 7 := by
        rw [hRatioPow4, one_pow, ← order_scale_zero]
        exact order_scale_strict_anti (by omega)
      exact lt_of_pow_lt_pow_left₀ 7 zero_le this
    have hPowBound44 : S.w d etaPowerSum < 1 := by
      have : S.w d etaPowerSum ^ 7 < 1 ^ 7 := by
        rw [one_pow, ← order_scale_zero]
        exact lt_of_le_of_lt hHs (order_scale_strict_anti (by omega))
      exact lt_of_pow_lt_pow_left₀ 7 zero_le this
    exact lt_of_le_of_lt ((S.w d).map_sub _ _)
      (max_lt (lt_of_le_of_lt ((S.w d).map_sub _ _) (max_lt hWeightedSmall.lt_one2 hPowBound44)) h5)
  have hfin : S.w d (sumLogDerivRatios D u ^ 2 / A) ^ 7 ≤ orderScale2 (4 * n) := by
    rw [key]
    exact valuation_sub_seventh_pow_le _ (valuation_sub_seventh_pow_le _
      ((hWeightedSmall.pow_of_ne_zero2 (by norm_num)).lt_order_scale _).le
      ((hκ.pow_of_ne_zero2 (by norm_num)).lt_order_scale _).le) hHs
  rw [hRatioPow4] at hfin
  exact absurd hfin (not_le.mpr (order_scale_strict_anti (by omega)))

theorem one_le_of_dim_nonneg_order_zero2 {γ : Γ} (h0 : γ ≠ 0) (hl : 0 ≤ size2 γ) (ho : secondaryOrder γ = 0) : 1 ≤ γ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hl ho
  refine WithZero.one_le_coe.mpr ?_
  show (0 : ℝ ×ₗ ℤ) ≤ Multiplicative.toAdd x
  rcases hl.lt_or_eq with h | h
  · exact (Prod.Lex.le_iff).mpr (Or.inl h)
  · exact (Prod.Lex.le_iff).mpr (Or.inr ⟨h, le_of_eq ho.symm⟩)

theorem lt_one_of_dim_neg8 {γ : Γ} (hl : size2 γ < 0) : γ < 1 := by
  by_contra h
  have h1 := dim_le_of_value_le one_ne_zero (not_lt.mp h)
  have h2 : size2 (1 : Γ) = 0 := by simp [size2]; rfl
  linarith

theorem square_step_unit_comparison {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) {x z : F} (h : S.projectedUnitValuation z < S.projectedUnitValuation x) (d : S.Dir) :
    S.w d z < S.w d x := by
  have hx : x ≠ 0 := fun e => by simp [e] at h
  by_cases hz : z = 0
  · rw [hz, map_zero]
    exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hx)
  have hq : z / x ≠ 0 := div_ne_zero hz hx
  have h1 : S.projectedUnitValuation (z / x) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (S.projectedUnitValuation.ne_zero_iff.mpr hx))]
    exact h
  have hl : size2 (S.projectedUnitValuation (z / x)) < 0 := by
    by_contra h2
    exact absurd h1
      (not_lt.mpr (one_le_of_dim_nonneg_order_zero2 (S.projectedUnitValuation.ne_zero_iff.mpr hq) (not_lt.mp h2) (S.real2 _)))
  rw [← S.size d] at hl
  have h2 := lt_one_of_dim_neg8 hl
  rwa [map_div₀, div_lt_one₀ (zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hx))] at h2

theorem order_pow_nonzero {a : Γ} (ha : a ≠ 0) (n : ℕ) : secondaryOrder (a ^ n) = n * secondaryOrder a := by
  induction n with
  | zero => simp [secondaryOrder]; rfl
  | succ n ih =>
    rw [pow_succ, order_mul13 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem valuation_seventh_pow_sum_le {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (h : w y = w x) : w (x ^ 7 + y ^ 7) ≤ w (x + y) * w x ^ 6 := by
  have e : x ^ 7 + y ^ 7 = (x + y) * (x ^ 6 * y ^ 0 - x ^ 5 * y ^ 1 + x ^ 4 * y ^ 2 -
      x ^ 3 * y ^ 3 + x ^ 2 * y ^ 4 - x ^ 1 * y ^ 5 + x ^ 0 * y ^ 6) := by ring
  have hk : ∀ k m : ℕ, k + m = 6 → w (x ^ k * y ^ m) ≤ w x ^ 6 := fun k m hkmNe => by
    rw [map_mul, map_pow, map_pow, h, ← pow_add, hkmNe]
  rw [e, map_mul]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  exact w.map_add_le (w.map_sub_le (w.map_add_le (w.map_sub_le (w.map_add_le (w.map_sub_le
    (hk 6 0 rfl) (hk 5 1 rfl)) (hk 4 2 rfl)) (hk 3 3 rfl)) (hk 2 4 rfl)) (hk 1 5 rfl))
    (hk 0 6 rfl)

theorem seventh_pow_derivative_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hq : ∀ x, w (q x) ≤ w x ^ 2)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : w (quadraticSymbol D δ q g h) ≤ size D w δ g h ^ 2 := by
  have hIndexJ : w (halfSymbol D δ g h) ≤ size D w δ g h := le_max_left _ _
  have hG : w (logDeriv2 D g) ≤ size D w δ g h := le_trans (le_max_left _ _) (le_max_right _ _)
  have hH : w (logDeriv2 D h) ≤ size D w δ g h := le_trans (le_max_right _ _) (le_max_right _ _)
  have hQuadraticRatioLeOne : ∀ x, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := fun x hx => by
    rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero _ (w.ne_zero_iff.mpr hx)))]
    exact hq x
  unfold quadraticSymbol
  refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
  · rw [map_pow]
    exact pow_le_pow_left' hIndexJ 2
  · rw [map_mul, map_pow, ← one_mul (size D w δ g h ^ 2)]
    exact mul_le_mul' (hQuadraticRatioLeOne g hg) (pow_le_pow_left' hH 2)
  · rw [map_mul, map_pow, ← one_mul (size D w δ g h ^ 2)]
    exact mul_le_mul' (hQuadraticRatioLeOne h hh) (pow_le_pow_left' hG 2)
  · rw [map_mul, sq]
    exact mul_le_mul' hG hH

theorem log_deriv_seventh_pow {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : IsApproximateDerivation2 2 w δ) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) : size D w δ (-g) (-h) ≤ size D w δ g h := by
  have h2 : (2 : F) ≠ 0 := by
    have : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [this]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have hom : ∀ x : F, logDeriv2 D (-x) = logDeriv2 D x := fun x => by
    unfold logDeriv2
    rw [map_neg, neg_div_neg_eq]
  have d0 : δ 0 = 0 := by
    have := hA.mul 0 0
    simpa using this
  have key : ∀ x : F, x ≠ 0 → w ((δ (-x) + δ x) / (2 * x)) ≤ 1 := by
    intro x hx
    have ha := hA.add x (-x)
    have e : δ (x + -x) - δ x - δ (-x) = -(δ (-x) + δ x) := by
      rw [add_neg_cancel, d0]
      ring
    rw [e, Valuation.map_neg, Valuation.map_neg, max_self] at ha
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr (w.ne_zero_iff.mpr (mul_ne_zero h2 hx))),
      map_mul]
    exact ha
  have e : halfSymbol D δ (-g) (-h) = halfSymbol D δ g h + (δ (-h) + δ h) / (2 * h) * logDeriv2 D g -
      (δ (-g) + δ g) / (2 * g) * logDeriv2 D h := by
    unfold halfSymbol symbol logDeriv2
    rw [map_neg, map_neg]
    field_simp
    ring
  unfold size
  rw [hom, hom]
  refine max_le ?_ (le_max_right _ _)
  rw [e]
  refine w.map_sub_le (w.map_add_le (le_max_left _ _) ?_) ?_
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (key h hh)).trans
      (le_trans (le_max_left _ _) (le_max_right _ _))
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (key g hg)).trans
      (le_trans (le_max_right _ _) (le_max_right _ _))

theorem mul_max_seventh_pow_le {t a b J : Γ} (ha : t * a ^ 7 ≤ J) (hb : t * b ^ 7 ≤ J) :
    t * max a b ^ 7 ≤ J := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem strict_bound_of_scaled_seventh_pow {t M J : Γ} (htPos6 : 0 < t) (htBound11 : t < 1) (hIndexJ : 0 < J)
    (hM : t * M ^ 7 ≤ J) : t * (t * M ^ 2) ^ 7 < J ^ 2 := by
  have e : t * (t * M ^ 2) ^ 7 = t ^ 6 * (t * M ^ 7) ^ 2 := by
    simp only [mul_pow, ← pow_mul]
    rw [show t * (t ^ 7 * M ^ (2 * 7)) = t ^ 8 * M ^ 14 by rw [← mul_assoc, ← pow_succ']]
    rw [show t ^ 6 * (t ^ 2 * M ^ (7 * 2)) = t ^ 8 * M ^ 14 by rw [← mul_assoc, ← pow_add]]
  rw [e]
  calc t ^ 6 * (t * M ^ 7) ^ 2 ≤ t ^ 6 * J ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left' hM 2) zero_le
    _ < J ^ 2 := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hIndexJ.ne'))
      (pow_lt_one₀ htPos6.le htBound11 (by norm_num))

theorem seventh_pow_log_deriv_identity {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hA : IsApproximateDerivation2 2 w δ)
    (hq : ∀ x, w (q x) ≤ w x ^ 2) (v : Fin 4 → F) (hWitness : ∀ i, v i ≠ 0) (J : Γ)
    (h0 : w (v 0) < maxCoordValuation w v) (h1 : w (v 1) = maxCoordValuation w v) (h2 : w (v 2) = maxCoordValuation w v)
    (h3 : w (v 3) = maxCoordValuation w v) (hep : pairValuationSup D w v < J) (hjk : normalizedRankWeight D w δ (v ∘ swap 0 2) ≤ J) :
    nu2 w v (v 0 * auxiliaryExpression D δ q (v ∘ swap 0 2) / v 2 ^ 2 + logDeriv2 D (v 1 / v 3) * sumLogDerivRatios D v / v 2) <
      J ^ 14 := by
  have hN : maxCoordValuation w v ≠ 0 := h1 ▸ w.ne_zero_iff.mpr (hWitness 1)
  have hs0 : w (v 0) ≠ 0 := w.ne_zero_iff.mpr (hWitness 0)
  obtain ⟨t, ht⟩ : ∃ t, t = w (v 0) / maxCoordValuation w v := ⟨_, rfl⟩
  have htPos6 : 0 < t := ht ▸ zero_lt_iff.mpr (div_ne_zero hs0 hN)
  have htBound11 : t < 1 := by
    rw [ht, div_lt_one₀ (zero_lt_iff.mpr hN)]
    exact h0
  have hSizeNeZero2 : 0 < J := lt_of_le_of_lt zero_le hep
  have hpe : ∀ i j, pp D w v i j ≤ pairValuationSup D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have hpp : ∀ i j, pp D w v i j ≤ J := fun i j => le_trans (hpe i j) hep.le
  have hPairOneThreeEq : pp D w v 1 3 = w (logDeriv2 D (v 1 / v 3)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h1, h3]
    field_simp
  have hPairTwoThree2 : pp D w v 2 3 = w (logDeriv2 D (v 2 / v 3)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h2, h3]
    field_simp
  have hPairZeroThreeEq : pp D w v 0 3 = t * w (logDeriv2 D (v 0 / v 3)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h3, ht]
    field_simp
  have hFirstPairEq2 : pp D w v 0 1 = t * w (logDeriv2 D (v 0 / v 1)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h1, ht]
    field_simp
  have s1 : (swap 0 2 : Perm (Fin 4)) 1 = 1 := by decide
  have s2 : (swap 0 2 : Perm (Fin 4)) 2 = 0 := by decide
  have hSwapFixesThree : (swap 0 2 : Perm (Fin 4)) 3 = 3 := by decide
  have hP : w (∏ i, v i) = w (v 0) * maxCoordValuation w v * maxCoordValuation w v * maxCoordValuation w v := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h1, h2, h3]
  have hSwapEq2 : normalizedRankWeight D w δ (v ∘ swap 0 2) = t * w (halfSymbol D δ (v 1 / v 3) (v 0 / v 3)) ^ 7 := by
    have hp : ∏ i, (v ∘ swap 0 2) i = ∏ i, v i := Equiv.prod_comp (swap 0 2) v
    rw [normalizedRankWeight, maxValuation_comp_perm, hp]
    simp only [Function.comp_apply, s1, s2, hSwapFixesThree]
    rw [map_mul, map_pow, hP, ht]
    field_simp
  have hM : t * size D w δ (v 1 / v 3) (v 0 / v 3) ^ 7 ≤ J := by
    unfold size
    refine mul_max_seventh_pow_le (hSwapEq2 ▸ hjk) (mul_max_seventh_pow_le ?_ (hPairZeroThreeEq ▸ hpp 0 3))
    refine le_trans (mul_le_of_le_one_left' htBound11.le) ?_
    exact hPairOneThreeEq ▸ hpp 1 3
  have hga : t * w (sumLogDerivRatios D v) ^ 7 ≤ pairValuationSup D w v := by
    have hle : w (sumLogDerivRatios D v) ≤ max (w (logDeriv2 D (v 0 / v 1))) (w (logDeriv2 D (v 2 / v 3))) :=
      w.map_add _ _
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left' hle 7) zero_le) ?_
    refine mul_max_seventh_pow_le (hFirstPairEq2 ▸ hpe 0 1) ?_
    exact le_trans (mul_le_of_le_one_left' htBound11.le) (hPairTwoThree2 ▸ hpe 2 3)
  have hBlockPowLe : w (logDeriv2 D (v 1 / v 3)) ^ 7 ≤ pairValuationSup D w v := hPairOneThreeEq ▸ hpe 1 3
  have hgNeZero11 : v 1 / v 3 ≠ 0 := div_ne_zero (hWitness 1) (hWitness 3)
  have g1 : v 0 / v 3 ≠ 0 := div_ne_zero (hWitness 0) (hWitness 3)
  have hH : w (auxiliaryExpression D δ q (v ∘ swap 0 2)) ≤ size D w δ (v 1 / v 3) (v 0 / v 3) ^ 2 := by
    have e : auxiliaryExpression D δ q (v ∘ swap 0 2) = quadraticSymbol D δ q (-(v 1 / v 3)) (-(v 0 / v 3)) := by
      simp only [auxiliaryExpression, Function.comp_apply, s1, s2, hSwapFixesThree, neg_div]
    rw [e]
    exact le_trans (seventh_pow_derivative_bound D w δ q hq (neg_ne_zero.mpr hgNeZero11) (neg_ne_zero.mpr g1))
      (pow_le_pow_left' (log_deriv_seventh_pow D w δ hA hgNeZero11 g1) 2)
  have hScaledSumBound : maxCoordValuation w v * w (v 0 * auxiliaryExpression D δ q (v ∘ swap 0 2) / v 2 ^ 2 +
      logDeriv2 D (v 1 / v 3) * sumLogDerivRatios D v / v 2) ≤ max (t * w (auxiliaryExpression D δ q (v ∘ swap 0 2)))
      (w (logDeriv2 D (v 1 / v 3)) * w (sumLogDerivRatios D v)) := by
    have hle : w (v 0 * auxiliaryExpression D δ q (v ∘ swap 0 2) / v 2 ^ 2 +
        logDeriv2 D (v 1 / v 3) * sumLogDerivRatios D v / v 2) ≤ max (w (v 0 * auxiliaryExpression D δ q (v ∘ swap 0 2) / v 2 ^ 2))
        (w (logDeriv2 D (v 1 / v 3) * sumLogDerivRatios D v / v 2)) := w.map_add _ _
    have hScaledHeightValEq : maxCoordValuation w v * w (v 0 * auxiliaryExpression D δ q (v ∘ swap 0 2) / v 2 ^ 2) =
        t * w (auxiliaryExpression D δ q (v ∘ swap 0 2)) := by
      rw [map_div₀, map_mul, map_pow, h2, ht]
      field_simp
    have hScaledBlockValEq : maxCoordValuation w v * w (logDeriv2 D (v 1 / v 3) * sumLogDerivRatios D v / v 2) =
        w (logDeriv2 D (v 1 / v 3)) * w (sumLogDerivRatios D v) := by
      rw [map_div₀, map_mul, h2]
      field_simp
    rw [← hScaledHeightValEq, ← hScaledBlockValEq, ← mul_max]
    exact mul_le_mul_of_nonneg_left hle zero_le
  have exists_bounded_augmented_index : ∀ E, nu2 w v E = (t * (maxCoordValuation w v * w E) ^ 7) ^ 7 := by
    intro E
    rw [nu2, map_div₀, map_mul, map_pow, map_pow, hP, ht]
    field_simp
  rw [exists_bounded_augmented_index, show J ^ 14 = (J ^ 2) ^ 7 by rw [← pow_mul]]
  refine pow_lt_pow_left₀ ?_ zero_le (by norm_num)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left' hScaledSumBound 7) zero_le) ?_
  rcases le_total (t * w (auxiliaryExpression D δ q (v ∘ swap 0 2))) (w (logDeriv2 D (v 1 / v 3)) * w (sumLogDerivRatios D v))
    with h | h
  · rw [max_eq_right h]
    have e : t * (w (logDeriv2 D (v 1 / v 3)) * w (sumLogDerivRatios D v)) ^ 7 =
        (t * w (sumLogDerivRatios D v) ^ 7) * w (logDeriv2 D (v 1 / v 3)) ^ 7 := by
      rw [mul_pow, mul_comm (w (logDeriv2 D (v 1 / v 3)) ^ 7), mul_assoc]
    rw [e]
    calc (t * w (sumLogDerivRatios D v) ^ 7) * w (logDeriv2 D (v 1 / v 3)) ^ 7 ≤ pairValuationSup D w v * pairValuationSup D w v :=
          mul_le_mul' hga hBlockPowLe
      _ = pairValuationSup D w v ^ 2 := (sq _).symm
      _ < J ^ 2 := pow_lt_pow_left₀ hep zero_le (by norm_num)
  · rw [max_eq_left h]
    refine lt_of_le_of_lt ?_ (strict_bound_of_scaled_seventh_pow htPos6 htBound11 hSizeNeZero2 hM)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left' (mul_le_mul_of_nonneg_left hH zero_le) 7) zero_le

theorem scaled_seventh_derivative_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (hWitness : ∀ i, v i ≠ 0)
    (h0 : w (v 0) = maxCoordValuation w v) (h1 : w (v 1) = maxCoordValuation w v) (h3 : w (v 3) = maxCoordValuation w v) :
    w (∏ i, v i) ^ 2 / maxCoordValuation w v * w (logDeriv2 D (v 2 / v 3) * sumLogDerivRatios D v / v 1) ^ 7 ≤ pairValuationSup D w v ^ 2 := by
  have hN : maxCoordValuation w v ≠ 0 := h1 ▸ w.ne_zero_iff.mpr (hWitness 1)
  have hValTwoLeMax : w (v 2) ≤ maxCoordValuation w v := Finset.le_sup (f := fun k => w (v k)) (Finset.mem_univ 2)
  obtain ⟨t, ht⟩ : ∃ t, t = w (v 2) / maxCoordValuation w v := ⟨_, rfl⟩
  have htBound11 : t ≤ 1 := by
    rw [ht, div_le_one₀ (zero_lt_iff.mpr hN)]
    exact hValTwoLeMax
  have hpe : ∀ i j, pp D w v i j ≤ pairValuationSup D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have hFirstPairEq2 : pp D w v 0 1 = w (logDeriv2 D (v 0 / v 1)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h0, h1]
    field_simp
  have hPairTwoThree2 : pp D w v 2 3 = t * w (logDeriv2 D (v 2 / v 3)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h3, ht]
    field_simp
  have hga : t * w (sumLogDerivRatios D v) ^ 7 ≤ pairValuationSup D w v := by
    have hle : w (sumLogDerivRatios D v) ≤ max (w (logDeriv2 D (v 0 / v 1))) (w (logDeriv2 D (v 2 / v 3))) :=
      w.map_add _ _
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left' hle 7) zero_le) ?_
    refine mul_max_seventh_pow_le ?_ (hPairTwoThree2 ▸ hpe 2 3)
    exact le_trans (mul_le_of_le_one_left' htBound11) (hFirstPairEq2 ▸ hpe 0 1)
  have hP : w (∏ i, v i) = maxCoordValuation w v * maxCoordValuation w v * w (v 2) * maxCoordValuation w v := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h0, h1, h3]
  have e : w (∏ i, v i) ^ 2 / maxCoordValuation w v * w (logDeriv2 D (v 2 / v 3) * sumLogDerivRatios D v / v 1) ^ 7 =
      (t * w (logDeriv2 D (v 2 / v 3)) ^ 7) * (t * w (sumLogDerivRatios D v) ^ 7) := by
    rw [hP, map_div₀, map_mul, h1, ht]
    field_simp
  rw [e, sq]
  exact mul_le_mul' (hPairTwoThree2 ▸ hpe 2 3) hga

theorem valuation_unit_pair_bound {F : Type} [Field F] (w : Valuation F Γ) {x y c c' : F}
    (hx : w x = 1) (hy : w y = 1) (hc : w (x - c) < 1) (hc' : w (y - c') < 1) :
    w (x / y - c / c') < 1 := by
  have hConstantValue : w c = 1 := by
    have e : c = x - (x - c) := by ring
    rw [e, w.map_sub_eq_of_lt_left (by rw [hx]; exact hc), hx]
  have hCPrimeValOne : w c' = 1 := by
    have e : c' = y - (y - c') := by ring
    rw [e, w.map_sub_eq_of_lt_left (by rw [hy]; exact hc'), hy]
  have hyNeZero : y ≠ 0 := fun e => by simp [e] at hy
  have c0 : c' ≠ 0 := fun e => by simp [e] at hCPrimeValOne
  have e : x / y - c / c' = ((x - c) * c' - c * (y - c')) / (y * c') := by
    field_simp
    ring
  rw [e, map_div₀, map_mul, hy, hCPrimeValOne, mul_one, div_one]
  refine w.map_sub_lt ?_ ?_
  · rw [map_mul, hCPrimeValOne, mul_one]
    exact hc
  · rw [map_mul, hConstantValue, one_mul]
    exact hc'

theorem exists_two_indices_outside_pair : ∀ (k a : Fin 4), k ≠ a →
    ∃ x y : Fin 4, x ≠ y ∧ x ≠ k ∧ x ≠ a ∧ y ≠ k ∧ y ≠ a := by
  decide

theorem exists_perm_with_prescribed_triple : ∀ (k a c : Fin 4), k ≠ a → k ≠ c → a ≠ c →
    ∃ σ : Perm (Fin 4), σ 0 = k ∧ σ 1 = a ∧ σ 3 = c := by
  decide

theorem flat_distinct_indices_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : LocalSetup u S q0 q I)
    (hI : I.Nonempty) (hz : ¬ HasSubmaximalPairing D S.projectedUnitValuation u)
    (hB : ∀ (σ : Perm (Fin 4)) E, IsAdmissibleAuxiliaryValue D S.projectedUnitValuation S.δ0 q0 (u ∘ σ) E →
      (σ 0 ∈ I → nu2 S.projectedUnitValuation (u ∘ σ) E = pairingGrowth D S.projectedUnitValuation S.δ0 u) ∧
        (σ 0 ∉ I → nu2 S.projectedUnitValuation (u ∘ σ) E < pairingGrowth D S.projectedUnitValuation S.δ0 u))
    (hR : ∀ (σ : Perm (Fin 4)) E, IsAdmissibleAuxiliaryValue D S.projectedUnitValuation S.δ0 q0 (u ∘ σ) E → σ 0 ∈ I →
      (∀ d, secondaryOrder (S.w d ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0))) = 0) ∧
        ∃ c : K, S.projectedUnitValuation ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0) - algebraMap K F c) <
          S.projectedUnitValuation ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)))
    (hP : ∀ i j, pp D S.projectedUnitValuation u i j = pairValuationSup D S.projectedUnitValuation u → ∀ d, 0 ≤ secondaryOrder (pp D (S.w d) u i j))
    (hK : ∀ σ : Perm (Fin 4), S.projectedUnitValuation (u (σ 0)) = maxCoordValuation S.projectedUnitValuation u → S.projectedUnitValuation (u (σ 1)) = maxCoordValuation S.projectedUnitValuation u →
      S.projectedUnitValuation (u (σ 3)) = maxCoordValuation S.projectedUnitValuation u →
      S.projectedUnitValuation ((∏ i, u i) ^ 2 * (auxiliaryExpression D S.δ0 q0 (u ∘ σ) / u (σ 0) +
        u (σ 0) * auxiliaryExpression D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1) ^ 2 -
        logDeriv2 D (u (σ 2) / u (σ 3)) * sumLogDerivRatios D (u ∘ σ) / u (σ 1)) ^ 7 / u (σ 0)) ^ 7 ≤
        S.projectedUnitValuation 2 ^ 49 * pairingGrowth D S.projectedUnitValuation S.δ0 u) (hIndexJ : pairValuationSup D S.projectedUnitValuation u < maxBlockEnd D S.projectedUnitValuation S.δ0 u) : False := by
  have hs : NondegenerateSolution D u := hS.2.1
  have hWitness : ∀ i, u i ≠ 0 := hs.ne
  have hsy := hS.1.2.1 K F D u hs S.projectedUnitValuation S.δ0 q0 S.small S.generatorPencil2 hS.2.2.2.1
  have hnl := hS.1.2.2.2.1 K F D u hs S.projectedUnitValuation S.δ0 q0 S.small S.generatorPencil2 hS.2.2.2.1
  have hq : ∀ x, S.projectedUnitValuation (q0 x) ≤ S.projectedUnitValuation x ^ 2 := hS.2.2.2.1.bound
  have hle : ∀ i, S.projectedUnitValuation (u i) ≤ maxCoordValuation S.projectedUnitValuation u := fun i =>
    Finset.le_sup (f := fun k => S.projectedUnitValuation (u k)) (Finset.mem_univ i)
  have hMaxNeZero4 : maxCoordValuation S.projectedUnitValuation u ≠ 0 := fun h =>
    (S.projectedUnitValuation.ne_zero_iff.mpr (hWitness 0)) (le_antisymm (h ▸ hle 0) zero_le)
  have hSizeNeZero2 : 0 < maxBlockEnd D S.projectedUnitValuation S.δ0 u := lt_of_le_of_lt zero_le hIndexJ
  have hRadiusSwap : pairingGrowth D S.projectedUnitValuation S.δ0 u = maxBlockEnd D S.projectedUnitValuation S.δ0 u ^ 14 := by
    rw [pairingGrowth, dite_eq_right hz]
    show max (pairValuationSup D S.projectedUnitValuation u) (maxBlockEnd D S.projectedUnitValuation S.δ0 u) ^ 14 = _
    rw [max_eq_right hIndexJ.le]
  have hjk : ∀ ρ : Perm (Fin 4), normalizedRankWeight D S.projectedUnitValuation S.δ0 (u ∘ ρ) ≤ maxBlockEnd D S.projectedUnitValuation S.δ0 u := by
    intro ρ
    have hR : maxBlockEnd D S.projectedUnitValuation S.δ0 u ^ 14 =
        max (pairValuationSup D S.projectedUnitValuation (u ∘ ρ)) (maxBlockEnd D S.projectedUnitValuation S.δ0 (u ∘ ρ)) ^ 14 := by
      rw [← hRadiusSwap, ← hsy.2.1 ρ, pairingGrowth, dite_eq_right fun h => hz (permuted_pair_bound D S.projectedUnitValuation u ρ h)]
      rfl
    have hm : max (pairValuationSup D S.projectedUnitValuation (u ∘ ρ)) (maxBlockEnd D S.projectedUnitValuation S.δ0 (u ∘ ρ)) ≤ maxBlockEnd D S.projectedUnitValuation S.δ0 u :=
      (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (14 : ℕ) ≠ 0)).mp hR.ge
    refine le_trans ?_ (le_trans (le_max_right _ _) hm)
    have := Finset.le_sup (f := fun k : Fin 4 => normalizedRankWeight D S.projectedUnitValuation S.δ0 ((u ∘ ρ) ∘ Equiv.swap 0 k))
      (Finset.mem_univ 0)
    simp only [swap_self, Equiv.coe_refl, Function.comp_id] at this
    exact this
  have hNoControlledPerm : ∀ ρ : Perm (Fin 4), ¬ LocalConfiguration D S.projectedUnitValuation (u ∘ ρ) := by
    intro ρ h
    apply hz
    apply permuted_pair_bound D S.projectedUnitValuation u ρ
    refine ⟨0, ?_⟩
    have e : permutePairing 0 (u ∘ ρ) = u ∘ ρ := by
      funext x
      simp [permutePairing]
    rw [e]
    exact h.1
  have hRhoMaxSpec : ∀ ρ : Perm (Fin 4), S.projectedUnitValuation (u (ρ 0)) = maxCoordValuation S.projectedUnitValuation u →
      IsAdmissibleAuxiliaryValue D S.projectedUnitValuation S.δ0 q0 (u ∘ ρ) (auxiliaryExpression D S.δ0 q0 (u ∘ ρ) / u (ρ 0)) := by
    intro ρ h
    refine Or.inr ⟨fun i => ?_, Or.inl ⟨?_, rfl⟩⟩
    · have := hNoControlledPerm (ρ * swap 1 i.succ)
      rw [Perm.coe_mul, ← Function.comp_assoc] at this
      show ¬ LocalConfiguration D S.projectedUnitValuation ((u ∘ ⇑ρ) ∘ ⇑(swap 1 i.succ))
      exact this
    · rw [maxValuation_comp_perm]
      exact h
  have hNuLeRadius : ∀ (ρ : Perm (Fin 4)) E, nu2 S.projectedUnitValuation (u ∘ ρ) E =
      (S.projectedUnitValuation (∏ i, u i) ^ 2 * S.projectedUnitValuation E ^ 7 / S.projectedUnitValuation (u (ρ 0))) ^ 7 := by
    intro ρ E
    have hp : ∏ i, (u ∘ ρ) i = ∏ i, u i := Equiv.prod_comp ρ u
    rw [nu2, map_div₀, map_mul, map_pow, map_pow, hp]
    rfl
  have hStrictBound10 : ∀ k, S.projectedUnitValuation (u k) < maxCoordValuation S.projectedUnitValuation u → k ∉ I := by
    intro k hk hkMem
    obtain ⟨σ, E, hσ, hE⟩ := hnl.1 k
    have hk' : S.projectedUnitValuation (u (σ 0)) < maxCoordValuation S.projectedUnitValuation u := by rw [hσ]; exact hk
    have hAdmissibleBound2 := (hB σ E hE).1 (by rw [hσ]; exact hkMem)
    rcases hE with ⟨hn, -⟩ | ⟨-, ⟨h0, -⟩ | ⟨-, h2, h3, rfl⟩⟩
    · exact hNoControlledPerm σ hn
    · rw [maxValuation_comp_perm] at h0
      exact (ne_of_lt hk') h0
    · have h1 : S.projectedUnitValuation (u (σ 1)) = maxCoordValuation S.projectedUnitValuation u :=
        flat_index_strict_dim_bound hS (σ 0) (σ 1) (σ.injective.ne (by decide)) hk'
      rw [maxValuation_comp_perm] at h2 h3
      have hj2 := hjk (σ * swap 0 2)
      rw [Perm.coe_mul, ← Function.comp_assoc] at hj2
      have hb := seventh_pow_log_deriv_identity D S.projectedUnitValuation S.δ0 q0 S.generatorPencil2 hq (u ∘ σ) (fun i => hWitness _)
        (maxBlockEnd D S.projectedUnitValuation S.δ0 u) (by rw [maxValuation_comp_perm]; exact hk') (by rw [maxValuation_comp_perm]; exact h1)
        (by rw [maxValuation_comp_perm]; exact h2) (by rw [maxValuation_comp_perm]; exact h3) (by rw [product_compatibility_comp_perm]; exact hIndexJ) hj2
      rw [hAdmissibleBound2, hRadiusSwap] at hb
      exact lt_irrefl _ hb
  have hSigmaMaxSpec : ∀ σ : Perm (Fin 4), S.projectedUnitValuation (u (σ 0)) = maxCoordValuation S.projectedUnitValuation u →
      S.projectedUnitValuation (u (σ 1)) = maxCoordValuation S.projectedUnitValuation u → S.projectedUnitValuation (u (σ 3)) = maxCoordValuation S.projectedUnitValuation u → σ 0 ∈ I →
      σ 1 ∈ I ∧ ∀ d, secondaryOrder (S.w d (u (σ 0) / u (σ 1))) = 0 := by
    intro σ h0 h1 h3 hI0
    have hP0 : S.projectedUnitValuation (∏ i, u i) ≠ 0 :=
      S.projectedUnitValuation.ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hWitness i)
    have hc0 : 0 < S.projectedUnitValuation (∏ i, u i) ^ 2 / maxCoordValuation S.projectedUnitValuation u :=
      zero_lt_iff.mpr (div_ne_zero (pow_ne_zero _ hP0) hMaxNeZero4)
    have hSwapZeroEq2 : (σ * swap 0 1 : Perm (Fin 4)) 0 = σ 1 := by simp [Perm.mul_apply]
    have hSigmaSpec := hRhoMaxSpec σ h0
    have hSeventhBound2 := hRhoMaxSpec (σ * swap 0 1) (by rw [hSwapZeroEq2]; exact h1)
    rw [hSwapZeroEq2, Perm.coe_mul] at hSeventhBound2
    obtain ⟨heightRatio, hHeightRatioEq⟩ : ∃ heightRatio, heightRatio = auxiliaryExpression D S.δ0 q0 (u ∘ σ) / u (σ 0) := ⟨_, rfl⟩
    obtain ⟨swappedHeightRatio, hWitness30⟩ : ∃ swappedHeightRatio, swappedHeightRatio = auxiliaryExpression D S.δ0 q0 (u ∘ ⇑σ ∘ ⇑(swap 0 1)) / u (σ 1) := ⟨_, rfl⟩
    rw [← hHeightRatioEq] at hSigmaSpec
    rw [← hWitness30] at hSeventhBound2
    have hQ : ∀ ρ : Perm (Fin 4), S.projectedUnitValuation (u (ρ 0)) = maxCoordValuation S.projectedUnitValuation u → ∀ E, nu2 S.projectedUnitValuation (u ∘ ρ) E =
        (S.projectedUnitValuation (∏ i, u i) ^ 2 / maxCoordValuation S.projectedUnitValuation u * S.projectedUnitValuation E ^ 7) ^ 7 := by
      intro ρ hρ E
      rw [hNuLeRadius, hρ, mul_div_right_comm]
    have hKs := hK σ h0 h1 h3
    have hHeightCombination : auxiliaryExpression D S.δ0 q0 (u ∘ σ) / u (σ 0) +
        u (σ 0) * auxiliaryExpression D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1) ^ 2 -
        logDeriv2 D (u (σ 2) / u (σ 3)) * sumLogDerivRatios D (u ∘ σ) / u (σ 1) =
        heightRatio + u (σ 0) / u (σ 1) * swappedHeightRatio - logDeriv2 D (u (σ 2) / u (σ 3)) * sumLogDerivRatios D (u ∘ σ) / u (σ 1) := by
      rw [hHeightRatioEq, hWitness30]
      ring
    rw [hHeightCombination, map_div₀, map_mul, map_pow, map_pow, h0, hRadiusSwap,
      mul_div_right_comm (S.projectedUnitValuation (∏ i, u i) ^ 2)] at hKs
    have h2 : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
    have hX : S.projectedUnitValuation (∏ i, u i) ^ 2 / maxCoordValuation S.projectedUnitValuation u *
        S.projectedUnitValuation (heightRatio + u (σ 0) / u (σ 1) * swappedHeightRatio - logDeriv2 D (u (σ 2) / u (σ 3)) * sumLogDerivRatios D (u ∘ σ) /
          u (σ 1)) ^ 7 < maxBlockEnd D S.projectedUnitValuation S.δ0 u ^ 2 := by
      refine lt_of_pow_lt_pow_left' 7 (lt_of_le_of_lt hKs ?_)
      rw [← pow_mul]
      exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hSizeNeZero2.ne'))
        (pow_lt_one₀ zero_le h2 (by norm_num))
    have hY : S.projectedUnitValuation (∏ i, u i) ^ 2 / maxCoordValuation S.projectedUnitValuation u *
        S.projectedUnitValuation (logDeriv2 D (u (σ 2) / u (σ 3)) * sumLogDerivRatios D (u ∘ σ) / u (σ 1)) ^ 7 <
        maxBlockEnd D S.projectedUnitValuation S.δ0 u ^ 2 := by
      have hp : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
      have := scaled_seventh_derivative_bound D S.projectedUnitValuation (u ∘ σ) (fun i => hWitness _) (by rw [maxValuation_comp_perm]; exact h0)
        (by rw [maxValuation_comp_perm]; exact h1) (by rw [maxValuation_comp_perm]; exact h3)
      rw [hp, maxValuation_comp_perm, product_compatibility_comp_perm] at this
      exact lt_of_le_of_lt this (pow_lt_pow_left₀ hIndexJ zero_le (by norm_num))
    have hsum : S.projectedUnitValuation (∏ i, u i) ^ 2 / maxCoordValuation S.projectedUnitValuation u * S.projectedUnitValuation (heightRatio + u (σ 0) / u (σ 1) * swappedHeightRatio) ^ 7 <
        maxBlockEnd D S.projectedUnitValuation S.δ0 u ^ 2 := by
      have e : heightRatio + u (σ 0) / u (σ 1) * swappedHeightRatio =
          (heightRatio + u (σ 0) / u (σ 1) * swappedHeightRatio - logDeriv2 D (u (σ 2) / u (σ 3)) * sumLogDerivRatios D (u ∘ σ) / u (σ 1)) +
            logDeriv2 D (u (σ 2) / u (σ 3)) * sumLogDerivRatios D (u ∘ σ) / u (σ 1) := by ring
      rw [e]
      refine lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (pow_le_pow_left' (S.projectedUnitValuation.map_add _ _) 7) zero_le) ?_
      rcases le_total (S.projectedUnitValuation (heightRatio + u (σ 0) / u (σ 1) * swappedHeightRatio -
        logDeriv2 D (u (σ 2) / u (σ 3)) * sumLogDerivRatios D (u ∘ σ) / u (σ 1)))
        (S.projectedUnitValuation (logDeriv2 D (u (σ 2) / u (σ 3)) * sumLogDerivRatios D (u ∘ σ) / u (σ 1))) with h | h
      · rw [max_eq_right h]
        exact hY
      · rw [max_eq_left h]
        exact hX
    have hnA := (hB σ heightRatio hSigmaSpec).1 hI0
    rw [hQ σ h0, hRadiusSwap, show maxBlockEnd D S.projectedUnitValuation S.δ0 u ^ 14 = (maxBlockEnd D S.projectedUnitValuation S.δ0 u ^ 2) ^ 7 by
      rw [← pow_mul]] at hnA
    have hQa : S.projectedUnitValuation (∏ i, u i) ^ 2 / maxCoordValuation S.projectedUnitValuation u * S.projectedUnitValuation heightRatio ^ 7 = maxBlockEnd D S.projectedUnitValuation S.δ0 u ^ 2 :=
      le_antisymm ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (7 : ℕ) ≠ 0)).mp
        hnA.le) ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (7 : ℕ) ≠ 0)).mp hnA.ge)
    have hBaseValNe : S.projectedUnitValuation heightRatio ≠ 0 := by
      intro h
      rw [h, zero_pow (by norm_num), mul_zero] at hQa
      exact (pow_ne_zero _ hSizeNeZero2.ne') hQa.symm
    have hlt : S.projectedUnitValuation (heightRatio + u (σ 0) / u (σ 1) * swappedHeightRatio) < S.projectedUnitValuation heightRatio := by
      by_contra hNotLt14
      refine (lt_irrefl (maxBlockEnd D S.projectedUnitValuation S.δ0 u ^ 2)) (lt_of_le_of_lt ?_ hsum)
      rw [← hQa]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left' (not_lt.mp hNotLt14) 7) zero_le
    have hr : S.projectedUnitValuation (u (σ 0) / u (σ 1)) = 1 := by
      rw [map_div₀, h0, h1, div_self hMaxNeZero4]
    have hScaledValEq : S.projectedUnitValuation (u (σ 0) / u (σ 1) * swappedHeightRatio) = S.projectedUnitValuation heightRatio := by
      have e : u (σ 0) / u (σ 1) * swappedHeightRatio = (heightRatio + u (σ 0) / u (σ 1) * swappedHeightRatio) - heightRatio := by ring
      rw [e, S.projectedUnitValuation.map_sub_eq_of_lt_right hlt]
    have hValEq28 : S.projectedUnitValuation swappedHeightRatio = S.projectedUnitValuation heightRatio := by
      rw [← hScaledValEq, map_mul, hr, one_mul]
    have hSigmaOneMem : σ 1 ∈ I := by
      by_contra hb
      have hSwappedBound := (hB (σ * swap 0 1) swappedHeightRatio (by rw [Perm.coe_mul]; exact hSeventhBound2)).2
        (by rw [hSwapZeroEq2]; exact hb)
      rw [hQ (σ * swap 0 1) (by rw [hSwapZeroEq2]; exact h1), hValEq28, hQa, hRadiusSwap,
        show maxBlockEnd D S.projectedUnitValuation S.δ0 u ^ 14 = (maxBlockEnd D S.projectedUnitValuation S.δ0 u ^ 2) ^ 7 by rw [← pow_mul]] at hSwappedBound
      exact lt_irrefl _ hSwappedBound
    refine ⟨hSigmaOneMem, fun d => ?_⟩
    have hScaledOrderZero := (hR σ heightRatio hSigmaSpec hI0).1 d
    have hSwappedRelation := (hR (σ * swap 0 1) swappedHeightRatio (by rw [Perm.coe_mul]; exact hSeventhBound2)
      (by rw [hSwapZeroEq2]; exact hSigmaOneMem)).1 d
    rw [hSwapZeroEq2] at hSwappedRelation
    have hu0 := hWitness (σ 0)
    have hu1 := hWitness (σ 1)
    have hProdNeZero : (∏ i, u i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hWitness i
    have hBaseNe2 : heightRatio ≠ 0 := fun h => hBaseValNe (by rw [h, map_zero])
    have hWitnessNe : swappedHeightRatio ≠ 0 := fun h => hBaseValNe (by rw [← hValEq28, h, map_zero])
    have hScaledSumEq : (∏ i, u i) ^ 2 * heightRatio ^ 7 / u (σ 0) +
        (u (σ 0) / u (σ 1)) ^ 6 * ((∏ i, u i) ^ 2 * swappedHeightRatio ^ 7 / u (σ 1)) =
        (∏ i, u i) ^ 2 * (heightRatio ^ 7 + (u (σ 0) / u (σ 1) * swappedHeightRatio) ^ 7) / u (σ 0) := by
      field_simp
    have hScaledSumVal : S.projectedUnitValuation ((∏ i, u i) ^ 2 * heightRatio ^ 7 / u (σ 0) +
        (u (σ 0) / u (σ 1)) ^ 6 * ((∏ i, u i) ^ 2 * swappedHeightRatio ^ 7 / u (σ 1))) <
        S.projectedUnitValuation ((∏ i, u i) ^ 2 * heightRatio ^ 7 / u (σ 0)) := by
      rw [hScaledSumEq, map_div₀, map_mul, map_div₀, map_mul, map_pow, map_pow, h0,
        mul_div_right_comm, mul_div_right_comm (S.projectedUnitValuation (∏ i, u i) ^ 2)]
      refine mul_lt_mul_of_pos_left ?_ hc0
      refine lt_of_le_of_lt (valuation_seventh_pow_sum_le S.projectedUnitValuation _ _ hScaledValEq) ?_
      rw [pow_succ' (S.projectedUnitValuation heightRatio) 6]
      exact mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr (pow_ne_zero _ hBaseValNe))
    have hDirAux := square_step_unit_comparison S hScaledSumVal d
    have hScaledSwapDirValEq : S.w d ((u (σ 0) / u (σ 1)) ^ 6 * ((∏ i, u i) ^ 2 * swappedHeightRatio ^ 7 / u (σ 1))) =
        S.w d ((∏ i, u i) ^ 2 * heightRatio ^ 7 / u (σ 0)) := by
      have e : (u (σ 0) / u (σ 1)) ^ 6 * ((∏ i, u i) ^ 2 * swappedHeightRatio ^ 7 / u (σ 1)) =
          ((∏ i, u i) ^ 2 * heightRatio ^ 7 / u (σ 0) +
            (u (σ 0) / u (σ 1)) ^ 6 * ((∏ i, u i) ^ 2 * swappedHeightRatio ^ 7 / u (σ 1))) -
          (∏ i, u i) ^ 2 * heightRatio ^ 7 / u (σ 0) := by ring
      rw [e, (S.w d).map_sub_eq_of_lt_right hDirAux]
    have hr0 : S.w d (u (σ 0) / u (σ 1)) ≠ 0 := (S.w d).ne_zero_iff.mpr (div_ne_zero hu0 hu1)
    have hbNeZero22 : S.w d ((∏ i, u i) ^ 2 * swappedHeightRatio ^ 7 / u (σ 1)) ≠ 0 := (S.w d).ne_zero_iff.mpr
      (div_ne_zero (mul_ne_zero (pow_ne_zero _ hProdNeZero) (pow_ne_zero _ hWitnessNe)) hu1)
    have ho := congrArg secondaryOrder hScaledSwapDirValEq
    rw [map_mul, order_mul13 (by rw [map_pow]; exact pow_ne_zero _ hr0) hbNeZero22, hSwappedRelation, hScaledOrderZero,
      map_pow, order_pow_nonzero hr0] at ho
    omega
  obtain ⟨k, hkMem⟩ := hI
  have hkMax3 : S.projectedUnitValuation (u k) = maxCoordValuation S.projectedUnitValuation u := by
    by_contra h
    exact hStrictBound10 k (lt_of_le_of_ne (hle k) h) hkMem
  have hMaxIndexExistsCoeff : ∀ a, S.projectedUnitValuation (u a) = maxCoordValuation S.projectedUnitValuation u → ∃ c : K,
      S.projectedUnitValuation (u k / u a - algebraMap K F c) < 1 := by
    intro a ha
    by_cases hka : k = a
    · refine ⟨1, ?_⟩
      rw [hka, div_self (hWitness a), map_one, sub_self, map_zero]
      exact zero_lt_one
    obtain ⟨x, y, hxy, hxk, hxa, hyk, hya⟩ := exists_two_indices_outside_pair k a hka
    obtain ⟨c', hcNeK, hcNeA, hc'⟩ : ∃ c', c' ≠ k ∧ c' ≠ a ∧ S.projectedUnitValuation (u c') = maxCoordValuation S.projectedUnitValuation u := by
      by_cases hx : S.projectedUnitValuation (u x) = maxCoordValuation S.projectedUnitValuation u
      · exact ⟨x, hxk, hxa, hx⟩
      · exact ⟨y, hyk, hya, flat_index_strict_dim_bound hS x y hxy (lt_of_le_of_ne (hle x) hx)⟩
    obtain ⟨σ, e0, e1, hValueUnchanged⟩ := exists_perm_with_prescribed_triple k a c' hka (Ne.symm hcNeK) (Ne.symm hcNeA)
    have hp := hSigmaMaxSpec σ (by rw [e0]; exact hkMax3) (by rw [e1]; exact ha) (by rw [hValueUnchanged]; exact hc')
      (by rw [e0]; exact hkMem)
    rw [e0, e1] at hp
    have hDirRatioLeOne : ∀ d, S.w d (u k / u a) ≤ 1 := fun d =>
      le_one_of_dim_nonpos_order_zero2 ((S.w d).ne_zero_iff.mpr (div_ne_zero (hWitness k) (hWitness a)))
        (by rw [S.size, map_div₀, hkMax3, ha, div_self hMaxNeZero4]; exact dim_nonpos_of_le_one2 one_ne_zero le_rfl)
        (hp.2 d)
    exact S.regular _ hDirRatioLeOne
  obtain ⟨i, j, hi, hc⟩ := hS.2.2.2.2.2.2.1
  by_cases hj : S.projectedUnitValuation (u j) = maxCoordValuation S.projectedUnitValuation u
  · obtain ⟨ci, hci⟩ := hMaxIndexExistsCoeff i hi
    obtain ⟨cj, hcj⟩ := hMaxIndexExistsCoeff j hj
    apply hc (ci / cj)
    have hx : S.projectedUnitValuation (u k / u j) = 1 := by rw [map_div₀, hkMax3, hj, div_self hMaxNeZero4]
    have hy : S.projectedUnitValuation (u k / u i) = 1 := by rw [map_div₀, hkMax3, hi, div_self hMaxNeZero4]
    have := valuation_unit_pair_bound S.projectedUnitValuation hy hx hci hcj
    have e : u k / u i / (u k / u j) = u j / u i := by
      have := hWitness i
      have := hWitness j
      have := hWitness k
      field_simp
    rw [map_div₀ (algebraMap K F), ← e]
    exact this
  · apply hc 0
    rw [map_zero, sub_zero, map_div₀, div_lt_one₀ (zero_lt_iff.mpr (S.projectedUnitValuation.ne_zero_iff.mpr (hWitness i))),
      hi]
    exact lt_of_le_of_ne (hle j) hj

theorem flat_index_pair_reduction {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : LocalSetup u S q0 q I)
    (hI : I.Nonempty) (hz : ¬ HasSubmaximalPairing D S.projectedUnitValuation u)
    (hB : ∀ (σ : Perm (Fin 4)) E, IsAdmissibleAuxiliaryValue D S.projectedUnitValuation S.δ0 q0 (u ∘ σ) E →
      (σ 0 ∈ I → nu2 S.projectedUnitValuation (u ∘ σ) E = pairingGrowth D S.projectedUnitValuation S.δ0 u) ∧
        (σ 0 ∉ I → nu2 S.projectedUnitValuation (u ∘ σ) E < pairingGrowth D S.projectedUnitValuation S.δ0 u))
    (hR : ∀ (σ : Perm (Fin 4)) E, IsAdmissibleAuxiliaryValue D S.projectedUnitValuation S.δ0 q0 (u ∘ σ) E → σ 0 ∈ I →
      (∀ d, secondaryOrder (S.w d ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0))) = 0) ∧
        ∃ c : K, S.projectedUnitValuation ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0) - algebraMap K F c) <
          S.projectedUnitValuation ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)))
    (hP : ∀ i j, pp D S.projectedUnitValuation u i j = pairValuationSup D S.projectedUnitValuation u → ∀ d, 0 ≤ secondaryOrder (pp D (S.w d) u i j))
    (hK : ∀ σ : Perm (Fin 4), S.projectedUnitValuation (u (σ 0)) = maxCoordValuation S.projectedUnitValuation u → S.projectedUnitValuation (u (σ 1)) = maxCoordValuation S.projectedUnitValuation u →
      S.projectedUnitValuation (u (σ 3)) = maxCoordValuation S.projectedUnitValuation u →
      S.projectedUnitValuation ((∏ i, u i) ^ 2 * (auxiliaryExpression D S.δ0 q0 (u ∘ σ) / u (σ 0) +
        u (σ 0) * auxiliaryExpression D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1) ^ 2 -
        logDeriv2 D (u (σ 2) / u (σ 3)) * sumLogDerivRatios D (u ∘ σ) / u (σ 1)) ^ 7 / u (σ 0)) ^ 7 ≤
        S.projectedUnitValuation 2 ^ 49 * pairingGrowth D S.projectedUnitValuation S.δ0 u) (hIndexJ : maxBlockEnd D S.projectedUnitValuation S.δ0 u ≤ pairValuationSup D S.projectedUnitValuation u) : False := by
  have hM : AdmissibleIndexChoice u S q0 I := ⟨hz, hB, hR, hP, hK, hIndexJ⟩
  obtain ⟨C⟩ := exists_flat_index_choice hS hM
  have hsq := flat_choice_derivative_bound hS hM C
  by_cases hg : S.projectedUnitValuation (sumLogDerivRatios D u) ^ 28 * S.projectedUnitValuation (∏ i, u i) ^ 4 < combinedScale2 D S.projectedUnitValuation u ∨ sumLogDerivRatios D u = 0
  · exact flat_triple_reduction hS hI hM C hg
  rw [not_or] at hg
  have hx : (∏ i, u i) * sumLogDerivRatios D u ^ 7 ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hS.2.1.ne i) (pow_ne_zero _ hg.2)
  have hg' : ¬ S.projectedUnitValuation (sumLogDerivRatios D u) ^ 28 * S.projectedUnitValuation (∏ i, u i) ^ 4 < combinedScale2 D S.projectedUnitValuation u := hg.1
  obtain ⟨d, hd⟩ := flat_order_sum_comparison hS hx 4 (by norm_num)
  have hd' : 4 * secondaryOrder (maxCoordValuation (S.w d) u) < secondaryOrder (S.w d ((∏ i, u i) * sumLogDerivRatios D u ^ 7)) := by
    exact_mod_cast hd
  exact flat_square_quotient_bound hS hM C hg' hsq d hd' (flat_complementary_pair_bound hS hM C hg' hsq d hd')


theorem symmetric_flat_index_cases {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : LocalSetup u S q0 q I)
    (hI : I.Nonempty) (hz : ¬ HasSubmaximalPairing D S.projectedUnitValuation u) : False := by
  have hB := fun σ E hE => flat_index_dim_bound hS σ E hE
  have hR := fun σ E hE hk => flat_seventh_power_comparison hS σ E hE hk
  have hP := fun i j h d => flat_index_order_comparison hS i j h d
  have hK := fun σ h0 h1 h3 => flat_pairing_bound hS hz σ h0 h1 h3
  rcases lt_or_ge (pairValuationSup D S.projectedUnitValuation u) (maxBlockEnd D S.projectedUnitValuation S.δ0 u) with hIndexJ | hIndexJ
  · exact flat_distinct_indices_bound hS hI hz hB hR hP hK hIndexJ
  · exact flat_index_pair_reduction hS hI hz hB hR hP hK hIndexJ

theorem symmetric_flat_reduction_of_loc (hL : Loc) : SymmetricFlatIndexReduction := by
  intro K F _ _ _ _ _ D u hs S q0 q hb hCorrectionBounds hf I hT hM hE i hi
  have hS : LocalSetup u S q0 q I := ⟨hL, hs, hb, hCorrectionBounds, hf, hT, hM, hE⟩
  have key : ∀ ρ : Perm (Fin 4), pairValuationMax D S.projectedUnitValuation (u ∘ ρ) < pairValuationSup D S.projectedUnitValuation u → ρ 0 ∈ I → ρ 1 ∈ I := by
    intro ρ hρ h0
    have := symmetric_flat_path_bound (symmetric_flat_nu_bound hS ρ) (by rwa [product_compatibility_comp_perm]) (by simpa using h0)
    simpa using this
  set τ : Perm (Fin 4) := swap 1 i.succ with hτ
  have hPermutedLt : pairValuationMax D S.projectedUnitValuation (u ∘ τ) < pairValuationSup D S.projectedUnitValuation u := hi
  have hPairProductBound : pairValuationMax D S.projectedUnitValuation (u ∘ ⇑(τ * swap (0 : Fin 4) 1)) < pairValuationSup D S.projectedUnitValuation u := by
    have e : u ∘ ⇑(τ * swap (0 : Fin 4) 1) = (u ∘ ⇑τ) ∘ ⇑(swap (0 : Fin 4) 1) := rfl
    rw [e, log_deriv_product_bound]
    exact hPermutedLt
  have hz2 : pairValuationMax D S.projectedUnitValuation (u ∘ ⇑(τ * doubleTransposition)) < pairValuationSup D S.projectedUnitValuation u := by
    have e : u ∘ ⇑(τ * doubleTransposition) = (u ∘ τ) ∘ doubleTransposition := rfl
    rw [e, derivative_bound_comp_pair_swap]
    exact hPermutedLt
  have hz3 : pairValuationMax D S.projectedUnitValuation (u ∘ ⇑(τ * doubleTransposition * swap (0 : Fin 4) 1)) < pairValuationSup D S.projectedUnitValuation u := by
    have e : u ∘ ⇑(τ * doubleTransposition * swap (0 : Fin 4) 1) =
        (u ∘ ⇑(τ * doubleTransposition)) ∘ ⇑(swap (0 : Fin 4) 1) := rfl
    rw [e, log_deriv_product_bound]
    exact hz2
  have a := key τ hPermutedLt
  have b := key _ hPairProductBound
  have c := key _ hz2
  have d := key _ hz3
  simp only [Perm.mul_apply, swap_apply_left, swap_apply_right] at b c d
  have p0 : doubleTransposition 0 = 2 := by decide
  have p1 : doubleTransposition 1 = 3 := by decide
  rw [p0, p1] at c d
  exact ⟨⟨a, b⟩, ⟨c, d⟩⟩

theorem nonempty_flat_reduction_of_loc (hL : Loc) : NonemptyFlatIndexReduction := by
  intro K F _ _ _ _ _ D u hs S q0 q hb hCorrectionBounds hf I hI hT hM hE
  by_contra hz
  exact symmetric_flat_index_cases ⟨hL, hs, hb, hCorrectionBounds, hf, hT, hM, hE⟩ hI hz

end local_to_flat_index_classification

theorem local_to_flat_index_classification : LocalToFlatIndexClassification := by
  intro hL
  exact local_to_flat_index_classification.reduction_of_cases (local_to_flat_index_classification.nonempty_flat_reduction_of_loc hL) (local_to_flat_index_classification.symmetric_flat_reduction_of_loc hL)

end ArithmeticCore.DiophantineExamples
