/- Reading edition
Combines height estimates for basis evaluations, multiplication table entries and finite
sums and products to bound constants associated with admissible point families.
-/

module
public import P.Consequences.T.TupleAndPolynomialHeightBounds
public import P.Consequences.V.ValuationSeparationAndCurvePointFibers

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField StatementData Finset
open PolynomialCombinationBounds
namespace PolynomialCombinationBounds

section Values
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

theorem basis_rank_le_of_sized {𝓑 : IntegralBasisData F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
    (hS : BoundedSmoothModel 𝓑 P₀ y g H) : 𝓑.m + 1 ≤ g := by
  have h1 := hS.model.natDegree_eq
  have h2 : finrank F⟮𝓑.t⟯ K = 𝓑.m + 1 := by
    rw [Module.finrank_eq_card_basis 𝓑.ω]
    simp
  have h3 := hS.degree.1
  omega

theorem height_bound_nonneg_of_sized {𝓑 : IntegralBasisData F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
    (hS : BoundedSmoothModel 𝓑 P₀ y g H) : 0 ≤ H :=
  (ht_nonneg _).trans (hS.table 0 0 0 0)

theorem value_mul_of_mem2 (O : points2 F K) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    residueValue O (f * g) = residueValue O f * residueValue O g := by
  obtain ⟨φ, hφ, -⟩ := (point_evaluation_and_fiber_bounds F K).1 O
  have h := map_mul φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [hφ, hφ, hφ] at h
  exact h

theorem value_pow_of_mem (O : points2 F K) {f : K} (hf : f ∈ O.1) (n : ℕ) :
    residueValue O (f ^ n) = residueValue O f ^ n := by
  obtain ⟨φ, hφ, -⟩ := (point_evaluation_and_fiber_bounds F K).1 O
  have h := map_pow φ ⟨f, hf⟩ n
  rw [hφ, hφ] at h
  exact h

theorem ht_basis_function_value_le {𝓑 : IntegralBasisData F K} {y : K} {H : ℝ} {O : points2 F K}
    (hO : IsGoodPoint 𝓑 y H O) (a : 𝓑.Index2) : ht (residueValue O (𝓑.s a)) ≤ (a.2 + 1 : ℕ) * H := by
  obtain ⟨htm, hProd⟩ := hO.2.2 𝓑.t (Or.inl rfl)
  obtain ⟨hdm, hDerivAux⟩ := hO.2.2 (𝓑.dual a.1) (Or.inr (Or.inr (Or.inr ⟨a.1, rfl⟩)))
  have hpPow : 𝓑.t ^ (a.2 : ℕ) ∈ O.1 := pow_mem htm _
  unfold IntegralBasisData.s
  rw [value_mul_of_mem2 O hpPow hdm, value_pow_of_mem O htm]
  refine (ht_mul_le _ _).trans ?_
  rw [ht_pow]
  push_cast
  nlinarith [ht_nonneg (residueValue O 𝓑.t)]

theorem ht_natCast_eq_log (e : ℕ) : ht (e : F) = Real.log e := by
  have h := ht_intCast2 (F := F) (e : ℤ)
  simp only [Int.cast_natCast, Nat.abs_cast] at h
  rw [h]
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  · rw [max_eq_left (by exact_mod_cast he)]

theorem ht_sum_le_log_card_add_sum {ι : Type} (s : Finset ι) (x : ι → F) :
    ht (∑ i ∈ s, x i) ≤ Real.log s.card + ∑ i ∈ s, ht (x i) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_sum_le s x
  rw [totalWeight_eq_finrank] at h
  simp only [ht]
  rw [div_le_iff₀ hd, add_mul, Finset.sum_mul]
  simp only [div_mul_cancel₀ _ hd.ne']
  linarith

theorem ht_table_eval_natCast_le {𝓑 : IntegralBasisData F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
    (hS : BoundedSmoothModel 𝓑 P₀ y g H) (l l' a : Fin (𝓑.m + 1)) (e : ℕ) :
    ht ((𝓑.table l l' a).eval (e : F)) ≤
      (2 * g + 1) * H + g * (2 * g + 1) * Real.log e + Real.log (2 * g + 1) := by
  set p := 𝓑.table l l' a with hp
  have hdeg : p.natDegree < 2 * g + 1 := by
    by_cases h0 : p = 0
    · rw [h0]; simp
    · have hle : p.natDegree + 𝓑.d a ≤ 𝓑.d l + 𝓑.d l' := 𝓑.tableBound l l' a h0
      have := hS.hSuccDegreeLePow l
      have := hS.hSuccDegreeLePow l'
      omega
  rw [eval_eq_sum_range' hdeg]
  refine (ht_sum_le_log_card_add_sum _ _).trans ?_
  have hValLe7 : ∀ i ∈ Finset.range (2 * g + 1),
      ht (p.coeff i * (e : F) ^ i) ≤ H + i * Real.log e := by
    intro i _
    refine (ht_mul_le _ _).trans ?_
    rw [ht_pow, ht_natCast_eq_log]
    have := hS.table l l' a i
    rw [← hp] at this
    linarith
  have hsum := Finset.sum_le_sum hValLe7
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.sum_mul] at hsum
  have auxiliaryBlockCompatibility : (∑ i ∈ Finset.range (2 * g + 1), (i : ℝ)) = g * (2 * g + 1) := by
    have h := Finset.sum_range_id_mul_two (2 * g + 1)
    have h' : (∑ i ∈ Finset.range (2 * g + 1), i) = g * (2 * g + 1) := by
      have : (2 * g + 1 - 1) = 2 * g := by omega
      rw [this] at h
      nlinarith
    have h'' := congrArg (Nat.cast : ℕ → ℝ) h'
    push_cast at h''
    exact h''
  rw [auxiliaryBlockCompatibility, nsmul_eq_mul] at hsum
  simp only [Finset.card_range]
  push_cast at hsum ⊢
  linarith

theorem index_card_zero_of_sized_one {𝓑 : IntegralBasisData F K} {P₀ : F[X][X]} {y : K} {H : ℝ}
    (hS : BoundedSmoothModel 𝓑 P₀ y 1 H) : Fintype.card 𝓑.Index2 = 0 := by
  have hm : 𝓑.m = 0 := by have := basis_rank_le_of_sized hS; omega
  rw [Fintype.card_sigma]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hl : l = 0 := Fin.ext (by have := l.isLt; simp; omega)
  subst hl
  simp [𝓑.d_zero]

theorem ht_evaluation_entry_le {𝓑 : IntegralBasisData F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
    {q : 𝓑.Index2 → points2 F K} (hS : BoundedSmoothModel 𝓑 P₀ y g H) (hq : ∀ j, IsGoodPoint 𝓑 y H (q j))
    (a j : 𝓑.Index2) : ht (inverseEvaluationMatrix 𝓑 q a j) ≤ 2 * (g ^ 3 * H + g * Real.log (g + 1)) := by
  have hH := height_bound_nonneg_of_sized hS
  have hn : Fintype.card 𝓑.Index2 ≤ g := hS.card_le
  have hnr : (Fintype.card 𝓑.Index2 : ℝ) ≤ g := by exact_mod_cast hn
  unfold inverseEvaluationMatrix
  refine (ht_inv_entry_le _ a j).trans ?_
  have hEntryBound : ∀ i b : 𝓑.Index2,
      ht ((Matrix.of fun j b => residueValue (q j) (𝓑.s b)) i b) ≤ g * H := by
    intro i b
    simp only [Matrix.of_apply]
    refine (ht_basis_function_value_le (hq i) b).trans ?_
    have hb : (b.2 : ℕ) + 1 ≤ g := by
      have := b.2.isLt
      have := hS.hSuccDegreeLePow b.1
      omega
    have hb' : (((b.2 : ℕ) + 1 : ℕ) : ℝ) ≤ g := by exact_mod_cast hb
    exact mul_le_mul_of_nonneg_right hb' hH
  have hsum : ∑ i : 𝓑.Index2, ∑ b : 𝓑.Index2,
      ht ((Matrix.of fun j b => residueValue (q j) (𝓑.s b)) i b) ≤
        (Fintype.card 𝓑.Index2 : ℝ) * ((Fintype.card 𝓑.Index2 : ℝ) * (g * H)) := by
    calc _ ≤ ∑ i : 𝓑.Index2, ∑ b : 𝓑.Index2, (g : ℝ) * H :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b _ => hEntryBound i b
      _ = _ := by simp [Finset.sum_const, Finset.card_univ]
  have hGH2 : (0 : ℝ) ≤ g * H := mul_nonneg (Nat.cast_nonneg _) hH
  have h1 : (Fintype.card 𝓑.Index2 : ℝ) * ((Fintype.card 𝓑.Index2 : ℝ) * (g * H)) ≤ g ^ 3 * H := by
    have hc0 : (0 : ℝ) ≤ Fintype.card 𝓑.Index2 := Nat.cast_nonneg _
    calc _ ≤ (g : ℝ) * ((g : ℝ) * (g * H)) := by gcongr
      _ = _ := by ring
  have hLogBound28 : Real.log ((Fintype.card 𝓑.Index2 + 1 : ℕ) : ℝ) ≤ Real.log (g + 1) := by
    apply Real.log_le_log (by positivity)
    push_cast
    linarith
  have hLogNonneg : 0 ≤ Real.log ((Fintype.card 𝓑.Index2 + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by push_cast; linarith [(Nat.cast_nonneg (Fintype.card 𝓑.Index2) : (0 : ℝ) ≤ _)])
  have h2 : (Fintype.card 𝓑.Index2 : ℝ) * Real.log ((Fintype.card 𝓑.Index2 + 1 : ℕ) : ℝ) ≤
      g * Real.log (g + 1) := by
    gcongr
  linarith

def evaluationConstantHeightBound (g : ℕ) (H : ℝ) : ℝ :=
  (2 * g ^ 3 + 2 * g ^ 2 + 2 * g + 1) * H + (2 * g ^ 3 + g ^ 2 + 2 * g + 3) * Real.log (2 * g + 2)

theorem value_mul3 (O : points2 F K) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    residueValue O (f * g) = residueValue O f * residueValue O g := by
  obtain ⟨φ, hφ, -, -⟩ := (point_evaluation_and_fiber_bounds F K).1 O
  have h1 := hφ ⟨f * g, mul_mem hf hg⟩
  have h2 := hφ ⟨f, hf⟩
  have h3 := hφ ⟨g, hg⟩
  have h4 : φ ⟨f * g, mul_mem hf hg⟩ = φ ⟨f, hf⟩ * φ ⟨g, hg⟩ := map_mul φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [← h1, h4, h2, h3]

theorem value_add3 (O : points2 F K) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    residueValue O (f + g) = residueValue O f + residueValue O g := by
  obtain ⟨φ, hφ, -, -⟩ := (point_evaluation_and_fiber_bounds F K).1 O
  have h1 := hφ ⟨f + g, add_mem hf hg⟩
  have h2 := hφ ⟨f, hf⟩
  have h3 := hφ ⟨g, hg⟩
  have h4 : φ ⟨f + g, add_mem hf hg⟩ = φ ⟨f, hf⟩ + φ ⟨g, hg⟩ := map_add φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [← h1, h4, h2, h3]

theorem value_sub2 (O : points2 F K) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    residueValue O (f - g) = residueValue O f - residueValue O g := by
  obtain ⟨φ, hφ, -, -⟩ := (point_evaluation_and_fiber_bounds F K).1 O
  have h1 := hφ ⟨f - g, sub_mem hf hg⟩
  have h2 := hφ ⟨f, hf⟩
  have h3 := hφ ⟨g, hg⟩
  have h4 : φ ⟨f - g, sub_mem hf hg⟩ = φ ⟨f, hf⟩ - φ ⟨g, hg⟩ := map_sub φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [← h1, h4, h2, h3]

theorem value_algebraMap2 (O : points2 F K) (c : F) : residueValue O (algebraMap F K c) = c :=
  ((point_evaluation_and_fiber_bounds F K).1 O).choose_spec.2.1 c

theorem value_sum (O : points2 F K) {ι : Type} (s : Finset ι) (x : ι → K)
    (hx : ∀ i ∈ s, x i ∈ O.1) : residueValue O (∑ i ∈ s, x i) = ∑ i ∈ s, residueValue O (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using value_algebraMap2 O 0
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, x j ∈ O.1 := fun j hj => hx j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      value_add3 O (hx i (Finset.mem_insert_self i s)) (sum_mem hs), ih hs]

theorem ht_prod_le_sum2 {ι : Type} (s : Finset ι) (x : ι → F) :
    ht (∏ i ∈ s, x i) ≤ ∑ i ∈ s, ht (x i) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_prod_le s x
  simp only [ht]
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right h hd.le

theorem ht_admissible_constant_le {𝓑 : IntegralBasisData F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
    {q : 𝓑.Index2 → points2 F K} (hS : BoundedSmoothModel 𝓑 P₀ y g H) (hq : ∀ j, IsGoodPoint 𝓑 y H (q j))
    (hN : IsAdmissiblePointFamily 𝓑 q) {c : F} (hc : IsSpecialConstant 𝓑 q c) : ht c ≤ evaluationConstantHeightBound g H := by
  have hm := basis_rank_le_of_sized hS
  have hH := height_bound_nonneg_of_sized hS
  have hg1 : 1 ≤ g := by omega
  have hgAux : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hMBound2 : ((𝓑.m : ℝ) + 1) ≤ g := by exact_mod_cast hm
  have hn : Fintype.card 𝓑.Index2 ≤ g := hS.card_le
  set L := Real.log (2 * g + 2) with hL
  have hLBound : 0 ≤ L := Real.log_nonneg (by linarith)
  have hLogBound28 : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * g + 2 → Real.log x ≤ L := by
    intro x hx0 hx
    rcases hx0.eq_or_lt with rfl | hx0
    · simpa using hLBound
    · exact Real.log_le_log hx0 hx
  have hLogBound39 : ∀ e : ℕ, e ≤ g → Real.log e ≤ L := fun e he =>
    hLogBound28 e (Nat.cast_nonneg e) (by have : (e : ℝ) ≤ g := by exact_mod_cast he
                                          linarith)
  have hLogTwo : Real.log 2 ≤ L := hLogBound28 2 (by norm_num) (by linarith)
  have hEstimate20 : ∀ e : ℕ, e ≤ g → ht ((e : ℕ) : F) ≤ L := by
    intro e he
    have h := ht_intCast2 (F := F) (e : ℤ)
    rw [Int.cast_natCast] at h
    rw [h]
    apply hLogBound28 _ (le_trans zero_le_one (le_max_right _ _))
    have : (e : ℝ) ≤ g := by exact_mod_cast he
    simp only [Int.cast_natCast, Nat.abs_cast]
    exact max_le (by linarith) (by linarith)
  have hCeilLtSize : ∀ j, ht (residueValue (q j) 𝓑.t) ≤ H := fun j => ((hq j).2.2 𝓑.t (Or.inl rfl)).2
  have hdiff : ∀ (j : 𝓑.Index2) (e : ℕ), e ≤ g → ht ((e : F) - residueValue (q j) 𝓑.t) ≤ 2 * L + H := by
    intro j e he
    have h1 := ht_sub_le ((e : F)) (residueValue (q j) 𝓑.t)
    have h3 := hEstimate20 e he
    have h2 := hCeilLtSize j
    linarith
  have hfin : ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α ≤ 2 * g ^ 3 + 2 * g ^ 2 + 2 * g + 1 →
      β ≤ 2 * g ^ 3 + g ^ 2 + 2 * g + 3 → α * H + β * L ≤ evaluationConstantHeightBound g H := by
    intro α β _ _ hα hβ
    unfold evaluationConstantHeightBound
    exact add_le_add (mul_le_mul_of_nonneg_right hα hH) (mul_le_mul_of_nonneg_right hβ hLBound)
  have hg2 : (0 : ℝ) ≤ g ^ 2 := by positivity
  have hg3 : (1 : ℝ) ≤ g ^ 3 := one_le_pow₀ hgAux
  rcases hc with ⟨j, f, hf, rfl⟩ | ⟨a, j, rfl⟩ | ⟨e, he, (⟨j, rfl⟩ | rfl | rfl)⟩
  · rcases hf with rfl | ⟨l, rfl | rfl⟩ | ⟨a, rfl⟩ | ⟨e, he, a, b, rfl⟩
    · refine (hCeilLtSize j).trans ?_
      have := hfin 1 0 zero_le_one le_rfl (by nlinarith) (by nlinarith)
      linarith
    · refine ((hq j).2.2 (𝓑.ω l) (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))).2.trans ?_
      have := hfin 1 0 zero_le_one le_rfl (by nlinarith) (by nlinarith)
      linarith
    · refine ((hq j).2.2 (𝓑.dual l) (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))).2.trans ?_
      have := hfin 1 0 zero_le_one le_rfl (by nlinarith) (by nlinarith)
      linarith
    · refine (ht_basis_function_value_le (hq j) a).trans ?_
      have ha : a.2.1 + 1 ≤ g := by
        have h1 := a.2.isLt
        have h2 := hS.hSuccDegreeLePow a.1
        omega
      have haReal : ((a.2.1 + 1 : ℕ) : ℝ) ≤ g := by exact_mod_cast ha
      have := hfin ((a.2.1 + 1 : ℕ) : ℝ) 0 (Nat.cast_nonneg _) le_rfl (by nlinarith) (by nlinarith)
      linarith
    · have heBound2 : e ≤ g := he.trans hn
      by_cases hmem : residueKernelEntry 𝓑 e a b ∈ (q j).1
      · have htMemO : 𝓑.t ∈ (q j).1 := ((hq j).2.2 _ (Or.inl rfl)).1
        have hDualIn : ∀ l, 𝓑.dual l ∈ (q j).1 := fun l =>
          ((hq j).2.2 _ (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))).1
        have hConstIn : ∀ c : F, algebraMap F K c ∈ (q j).1 := (q j).2.1
        have huMem2 : algebraMap F K (e : F) - 𝓑.t ∈ (q j).1 := sub_mem (hConstIn _) htMemO
        have hvu : residueValue (q j) (algebraMap F K (e : F) - 𝓑.t) = (e : F) - residueValue (q j) 𝓑.t := by
          rw [value_sub2 _ (hConstIn _) htMemO, value_algebraMap2]
        have hSubNe5 : residueValue (q j) (algebraMap F K (e : F) - 𝓑.t) ≠ 0 := by
          rw [hvu, sub_ne_zero]
          exact (hN.2.1 j e he).symm
        have hu0 : algebraMap F K (e : F) - 𝓑.t ≠ 0 := by
          intro h
          apply hSubNe5
          rw [h]
          simpa using value_algebraMap2 (q j) 0
        have hnum : (∑ l, 𝓑.dual l * algebraMap F K ((𝓑.table l b a).eval (e : F))) =
            residueKernelEntry 𝓑 e a b * (algebraMap F K (e : F) - 𝓑.t) := by
          unfold residueKernelEntry
          rw [div_mul_cancel₀ _ hu0]
        have hEvalSum4 : residueValue (q j) (∑ l, 𝓑.dual l * algebraMap F K ((𝓑.table l b a).eval (e : F))) =
            ∑ l, residueValue (q j) (𝓑.dual l) * (𝓑.table l b a).eval (e : F) := by
          rw [value_sum _ _ _ (fun l _ => mul_mem (hDualIn l) (hConstIn _))]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [value_mul3 _ (hDualIn l) (hConstIn _), value_algebraMap2]
        have hVal2 : residueValue (q j) (residueKernelEntry 𝓑 e a b) =
            (∑ l, residueValue (q j) (𝓑.dual l) * (𝓑.table l b a).eval (e : F)) /
              ((e : F) - residueValue (q j) 𝓑.t) := by
          rw [← hvu, eq_div_iff hSubNe5, ← value_mul3 _ hmem huMem2, ← hnum, hEvalSum4]
        rw [hVal2]
        refine (ht_div_le _ _).trans ?_
        have hsum := ht_sum_le_log_card_add_sum (Finset.univ : Finset (Fin (𝓑.m + 1)))
          (fun l => residueValue (q j) (𝓑.dual l) * (𝓑.table l b a).eval (e : F))
        have hValLe7 : ∀ l : Fin (𝓑.m + 1), ht (residueValue (q j) (𝓑.dual l) * (𝓑.table l b a).eval (e : F)) ≤
            H + ((2 * g + 1) * H + g * (2 * g + 1) * L + L) := by
          intro l
          refine (ht_mul_le _ _).trans ?_
          have h1 := ((hq j).2.2 (𝓑.dual l) (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))).2
          have h2 := ht_table_eval_natCast_le hS l b a e
          have h3 := hLogBound39 e heBound2
          have h4 : Real.log (2 * g + 1) ≤ L := hLogBound28 _ (by positivity) (by linarith)
          have h5 : g * (2 * g + 1) * Real.log e ≤ g * (2 * g + 1) * L := by
            apply mul_le_mul_of_nonneg_left h3; positivity
          linarith
        have hCancelSum : ∑ l : Fin (𝓑.m + 1), ht (residueValue (q j) (𝓑.dual l) * (𝓑.table l b a).eval (e : F)) ≤
            (𝓑.m + 1) * (H + ((2 * g + 1) * H + g * (2 * g + 1) * L + L)) := by
          refine (Finset.sum_le_sum fun l _ => hValLe7 l).trans ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          exact le_rfl
        have hcard : Real.log ((Finset.univ : Finset (Fin (𝓑.m + 1))).card) ≤ L := by
          rw [Finset.card_univ, Fintype.card_fin]
          exact hLogBound28 _ (by positivity) (by push_cast; linarith)
        have hd := hdiff j e heBound2
        have hinner : 0 ≤ H + ((2 * g + 1) * H + g * (2 * g + 1) * L + L) := by positivity
        have hmul : ((𝓑.m : ℝ) + 1) * (H + ((2 * g + 1) * H + g * (2 * g + 1) * L + L)) ≤
            g * (H + ((2 * g + 1) * H + g * (2 * g + 1) * L + L)) :=
          mul_le_mul_of_nonneg_right hMBound2 hinner
        have := hfin (2 * g ^ 2 + 2 * g + 1) (2 * g ^ 3 + g ^ 2 + g + 3) (by positivity)
          (by positivity) (by nlinarith) (by nlinarith)
        nlinarith
      · have h0 : residueValue (q j) (residueKernelEntry 𝓑 e a b) = 0 := by
          simp [residueValue, hmem]
        rw [h0, ht_zero]
        have := hfin 0 0 le_rfl le_rfl (by nlinarith) (by nlinarith)
        linarith
  · refine (ht_evaluation_entry_le hS hq a j).trans ?_
    have h1 : Real.log (g + 1) ≤ L := hLogBound28 _ (by positivity) (by linarith)
    have h2 : (g : ℝ) * Real.log (g + 1) ≤ g * L := mul_le_mul_of_nonneg_left h1 (by positivity)
    have := hfin (2 * g ^ 3) (2 * g) (by positivity) (by positivity) (by nlinarith) (by nlinarith)
    nlinarith
  · rw [ht_inv]
    refine (hdiff j e (he.trans hn)).trans ?_
    have := hfin 1 2 zero_le_one zero_le_two (by nlinarith) (by nlinarith)
    linarith
  · refine (ht_prod_le_sum2 _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hdiff j e (he.trans hn)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hnR : (Fintype.card 𝓑.Index2 : ℝ) ≤ g := by exact_mod_cast hn
    have h0 : 0 ≤ 2 * L + H := by positivity
    have h1 := mul_le_mul_of_nonneg_right hnR h0
    have := hfin g (2 * g) (by positivity) (by positivity) (by nlinarith) (by nlinarith)
    nlinarith
  · rw [ht_inv]
    refine (ht_prod_le_sum2 _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hdiff j e (he.trans hn)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hnR : (Fintype.card 𝓑.Index2 : ℝ) ≤ g := by exact_mod_cast hn
    have h0 : 0 ≤ 2 * L + H := by positivity
    have h1 := mul_le_mul_of_nonneg_right hnR h0
    have := hfin g (2 * g) (by positivity) (by positivity) (by nlinarith) (by nlinarith)
    nlinarith

end Values

end PolynomialCombinationBounds
end ArithmeticResults.Curves2
