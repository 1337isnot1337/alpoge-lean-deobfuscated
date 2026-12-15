/- Reading edition
Defines signed digit expansions of nilpotent elements in a graded family and a tail Witt
polynomial built from them, proving it is exponential and controlling its coefficients and
evaluations at integer points.
-/

module
public import P.CoordinateModels.W.WittVariableCoordinatesAndSlotDegrees
public import P.CoordinateModels.S.SlotWeightsAndBalancedDegrees

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.GradedFamilies
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A : Type} [Field K] [CharP K p] [CommRing A] [Algebra K A]

variable (p) in
structure SignedDigitExpansion (F : StructuralData K A (CoordIndex dep → ℕ)) (D : ℕ) (n : CoordIndex dep → ℕ → A) : Prop where
  mem : ∀ β i, n β i ∈ F.G (· = Pi.single β (p ^ i))
  nil : ∀ β i, n β i ^ p ^ (β.1.2 + 1) = 0
  cut : ∀ β : CoordIndex dep, ∀ x ∈ F.G fun w => p ^ (D + β.1.2 + 1) ≤ w β, x = 0

omit [Fact p.Prime] in
theorem natCast_eq_zero_of_charP (K : Type) [Field K] [CharP K p] {A : Type} [CommRing A] [Algebra K A] :
    (p : A) = 0 :=
  (map_natCast (algebraMap K A) p).symm.trans (by rw [CharP.cast_eq_zero, map_zero])

variable {F : StructuralData K A (CoordIndex dep → ℕ)} {D : ℕ} {n : CoordIndex dep → ℕ → A}

omit [Fact p.Prime] [Fintype ι] [CharP K p] in
theorem SignedDigitExpansion.pow_mem_scaled_span (h : SignedDigitExpansion p F D n) (β : CoordIndex dep) (i s : ℕ) :
    n β i ^ s ∈ F.G (· = Pi.single β (s * p ^ i)) :=
  F.mono (fun _ hw => hw.trans (by rw [← Pi.single_smul, smul_eq_mul]))
    (F.pow_mem_scaled_span eq_isAdditiveRelation (h.mem β i) s)

omit [Fintype ι] [CharP K p] in
theorem SignedDigitExpansion.pow_eq_zero_of_le2 (h : SignedDigitExpansion p F D n) (β : CoordIndex dep) {i k : ℕ} (hi : D + β.1.2 + 1 ≤ k + i) :
    n β i ^ p ^ k = 0 :=
  h.cut β _ <| F.mono (fun w hw => by
    rw [hw, Pi.single_eq_same, ← pow_add]
    exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hi) (h.pow_mem_scaled_span β i _)

variable (p c) in
def negPrefixExpProduct (D : ℕ) (n : CoordIndex dep → ℕ → A) (β : CoordIndex dep) (z : ℤ) : A :=
  ∏ i ∈ Finset.range D, wittCharacterSeries c (β.1.2 + 1) ((-z : ℤ) : WittVector p A) (n β i)

omit [Fintype ι] [CharP K p] in
theorem SignedDigitExpansion.negPrefixExpProduct_mem_weight_le (h : SignedDigitExpansion p F D n) (hc : IsWittCharacterSequence p c) (β : CoordIndex dep) (z : ℤ) :
    negPrefixExpProduct p c D n β z ∈ F.G fun w => w β ≤ 2 * p ^ (D + β.1.2) ∧ ∀ β' ≠ β, w β' = 0 := by
  have hR : IsAdditiveRelation fun (m : ℕ) (w : CoordIndex dep → ℕ) => w β ≤ m ∧ ∀ β' ≠ β, w β' = 0 :=
    ⟨⟨le_rfl, fun _ _ => rfl⟩, fun _ _ _ _ h₁ h₂ => ⟨Nat.add_le_add h₁.1 h₂.1, fun β' hβ' => by
      simp [h₁.2 β' hβ', h₂.2 β' hβ']⟩⟩
  refine F.mono (fun w hw => ⟨hw.1.trans (geom_sum_le_two_mul D β.1.2), hw.2⟩)
    (F.prod_mem2 hR _ fun i _ => ?_)
  refine truncExp_int_mem hc.zero (fun s => ?_) _ _
  rcases lt_or_ge s (p ^ (β.1.2 + 1)) with hs | hs
  · refine F.mono (fun w hw => ?_) (h.pow_mem_scaled_span β i s)
    subst hw
    exact ⟨by rw [Pi.single_eq_same]; exact Nat.mul_le_mul_right _ hs.le,
      fun β' hβ' => Pi.single_eq_of_ne hβ' _⟩
  · rw [pow_eq_zero_of_le hs (h.nil β i)]; exact zero_mem _

omit [Fintype ι] in
theorem SignedDigitExpansion.prod_mul_negPrefix_eq_tail (h : SignedDigitExpansion p F D n) (hc : IsWittCharacterSequence p c) (β : CoordIndex dep) (z : ℤ) {M : ℕ}
    (hM : D + β.1.2 + 1 ≤ M) :
    (∏ i ∈ Finset.range M, wittCharacterSeries c (β.1.2 + 1) (z : WittVector p A) (n β i)) * negPrefixExpProduct p c D n β z =
      ∏ k ∈ Finset.range (β.1.2 + 1), wittCharacterSeries c (β.1.2 + 1) (z : WittVector p A) (n β (D + k)) := by
  have hinv : (∏ i ∈ Finset.range D, wittCharacterSeries c (β.1.2 + 1) (z : WittVector p A) (n β i)) *
      negPrefixExpProduct p c D n β z = 1 := by
    rw [negPrefixExpProduct, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by
      rw [Int.cast_neg]; exact truncExp_mul_neg hc (natCast_eq_zero_of_charP K) (h.nil β i) _
  rw [← Finset.prod_subset (Finset.range_mono (by omega : D + (β.1.2 + 1) ≤ M)) fun i _ hi => ?_,
    Finset.prod_range_add, mul_right_comm, hinv, one_mul]
  rw [Finset.mem_range, not_lt] at hi
  have h0 : n β i = 0 := by simpa using h.pow_eq_zero_of_le2 β (i := i) (k := 0) (by omega)
  rw [h0, truncExp_zero_arg hc.zero]

omit [Fintype ι] in
theorem SignedDigitExpansion.exists_poly_tail_prod_pow_p (h : SignedDigitExpansion p F D n) (hc : IsWittCharacterSequence p c) (β : CoordIndex dep) :
    ∃ f : Polynomial K, f.coeff 0 = 1 ∧ ∏ k ∈ Finset.range (β.1.2 + 1),
      wittCharacterSeries c (β.1.2 + 1) (((p : ℤ) ^ β.1.2 : ℤ) : WittVector p A) (n β (D + k)) =
        Polynomial.aeval (n β D ^ p ^ β.1.2) f := by
  refine ⟨∑ i ∈ Finset.range (p ^ (β.1.2 + 1)), Polynomial.C (c i : K) * Polynomial.X ^ i, ?_, ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero]
    simpa [Polynomial.eval_finsetSum] using
      sum_mul_zero_pow_eq_one (S := K) hc.zero (prime_pow_ne_zero (p := p) (β.1.2 + 1))
  rw [Finset.prod_eq_single_of_mem 0 (by simp) fun k _ hk => ?_,
    truncExp_prime_pow_cast K hc.zero (Nat.lt_succ_self _)]
  · simp
  rw [truncExp_prime_pow_cast K hc.zero (Nat.lt_succ_self _),
    h.pow_eq_zero_of_le2 β (i := D + k) (k := β.1.2) (by omega)]
  exact sum_mul_zero_pow_eq_one hc.zero (prime_pow_ne_zero _)

variable (p) in
def shift (D : ℕ) : WittMultiIndex dep →+ (CoordIndex dep → ℕ) where
  toFun s β := p ^ D * s β
  map_zero' := funext fun _ => by simp
  map_add' s s' := funext fun _ => by simp [mul_add]

variable (dep) in
def input_bound_double_exp : Finset (Σ _ : CoordIndex dep, ℕ) := Finset.univ.sigma fun β => Finset.range (β.1.2 + 1)

omit [DecidableEq ι] in
theorem mem_tailIndices_iff {a : Σ _ : CoordIndex dep, ℕ} : a ∈ input_bound_double_exp dep ↔ a.2 ≤ a.1.1.2 := by
  rw [input_bound_double_exp, Finset.mem_sigma, Finset.mem_range, Nat.lt_add_one_iff]
  exact and_iff_right (Finset.mem_univ _)

variable (p c) in
def tailWittPolynomial (D : ℕ) (n : CoordIndex dep → ℕ → A) : CoordPolynomial A dep :=
  ∏ a ∈ input_bound_double_exp dep, branchSelector p dep c a.1.1.1 (dep a.1.1.1 - 1 - a.2) (n a.1 (D + (a.1.1.2 - a.2)))

omit [Fact p.Prime] [Fintype ι] [CharP K p] in
theorem SignedDigitExpansion.shifted_digit_mem_single (h : SignedDigitExpansion p F D n) (β : CoordIndex dep) (e : ℕ) :
    n β (D + e) ∈ (F.comap2 (shift p D)).G (· = Finsupp.single β (p ^ e)) := by
  refine F.mono (fun w hw => ⟨_, rfl, hw.trans (funext fun γ => ?_)⟩) (h.mem β (D + e))
  by_cases hγ : γ = β <;> simp [shift, hγ, pow_add]

omit [Fintype ι] [CharP K p] in
theorem SignedDigitExpansion.tail_digit_mem_comap_weightEq (h : SignedDigitExpansion p F D n) (β : CoordIndex dep) {k : ℕ} (hk : k ≤ β.1.2) :
    n β (D + (β.1.2 - k)) ∈
      (F.comap2 (shift p D)).G (HasUniformWeights p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - k)))) :=
  (F.comap2 _).mono (fun _ hs => by rw [hs]; exact balanced_single_pow β hk) (h.shifted_digit_mem_single β _)

omit [Fintype ι] [CharP K p] in
theorem SignedDigitExpansion.nil' (h : SignedDigitExpansion p F D n) (β : CoordIndex dep) (i : ℕ) : n β i ^ p ^ dep β.1.1 = 0 :=
  pow_eq_zero_of_le (Nat.pow_le_pow_right (Fact.out : p.Prime).pos β.2) (h.nil β i)

theorem SignedDigitExpansion.tailWittPolynomial_isExponential (h : SignedDigitExpansion p F D n) (hc : IsWittCharacterSequence p c) : IsWittExponential p (tailWittPolynomial p c D n) :=
  is_witt_exponential_prod _ fun a _ => is_witt_exponential_branch_selector hc (natCast_eq_zero_of_charP K) _ _ (h.nil' a.1 _)

theorem SignedDigitExpansion.coeffSpan_le_comap_shift (h : SignedDigitExpansion p F D n) (u : ι → ℕ) :
    coeffSpan p K (tailWittPolynomial p c D n) u ≤ (F.comap2 (shift p D)).G (HasUniformWeights p u) := by
  have hg : (F.comap2 (shift p D)).weightedCoeffBound (fun I => HasUniformWeights p (slotDegree p I)) (tailWittPolynomial p c D n) :=
    StructuralData.weightedCoeffBound.abelianProd (additive_comp_slotDegree balanced_additive) _
      fun a ha => weightedCoeffBound_branchSelector (natCast_eq_zero_of_charP K) balanced_additive (h.tail_digit_mem_comap_weightEq a.1 (mem_tailIndices_iff.1 ha))
  rw [coeffSpan, Submodule.span_le]
  rintro _ ⟨I, rfl, rfl⟩
  exact hg I

theorem SignedDigitExpansion.ev_integer_tailWittPolynomial (h : SignedDigitExpansion p F D n) (hc : IsWittCharacterSequence p c) (z : ι → ℤ) :
    ev A dep (integerWittPoint p A z) (tailWittPolynomial p c D n) =
      ∏ β : CoordIndex dep, ∏ k ∈ Finset.range (β.1.2 + 1),
        wittCharacterSeries c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)) := by
  rw [tailWittPolynomial, map_prod, input_bound_double_exp, Finset.prod_sigma]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← Finset.prod_range_reflect
    (fun k => wittCharacterSeries c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)))]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [ev_integer_branchSelector (natCast_eq_zero_of_charP K), truncExp_stable_of_nilpotent hc.zero β.2 _ (h.nil β _), Nat.add_sub_cancel]

theorem SignedDigitExpansion.linear_coeff_sub_digit_mem_higher (h : SignedDigitExpansion p F D n) (hc : IsWittCharacterSequence p c) (β : CoordIndex dep) (hl : 0 < dep β.1.1) :
    (tailWittPolynomial p c D n).coeff (Finsupp.single (coordIdx β.1.1 0 hl) (p ^ (dep β.1.1 - 1 - β.1.2))) - n β D ∈
      (F.comap2 (shift p D)).G (BalancedDegTwo p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - β.1.2)))) := by
  have hm : (⟨β, β.1.2⟩ : Σ _ : CoordIndex dep, ℕ) ∈ input_bound_double_exp dep := mem_tailIndices_iff.2 le_rfl
  have key : (tailWittPolynomial p c D n).coeff _ - _ ∈ _ :=
    prod_branchSelector_coeff_sub_mem hc (natCast_eq_zero_of_charP K) balanced_additive balanced_add_degTwo (input_bound_double_exp dep) (L := fun a => a.1.1.1)
      (e := fun a => dep a.1.1.1 - 1 - a.2) (ν := fun a => n a.1 (D + (a.1.1.2 - a.2)))
      (fun a ha => h.tail_digit_mem_comap_weightEq a.1 (mem_tailIndices_iff.1 ha)) (fun a _ => h.nil' a.1 _) hl
      (dep β.1.1 - 1 - β.1.2)
  rw [← Finset.add_sum_erase _ _ hm, ← sub_sub] at key
  have := (Submodule.sub_mem_iff_left _ (Submodule.sum_mem _ ?_)).1 key
  · convert this using 3; simp
  rintro ⟨γ, k⟩ ha
  obtain ⟨hKNe, hk⟩ := Finset.mem_erase.1 ha
  have hk : k ≤ γ.1.2 := mem_tailIndices_iff.1 hk
  dsimp only
  split_ifs with hDiffEq2
  · obtain ⟨hl', he⟩ : γ.1.1 = β.1.1 ∧ dep γ.1.1 - 1 - k = dep β.1.1 - 1 - β.1.2 := hDiffEq2
    have hkj : k = β.1.2 := by have := γ.2; have := β.2; have := congrArg dep hl'; omega
    have hpos : γ.1.2 - k ≠ 0 := fun h0 => hKNe (by
      obtain rfl : γ = β := Subtype.ext (Prod.ext hl' (by omega))
      rw [hkj])
    refine (F.comap2 _).mono (fun s hs => ?_) (h.shifted_digit_mem_single γ _)
    rw [hs, BalancedDegTwo, Finsupp.degree_single, ← he, ← hl']
    exact ⟨balanced_single_pow γ hk, Nat.one_lt_pow hpos (Fact.out : p.Prime).one_lt⟩
  · exact zero_mem _

end AuxiliaryTheory.CoordinateModels.WittPolynomials.GradedFamilies
