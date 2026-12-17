/- Reading edition
Assumes the inputs bundled in `TranscendentalExtensionReduction`, including arithmetic size
bounds, quotient closure, an algebraic root size bound, a factorization of `f`, a dual
derivation, and a logarithmic derivative bound for `D`. Proves monotonicity and closure
properties for `AlgOfSize2`, a signed power product bound, a valuation factorization for
products of differences, and `eq_one_of_pow_relation`. Then proves `root_size_statement_holds`.
Warning: `hProductSqBound` binds a product bound in one proof and a product-rewriting equality
with no bound in another. Warning: `hValNe` binds an equality of valuations, despite its name,
and `ha0` binds `a ≠ 0`.
-/

module
public import P.Vojta.H.HeightTransferAndDerivationBounds
public import P.Vojta.S.SimpleExtensionLogDerivativeBounds
public import P.Vojta.A.AmbientTensorValuationExtension
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.I.IntegerPolynomialBoundProperties

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.HeightTransfer2
open ArithmeticCore.V.Vojta ArithmeticCore.V.TensorValuationExtension ArithmeticCore.V.TensorValuationExtension.ForwardStep ArithmeticCore.V.LogJacobianBounds MvPolynomial PolynomialBoundProperties
open Fintype (card)

namespace TranscendentalDerivationExtension

theorem algOfSize_mono14 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, polynomial_bound_mono h hb, he⟩

variable {G : ℕ → ℕ} {E : IndependentParameterField} {g : ℕ}

theorem algOfSize_iterate_mono2 (hG : Good G) {i j : ℕ} {x : E.K} (hx : AlgOfSize2 (G^[i] g) E.y x) (hij : i ≤ j) :
    AlgOfSize2 (G^[j] g) E.y x :=
  algOfSize_mono14 (hG.iterate_growth_le_tower hij le_rfl) hx

theorem algOfSize_add (hA : Size2.ArithmeticSizeBounds G) {i : ℕ} {a b : E.K} (ha : AlgOfSize2 (G^[i] g) E.y a)
    (hb : AlgOfSize2 (G^[i] g) E.y b) : AlgOfSize2 (G^[i + 1] g) E.y (a + b) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a b ha hb).1

theorem algOfSize_mul (hA : Size2.ArithmeticSizeBounds G) {i : ℕ} {a b : E.K} (ha : AlgOfSize2 (G^[i] g) E.y a)
    (hb : AlgOfSize2 (G^[i] g) E.y b) : AlgOfSize2 (G^[i + 1] g) E.y (a * b) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a b ha hb).2.1

theorem algOfSize_neg (hA : Size2.ArithmeticSizeBounds G) {i : ℕ} {a : E.K} (ha : AlgOfSize2 (G^[i] g) E.y a) :
    AlgOfSize2 (G^[i + 1] g) E.y (-a) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a a ha ha).2.2.1

theorem bounded_inv2 (hA : Size2.ArithmeticSizeBounds G) {i : ℕ} {a : E.K} (ha : AlgOfSize2 (G^[i] g) E.y a) :
    AlgOfSize2 (G^[i + 1] g) E.y a⁻¹ := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a a ha ha).2.2.2.1

theorem algOfSize_sub (hG : Good G) (hA : Size2.ArithmeticSizeBounds G) {i : ℕ} {a b : E.K} (ha : AlgOfSize2 (G^[i] g) E.y a)
    (hb : AlgOfSize2 (G^[i] g) E.y b) : AlgOfSize2 (G^[i + 2] g) E.y (a - b) := by
  rw [sub_eq_add_neg]
  exact algOfSize_add hA (algOfSize_iterate_mono2 hG ha (Nat.le_succ i)) (algOfSize_neg hA hb)

theorem algOfSize_div (hG : Good G) (hA : Size2.ArithmeticSizeBounds G) {i : ℕ} {a b : E.K} (ha : AlgOfSize2 (G^[i] g) E.y a)
    (hb : AlgOfSize2 (G^[i] g) E.y b) : AlgOfSize2 (G^[i + 2] g) E.y (a / b) := by
  rw [div_eq_mul_inv]
  exact algOfSize_mul hA (algOfSize_iterate_mono2 hG ha (Nat.le_succ i)) (bounded_inv2 hA hb)

theorem zpow_eq_div_toNat {K : Type} [Field K] (u : K) (m : ℤ) : u ^ m = u ^ m.toNat / u ^ (-m).toNat := by
  rcases le_or_gt 0 m with hm | hm
  · have h1 : (-m).toNat = 0 := by omega
    rw [h1, pow_zero, div_one, ← zpow_natCast, Int.toNat_of_nonneg hm]
  · have h1 : m.toNat = 0 := by omega
    rw [h1, pow_zero, one_div, ← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]

theorem prod_map_bind_replicate {K : Type} [CommMonoid K] (R : Finset K) (e : K → ℕ) (h : K → K) :
    ((R.val.bind fun β => Multiset.replicate (e β) β).map h).prod = ∏ β ∈ R, h β ^ e β := by
  rw [Multiset.map_bind, Multiset.prod_bind, Finset.prod_eq_multiset_prod]
  congr 1
  refine Multiset.map_congr rfl fun β _ => ?_
  rw [Multiset.map_replicate, Multiset.prod_replicate]

theorem card_bind_replicate_le {K : Type} (R : Finset K) (e : K → ℕ) (B : ℕ) (he : ∀ β ∈ R, e β ≤ B) :
    Multiset.card (R.val.bind fun β => Multiset.replicate (e β) β) ≤ R.card * B := by
  rw [Multiset.card_bind]
  simp only [Function.comp_def, Multiset.card_replicate]
  rw [← Finset.sum_eq_multiset_sum]
  simpa using Finset.sum_le_card_nsmul R e B he

theorem mem_of_mem_bind_replicate {K : Type} {R : Finset K} {e : K → ℕ} {β : K}
    (h : β ∈ R.val.bind fun β => Multiset.replicate (e β) β) : β ∈ R := by
  obtain ⟨γ, hγ, hβ⟩ := Multiset.mem_bind.1 h
  rw [Multiset.eq_of_mem_replicate hβ]
  exact hγ

theorem alg_of_size_mul_zpow_prod (hG : Good G) (quotientClosure : Size2.QuotientClosure G) {i : ℕ} (hi : 3 ≤ i) (a : E.K) (w : E.K → E.K)
    (R : Finset E.K) (n : E.K → ℤ) (ha : AlgOfSize2 (G^[i] g) E.y a) (h1 : AlgOfSize2 (G^[i] g) E.y 1)
    (hw : ∀ β ∈ R, AlgOfSize2 (G^[i] g) E.y (w β) ∧ w β ≠ 0) (hR : R.card ≤ G g)
    (hn : ∀ β ∈ R, (n β).natAbs ≤ G g) :
    AlgOfSize2 (G^[i + 1] g) E.y (a * (∏ β ∈ R, w β ^ (n β).toNat) / ∏ β ∈ R, w β ^ (-n β).toNat) := by
  classical
  let W : Option E.K → E.K := fun o => o.elim a fun z => if z ∈ R then w z else 1
  have hW : ∀ l, AlgOfSize2 (G^[i] g) E.y (W l) := by
    rintro (_ | z)
    · exact ha
    · by_cases hz : z ∈ R
      · simpa [W, hz] using (hw z hz).1
      · simpa [W, hz] using h1
  have hCardLe : R.card * G g ≤ G^[2] g := hG.val_prod_le_add (i := 1) hR le_rfl
  have hProductSqBound : ∀ e : E.K → ℕ, (∀ β ∈ R, e β ≤ G g) →
      Bounded2 (G^[2] g) (∏ β ∈ R, X (some β) ^ e β : MvPolynomial (Option E.K) ℤ) := by
    intro e he
    refine polynomial_bound_mono hCardLe (bounded_prod17 R _ fun β hβ => polynomial_bound_mono ?_ (bounded_pow (bounded_X (some β)) (e β)))
    simpa using he β hβ
  have hpos : ∀ β ∈ R, (n β).toNat ≤ G g := fun β hβ => by have := hn β hβ; omega
  have hneg : ∀ β ∈ R, (-n β).toNat ≤ G g := fun β hβ => by have := hn β hβ; omega
  have h3 : 1 + G^[2] g ≤ G^[i] g := by
    have h2 : 1 ≤ G^[2] g := by have := hG.add_le_iterate 2 g; omega
    exact (hG.val_add_le h2 le_rfl).trans (hG.iterate_growth_le_tower hi le_rfl)
  have hnum : Bounded2 (G^[i] g) (X none * ∏ β ∈ R, X (some β) ^ (n β).toNat : MvPolynomial (Option E.K) ℤ) :=
    polynomial_bound_mono h3 (bounded_mul44 (bounded_X none) (hProductSqBound _ hpos))
  have hden : Bounded2 (G^[i] g) (∏ β ∈ R, X (some β) ^ (-n β).toNat : MvPolynomial (Option E.K) ℤ) :=
    polynomial_bound_mono ((Nat.le_add_left _ 1).trans h3) (hProductSqBound _ hneg)
  have hProdNe : ∏ β ∈ R, w β ^ (-n β).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun β hβ => pow_ne_zero _ (hw β hβ).2
  have hAevalProd : ∀ (e : E.K → ℕ), aeval W (∏ β ∈ R, X (some β) ^ e β : MvPolynomial (Option E.K) ℤ) =
      ∏ β ∈ R, w β ^ e β := by
    intro e
    rw [map_prod]
    refine Finset.prod_congr rfl fun β hβ => ?_
    simp [W, hβ]
  rw [Function.iterate_succ_apply']
  refine (quotientClosure E (G^[i] g) (Option E.K)).1 W _ hW ⟨_, _, hnum, hden, ?_, ?_⟩
  · rw [hAevalProd]
    exact hProdNe
  · rw [hAevalProd, map_mul, hAevalProd, aeval_X]
    simp only [W, Option.elim]
    field_simp

section Valuation
variable {M : Type} [Field M] {O : ValuationSubring M} {x a₀ : M}

theorem valuation_prod_sub_factor (s : Multiset M)
    (hClosest : ∀ a ∈ s, O.valuation (x - a₀) ≤ O.valuation (x - a)) :
    ∃ n ≤ Multiset.card s, O.valuation (s.map (x - ·)).prod =
      O.valuation (s.map (comparisonFactor O x a₀ 1)).prod * O.valuation (x - a₀) ^ n := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp⟩
  | cons a s ih =>
    obtain ⟨n, hns, hn⟩ := ih fun c hc => hClosest c (Multiset.mem_cons_of_mem hc)
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, hn, Multiset.card_cons]
    by_cases h : O.valuation (x - a₀) < O.valuation (a₀ - a)
    · refine ⟨n, hns.trans (Nat.le_succ _), ?_⟩
      rw [comparison_factor_eq_sub h, valuation_sub_eq_center_sub h]
      ac_rfl
    · refine ⟨n + 1, Nat.succ_le_succ hns, ?_⟩
      rw [comparison_factor_eq_scale h, valuation_sub_eq_approx_dist (hClosest a (Multiset.mem_cons_self a s)) h, map_one,
        one_mul, pow_succ]
      ac_rfl

end Valuation

theorem eq_one_of_pow_relation {Γ : Type*} [CommGroupWithZero Γ] {y δ : Γ} {n m B : ℕ} (hδ : δ ≠ 0)
    (hn : n ≤ B) (hm : m ≤ B) (h : y * δ ^ n = δ ^ m)
    (hNonzero : ∀ k : ℕ, 0 < k → k ≤ B → δ ^ k ≠ y ∧ δ ^ k ≠ y⁻¹) : y = 1 := by
  rcases le_or_gt n m with hnm | hnm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [pow_add, mul_comm (δ ^ n)] at h
    have hy : y = δ ^ k := mul_right_cancel₀ (pow_ne_zero n hδ) h
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hy, hk, pow_zero]
    · exact absurd hy.symm (hNonzero k hk (by omega)).1
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hnm
    have h' : y * δ ^ (k + 1) * δ ^ m = 1 * δ ^ m := by
      rw [one_mul, mul_assoc, ← pow_add]
      convert h using 3
      omega
    have h1 : y * δ ^ (k + 1) = 1 := mul_right_cancel₀ (pow_ne_zero m hδ) h'
    exact absurd (eq_inv_of_mul_eq_one_right h1) (hNonzero (k + 1) k.succ_pos (by omega)).2

theorem pow_ne_valuation_of_no_small_value (hG : Good G) (hA : Size2.ArithmeticSizeBounds G) (hRoot : AlgebraicRootSizeBound G) [IsAlgClosed E.K]
    (O : ValuationSubring E.K) (K₀ : IntermediateField ℚ E.K) [IsAlgClosed K₀] (hτ : card E.τ ≤ g)
    (h0 : AlgOfSize2 (G^[1] g) E.y 0) (h1 : AlgOfSize2 (G^[1] g) E.y 1) {f : E.K} (hfK : f ∈ K₀)
    (hAlg : AlgOfSize2 (G^[4] g) E.y f) {δ : O.ValueGroup}
    (hnone : ∀ z ∈ K₀, AlgOfSize2 (G^[7] g) E.y z → O.valuation z ≠ δ) (k : ℕ) (hk : 0 < k) (hkLe : k ≤ G^[2] g) :
    δ ^ k ≠ O.valuation f ∧ δ ^ k ≠ (O.valuation f)⁻¹ := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (⟨f, hfK⟩ : K₀) hk
  have hr' : (r : E.K) ^ k = f := by simpa using congrArg (fun t : K₀ => (t : E.K)) hr
  have hNegF : AlgOfSize2 (G^[5] g) E.y (-f) := algOfSize_neg hA hAlg
  have hrs : AlgOfSize2 (G^[6] g) E.y (r : E.K) := by
    rw [Function.iterate_succ_apply']
    refine hRoot E (G^[5] g) (Polynomial.X ^ k - Polynomial.C f) r ?_ (Polynomial.X_pow_sub_C_ne_zero hk f) ?_ ?_ ?_
    · exact hτ.trans (hG.le_growth_iterate 5 g)
    · rw [Polynomial.natDegree_X_pow_sub_C]
      exact hkLe.trans (hG.iterate_growth_le_tower (by norm_num) le_rfl)
    · intro j
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      split_ifs with hjk hj0 hj0
      · omega
      · simpa using algOfSize_iterate_mono2 hG h1 (by norm_num : 1 ≤ 5)
      · simpa using hNegF
      · simpa using algOfSize_iterate_mono2 hG h0 (by norm_num : 1 ≤ 5)
    · simp [hr']
  constructor
  · intro heq
    refine hnone r r.2 (algOfSize_iterate_mono2 hG hrs (by norm_num)) ?_
    refine (pow_left_inj₀ zero_le zero_le hk.ne').1 ?_
    rw [← map_pow, hr', heq]
  · intro heq
    refine hnone (r : E.K)⁻¹ (inv_mem r.2) (bounded_inv2 hA hrs) ?_
    refine (pow_left_inj₀ zero_le zero_le hk.ne').1 ?_
    rw [← map_pow, inv_pow, hr', map_inv₀, heq]

end TranscendentalDerivationExtension

open TranscendentalDerivationExtension

theorem root_size_statement_holds : TranscendentalExtensionReduction := by
  intro dual G G' hL hEstimates hAlgCard hRoot factor E _ O g γ _ c hc hNotAlgebraic strict D hD
  classical
  obtain ⟨hA, quotientClosure, -⟩ := hEstimates
  have hG : Good G := hL.1
  let K₀ : IntermediateField ℚ E.K := relativeAlgebraicClosure2 (gen (c ∘ some))
  have : IsAlgClosed K₀ := is_alg_closed_relative_closure _
  have hτ : card E.τ ≤ g := hc.1
  have hxs : AlgOfSize2 g E.y (c none) := hc.2.2 none
  have h0 : AlgOfSize2 (G^[1] g) E.y 0 := by
    simpa using (hA E g (c none) (c none) hxs hxs).2.2.2.2.2 0 (by simp)
  have h1 : AlgOfSize2 (G^[1] g) E.y 1 := by
    simpa using (hA E g (c none) (c none) hxs hxs).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
  have hxK : c none ∉ K₀ := fun h => hNotAlgebraic (mem_relative_algebraic_closure_iff.1 h)
  obtain ⟨derivD, hDerivDVanishes, hDualSpec3⟩ := exists_derivation_of_transcendental dual K₀ fun h => hxK (mem_of_isAlgebraic_of_isAlgClosed K₀ h)
  have hxa : ∀ a ∈ K₀, c none - a ≠ 0 := fun a ha h => hxK (sub_eq_zero.1 h ▸ ha)
  have hfin : {z | z ∈ K₀ ∧ AlgOfSize2 (G^[1] g) E.y z}.Finite :=
    (hAlgCard E (G g) (hτ.trans (hG.le_growth_iterate 1 g))).1.subset fun z hz => hz.2
  obtain ⟨a₀, ⟨haZeroMemBase, haZeroSpec⟩, ha₀⟩ :=
    Set.exists_min_image _ (fun z => O.valuation (c none - z)) hfin ⟨0, zero_mem _, h0⟩
  have hValNe2 : O.valuation (c none - a₀) ≠ 0 := (Valuation.ne_zero_iff _).2 (hxa a₀ haZeroMemBase)
  obtain ⟨b, hbMemK, hbs, hbNe, hValCases⟩ : ∃ b ∈ K₀, AlgOfSize2 (G^[7] g) E.y b ∧ b ≠ 0 ∧
      (O.valuation b = O.valuation (c none - a₀) ∨
        (b = 1 ∧ ∀ z ∈ K₀, AlgOfSize2 (G^[7] g) E.y z → O.valuation z ≠ O.valuation (c none - a₀))) := by
    by_cases hex : ∃ z ∈ K₀, AlgOfSize2 (G^[7] g) E.y z ∧ O.valuation z = O.valuation (c none - a₀)
    · obtain ⟨z, hAlgebraic, hzs, hValNe⟩ := hex
      refine ⟨z, hAlgebraic, hzs, fun h => hValNe2 ?_, Or.inl hValNe⟩
      rw [← hValNe, h, map_zero]
    · push Not at hex
      exact ⟨1, one_mem _, algOfSize_iterate_mono2 hG h1 (by norm_num), one_ne_zero, Or.inr ⟨rfl, hex⟩⟩
  obtain ⟨D', hDExt, hDSpec⟩ : ∃ D' : Derivation ℚ E.K E.K, (∀ z ∈ K₀, D' z = D z) ∧
      D' (c none) = D a₀ + (c none - a₀) * (D b / b) :=
    ⟨D + (D a₀ + (c none - a₀) * (D b / b) - D (c none)) • derivD, fun z hz => by simp [hDerivDVanishes z hz],
      by simp [hDualSpec3]⟩
  rw [← hDExt a₀ haZeroMemBase, ← hDExt b hbMemK] at hDSpec
  have hShiftSmall : ∀ z ∈ K₀, AlgOfSize2 (G^[9] g) E.y z → LogDerivBounded O strict D' z := by
    intro z hz hzs
    unfold LogDerivBounded
    rw [hDExt z hz]
    exact hD z (mem_relative_algebraic_closure_iff.1 hz) (algOfSize_mono14 (hL.le le_rfl (by norm_num)) hzs)
  refine ⟨D', fun z hz => hDExt z (le_relative_algebraic_closure _ hz), fun f hf hAlg => ?_⟩
  by_cases hfZero : f = 0
  · subst hfZero
    simp [LogDerivBounded]
  obtain ⟨a, R, n, hfac, hFactorBounds, hFactorProp, haK, hRK⟩ := factor E g γ c f hc hf hfZero hAlg
  have haMemBase : a ∈ K₀ := mem_relative_algebraic_closure_iff.2 haK
  have hRootsMemBase : ∀ β ∈ R, β ∈ K₀ := fun β hβ => mem_relative_algebraic_closure_iff.2 (hRK β hβ).1
  have hn : ∀ β ∈ R, (n β).natAbs ≤ G g := fun β hβ => (hRK β hβ).2
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hfZero (by rw [hfac, zero_mul])
  have hSubAlgBound : ∀ β ∈ R, AlgOfSize2 (G^[3] g) E.y (a₀ - β) := fun β hβ => algOfSize_sub hG hA haZeroSpec (hFactorBounds.2 β hβ)
  let P : Multiset E.K := R.val.bind fun β => Multiset.replicate (n β).toNat β
  let Q : Multiset E.K := R.val.bind fun β => Multiset.replicate (-n β).toNat β
  have hPR : ∀ β ∈ P + Q, β ∈ R := fun β hβ => (Multiset.mem_add.1 hβ).elim mem_of_mem_bind_replicate mem_of_mem_bind_replicate
  have hProductSqBound : ∀ h : E.K → E.K, a * (P.map h).prod / (Q.map h).prod =
      a * (∏ β ∈ R, h β ^ (n β).toNat) / ∏ β ∈ R, h β ^ (-n β).toNat := fun h => by
    rw [prod_map_bind_replicate, prod_map_bind_replicate]
  have hCardP : Multiset.card P ≤ G^[2] g :=
    (card_bind_replicate_le R _ (G g) fun β hβ => by have := hn β hβ; omega).trans (hG.val_prod_le_add (i := 1) hFactorBounds.1 le_rfl)
  have hCardQ : Multiset.card Q ≤ G^[2] g :=
    (card_bind_replicate_le R _ (G g) fun β hβ => by have := hn β hβ; omega).trans (hG.val_prod_le_add (i := 1) hFactorBounds.1 le_rfl)
  have hf' : f = a * (P.map (c none - ·)).prod / (Q.map (c none - ·)).prod := by
    rw [hProductSqBound, hfac, mul_div_assoc, ← Finset.prod_div_distrib]
    congr 1
    exact Finset.prod_congr rfl fun β _ => zpow_eq_div_toNat _ _
  have hClosest : ∀ β ∈ P + Q, O.valuation (c none - a₀) ≤ O.valuation (c none - β) := fun β hβ =>
    ha₀ β ⟨hRootsMemBase β (hPR β hβ), hFactorBounds.2 β (hPR β hβ)⟩
  have hMinP : ∀ β ∈ P, O.valuation (c none - a₀) ≤ O.valuation (c none - β) :=
    fun β hβ => hClosest β (Multiset.mem_add.2 (Or.inl hβ))
  have hMinQ : ∀ β ∈ Q, O.valuation (c none - a₀) ≤ O.valuation (c none - β) :=
    fun β hβ => hClosest β (Multiset.mem_add.2 (Or.inr hβ))
  have hFactorMem : ∀ β ∈ R, comparisonFactor O (c none) a₀ b β ∈ K₀ := by
    intro β hβ
    unfold comparisonFactor
    split_ifs
    · exact sub_mem haZeroMemBase (hRootsMemBase β hβ)
    · exact hbMemK
  have hQuotientMem : a * (P.map (comparisonFactor O (c none) a₀ b)).prod / (Q.map (comparisonFactor O (c none) a₀ b)).prod ∈
      K₀ := by
    rw [hProductSqBound]
    exact div_mem (mul_mem haMemBase (prod_mem fun β hβ => pow_mem (hFactorMem β hβ) _))
      (prod_mem fun β hβ => pow_mem (hFactorMem β hβ) _)
  have hAlgEight : AlgOfSize2 (G^[8] g) E.y
      (a * (P.map (comparisonFactor O (c none) a₀ b)).prod / (Q.map (comparisonFactor O (c none) a₀ b)).prod) := by
    rw [hProductSqBound]
    refine alg_of_size_mul_zpow_prod hG quotientClosure (i := 7) (by norm_num) a _ R n (algOfSize_iterate_mono2 (i := 1) hG hFactorProp (by norm_num))
      (algOfSize_iterate_mono2 hG h1 (by norm_num)) (fun β hβ => ⟨?_, comparison_factor_ne_zero hbNe β⟩) hFactorBounds.1 hn
    unfold comparisonFactor
    split_ifs
    · exact algOfSize_iterate_mono2 hG (hSubAlgBound β hβ) (by norm_num)
    · exact hbs
  rw [hf']
  refine growth_bound_of_comparison_quotient strict D' hbNe ha0 hDSpec (fun β hβ => hxa β (hRootsMemBase β (hPR β hβ))) hClosest
    (fun β hβ => hShiftSmall _ (div_mem (sub_mem haZeroMemBase (hRootsMemBase β (hPR β hβ))) hbMemK)
      (algOfSize_div hG hA (algOfSize_iterate_mono2 hG (hSubAlgBound β (hPR β hβ)) (by norm_num)) hbs)) ?_ ?_
    (hShiftSmall _ hQuotientMem (algOfSize_iterate_mono2 hG hAlgEight (by norm_num)))
  · intro β hβ heq
    rcases hValCases with hvb | ⟨rfl, hnone⟩
    · rw [map_div₀, heq, hvb, div_self hValNe2]
    · exact absurd heq (hnone _ (sub_mem haZeroMemBase (hRootsMemBase β (hPR β hβ)))
        (algOfSize_iterate_mono2 hG (hSubAlgBound β (hPR β hβ)) (by norm_num)))
  · rcases hValCases with hvb | ⟨rfl, hnone⟩
    · have hValEq : O.valuation (a * (P.map (c none - ·)).prod / (Q.map (c none - ·)).prod) =
          O.valuation (a * (P.map (comparisonFactor O (c none) a₀ b)).prod /
            (Q.map (comparisonFactor O (c none) a₀ b)).prod) := by
        rw [map_div₀, map_mul, map_div₀, map_mul, valuation_prod_eq_comparison_prod hvb _ hMinP, valuation_prod_eq_comparison_prod hvb _ hMinQ]
      exact fun h => hValEq ▸ h
    · intro hv1
      obtain ⟨m₁, hm₁, hn₁⟩ := valuation_prod_sub_factor P hMinP
      obtain ⟨m₂, hm₂, hn₂⟩ := valuation_prod_sub_factor Q hMinQ
      have hValQNe : O.valuation (Q.map (comparisonFactor O (c none) a₀ 1)).prod ≠ 0 := by
        refine (Valuation.ne_zero_iff _).2 fun h => ?_
        obtain ⟨β, -, hBetaEq⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
        exact comparison_factor_ne_zero one_ne_zero β hBetaEq
      have hAlgFour : AlgOfSize2 (G^[4] g) E.y
          (a * (P.map (comparisonFactor O (c none) a₀ 1)).prod / (Q.map (comparisonFactor O (c none) a₀ 1)).prod) := by
        rw [hProductSqBound]
        refine alg_of_size_mul_zpow_prod hG quotientClosure (i := 3) le_rfl a _ R n (algOfSize_iterate_mono2 (i := 1) hG hFactorProp (by norm_num))
          (algOfSize_iterate_mono2 hG h1 (by norm_num)) (fun β hβ => ⟨?_, comparison_factor_ne_zero one_ne_zero β⟩) hFactorBounds.1 hn
        unfold comparisonFactor
        split_ifs
        · exact hSubAlgBound β hβ
        · exact algOfSize_iterate_mono2 hG h1 (by norm_num)
      refine eq_one_of_pow_relation (B := G^[2] g) hValNe2 (hm₁.trans hCardP) (hm₂.trans hCardQ) ?_
        fun k hk hkLe => pow_ne_valuation_of_no_small_value hG hA hRoot O K₀ hτ h0 h1 hQuotientMem hAlgFour hnone k hk hkLe
      rw [map_div₀, map_mul, hn₁, hn₂, div_eq_one_iff_eq (mul_ne_zero hValQNe (pow_ne_zero _ hValNe2))] at hv1
      rw [map_div₀, map_mul, div_mul_eq_mul_div, div_eq_iff hValQNe, mul_assoc, hv1, mul_comm]

end ArithmeticCore.V.Main7.HeightTransfer2
