/- Reading edition
Combines box estimates and root size bounds with univariate specialization and
factorization by root multiplicities to obtain a bounded factorization in one
distinguished generator.
-/

module
public import P.Vojta.H.HeightTransferAndDerivationBounds
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.P.PolynomialNormAndCoefficientBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.HeightTransfer2
open ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field MvPolynomial

private theorem algOfSize_mono10 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, PolynomialBoundProperties.polynomial_bound_mono h hb, he⟩

private theorem aeval_eq_eval_option_equiv_left2 {γ K : Type} [CommRing K] (c : Option γ → K) (P : MvPolynomial (Option γ) ℤ) :
    aeval c P = ((optionEquivLeft ℤ γ P).map (aeval (c ∘ some)).toRingHom).eval (c none) := by
  induction P using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

private theorem eval_eq_prod_over_root_superset {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K] (p : Polynomial K) (x : K)
    (S : Finset K) (hS : p.roots.toFinset ⊆ S) :
    p.eval x = p.leadingCoeff * ∏ b ∈ S, (x - b) ^ p.roots.count b := by
  conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := p))]
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
  simp only [Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [Finset.prod_multiset_map_count p.roots (fun b => x - b)]
  congr 1
  refine Finset.prod_subset hS fun b _ hb => ?_
  rw [Multiset.mem_toFinset, ← Multiset.count_eq_zero] at hb
  simp [hb]

theorem bounded_factorization_of_root_bound : GeneratorFactorizationReduction := by
  intro G G' hL hS hR E _ g γ _ c f hc hf hPNe hHermitian
  classical
  have hG := hL.1
  obtain ⟨hLevel, hReg, -, -, hQ, -⟩ := hS
  obtain ⟨A, B, hA, hB, hBNe, hAB⟩ := hQ E g (Option γ) c f hc hHermitian hf
  set L := gen (c ∘ some)
  let ψ : MvPolynomial γ ℤ →+* L :=
    eval₂Hom (Int.castRingHom L) fun i => ⟨c (some i), IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have hψ : ∀ q, algebraMap L E.K (ψ q) = aeval (c ∘ some) q := fun q => by
    induction q using MvPolynomial.induction_on with
    | C n => simp [ψ]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp]; simp [ψ]
  have hw : ∀ l, AlgOfSize2 (G g) E.y ((c ∘ some) l) := fun l => algOfSize_mono10 (hG.lowerTail g).le (hc.2.2 (some l))
  have key : ∀ P : MvPolynomial (Option γ) ℤ, Bounded2 (G g) P → aeval c P ≠ 0 →
      ∃ p : Polynomial E.K, p.eval (c none) = aeval c P ∧ p ≠ 0 ∧ p.natDegree ≤ G g ∧
        AlgOfSize2 (G (G g)) E.y p.leadingCoeff ∧ p.leadingCoeff ∈ L ∧
        ∀ b ∈ p.roots, AlgOfSize2 (G (G (G g))) E.y b ∧ IsAlgebraic L b := by
    intro P hP hP0
    have hPb := PolynomialBoundProperties.univariate_bound_option_equiv_left hP
    set q := (optionEquivLeft ℤ γ P).map ψ
    have hMapEq : q.map (algebraMap L E.K) = (optionEquivLeft ℤ γ P).map (aeval (c ∘ some)).toRingHom := by
      rw [Polynomial.map_map]
      congr 1
      exact RingHom.ext hψ
    have hcoeff : ∀ k, (q.map (algebraMap L E.K)).coeff k = aeval (c ∘ some) ((optionEquivLeft ℤ γ P).coeff k) := by
      intro k
      rw [hMapEq, Polynomial.coeff_map]
      rfl
    have hsize : ∀ k, AlgOfSize2 (G (G g)) E.y ((q.map (algebraMap L E.K)).coeff k) := by
      intro k
      refine (hReg E (G g) γ).1 (c ∘ some) _ hw ⟨_, 1, hPb.2 k, ?_, by simp, by rw [hcoeff]; simp⟩
      simpa using PolynomialBoundProperties.bounded_c_of_nat_abs_le (σ := γ) (g := G g) (m := 1) (by simp [Nat.one_le_two_pow])
    have hEvalNone : (q.map (algebraMap L E.K)).eval (c none) = aeval c P := by
      rw [hMapEq, aeval_eq_eval_option_equiv_left2]
    have hp0 : q.map (algebraMap L E.K) ≠ 0 := fun h => hP0 (by rw [← hEvalNone, h, Polynomial.eval_zero])
    have hDegLe : (q.map (algebraMap L E.K)).natDegree ≤ G g :=
      (Polynomial.natDegree_map_le).trans (Polynomial.natDegree_map_le.trans hPb.1)
    refine ⟨q.map (algebraMap L E.K), hEvalNone, hp0, hDegLe, hsize _, ?_, fun b hb => ⟨?_, ?_⟩⟩
    · rw [Polynomial.leadingCoeff, Polynomial.coeff_map]
      exact (q.coeff _).2
    · have hRoot5 := (Polynomial.mem_roots hp0).1 hb
      exact hR E (G (G g)) _ b (hc.1.trans ((hG.lowerTail g).le.trans (hG.lowerTail _).le)) hp0
        (hDegLe.trans (hG.lowerTail _).le) hsize hRoot5
    · refine ⟨q, fun h => hp0 (by rw [h, Polynomial.map_zero]), ?_⟩
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact (Polynomial.mem_roots hp0).1 hb
  have hANe : aeval c A ≠ 0 := by rw [← hAB]; exact mul_ne_zero hBNe hPNe
  obtain ⟨hBoundedIter, evalAlg, hPAux8, dA, lA, hLevelA, levelA⟩ := key A hA hANe
  obtain ⟨pB, branchEvalMap, uniformization_input, hMAux, hBoundAux, hLevelB, stageGrowth⟩ := key B hB hBNe
  set x := c none
  set R := hBoundedIter.roots.toFinset ∪ pB.roots.toFinset
  have hSubNe : ∀ b ∈ R, x - b ≠ 0 := by
    intro b hb h
    rw [sub_eq_zero] at h
    rcases Finset.mem_union.1 hb with hb | hb
    · have hRoot5 := (Polynomial.mem_roots hPAux8).1 (Multiset.mem_toFinset.1 hb)
      rw [Polynomial.IsRoot.def, ← h, evalAlg] at hRoot5
      exact hANe hRoot5
    · have hRoot5 := (Polynomial.mem_roots uniformization_input).1 (Multiset.mem_toFinset.1 hb)
      rw [Polynomial.IsRoot.def, ← h, branchEvalMap] at hRoot5
      exact hBNe hRoot5
  have hRootCount : ∀ p : Polynomial E.K, p.natDegree ≤ G g → ∀ b, p.roots.count b ≤ G g := fun p hp b =>
    (Multiset.count_le_card _ _).trans ((Polynomial.card_roots' _).trans hp)
  have hcard : ∀ p : Polynomial E.K, p.natDegree ≤ G g → p.roots.toFinset.card ≤ G g := fun p hp =>
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hp)
  refine ⟨hBoundedIter.leadingCoeff * pB.leadingCoeff⁻¹, R, fun b => (hBoundedIter.roots.count b : ℤ) - pB.roots.count b, ?_,
    ⟨?_, fun b hb => ?_⟩, ?_, ?_, fun b hb => ⟨?_, ?_⟩⟩
  · have hf' : f = aeval c A / aeval c B := eq_div_of_mul_eq hBNe (by rw [mul_comm]; exact hAB)
    rw [hf', ← evalAlg, ← branchEvalMap, eval_eq_prod_over_root_superset hBoundedIter x R Finset.subset_union_left,
      eval_eq_prod_over_root_superset pB x R Finset.subset_union_right, mul_div_mul_comm, div_eq_mul_inv hBoundedIter.leadingCoeff,
      ← Finset.prod_div_distrib]
    congr 1
    refine Finset.prod_congr rfl fun b hb => ?_
    rw [zpow_sub₀ (hSubNe b hb), zpow_natCast, zpow_natCast]
  · calc R.card ≤ hBoundedIter.roots.toFinset.card + pB.roots.toFinset.card := Finset.card_union_le _ _
      _ ≤ G g + G g := add_le_add (hcard hBoundedIter dA) (hcard pB hMAux)
      _ ≤ G' g := hL.le (hG.val_add_le (i := 1) le_rfl le_rfl) (by norm_num)
  · have hBound : AlgOfSize2 (G (G (G g))) E.y b := by
      rcases Finset.mem_union.1 hb with hb | hb
      · exact (levelA b (Multiset.mem_toFinset.1 hb)).1
      · exact (stageGrowth b (Multiset.mem_toFinset.1 hb)).1
    exact algOfSize_mono10 (hL.le (i := 3) le_rfl (by norm_num)) hBound
  · have hinv := (hLevel E _ _ _ hBoundAux hBoundAux).2.2.2.1
    have hlead := algOfSize_mono10 (hG.lowerTail _).le lA
    exact algOfSize_mono10 (hL.le (i := 4) le_rfl (by norm_num)) (hLevel E _ _ _ hlead hinv).2.1
  · exact isAlgebraic_algebraMap (⟨_, mul_mem hLevelA (inv_mem hLevelB)⟩ : L)
  · rcases Finset.mem_union.1 hb with hb | hb
    · exact (levelA b (Multiset.mem_toFinset.1 hb)).2
    · exact (stageGrowth b (Multiset.mem_toFinset.1 hb)).2
  · have h1 := hRootCount hBoundedIter dA b
    have h2 := hRootCount pB hMAux b
    have h3 : G g ≤ G' g := hL.le (i := 1) le_rfl (by norm_num)
    simp only
    omega

end ArithmeticCore.V.Main7.HeightTransfer2
