/- Reading edition
Shows bounded pair data yields a transcendence basis with bounded generators and uses this
to prove the valuation Jacobian bound.
-/

module
public import P.Arithmetic.S.ShiftChainIterationAndJacobianBounds
import P.Arithmetic.V.ValuationJacobianBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveTranscendence
open StatementData MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2 ArithmeticCore.ProofSteps
open ArithmeticCore.EffectiveHeights ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds

namespace ValuationJacobianBound

theorem valuation_bound_mono5 {a g g' : ℕ} {K : Type} [Field K] [CharZero K] {n : ℕ} {z : Fin n → K} (h : g ≤ g')
    (hz : HasBoundedFieldGenerators2 a g z) : HasBoundedFieldGenerators2 a g' z := by
  obtain ⟨hb, hn, s, hs, w, hw, hgen⟩ := hz
  exact ⟨hb, hn, s, hs, w, fun l => alg_of_size_mono2 h (hw l), hgen⟩

theorem generatedBasis_of_pairBounded {a g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hT : IsBoundedCoordinateBasis a P T)
    (h : PairBounded2 g P T) : HasBoundedFieldGenerators2 a g (P.x ∘ T) :=
  ⟨hT.1, hT.2.1, P.M + 1, hT.2.2, P.x, h.2.2.1, P.coordinatesGenerateField⟩

end ValuationJacobianBound

open ValuationJacobianBound ArithmeticCore.ProofSteps.ValuationJacobianBound in
theorem valuation_jacobian_bound : EffectiveTranscendence.ValuationJacobianBound := by
  intro hRefinement a G G' hG hRb hSt g P T e s t b O u hFAuxiliary hR hTMem hu hunit
  obtain ⟨hBControl, hDual, -, he, ht, hb, hRegAux, hreg⟩ := hR
  obtain ⟨huLeft, huRight⟩ := hu
  have hT := hG.1
  have hGIterGe : ∀ i, g ≤ G^[i] g := fun i => hT.le_growth_iterate i g
  have law := hT.field P.K P.n (P.x ∘ T) hFAuxiliary.1 hFAuxiliary.2.1
  have am := hT.independence3 ⟨P.K, Fin P.n, P.x ∘ T, hFAuxiliary.1.1⟩
  have hBinNe : jacobianDet4 P.basisOfQDerivations u ≠ 0 := fun h => huRight (by rw [log_jacobian_eq_jacobian_div_prod2, h, zero_div])
  obtain ⟨hind, D, hD, hchain⟩ := (hRefinement P.K P.n P.basisOfQDerivations u).2 hBinNe
  have hRefine := (hRefinement P.K P.n D u).1 hD
  obtain ⟨hIndepD, hRbBound⟩ := hRb g P.K P.n (P.x ∘ T) u (generatedBasis_of_pairBounded hFAuxiliary hBControl) hind huLeft
  have hconst : ∀ m : ℤ, m.natAbs ≤ 2 ^ g → AlgOfSize2 (G g) (P.x ∘ T) (m : P.K) :=
    fun m hm => (am g b b hb hb).2.2.2.2.2 m hm
  have hShiftSize : ∀ l i, AlgOfSize2 (G g) (P.x ∘ T) (P.basisOfQDerivations l ((P.x ∘ T) i)) := by
    intro l i
    change AlgOfSize2 _ _ (P.basisOfQDerivations l (P.x (T i)))
    rw [hDual i l]
    split_ifs
    · simpa using hconst 1 (by simp [Nat.one_le_two_pow])
    · simpa using hconst 0 (by simp)
  have hBinSize : AlgOfSize2 (G^[3] g) (P.x ∘ T) (jacobianDet4 P.basisOfQDerivations u) :=
    law.det (G (G g)) (Matrix.of fun i j => P.basisOfQDerivations j (u i))
      fun i j => law.deriv (G g) (P.basisOfQDerivations j) (u i) (hShiftSize j) (alg_of_size_mono2 (hGIterGe 1) (huLeft i))
  have hc : AlgOfSize2 (G^[4] g) (P.x ∘ T) (b * jacobianDet4 P.basisOfQDerivations u ^ e) := by
    have hw : ∀ l, AlgOfSize2 (G^[3] g) (P.x ∘ T) (![b, jacobianDet4 P.basisOfQDerivations u] l) := by
      intro l
      fin_cases l
      · exact alg_of_size_mono2 (hGIterGe 3) hb
      · exact hBinSize
    have hMonomialEq : (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) = monomial (Finsupp.single 0 1 + Finsupp.single 1 e) 1 := by
      rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
    have hq : aeval ![b, jacobianDet4 P.basisOfQDerivations u] (1 : MvPolynomial (Fin 2) ℤ) * (b * jacobianDet4 P.basisOfQDerivations u ^ e) =
        aeval ![b, jacobianDet4 P.basisOfQDerivations u] (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) := by
      simp
    have hcard : Fintype.card (Fin 2) ≤ (a + 2) ^ 2 := by
      rw [Fintype.card_fin]
      exact le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ a + 2) 2)
    rw [Function.iterate_succ_apply']
    refine law.quot (G^[3] g) (Fin 2) _ _ hcard hw ⟨X 0 * X 1 ^ e, 1, bounded_monomial_one4 _ hMonomialEq ?_,
      bounded_monomial_one4 0 (by rw [← C_1, C_apply]) (by simp), by simp, hq⟩
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X_pow]
    have := hT.add_le_iterate 3 g
    omega
  have hcu : AlgOfSize2 (G^[5] g) u (b * jacobianDet4 P.basisOfQDerivations u ^ e) := by
    rw [Function.iterate_succ_apply']
    exact (hRbBound (G^[4] g) (hGIterGe 4) _).1 hc
  have hGIterMono : G g ≤ G^[5] g := hT.iterate_mono_in_count (i := 1) (by norm_num) le_rfl
  have htu : ∀ j, AlgOfSize2 (G^[5] g) u (t j) := fun j =>
    alg_of_size_mono2 hGIterMono ((hRbBound g le_rfl (t j)).1 (ht j))
  by_cases hEscape : ∃ x ∈ O, AlgOfSize2 (G (G^[5] g)) u x ∧ ∃ j, D j x ∉ O
  ·
    obtain ⟨x, hxProp, hxs, j, hxj⟩ := hEscape
    right
    have hxb : AlgOfSize2 (G^[7] g) (P.x ∘ T) x := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hRbBound _ ((hGIterGe 6).trans_eq (Function.iterate_succ_apply' G 5 g)) x).2 hxs
    obtain ⟨y, hy1, hDyEq, hySize⟩ : ∃ y, O.valuation y = 1 ∧ D j y = D j x ∧ AlgOfSize2 (G^[9] g) (P.x ∘ T) y := by
      by_cases hx1 : O.valuation x = 1
      · exact ⟨x, hx1, rfl, alg_of_size_mono2 (hT.iterate_mono_in_count (by norm_num) le_rfl) hxb⟩
      · have hxLt : O.valuation x < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff x).2 hxProp) hx1
        have h1 : AlgOfSize2 (G^[8] g) (P.x ∘ T) (1 : P.K) := by
          rw [Function.iterate_succ_apply']
          have hAmOne := (am (G^[7] g) x x hxb hxb).2.2.2.2.2 1 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
          rw [Int.cast_one] at hAmOne
          exact hAmOne
        refine ⟨1 + x, Valuation.map_one_add_of_lt _ hxLt, by simp, ?_⟩
        rw [Function.iterate_succ_apply']
        exact (am (G^[8] g) 1 x h1 (alg_of_size_mono2 (hT.iterate_mono_in_count (by norm_num) le_rfl) hxb)).1
    have hUpdateVal : ∀ l, O.valuation (Function.update u j y l) = 1 := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simpa using hy1
      · simpa [hl] using hunit l
    have hUpdateMul : jacobianDet4 P.basisOfQDerivations (Function.update u j y) = D j x * jacobianDet4 P.basisOfQDerivations u := by
      rw [hchain (Function.update u j y), hRefine j y, hDyEq]
    have hDGt : 1 < O.valuation (D j x) := by
      rw [← not_le, O.valuation_le_one_iff]
      exact hxj
    have hlt : O.valuation (P.logJacobian2 u) < O.valuation (P.logJacobian2 (Function.update u j y)) := by
      rw [valuation_log_jacobian_eq P O hunit, valuation_log_jacobian_eq P O hUpdateVal, hUpdateMul, map_mul]
      have hpos : 0 < O.valuation (jacobianDet4 P.basisOfQDerivations u) := by
        rw [zero_lt_iff]
        exact (Valuation.ne_zero_iff _).2 hBinNe
      simpa using mul_lt_mul_of_pos_right hDGt hpos
    refine ⟨Function.update u j y, ⟨fun l => ?_, fun h0 => ?_⟩, hUpdateVal, hlt⟩
    · rcases eq_or_ne l j with rfl | hl
      · simpa using alg_of_size_mono2 (hG.le (by norm_num : 9 ≤ 99) le_rfl) hySize
      · simpa [hl] using alg_of_size_mono2 (hG.le (i := 0) (by norm_num) le_rfl) (huLeft l)
    · rw [h0, map_zero] at hlt
      exact absurd hlt (not_lt.2 zero_le')
  ·
    push_neg at hEscape
    by_cases hWitness : 1 ≤ O.valuation (b * P.logJacobian2 u ^ e)
    · exact Or.inl hWitness
    exfalso
    push_neg at hWitness
    have hvc : O.valuation (b * jacobianDet4 P.basisOfQDerivations u ^ e) < 1 := by
      rwa [map_mul, map_pow, ← valuation_log_jacobian_eq P O hunit, ← map_pow, ← map_mul]
    have hOu : ContainsCoords O u := ⟨hTMem.1, fun l => (O.valuation_le_one_iff _).1 (hunit l).le⟩
    obtain ⟨O', hOValid, hOBound, hdom⟩ := hSt (G^[5] g) P.K O P.n u D (b * jacobianDet4 P.basisOfQDerivations u ^ e)
      (valuation_bound_mono5 hGIterMono hIndepD) hD hOu (mul_ne_zero hRegAux (pow_ne_zero _ hBinNe)) hcu hvc hEscape
    have hOT : ContainsCoords O' t := ⟨fun q => by simpa using hOValid.1 q, fun j => (hdom _ (htu j)).1 (hTMem.2 j)⟩
    obtain ⟨u', huUnit, hu'v⟩ := hreg O' hOValid hOT
    have hc' := (hdom _ hcu).2 hvc
    have hValLeOne : O'.valuation (jacobianDet4 D u') ≤ 1 :=
      (O'.valuation_le_one_iff _).2 (jacobian_mem_of_deriv_mem O' D hOBound fun l => (O'.valuation_le_one_iff _).1 (huUnit l).le)
    have heq : O'.valuation (b * P.logJacobian2 u' ^ e) =
        O'.valuation (b * jacobianDet4 P.basisOfQDerivations u ^ e) * O'.valuation (jacobianDet4 D u') ^ e := by
      rw [map_mul, map_pow, valuation_log_jacobian_eq P O' huUnit, hchain u', map_mul, map_mul, map_pow, mul_pow]
      ac_rfl
    have hlt : O'.valuation (b * P.logJacobian2 u' ^ e) < 1 := by
      rw [heq]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one' hValLeOne e)) hc'
    exact absurd hu'v (not_le.2 hlt)

end ArithmeticCore.EffectiveTranscendence
