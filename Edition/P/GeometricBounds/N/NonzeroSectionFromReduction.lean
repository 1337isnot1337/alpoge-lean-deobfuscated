/- Reading edition
Shows pole order bounds pass to rational spans and that nonzero integer polynomials stay
nonzero on independent elements, assembling a nonzero section from a reduction.
-/

import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.D.DegreeBoundFromInvertedCoordinate
import P.Arithmetic.V.ValuativeTracePolynomiality
import P.Arithmetic.I.InvertingIndependentCoordinates
import P.GeometricBounds.D.DivisorialSectionBoundsAndSeparation

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone

open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm
open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm

namespace nonzero_section_from_reduction

def toIndependentParameterField11 {n : ℕ} (X : DifferentialField n) : IndependentParameterField where
  K := X.K
  τ := Fin n
  y := X.τ
  indep := X.basis.1

theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, (polynomial_bound_properties2 _ Unit g g' H H).1 h hb, he⟩

theorem graded_family_mono13 {n r : ℕ} (X : DifferentialField n) {e : Fin r → X.K} {s s' : ℕ} (h : s ≤ s') (he : X.StructuralData s e) :
    X.StructuralData s' e :=
  ⟨he.1.trans h, fun i => alg_of_size_mono2 h (he.2 i)⟩

theorem has_point_expansion_mono6 {n : ℕ} {K : Type} [Field K] [CharZero K] {τ : Fin n → K} {s s' : ℕ} (h : s ≤ s')
    (hs : HasBoundedFieldGenerators s τ) : HasBoundedFieldGenerators s' τ := by
  obtain ⟨hi, hn, r, hr, w, hw, hg⟩ := hs
  exact ⟨hi, hn.trans h, r, hr.trans h, w, fun l => alg_of_size_mono2 h (hw l), hg⟩

theorem size_mono34 {n : ℕ} (P : SectionProblem n) {s s' : ℕ} (h : s ≤ s') (hP : P.Size2 s) : P.Size2 s' := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨has_point_expansion_mono6 h h1, graded_family_mono13 _ h h2, h3.trans h, fun C hC => ?_⟩
  obtain ⟨c1, c2, finiteness_branch_of_auxiliary_results⟩ := h4 C hC
  exact ⟨has_point_expansion_mono6 h c1, graded_family_mono13 _ h c2, alg_of_size_mono2 h finiteness_branch_of_auxiliary_results⟩

theorem map_aeval_of_map_params {n : ℕ} {X Y : DifferentialField n} (ι : X.K →+* Y.K) (hι : ι ∘ X.τ = Y.τ)
    (H : MvPolynomial (Fin n) ℤ) : ι (aeval X.τ H) = aeval Y.τ H := by
  rw [← hι]
  induction H using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, hp, Function.comp_apply]

theorem aeval_int_ne_zero_of_algebraic_independent6 {n : ℕ} {K : Type} [Field K] [CharZero K] {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) {H : MvPolynomial (Fin n) ℤ} (hH : H ≠ 0) : aeval τ H ≠ 0 := by
  intro h0
  have hm : MvPolynomial.map (algebraMap ℤ ℚ) H ≠ 0 := by
    intro h
    apply hH
    have hinj : Function.Injective (MvPolynomial.map (σ := Fin n) (algebraMap ℤ ℚ)) :=
      MvPolynomial.map_injective _ (RingHom.injective_int _)
    exact hinj (by rw [h, map_zero])
  apply hm
  apply hτ
  rw [map_zero, MvPolynomial.aeval_map_algebraMap]
  exact h0

theorem pole_bound_of_mem_span {n N : ℕ} (X : DifferentialField n) (O : ValuationSubring X.K)
    (hO : ∀ q : ℚ, (q : X.K) ∈ O) (k : ℕ) (z : Fin N → X.K) (hz : ∀ j, X.HasValuationGrowthBound O k (z j)) :
    ∀ x ∈ Submodule.span ℚ (Set.range z), X.HasValuationGrowthBound O k x := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact hz j
  | zero =>
    intro B _ _
    simp
  | add x y _ _ hx hy =>
    intro B hB hl
    exact (Valuation.map_add _ _ _).trans (max_le (hx B hB hl) (hy B hB hl))
  | smul q x _ hx =>
    intro B hB hl
    rw [Rat.smul_def, map_mul]
    have hq : O.valuation (q : X.K) ≤ 1 := (O.valuation_le_one_iff _).mpr (hO q)
    calc O.valuation (q : X.K) * O.valuation x ≤ 1 * B ^ k :=
          mul_le_mul' hq (hx B hB hl)
      _ = B ^ k := one_mul _

end nonzero_section_from_reduction

theorem nonzero_section_from_reduction : NonzeroSectionFromReduction := by
  intro hEval3 hPow G G' hGG' hEstimates hRegularBound hSBasic projectiveStar s n P f hPs hf hSolution
  have hG : Good G := hGG'.1
  obtain ⟨hMAux8, hResult2, -⟩ := hEstimates
  have hf1 : P.IsGlobalSection 1 f := by
    obtain ⟨i, hi⟩ := P.one
    simpa [hi] using hSolution i
  obtain ⟨N, e, hFEq, hSpan⟩ := hSBasic s n P hPs
  have hSpanEq19 : f ∈ rationalSpan e := hSpan f hf1
  have hns : n ≤ s := hPs.1.2.1
  have hms : P.m ≤ s := hPs.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = G (G s) := ⟨_, rfl⟩
  have hSLeS1 : s ≤ s1 := by
    have := hG.le_growth_iterate 2 s
    simpa [hs1] using this
  have hGsLeS1 : G s ≤ s1 := by rw [hs1]; exact (hG.lowerTail (G s)).le
  obtain ⟨H, hHNonneg, hErrorBound, -, hHp⟩ := hRegularBound s1 n (hns.trans hSLeS1)
  have hSizeBound33 : ∀ C ∈ P.log, AlgOfSize2 s1 C.Y.τ 1 ∧ ∀ j, AlgOfSize2 s1 C.Y.τ (C.a * C.ι (e j)) := by
    intro C hC
    have ha : AlgOfSize2 s C.Y.τ C.a := (hPs.2.2.2 C hC).2.2
    have hMapEq12 := ((hEval3 n C.Y).1 P.B C.ι C.map).2.2.1
    have heProp : ∀ j, AlgOfSize2 (G s) C.Y.τ (C.ι (e j)) := fun j => (hMapEq12 (G s) (e j)).mpr (hFEq.2 j)
    have ha' : AlgOfSize2 (G s) C.Y.τ C.a := nonzero_section_from_reduction.alg_of_size_mono2 (hG.lowerTail s).le ha
    refine ⟨?_, fun j => ?_⟩
    · have := (hMAux8 (nonzero_section_from_reduction.toIndependentParameterField11 C.Y) s C.a C.a ha ha).2.2.2.2.2 1
        (by simpa using Nat.one_le_two_pow)
      have h1 := nonzero_section_from_reduction.alg_of_size_mono2 hGsLeS1 this
      rw [Int.cast_one] at h1
      exact h1
    · have := (hMAux8 (nonzero_section_from_reduction.toIndependentParameterField11 C.Y) (G s) C.a (C.ι (e j)) ha' (heProp j)).2.1
      rw [hs1]
      exact this
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = aeval P.B.τ H := ⟨_, rfl⟩
  have hDiscNeZero : Δ ≠ 0 := hΔ ▸ nonzero_section_from_reduction.aeval_int_ne_zero_of_algebraic_independent6 P.B.basis.1 hHNonneg
  obtain ⟨L, hL⟩ : ∃ L, L = G s1 + 2 * n * P.m + 1 := ⟨_, rfl⟩
  have hPrincipalSpec : ∀ b ∈ rationalSpan e, ∀ C ∈ P.log, ∀ O, ContainsRationalsAndCoordinates O C.t →
      C.Y.HasValuationGrowthBound O (G s1) (C.ι Δ) ∧ C.Y.HasValuationGrowthBound O (G s1) (C.a * C.ι (Δ * b)) := by
    intro b hb C hC O hO
    have hIotaDelta : C.ι Δ = aeval C.Y.τ H := hΔ ▸ nonzero_section_from_reduction.map_aeval_of_map_params C.ι C.map H
    refine ⟨?_, ?_⟩
    · have := hHp C.Y O 1 (hSizeBound33 C hC).1
      simpa [hIotaDelta] using this
    · have hz : ∀ j, C.Y.HasValuationGrowthBound O (G s1) (aeval C.Y.τ H * (C.a * C.ι (e j))) :=
        fun j => hHp C.Y O _ ((hSizeBound33 C hC).2 j)
      have hLin2 : ∀ x ∈ rationalSpan e, aeval C.Y.τ H * (C.a * C.ι x) ∈
          Submodule.span ℚ (Set.range fun j => aeval C.Y.τ H * (C.a * C.ι (e j))) := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨j, rfl⟩ := hx
          exact Submodule.subset_span ⟨j, rfl⟩
        | zero => simp
        | add x y _ _ hx hy =>
          rw [map_add, mul_add, mul_add]
          exact add_mem hx hy
        | smul q x _ hx =>
          have : aeval C.Y.τ H * (C.a * C.ι (q • x)) = q • (aeval C.Y.τ H * (C.a * C.ι x)) := by
            rw [Rat.smul_def, Rat.smul_def, map_mul, map_ratCast]
            ring
          rw [this]
          exact Submodule.smul_mem _ q hx
      have := nonzero_section_from_reduction.pole_bound_of_mem_span C.Y O hO.1 (G s1) _ hz _ (hLin2 b hb)
      have e2 : C.a * C.ι (Δ * b) = aeval C.Y.τ H * (C.a * C.ι b) := by
        rw [map_mul, hIotaDelta]
        ring
      rw [e2]
      exact this
  obtain ⟨s2, hSqrtLe4⟩ : ∃ s2, s2 = L + G s := ⟨_, rfl⟩
  obtain ⟨b, hSpanAux8, hNonneg6, hAlgSize5, hStar2⟩ :=
    projectiveStar s2 n L N P e (nonzero_section_from_reduction.size_mono34 P (by have := (hG.lowerTail s).le; omega) hPs)
      (nonzero_section_from_reduction.graded_family_mono13 _ (by omega) hFEq) (by omega) f hSpanEq19 hf hSolution
  have hres : P.IsGlobalSection L (b ^ L * Δ) := by
    have := hPow n (G s1) P b Δ (hL ▸ hStar2) (hPrincipalSpec b hSpanAux8)
    rw [hL]
    exact this
  obtain ⟨hSumEstimate3, hAuxBound2⟩ : ∃ hSumEstimate3, hSumEstimate3 = G s2 + L + G s1 := ⟨_, rfl⟩
  have hsize : AlgOfSize2 (G hSumEstimate3) P.B.τ (b ^ L * Δ) := by
    obtain ⟨i0, -⟩ := P.one
    have hy0 : AlgOfSize2 s P.B.τ (P.y i0) := hPs.2.1.2 i0
    have hτ : ∀ l, AlgOfSize2 (G s) P.B.τ (P.B.τ l) :=
      (hMAux8 (nonzero_section_from_reduction.toIndependentParameterField11 P.B) s (P.y i0) (P.y i0) hy0 hy0).2.2.2.2.1
    have hGsLeS2 : G s ≤ s2 := by omega
    have hGs2Le : G s2 ≤ hSumEstimate3 := by omega
    have hS2LeG : s2 ≤ G s2 := (hG.lowerTail s2).le
    let w : Option (Fin n) → P.B.K := fun o => o.elim b P.B.τ
    have hw : ∀ l, AlgOfSize2 hSumEstimate3 (nonzero_section_from_reduction.toIndependentParameterField11 P.B).y (w l) := by
      intro l
      cases l with
      | none => exact nonzero_section_from_reduction.alg_of_size_mono2 hGs2Le hAlgSize5
      | some i => exact nonzero_section_from_reduction.alg_of_size_mono2 (by omega) (hτ i)
    have hquot : QuotOfSize2 hSumEstimate3 w (b ^ L * Δ) := by
      refine ⟨MvPolynomial.X none ^ L * rename some H, 1, ?_, ?_, by simp, ?_⟩
      · have hLeftAux := polynomial_bound_properties2 (Option (Fin n)) (Fin n) 1 0 (MvPolynomial.X none) 0
        have h1 := hLeftAux.2.2.2.2.2.2.2.1 (hLeftAux.2.2.1 none) L
        have h2 := (polynomial_bound_properties2 (Fin n) (Option (Fin n)) (G s1) 0 H 0).2.2.2.2.2.2.2.2.2.1 hErrorBound some
        have h3 := (polynomial_bound_properties2 (Option (Fin n)) (Fin n) (L * 1) (G s1)
          (MvPolynomial.X none ^ L) (rename some H)).2.2.2.2.2.2.1 h1 h2
        exact (polynomial_bound_properties2 (Option (Fin n)) (Fin n) (L * 1 + G s1) hSumEstimate3 _ 0).1 (by omega) h3
      · have := (polynomial_bound_properties2 (Option (Fin n)) (Fin n) hSumEstimate3 0 0 0).2.2.2.1 1
          (by simpa using Nat.one_le_two_pow)
        simpa using this
      · simp [w, hΔ, aeval_rename, Function.comp_def]
    exact (hResult2 (nonzero_section_from_reduction.toIndependentParameterField11 P.B) hSumEstimate3 (Option (Fin n))).1 w _ hw hquot
  have hGOne : G s ≤ G^[1] s := by simp
  have hSupport7 : s1 ≤ G^[2] s := hs1 ▸ hG.growth_le_step hGOne
  have hGs1LeIter3 : G s1 ≤ G^[3] s := hG.growth_le_step hSupport7
  have hn3 : n ≤ G^[3] s := hns.trans (hG.le_growth_iterate 3 s)
  have hCubeLe : P.m ≤ G^[3] s := hms.trans (hG.le_growth_iterate 3 s)
  have h23 : 2 ≤ G^[3] s := le_trans (by norm_num) (hG.up (hG.thousand_le_iterate s) (by norm_num))
  have h4 : 2 * n ≤ G^[4] s := hG.val_prod_le_add h23 hn3
  have h5 : 2 * n * P.m ≤ G^[5] s := hG.val_prod_le_add h4 (hG.up hCubeLe (by norm_num))
  have h6 : G s1 + 2 * n * P.m ≤ G^[6] s := hG.val_add_le (hG.up hGs1LeIter3 (by norm_num)) h5
  have hBase4 : 1 ≤ G^[6] s := le_trans (by norm_num) (hG.up h23 (by norm_num))
  have hLSeven : L ≤ G^[7] s := hL ▸ hG.val_add_le h6 hBase4
  have hSecondBound11 : s2 ≤ G^[8] s := hSqrtLe4 ▸ hG.val_add_le hLSeven (hG.up hGOne (by norm_num))
  have hGs2LeIter9 : G s2 ≤ G^[9] s := hG.growth_le_step hSecondBound11
  have hAux2 : G s2 + L ≤ G^[10] s := hG.val_add_le hGs2LeIter9 (hG.up hLSeven (by norm_num))
  have hIterBound11 : hSumEstimate3 ≤ G^[11] s := hAuxBound2 ▸ hG.val_add_le hAux2 (hG.up hGs1LeIter3 (by norm_num))
  have hNextIterBound : G hSumEstimate3 ≤ G' s := hGG'.le (hG.growth_le_step hIterBound11) (by norm_num)
  have hGProperty2 : L ≤ G' s := hGG'.le hLSeven (by norm_num)
  exact ⟨L, b ^ L * Δ, by omega, hGProperty2, mul_ne_zero (pow_ne_zero _ hNonneg6) hDiscNeZero,
    nonzero_section_from_reduction.alg_of_size_mono2 hNextIterBound hsize, hres⟩

end ArithmeticCore.MilnorWood2.Cone
