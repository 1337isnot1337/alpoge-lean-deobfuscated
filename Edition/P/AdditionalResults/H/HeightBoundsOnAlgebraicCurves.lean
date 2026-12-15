/- Reading edition
Bounds heights of algebraic points on one-dimensional prime varieties using bivariate
relations and resultants, giving linear coordinate comparisons and polynomial bounds in N
for modular-related coordinate pairs.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.H.HeightInvarianceUnderFieldEmbeddings
import P.AdditionalResults.Z.ZilberPinkReductionInterfaces
import P.AdditionalResults.I.IsogenyMatrixArithmeticProofs
import P.AdditionalResults.H.HeckeFixedPointFiniteness
import P.AdditionalResults.M.ModularRelationOverAlgebraicNumbers
import P.AdditionalResults.M.ModularPartnersAlgebraicInstance
import P.AdditionalResults.A.AffineHeightToolkit
import P.AdditionalResults.C.CurveProjectionProofs
import P.AdditionalResults.M.ModularPolynomialConstruction
import P.AdditionalResults.L.LegendreIsogenyHeightBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.ZilberPinkReductionInterfaces.CurveHeightBounds2

open IntermediateField Polynomial Height

noncomputable section

theorem logHeight_le_sum_logHeight_one3 {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*}
    [Fintype ι] (r : ι → K) : logHeight r ≤ ∑ i, logHeight₁ (r i) := by
  classical
  let e := Fintype.equivFin ι
  have h1 := ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightProperties.log_height_le_sum_log_height (r ∘ e.symm)
  rw [logHeight_comp_equiv] at h1
  have h2 : ∑ i : Fin (Fintype.card ι), logHeight₁ ((r ∘ e.symm) i) = ∑ i, logHeight₁ (r i) :=
    Equiv.sum_comp e.symm (fun i => logHeight₁ (r i))
  linarith

theorem log_height_powers_le {K : Type*} [Field K] [AdmissibleAbsValues K] (δ : ℕ) (φ : K) :
    logHeight (fun j : Fin (δ + 1) => φ ^ (j : ℕ)) ≤ δ * logHeight₁ φ := by
  classical
  let x : Fin δ → Fin 2 → K := fun _ => ![φ, 1]
  have hx : ∀ a, x a ≠ 0 := fun a h0 =>
    (one_ne_zero : (1 : K) ≠ 0) (by simpa [x] using congrFun h0 1)
  let f : Fin (δ + 1) → (Fin δ → Fin 2) := fun j a => if (a : ℕ) < j then 0 else 1
  have hT : (fun I : Fin δ → Fin 2 ↦ ∏ a, x a (I a)) ∘ f =
      fun j : Fin (δ + 1) => φ ^ (j : ℕ) := by
    ext j
    have hj := j.isLt
    have e1 : ∀ a : Fin δ, x a (f j a) = if (a : ℕ) < j then φ else 1 := by
      intro a
      simp only [x, f]
      split_ifs <;> rfl
    simp only [Function.comp_apply, e1]
    rw [Fin.prod_univ_eq_prod_range (fun a => if a < (j : ℕ) then φ else 1) δ, Finset.prod_ite,
      Finset.prod_const, Finset.prod_const_one, mul_one]
    have hf : (Finset.range δ).filter (fun a => a < (j : ℕ)) = Finset.range j := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf, Finset.card_range]
  have h1 := logHeight_comp_le f (fun I : Fin δ → Fin 2 ↦ ∏ a, x a (I a))
  rw [hT, logHeight_fun_prod_eq hx] at h1
  simpa [x, logHeight₁_eq_logHeight] using h1

theorem logHeight_root_le_bivariate {K : Type*} [Field K] [AdmissibleAbsValues K] (d δ : ℕ)
    (hd : 1 ≤ d) (A : Fin (d + 1) × Fin (δ + 1) → K) (φ y : K)
    (hr : ∑ j : Fin (δ + 1), A (Fin.last d, j) * φ ^ (j : ℕ) ≠ 0)
    (h : ∑ i : Fin (d + 1), (∑ j : Fin (δ + 1), A (i, j) * φ ^ (j : ℕ)) * y ^ (i : ℕ) = 0) :
    logHeight₁ y ≤ (totalWeight K : ℝ) * Real.log d + (totalWeight K : ℝ) * Real.log (δ + 1) +
      ∑ hInjective28, logHeight₁ (A hInjective28) + δ * logHeight₁ φ := by
  let r : Fin (d + 1) → K := fun i => ∑ j : Fin (δ + 1), A (i, j) * φ ^ (j : ℕ)
  have hBound2 := ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightProperties.mul_height_root_le2 d hd r hr y h
  have hdNe : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have h1 : logHeight₁ y ≤ Real.log ((d : ℝ) ^ totalWeight K * mulHeight r) :=
    Real.log_le_log (mulHeight₁_pos _) hBound2
  rw [Real.log_mul (pow_ne_zero _ hdNe) (mulHeight_ne_zero r), Real.log_pow,
    ← logHeight_eq_log_mulHeight] at h1
  have h2 : logHeight r ≤ totalWeight K * Real.log (Nat.card (Fin (δ + 1))) + logHeight A +
      logHeight (fun j : Fin (δ + 1) => φ ^ (j : ℕ)) :=
    logHeight_linearMap_apply_le A (fun j : Fin (δ + 1) => φ ^ (j : ℕ))
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h2
  have h3 := logHeight_le_sum_logHeight_one3 A
  have h4 := log_height_powers_le δ φ
  linarith

end

end ModularFiniteness.ZilberPinkReductionInterfaces.CurveHeightBounds2

namespace ModularFiniteness.ZilberPinkReductionInterfaces.CurveHeightBounds2

open IntermediateField Polynomial Height

noncomputable section

theorem eval_eval_eq_eval_map3 (φ y : ℂ) (G : Polynomial (Polynomial ℂ)) :
    Polynomial.evalEval φ y G = (G.map (Polynomial.evalRingHom φ)).eval y := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.evalEval_add, hp, hq, Polynomial.map_add, Polynomial.eval_add]
  | monomial n a => simp [Polynomial.evalEval]

theorem projection_statement_holds : ModularFiniteness.ZilberPinkReductionInterfaces.UniformPolynomialEstimates := by
  intro G δ halg hdeg
  classical
  refine ⟨Real.log ((G.natDegree : ℝ) + 1) + Real.log ((δ : ℝ) + 1) +
    ∑ i ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
      CyclicIsogenyBounds.affineHeight2 ((G.coeff i).coeff j), ?_⟩
  intro φ y hφ hEvalZero36 hNonzero
  set f := G.map (Polynomial.evalRingHom φ) with hf
  have hCoeffExpand : ∀ i, f.coeff i = ∑ j ∈ Finset.range (δ + 1), (G.coeff i).coeff j * φ ^ j := by
    intro i
    rw [hf, Polynomial.coeff_map, Polynomial.coe_evalRingHom,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg i))]
  have hfy : f.eval y = 0 := by rw [← eval_eval_eq_eval_map3]; exact hEvalZero36
  have hDegLe : f.natDegree ≤ G.natDegree := Polynomial.natDegree_map_le
  have hd : 1 ≤ f.natDegree := by
    by_contra h0
    have hDegZero : f.natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hDegZero
    rw [hC, Polynomial.eval_C] at hfy
    apply hNonzero
    rw [hC, hfy, map_zero]
  have hMemField : ∀ L : IntermediateField ℚ ℂ, φ ∈ L →
      (∀ i, i ≤ G.natDegree → ∀ j, j ≤ δ → (G.coeff i).coeff j ∈ L) → ∀ n, f.coeff n ∈ L := by
    intro L hPhiMem hGMem n
    by_cases hn : n ≤ G.natDegree
    · rw [hCoeffExpand]
      exact sum_mem fun j hj => mul_mem (hGMem n hn j (by
        have := Finset.mem_range.mp hj; omega)) (pow_mem hPhiMem _)
    · rw [hf, Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      exact zero_mem _
  let T : Finset ℂ := insert φ ((Finset.range (G.natDegree + 1) ×ˢ Finset.range (δ + 1)).image
    (fun hInjective28 : ℕ × ℕ => (G.coeff hInjective28.1).coeff hInjective28.2))
  have hTAlg : ∀ z ∈ T, IsAlgebraic ℚ z := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hφ
    · obtain ⟨hInjective28, _, rfl⟩ := Finset.mem_image.mp hz
      exact halg _ _
  have hSubField : ∀ L : IntermediateField ℚ ℂ, (∀ z ∈ T, z ∈ L) →
      ∀ i, i ≤ G.natDegree → ∀ j, j ≤ δ → (G.coeff i).coeff j ∈ L := by
    intro L hL i hi j hj
    have hij : ((i, j) : ℕ × ℕ) ∈ Finset.range (G.natDegree + 1) ×ˢ Finset.range (δ + 1) :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    exact hL _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (fun hInjective28 : ℕ × ℕ => (G.coeff hInjective28.1).coeff hInjective28.2) hij))
  obtain ⟨numField, hF0, hm0⟩ := ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightProperties.exists_numberField_containing2 T hTAlg
  have hYAlg : IsAlgebraic ℚ y := by
    have : Algebra.IsAlgebraic ℚ numField := Algebra.IsAlgebraic.of_finite ℚ numField
    have hlift : f ∈ Polynomial.lifts (algebraMap numField ℂ) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      exact ⟨⟨f.coeff n, hMemField numField (hm0 φ (Finset.mem_insert_self _ _)) (hSubField numField hm0) n⟩, rfl⟩
    obtain ⟨g, hg⟩ := (Polynomial.mem_lifts f).mp hlift
    have hg0 : g ≠ 0 := by
      rintro rfl
      apply hNonzero
      rw [← hg, Polynomial.map_zero]
    have hYAlgOver : IsAlgebraic numField y :=
      ⟨g, hg0, by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hg, hfy]⟩
    exact IsAlgebraic.restrictScalars ℚ hYAlgOver
  obtain ⟨F, hF, hm⟩ := ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightProperties.exists_numberField_containing2 (insert y T) (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hYAlg
    · exact hTAlg z hz)
  have : NumberField F := {}
  have hTSub : ∀ z ∈ T, z ∈ F := fun z hz => hm z (Finset.mem_insert_of_mem hz)
  have hRep := hSubField F hTSub
  set d := f.natDegree with hDegreeLe
  have hA1 : ∀ i : Fin (d + 1), (i : ℕ) ≤ G.natDegree := fun i => by
    have := i.isLt
    omega
  have hA2 : ∀ j : Fin (δ + 1), (j : ℕ) ≤ δ := fun j => Nat.lt_succ_iff.mp j.isLt
  let A : Fin (d + 1) × Fin (δ + 1) → F := fun hInjective28 =>
    ⟨(G.coeff hInjective28.1).coeff hInjective28.2, hRep _ (hA1 hInjective28.1) _ (hA2 hInjective28.2)⟩
  let φ' : F := ⟨φ, hTSub φ (Finset.mem_insert_self _ _)⟩
  let y' : F := ⟨y, hm y (Finset.mem_insert_self _ _)⟩
  have hCoeffEq : ∀ i : Fin (d + 1),
      algebraMap F ℂ (∑ j : Fin (δ + 1), A (i, j) * φ' ^ (j : ℕ)) = f.coeff i := by
    intro i
    rw [map_sum, hCoeffExpand, ← Fin.sum_univ_eq_sum_range (fun j => (G.coeff i).coeff j * φ ^ j)]
    simp only [map_mul, map_pow]
    rfl
  have hr : ∑ j : Fin (δ + 1), A (Fin.last d, j) * φ' ^ (j : ℕ) ≠ 0 := by
    intro h0
    have h1 := hCoeffEq (Fin.last d)
    rw [h0, map_zero, Fin.val_last] at h1
    exact hNonzero (Polynomial.leadingCoeff_eq_zero.mp h1.symm)
  have hsum : ∑ i : Fin (d + 1), (∑ j : Fin (δ + 1), A (i, j) * φ' ^ (j : ℕ)) * y' ^ (i : ℕ) = 0 := by
    apply (algebraMap F ℂ).injective
    rw [map_sum, map_zero]
    simp only [map_mul, map_pow, hCoeffEq]
    rw [Polynomial.eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hfy
    exact hfy
  have hL := logHeight_root_le_bivariate d δ hd A φ' y' hr hsum
  rw [ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightProperties.totalWeight_eq_finrank4 F] at hL
  have hn := ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightProperties.finrank_rat_cast_pos F
  set n : ℝ := (Module.finrank ℚ F : ℝ) with hnEq2
  have hy : CyclicIsogenyBounds.affineHeight2 y = logHeight₁ y' / n := ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightProperties.affineHeight_eq_logHeight_div_finrank F y'
  have hHeightEq : CyclicIsogenyBounds.affineHeight2 φ = logHeight₁ φ' / n := ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightProperties.affineHeight_eq_logHeight_div_finrank F φ'
  have hCoeffHeightEq : ∀ hInjective28, CyclicIsogenyBounds.affineHeight2 ((G.coeff hInjective28.1).coeff hInjective28.2) = logHeight₁ (A hInjective28) / n :=
    fun hInjective28 => ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightProperties.affineHeight_eq_logHeight_div_finrank F (A hInjective28)
  have key : CyclicIsogenyBounds.affineHeight2 y ≤ Real.log d + Real.log (δ + 1) +
      ∑ hInjective28 : Fin (d + 1) × Fin (δ + 1), CyclicIsogenyBounds.affineHeight2 ((G.coeff hInjective28.1).coeff hInjective28.2) + δ * CyclicIsogenyBounds.affineHeight2 φ := by
    rw [hy, hHeightEq, Finset.sum_congr rfl (fun hInjective28 _ => hCoeffHeightEq hInjective28), ← Finset.sum_div]
    have e1 := div_le_div_of_nonneg_right hL hn.le
    have e2 : (n * Real.log d + n * Real.log (δ + 1) + ∑ hInjective28, logHeight₁ (A hInjective28) +
        δ * logHeight₁ φ') / n = Real.log d + Real.log (δ + 1) + (∑ hInjective28, logHeight₁ (A hInjective28)) / n +
        δ * (logHeight₁ φ' / n) := by
      rw [add_div, add_div, add_div, mul_div_cancel_left₀ _ hn.ne',
        mul_div_cancel_left₀ _ hn.ne', mul_div_assoc]
    linarith
  have hLogLe47 : Real.log d ≤ Real.log ((G.natDegree : ℝ) + 1) := by
    apply Real.log_le_log (by exact_mod_cast (by omega : 0 < d))
    have : (d : ℝ) ≤ G.natDegree := by exact_mod_cast hDegLe
    linarith
  have hHeightSumLe : ∑ hInjective28 : Fin (d + 1) × Fin (δ + 1), CyclicIsogenyBounds.affineHeight2 ((G.coeff hInjective28.1).coeff hInjective28.2) ≤
      ∑ i ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
        CyclicIsogenyBounds.affineHeight2 ((G.coeff i).coeff j) := by
    have inner : ∀ i : ℕ, ∑ j : Fin (δ + 1), CyclicIsogenyBounds.affineHeight2 ((G.coeff i).coeff j) =
        ∑ j ∈ Finset.range (δ + 1), CyclicIsogenyBounds.affineHeight2 ((G.coeff i).coeff j) :=
      fun i => Fin.sum_univ_eq_sum_range (fun j => CyclicIsogenyBounds.affineHeight2 ((G.coeff i).coeff j)) (δ + 1)
    rw [Fintype.sum_prod_type]
    dsimp only
    simp only [inner]
    rw [Fin.sum_univ_eq_sum_range
      (fun i => ∑ j ∈ Finset.range (δ + 1), CyclicIsogenyBounds.affineHeight2 ((G.coeff i).coeff j)) (d + 1)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      simp only [Finset.mem_range] at hi ⊢
      omega
    · intro i _ _
      exact Finset.sum_nonneg fun j _ => ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightProperties.affineHeight_nonneg _ (halg _ _)
  linarith

end

end ModularFiniteness.ZilberPinkReductionInterfaces.CurveHeightBounds2

namespace ModularFiniteness.ZilberPinkReductionInterfaces.CurveHeightBounds2

open ModularFiniteness

noncomputable section

theorem is_algebraic_algebraic_numbers_cast (z : ModularUnlikelyIntersections.AlgNumbers) : IsAlgebraic ℚ (algebraMap ModularUnlikelyIntersections.AlgNumbers ℂ z) :=
  mem_algebraicClosure_iff.1 z.2

theorem mem_points_of_mem_algebraicPoints {n k : ℕ} (p : Ideal (AlgPolyRing n k)) (P : Fin n ⊕ Fin k → ℂ) (hP : P ∈ algebraicPoints p) :
    P ∈ complexZeroLocus2 p := by
  obtain ⟨Q, hQ, -, rfl⟩ := hP
  intro F hF
  have h1 : MvPolynomial.aeval (fun v => algebraMap ModularUnlikelyIntersections.AlgNumbers ℂ (Q v)) F =
      algebraMap ModularUnlikelyIntersections.AlgNumbers ℂ (MvPolynomial.eval Q F) := by
    rw [MvPolynomial.aeval_def]
    show _ = algebraMap ModularUnlikelyIntersections.AlgNumbers ℂ (MvPolynomial.eval₂ (RingHom.id _) Q F)
    rw [MvPolynomial.eval₂_comp_left]
    rfl
  rw [h1, hQ F hF, map_zero]

theorem isAlgebraic_coord_of_mem {n k : ℕ} (p : Ideal (AlgPolyRing n k)) (P : Fin n ⊕ Fin k → ℂ) (hP : P ∈ algebraicPoints p)
    (w : Fin n ⊕ Fin k) : IsAlgebraic ℚ (P w) := by
  obtain ⟨Q, -, -, rfl⟩ := hP
  exact is_algebraic_algebraic_numbers_cast (Q w)

theorem aeval_X_not_mem_of_ne_zero {n k : ℕ} (p : Ideal (AlgPolyRing n k)) (hp : p.IsPrime) (v : Fin n ⊕ Fin k)
    (hWitness : v ∈ nonconstantCoordinates p) (w : Polynomial ModularUnlikelyIntersections.AlgNumbers) (hw : w ≠ 0) :
    Polynomial.aeval (MvPolynomial.X v : AlgPolyRing n k) w ∉ p := by
  have hv' : ∀ a : ModularUnlikelyIntersections.AlgNumbers, (MvPolynomial.X v - MvPolynomial.C a : AlgPolyRing n k) ∉ p := hWitness
  intro hEvalZero2
  rw [(IsAlgClosed.splits w).eq_prod_roots, map_mul, map_multiset_prod, Multiset.map_map] at hEvalZero2
  rcases hp.mem_or_mem hEvalZero2 with h | h
  · apply hp.ne_top
    refine p.eq_top_of_isUnit_mem h ?_
    rw [Polynomial.aeval_C]
    exact (isUnit_iff_ne_zero.2 (Polynomial.leadingCoeff_ne_zero.2 hw)).map _
  · obtain ⟨q, hq, hqMem⟩ := (hp.multiset_prod_mem_iff_exists_mem _).1 h
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hq
    exact hv' r (by simpa using hqMem)

def constSubXMul (w0 : Polynomial ModularUnlikelyIntersections.AlgNumbers) (hG7 : Polynomial (Polynomial ModularUnlikelyIntersections.AlgNumbers)) :
    Polynomial (Polynomial ModularUnlikelyIntersections.AlgNumbers) :=
  Polynomial.C w0 - Polynomial.X * hG7

theorem coord_height_linear_bound (hGaloisTransport3 : MinimalLieDomainGaloisTransport) (hPartition10 : partitionValue) (h5 : UniformPolynomialEstimates) {n k : ℕ} (p : Ideal (AlgPolyRing n k)) (hp : isTorusCurveIdeal p)
    (v : Fin n ⊕ Fin k) (hWitness : v ∈ nonconstantCoordinates p) (w : Fin n ⊕ Fin k) :
    ∃ (δ : ℕ) (C : ℝ) (E : Set (Fin n ⊕ Fin k → ℂ)), E.Finite ∧
      ∀ P ∈ algebraicPoints p, P ∉ E → CyclicIsogenyBounds.affineHeight2 (P w) ≤ δ * CyclicIsogenyBounds.affineHeight2 (P v) + C := by
  classical
  by_cases hw : (MvPolynomial.X w : AlgPolyRing n k) ∈ p
  · refine ⟨0, CyclicIsogenyBounds.affineHeight2 (0 : ℂ), ∅, Set.finite_empty, fun P hP _ => ?_⟩
    have h0 : P w = 0 := by
      have := mem_points_of_mem_algebraicPoints p P hP _ hw
      simpa using this
    rw [h0]
    simp
  · obtain ⟨w0, hG7, hw0, hG⟩ := hGaloisTransport3 n k p hp v hWitness (MvPolynomial.X w) hw
    let H : Polynomial (Polynomial ℂ) :=
      (constSubXMul w0 hG7).map (Polynomial.mapRingHom (algebraMap ModularUnlikelyIntersections.AlgNumbers ℂ))
    let δ := H.support.sup fun i => (H.coeff i).natDegree
    have halg : ∀ i j : ℕ, IsAlgebraic ℚ ((H.coeff i).coeff j) := by
      intro i j
      simp only [H, Polynomial.coeff_map, Polynomial.coe_mapRingHom]
      exact is_algebraic_algebraic_numbers_cast _
    have hdeg : ∀ i : ℕ, (H.coeff i).natDegree ≤ δ := by
      intro i
      by_cases hi : i ∈ H.support
      · exact Finset.le_sup (f := fun i => (H.coeff i).natDegree) hi
      · rw [Polynomial.notMem_support_iff.mp hi]
        simp
    obtain ⟨C, hC⟩ := h5 H δ halg hdeg
    have hF := aeval_X_not_mem_of_ne_zero p hp.1 v hWitness w0 hw0
    refine ⟨δ, C, {P | P ∈ complexZeroLocus2 p ∧ MvPolynomial.aeval P
      (Polynomial.aeval (MvPolynomial.X v : AlgPolyRing n k) w0) = 0}, (hPartition10 n k p hp _ hF).1, ?_⟩
    intro P hP hNotMemUnion2
    have hPG := mem_points_of_mem_algebraicPoints p P hP
    have hwv : Polynomial.aeval (P v) w0 ≠ 0 := by
      intro h0
      apply hNotMemUnion2
      refine ⟨hPG, ?_⟩
      rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
      exact h0
    have hrel := hPG _ hG
    rw [ModularFiniteness.ZilberPinkReductionInterfaces.CurveProjectionProofs.aeval_relation_eq, MvPolynomial.aeval_X] at hrel
    have hEvalZero36 : Polynomial.evalEval (P v) (P w) H = 0 := by
      simp only [H]
      rw [ModularFiniteness.ZilberPinkReductionInterfaces.CurveProjectionProofs.evalEval_map_eq_eval2]
      simp only [constSubXMul, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul,
        Polynomial.eval₂_X, Polynomial.coe_eval₂RingHom]
      rw [← Polynomial.aeval_def]
      exact hrel
    have hNonzero : H.map (Polynomial.evalRingHom (P v)) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun q => q.coeff 0) h0
      simp only [H, constSubXMul, Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coe_mapRingHom,
        Polynomial.coe_evalRingHom, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
        Polynomial.coeff_X_mul_zero, sub_zero, Polynomial.eval_map] at h1
      apply hwv
      rw [Polynomial.aeval_def]
      exact h1
    exact hC (P v) (P w) (isAlgebraic_coord_of_mem p P hP v) hEvalZero36 hNonzero

theorem kernel_test_of_counts (hGaloisTransport3 : MinimalLieDomainGaloisTransport) (hPartition10 : partitionValue) (h5 : UniformPolynomialEstimates) : ModularFiniteness.ZilberPinkReductionInterfaces.HeightBoundStatement4 := by
  intro n k p hp v hWitness
  classical
  choose δ C E hE hb using fun w => coord_height_linear_bound hGaloisTransport3 hPartition10 h5 p hp v hWitness w
  have hS : 0 ≤ ∑ w, ((δ w : ℝ) + |C w|) :=
    Finset.sum_nonneg fun w _ => add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  refine ⟨∑ w, ((δ w : ℝ) + |C w|) + 1, ⋃ w, E w, by linarith, Set.finite_iUnion hE, ?_⟩
  intro P hP hNotMemUnion2 w
  have hNotMem : P ∉ E w := fun h => hNotMemUnion2 (Set.mem_iUnion.mpr ⟨w, h⟩)
  have h1 := hb w P hP hNotMem
  have h0 : 0 ≤ CyclicIsogenyBounds.affineHeight2 (P v) := ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightProperties.affineHeight_nonneg _ (isAlgebraic_coord_of_mem p P hP v)
  have hle : (δ w : ℝ) + |C w| ≤ ∑ w, ((δ w : ℝ) + |C w|) :=
    Finset.single_le_sum (f := fun w => (δ w : ℝ) + |C w|)
      (fun w _ => add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (Finset.mem_univ w)
  have hLeAbs := le_abs_self (C w)
  have e1 := mul_nonneg (sub_nonneg.mpr hle) (by linarith : (0 : ℝ) ≤ CyclicIsogenyBounds.affineHeight2 (P v) + 1)
  have e2 := mul_nonneg (abs_nonneg (C w)) h0
  have e3 : (0 : ℝ) ≤ δ w := Nat.cast_nonneg _
  nlinarith

end

end ModularFiniteness.ZilberPinkReductionInterfaces.CurveHeightBounds2

namespace ModularFiniteness.ZilberPinkReductionInterfaces.CurveHeightBounds2

theorem kernel_test_statement_holds : ModularFiniteness.ZilberPinkReductionInterfaces.HeightBoundStatement4 := kernel_test_of_counts ModularFiniteness.ZilberPinkReductionInterfaces.CurveProjectionProofs.galois_transport_holds ModularFiniteness.ZilberPinkReductionInterfaces.CurveProjectionProofs.finite_algebraic_zeros_holds projection_statement_holds

end ModularFiniteness.ZilberPinkReductionInterfaces.CurveHeightBounds2

namespace ModularFiniteness.ZilberPinkReductionInterfaces.CurveHeightBounds2

open Polynomial

noncomputable section

theorem is_algebraic_iff_mem_algebraic_closure (z : ℂ) : IsAlgebraic ℚ z ↔ z ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff.symm

theorem affineHeight_one : CyclicIsogenyBounds.affineHeight2 (1 : ℂ) = 0 := by
  have h := ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightProperties.affineHeight_zpow (1 : ℂ) 0 isAlgebraic_one
  simpa using h

theorem affine_height_pow_le (u : ℂ) (j : ℕ) (hu : IsAlgebraic ℚ u) : CyclicIsogenyBounds.affineHeight2 (u ^ j) ≤ j * CyclicIsogenyBounds.affineHeight2 u := by
  have h := ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightProperties.affineHeight_zpow u (j : ℤ) hu
  rw [zpow_natCast] at h
  rw [h]
  simp

theorem affineHeight_prod_le (s : Multiset ℂ) (hs : ∀ z ∈ s, IsAlgebraic ℚ z) :
    CyclicIsogenyBounds.affineHeight2 s.prod ≤ (s.map CyclicIsogenyBounds.affineHeight2).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [affineHeight_one]
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ z ∈ s, IsAlgebraic ℚ z := fun z hz => hs z (Multiset.mem_cons_of_mem hz)
    have hp : IsAlgebraic ℚ s.prod := by
      rw [is_algebraic_iff_mem_algebraic_closure]
      exact multiset_prod_mem s fun z hz => (is_algebraic_iff_mem_algebraic_closure z).1 (hs' z hz)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    have := ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightProperties.affineHeight_mul_le a s.prod ha hp
    linarith [ih hs']

theorem affineHeight_natCast_le (a : ℕ) : CyclicIsogenyBounds.affineHeight2 (a : ℂ) ≤ (a : ℝ) + 1 := by
  have h1 := ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightProperties.affineHeight_ratCast (a : ℚ)
  have h2 := ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightProperties.log_height_int_cast_le_log2 (a : ℤ) (a + 1) (by simp) (by omega)
  have e1 : (((a : ℚ)) : ℂ) = (a : ℂ) := Rat.cast_natCast a
  have e2 : ((a : ℤ) : ℚ) = (a : ℚ) := Int.cast_natCast a
  rw [e1] at h1
  rw [e2] at h2
  rw [h1]
  have h3 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((a + 1 : ℕ) : ℝ))
  push_cast at h2 h3
  linarith

theorem nat_degree_det_le_mul {m : ℕ} (M : Matrix (Fin m) (Fin m) (Polynomial ℂ)) (D : ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ D) : M.det.natDegree ≤ m * D := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  rw [Units.smul_def, zsmul_eq_mul]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : Fin m, D := Finset.sum_le_sum fun i _ => h _ _
    _ = m * D := by simp

theorem nat_degree_resultant_le (f g : Polynomial (Polynomial ℂ)) (D : ℕ)
    (hf : ∀ i, (f.coeff i).natDegree ≤ D) (hg : ∀ i, (g.coeff i).natDegree ≤ D) :
    (Polynomial.resultant f g).natDegree ≤ (f.natDegree + g.natDegree) * D := by
  unfold Polynomial.resultant
  apply nat_degree_det_le_mul
  intro i j
  simp only [Polynomial.sylvester, Matrix.of_apply]
  induction j using Fin.addCases with
  | left j₁ =>
    simp only [Fin.addCases_left]
    split_ifs
    · exact hg _
    · simp
  | right j₁ =>
    simp only [Fin.addCases_right]
    split_ifs
    · exact hf _
    · simp

theorem resultant_eval_eq_prod_roots (Φ G : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic) (a : ℂ) :
    (Polynomial.resultant Φ G).eval a =
      ((Φ.map (evalRingHom a)).roots.map fun y => evalEval a y G).prod := by
  have hm : (Φ.map (evalRingHom a)).natDegree = Φ.natDegree := hΦ.natDegree_map _
  have h1 : (evalRingHom a) (Polynomial.resultant Φ G Φ.natDegree G.natDegree) =
      Polynomial.resultant (Φ.map (evalRingHom a)) (G.map (evalRingHom a)) Φ.natDegree
        G.natDegree := (Polynomial.resultant_map_map Φ G Φ.natDegree G.natDegree _).symm
  rw [← coe_evalRingHom, h1]
  conv_lhs => rw [← hm]
  rw [Polynomial.resultant_eq_prod_eval _ _ _ natDegree_map_le (IsAlgClosed.splits _),
    (hΦ.map _).leadingCoeff, one_pow, one_mul]
  congr 1
  apply Multiset.map_congr rfl
  intro y _
  exact (eval_eval_eq_eval_map3 a y G).symm

theorem mem_roots_iff_evalEval (Φ : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic) (a y : ℂ) :
    y ∈ (Φ.map (evalRingHom a)).roots ↔ evalEval a y Φ = 0 := by
  rw [Polynomial.mem_roots (hΦ.map _).ne_zero, Polynomial.IsRoot.def, eval_eval_eq_eval_map3]

theorem resultant_eval_eq_zero_of_common_root (Φ G : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic) (x y : ℂ)
    (h1 : evalEval x y Φ = 0) (h2 : evalEval x y G = 0) :
    (Polynomial.resultant Φ G).eval x = 0 := by
  rw [resultant_eval_eq_prod_roots Φ G hΦ]
  apply Multiset.prod_eq_zero
  exact Multiset.mem_map.mpr ⟨y, (mem_roots_iff_evalEval Φ hΦ x y).mpr h1, h2⟩

theorem exists_common_root_of_resultant_zero (Φ G : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic)
    (h0 : Polynomial.resultant Φ G = 0) (a : ℂ) :
    ∃ y : ℂ, evalEval a y Φ = 0 ∧ evalEval a y G = 0 := by
  have h := resultant_eval_eq_prod_roots Φ G hΦ a
  rw [h0, eval_zero] at h
  obtain ⟨y, hy, hy0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h.symm)
  exact ⟨y, (mem_roots_iff_evalEval Φ hΦ a y).mp hy, hy0⟩

theorem resultant_modular_diagonal_ne_zero (N : ℕ) (hN : 2 ≤ N) (Φ : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic)
    (hiff : ∀ x y : ℂ, evalEval x y Φ = 0 ↔ ModularUnlikelyIntersections.IsModularRelated N x y) :
    Polynomial.resultant Φ (Polynomial.X - Polynomial.C Polynomial.X) ≠ 0 := by
  intro h0
  have hEvalZero34 : ∀ a : ℂ, ModularUnlikelyIntersections.IsModularRelated N a a := by
    intro a
    obtain ⟨y, h1, h2⟩ := exists_common_root_of_resultant_zero Φ _ hΦ h0 a
    have hy : y = a := by
      simp only [evalEval_sub, evalEval_X, evalEval_C, eval_X] at h2
      exact sub_eq_zero.mp h2
    rw [hy] at h1
    exact (hiff a a).mp h1
  have hfin := ModularUnlikelyIntersections.C.hecke_fixed_points_finite N hN
  have : {x : ℂ | ModularUnlikelyIntersections.IsModularRelated N x x} = Set.univ := Set.eq_univ_of_forall hEvalZero34
  rw [this] at hfin
  exact Set.infinite_univ hfin

end

end ModularFiniteness.ZilberPinkReductionInterfaces.CurveHeightBounds2

namespace ModularFiniteness.ZilberPinkReductionInterfaces.CurveHeightBounds2

open Polynomial

noncomputable section

theorem evalEval_height_bound (G : Polynomial (Polynomial ℂ)) (δ : ℕ)
    (halg : ∀ i j : ℕ, IsAlgebraic ℚ ((G.coeff i).coeff j)) (hdeg : ∀ i, (G.coeff i).natDegree ≤ δ)
    (a y : ℂ) (ha : IsAlgebraic ℚ a) (hy : IsAlgebraic ℚ y) :
    IsAlgebraic ℚ (evalEval a y G) ∧
    CyclicIsogenyBounds.affineHeight2 (evalEval a y G) ≤ Real.log ((G.natDegree : ℝ) + 1) +
      ((G.natDegree : ℝ) + 1) * Real.log ((δ : ℝ) + 1) +
      (∑ l ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
        CyclicIsogenyBounds.affineHeight2 ((G.coeff l).coeff j)) +
      ((G.natDegree : ℝ) + 1) * ((δ : ℝ) + 1) * (δ * CyclicIsogenyBounds.affineHeight2 a + G.natDegree * CyclicIsogenyBounds.affineHeight2 y) := by
  classical
  set n := G.natDegree with hn
  have hTermAlg : ∀ l j : ℕ, IsAlgebraic ℚ ((G.coeff l).coeff j * a ^ j * y ^ l) := fun l j =>
    (is_algebraic_iff_mem_algebraic_closure _).2 (mul_mem (mul_mem ((is_algebraic_iff_mem_algebraic_closure _).1 (halg l j)) (pow_mem ((is_algebraic_iff_mem_algebraic_closure _).1 ha) _))
      (pow_mem ((is_algebraic_iff_mem_algebraic_closure _).1 hy) _))
  have hSumAlg : ∀ l : ℕ, IsAlgebraic ℚ
      (∑ j ∈ Finset.range (δ + 1), (G.coeff l).coeff j * a ^ j * y ^ l) := fun l =>
    (is_algebraic_iff_mem_algebraic_closure _).2 (sum_mem fun j _ => (is_algebraic_iff_mem_algebraic_closure _).1 (hTermAlg l j))
  have heq : evalEval a y G = ∑ l ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (δ + 1),
      (G.coeff l).coeff j * a ^ j * y ^ l := by
    rw [eval_eval_eq_eval_map3, eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [coeff_map, coe_evalRingHom, eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg l)),
      Finset.sum_mul]
  have ha0 := ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightProperties.affineHeight_nonneg a ha
  have hy0 := ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightProperties.affineHeight_nonneg y hy
  refine ⟨heq ▸ (is_algebraic_iff_mem_algebraic_closure _).2 (sum_mem fun l _ => (is_algebraic_iff_mem_algebraic_closure _).1 (hSumAlg l)), ?_⟩
  rw [heq]
  have h1 := ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightProperties.affineHeight_sum_le (Finset.range (n + 1)) _ (fun l _ => hSumAlg l)
  have h2 : ∀ l ∈ Finset.range (n + 1),
      CyclicIsogenyBounds.affineHeight2 (∑ j ∈ Finset.range (δ + 1), (G.coeff l).coeff j * a ^ j * y ^ l) ≤
        Real.log ((δ : ℝ) + 1) + ∑ j ∈ Finset.range (δ + 1),
          (CyclicIsogenyBounds.affineHeight2 ((G.coeff l).coeff j) + (δ * CyclicIsogenyBounds.affineHeight2 a + n * CyclicIsogenyBounds.affineHeight2 y)) := by
    intro l hl
    have h3 := ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightProperties.affineHeight_sum_le (Finset.range (δ + 1)) _ (fun j _ => hTermAlg l j)
    rw [Finset.card_range] at h3
    push_cast at h3
    refine h3.trans (add_le_add le_rfl (Finset.sum_le_sum fun j hj => ?_))
    have hl' : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hj' : j ≤ δ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have e1 := ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightProperties.affineHeight_mul_le ((G.coeff l).coeff j * a ^ j) (y ^ l)
      ((is_algebraic_iff_mem_algebraic_closure _).2 (mul_mem ((is_algebraic_iff_mem_algebraic_closure _).1 (halg l j)) (pow_mem ((is_algebraic_iff_mem_algebraic_closure _).1 ha) j)))
      ((is_algebraic_iff_mem_algebraic_closure _).2 (pow_mem ((is_algebraic_iff_mem_algebraic_closure _).1 hy) l))
    have e2 := ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightProperties.affineHeight_mul_le ((G.coeff l).coeff j) (a ^ j) (halg l j)
      ((is_algebraic_iff_mem_algebraic_closure _).2 (pow_mem ((is_algebraic_iff_mem_algebraic_closure _).1 ha) j))
    have e3 := affine_height_pow_le a j ha
    have hYBound := affine_height_pow_le y l hy
    have hjMulLe : (j : ℝ) * CyclicIsogenyBounds.affineHeight2 a ≤ δ * CyclicIsogenyBounds.affineHeight2 a :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj') ha0
    have hlMulLe : (l : ℝ) * CyclicIsogenyBounds.affineHeight2 y ≤ n * CyclicIsogenyBounds.affineHeight2 y :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hl') hy0
    linarith
  rw [Finset.card_range] at h1
  push_cast at h1
  have h4 := Finset.sum_le_sum h2
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h4
  push_cast at h4
  nlinarith [h1, h4]

end

end ModularFiniteness.ZilberPinkReductionInterfaces.CurveHeightBounds2

namespace ModularFiniteness.ZilberPinkReductionInterfaces.CurveHeightBounds2

open Polynomial

noncomputable section

theorem exists_evalEval_height_linear (G : Polynomial (Polynomial ℂ))
    (halg : ∀ i j : ℕ, IsAlgebraic ℚ ((G.coeff i).coeff j)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a z : ℂ, IsAlgebraic ℚ a → IsAlgebraic ℚ z →
      IsAlgebraic ℚ (evalEval a z G) ∧ CyclicIsogenyBounds.affineHeight2 (evalEval a z G) ≤ K * (1 + CyclicIsogenyBounds.affineHeight2 a + CyclicIsogenyBounds.affineHeight2 z) := by
  classical
  obtain ⟨δ, hdeg⟩ : ∃ δ : ℕ, ∀ i, (G.coeff i).natDegree ≤ δ :=
    ⟨G.support.sup fun i => (G.coeff i).natDegree, fun i => by
      by_cases hi : i ∈ G.support
      · exact Finset.le_sup (f := fun i => (G.coeff i).natDegree) hi
      · rw [Polynomial.notMem_support_iff.mp hi]
        simp⟩
  have hSumNonneg : 0 ≤ ∑ l ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
      CyclicIsogenyBounds.affineHeight2 ((G.coeff l).coeff j) :=
    Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun j _ =>
      ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightProperties.affineHeight_nonneg _ (halg l j)
  have hnNonneg : (0 : ℝ) ≤ G.natDegree := Nat.cast_nonneg _
  have hDeltaNonneg : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  have hLogDegNonneg : 0 ≤ Real.log ((G.natDegree : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hLogDeltaNonneg : 0 ≤ Real.log ((δ : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hP : (0 : ℝ) ≤ ((G.natDegree : ℝ) + 1) * ((δ : ℝ) + 1) := by positivity
  have hX : 0 ≤ Real.log ((G.natDegree : ℝ) + 1) + ((G.natDegree : ℝ) + 1) * Real.log ((δ : ℝ) + 1) +
      ∑ l ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
        CyclicIsogenyBounds.affineHeight2 ((G.coeff l).coeff j) := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ (G.natDegree : ℝ) + 1) hLogDeltaNonneg
    linarith
  refine ⟨Real.log ((G.natDegree : ℝ) + 1) + ((G.natDegree : ℝ) + 1) * Real.log ((δ : ℝ) + 1) +
      (∑ l ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
        CyclicIsogenyBounds.affineHeight2 ((G.coeff l).coeff j)) +
      ((G.natDegree : ℝ) + 1) * ((δ : ℝ) + 1) * ((δ : ℝ) + G.natDegree),
    add_nonneg hX (mul_nonneg hP (by linarith)), ?_⟩
  intro a z ha hz
  obtain ⟨h1, h2⟩ := evalEval_height_bound G δ halg hdeg a z ha hz
  refine ⟨h1, h2.trans ?_⟩
  have ha0 := ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightProperties.affineHeight_nonneg a ha
  have hZBound := ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightProperties.affineHeight_nonneg z hz
  have s1 := le_mul_of_one_le_right hX (by linarith : (1 : ℝ) ≤ 1 + CyclicIsogenyBounds.affineHeight2 a + CyclicIsogenyBounds.affineHeight2 z)
  have s2 : (δ : ℝ) * CyclicIsogenyBounds.affineHeight2 a + G.natDegree * CyclicIsogenyBounds.affineHeight2 z ≤
      ((δ : ℝ) + G.natDegree) * (1 + CyclicIsogenyBounds.affineHeight2 a + CyclicIsogenyBounds.affineHeight2 z) := by
    linarith [mul_nonneg hDeltaNonneg hZBound, mul_nonneg hnNonneg ha0]
  have hMulLe := mul_le_mul_of_nonneg_left s2 hP
  linarith [s1, hMulLe]

theorem modular_point_height_bound (hTwoLeC : ℝ) (hConstBound9 : 0 < hTwoLeC)
    (hModularHeight : ∀ (N : ℕ) (x y : ℂ), ModularUnlikelyIntersections.IsModularRelated N x y → IsAlgebraic ℚ x →
      CyclicIsogenyBounds.affineHeight2 y ≤ hTwoLeC * (CyclicIsogenyBounds.affineHeight2 x + Real.log (N : ℝ) + 1))
    (G : Polynomial (Polynomial ℂ)) (halg : ∀ i j : ℕ, IsAlgebraic ℚ ((G.coeff i).coeff j)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (Φ : Polynomial (Polynomial ℂ)), 1 ≤ N → Φ.Monic →
      Φ.natDegree ≤ N ^ 4 → (∀ i : ℕ, (Φ.coeff i).natDegree ≤ N ^ 4) →
      (∀ x y : ℂ, evalEval x y Φ = 0 ↔ ModularUnlikelyIntersections.IsModularRelated N x y) → Polynomial.resultant Φ G ≠ 0 →
      ∀ x y : ℂ, ModularUnlikelyIntersections.IsModularRelated N x y → evalEval x y G = 0 → CyclicIsogenyBounds.affineHeight2 x ≤ C * (N : ℝ) ^ 40 := by
  classical
  obtain ⟨approxConst, hKeyIneq, hBound⟩ := ModularFiniteness.ZilberPinkReductionInterfaces.interpolation_height_bound_holds
  obtain ⟨δ, hdeg⟩ : ∃ δ : ℕ, ∀ i, (G.coeff i).natDegree ≤ δ :=
    ⟨G.support.sup fun i => (G.coeff i).natDegree, fun i => by
      by_cases hi : i ∈ G.support
      · exact Finset.le_sup (f := fun i => (G.coeff i).natDegree) hi
      · rw [Polynomial.notMem_support_iff.mp hi]
        simp⟩
  obtain ⟨K, hK0, hKBound⟩ := exists_evalEval_height_linear G halg
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = (1 + (G.natDegree : ℝ)) * (1 + (δ : ℝ)) := ⟨_, rfl⟩
  have hC0Nonneg : 0 ≤ c0 := by rw [hc0]; positivity
  obtain ⟨coeffConst, hCoeffConstEq⟩ : ∃ coeffConst : ℝ, coeffConst = K * (2 + 3 * hTwoLeC) + 1 := ⟨_, rfl⟩
  have hCoeffConstPos : 0 < coeffConst := by
    have := mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ 2 + 3 * hTwoLeC)
    linarith
  refine ⟨approxConst * coeffConst * (c0 + 1) ^ 5 + (c0 + 1), by positivity, ?_⟩
  intro N Φ hN hΦ hPhiDeg hPhiSpec hiff hR x y hxy hG
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hOneLeN4 : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ hN1
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = (Φ.natDegree + G.natDegree) * max (N ^ 4) δ := ⟨_, rfl⟩
  have hResDegLe : (Polynomial.resultant Φ G).natDegree ≤ e := by
    rw [he]
    exact nat_degree_resultant_le Φ G _ (fun i => (hPhiSpec i).trans (le_max_left _ _))
      (fun i => (hdeg i).trans (le_max_right _ _))
  have hm : (Φ.natDegree : ℝ) ≤ (N : ℝ) ^ 4 := by exact_mod_cast hPhiDeg
  have hE : (e : ℝ) ≤ c0 * ((N : ℝ) ^ 4) ^ 2 := by
    have hD : max (N ^ 4) δ ≤ N ^ 4 + δ := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    have hD' : ((max (N ^ 4) δ : ℕ) : ℝ) ≤ (N : ℝ) ^ 4 + δ := by exact_mod_cast hD
    have h1 : (e : ℝ) = ((Φ.natDegree : ℝ) + G.natDegree) * ((max (N ^ 4) δ : ℕ) : ℝ) := by
      rw [he]
      push_cast
      ring
    have hnNonneg : (0 : ℝ) ≤ G.natDegree := Nat.cast_nonneg _
    have hDeltaNonneg : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
    have a1 : (Φ.natDegree : ℝ) + G.natDegree ≤ (1 + G.natDegree) * (N : ℝ) ^ 4 := by
      have := mul_le_mul_of_nonneg_left hOneLeN4 hnNonneg
      linarith
    have a2 : ((max (N ^ 4) δ : ℕ) : ℝ) ≤ (1 + δ) * (N : ℝ) ^ 4 := by
      have := mul_le_mul_of_nonneg_left hOneLeN4 hDeltaNonneg
      linarith
    rw [h1, hc0]
    calc ((Φ.natDegree : ℝ) + G.natDegree) * ((max (N ^ 4) δ : ℕ) : ℝ)
        ≤ ((1 + G.natDegree) * (N : ℝ) ^ 4) * ((1 + δ) * (N : ℝ) ^ 4) :=
          mul_le_mul a1 a2 (Nat.cast_nonneg _) (by positivity)
      _ = (1 + (G.natDegree : ℝ)) * (1 + (δ : ℝ)) * ((N : ℝ) ^ 4) ^ 2 := by ring
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (N : ℝ) ^ 4 *
      (K * (1 + ((e : ℝ) + 1) + hTwoLeC * (((e : ℝ) + 1) + N + 1))) := ⟨_, rfl⟩
  have hBoundNonneg : 0 ≤ K * (1 + ((e : ℝ) + 1) + hTwoLeC * (((e : ℝ) + 1) + N + 1)) := by
    apply mul_nonneg hK0
    have : 0 ≤ hTwoLeC * (((e : ℝ) + 1) + N + 1) := mul_nonneg hConstBound9.le (by positivity)
    have : (0 : ℝ) ≤ e := Nat.cast_nonneg _
    linarith
  have hB0 : 0 ≤ B := by rw [hB]; exact mul_nonneg (by positivity) hBoundNonneg
  have hResAlg : ∀ a : ℕ, a ≤ e → IsAlgebraic ℚ ((Polynomial.resultant Φ G).eval (a : ℂ)) ∧
      CyclicIsogenyBounds.affineHeight2 ((Polynomial.resultant Φ G).eval (a : ℂ)) ≤ B := by
    intro a hae
    have ha : IsAlgebraic ℚ (a : ℂ) := (is_algebraic_iff_mem_algebraic_closure _).2 (natCast_mem _ a)
    have hHeightALe : CyclicIsogenyBounds.affineHeight2 (a : ℂ) ≤ (e : ℝ) + 1 := by
      have h1 := affineHeight_natCast_le a
      have : (a : ℝ) ≤ e := by exact_mod_cast hae
      linarith
    have hLogNLe2 : Real.log (N : ℝ) ≤ N := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < N)
      linarith
    have hEvalZero36 : ∀ z ∈ (Φ.map (evalRingHom (a : ℂ))).roots, ModularUnlikelyIntersections.IsModularRelated N a z :=
      fun z hz => (hiff _ _).mp ((mem_roots_iff_evalEval Φ hΦ _ _).mp hz)
    have hRootsAlg : ∀ z ∈ (Φ.map (evalRingHom (a : ℂ))).roots, IsAlgebraic ℚ z :=
      fun z hz => ModularUnlikelyIntersections.C.modular_relation_preserves_algebraic N _ _ (hEvalZero36 z hz) ha
    have hfac : ∀ z ∈ (Φ.map (evalRingHom (a : ℂ))).roots, IsAlgebraic ℚ (evalEval (a : ℂ) z G) ∧
        CyclicIsogenyBounds.affineHeight2 (evalEval (a : ℂ) z G) ≤
          K * (1 + ((e : ℝ) + 1) + hTwoLeC * (((e : ℝ) + 1) + N + 1)) := by
      intro z hz
      obtain ⟨h1, h2⟩ := hKBound _ _ ha (hRootsAlg z hz)
      refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_left ?_ hK0)⟩
      have hz' := hModularHeight N _ _ (hEvalZero36 z hz) ha
      have hHeightZLe : CyclicIsogenyBounds.affineHeight2 z ≤ hTwoLeC * (((e : ℝ) + 1) + N + 1) :=
        hz'.trans (mul_le_mul_of_nonneg_left (by linarith) hConstBound9.le)
      linarith
    rw [resultant_eval_eq_prod_roots Φ G hΦ]
    have hRootsEvalAlg : ∀ w ∈ (Φ.map (evalRingHom (a : ℂ))).roots.map (fun z => evalEval (a : ℂ) z G),
        IsAlgebraic ℚ w := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
      exact (hfac z hz).1
    refine ⟨(is_algebraic_iff_mem_algebraic_closure _).2 (multiset_prod_mem _ fun w hw => (is_algebraic_iff_mem_algebraic_closure w).1 (hRootsEvalAlg w hw)), ?_⟩
    refine (affineHeight_prod_le _ hRootsEvalAlg).trans ?_
    rw [Multiset.map_map]
    refine (Multiset.sum_le_card_nsmul _
      (K * (1 + ((e : ℝ) + 1) + hTwoLeC * (((e : ℝ) + 1) + N + 1))) ?_).trans ?_
    · intro w hw
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
      exact (hfac z hz).2
    · rw [Multiset.card_map, nsmul_eq_mul, hB]
      apply mul_le_mul_of_nonneg_right _ hBoundNonneg
      have h1 := Polynomial.card_roots' (Φ.map (evalRingHom (a : ℂ)))
      rw [hΦ.natDegree_map] at h1
      have h2 : (Multiset.card (Φ.map (evalRingHom (a : ℂ))).roots : ℝ) ≤ Φ.natDegree := by
        exact_mod_cast h1
      linarith
  have hCoeffExpand := hBound e (Polynomial.resultant Φ G) B hResDegLe hResAlg
  have hx0 : (Polynomial.resultant Φ G).eval x = 0 :=
    resultant_eval_eq_zero_of_common_root Φ G hΦ x y ((hiff x y).mpr hxy) hG
  have hx := ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightProperties.affineHeight_root_le_coeffs _ hR (fun i => (hCoeffExpand i).1) x hx0
  obtain ⟨boundConst, hbc⟩ : ∃ boundConst : ℝ, boundConst = approxConst * ((e : ℝ) + 1) ^ 2 * (B + Real.log ((e : ℝ) + 2)) :=
    ⟨_, rfl⟩
  have hLogNonneg : 0 ≤ Real.log ((e : ℝ) + 2) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ e := Nat.cast_nonneg _
    linarith)
  have hBoundConstNonneg : 0 ≤ boundConst := by
    rw [hbc]
    exact mul_nonneg (mul_nonneg hKeyIneq.le (by positivity)) (add_nonneg hB0 hLogNonneg)
  have hsum : ∑ i ∈ Finset.range ((Polynomial.resultant Φ G).natDegree + 1),
      CyclicIsogenyBounds.affineHeight2 ((Polynomial.resultant Φ G).coeff i) ≤ ((e : ℝ) + 1) * boundConst := by
    refine (Finset.sum_le_card_nsmul _ _ boundConst fun i _ => ?_).trans ?_
    · rw [hbc]; exact (hCoeffExpand i).2
    · rw [Finset.card_range, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hBoundConstNonneg
      have : ((Polynomial.resultant Φ G).natDegree : ℝ) ≤ e := by exact_mod_cast hResDegLe
      push_cast
      linarith
  have hLogLe47 : Real.log ((Polynomial.resultant Φ G).natDegree : ℝ) ≤ e := by
    have h1 : ((Polynomial.resultant Φ G).natDegree : ℝ) ≤ e := by exact_mod_cast hResDegLe
    rcases Nat.eq_zero_or_pos (Polynomial.resultant Φ G).natDegree with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Nat.cast_nonneg _
    · have := Real.log_le_sub_one_of_pos (by exact_mod_cast hpos :
        (0 : ℝ) < (Polynomial.resultant Φ G).natDegree)
      linarith
  have hxb : CyclicIsogenyBounds.affineHeight2 x ≤ ((e : ℝ) + 1) * boundConst + e := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (c0 + 1) * ((N : ℝ) ^ 4) ^ 2 := ⟨_, rfl⟩
  have hOneLeN8 : (1 : ℝ) ≤ ((N : ℝ) ^ 4) ^ 2 := one_le_pow₀ hOneLeN4
  have hN8LeQ : ((N : ℝ) ^ 4) ^ 2 ≤ Q := by
    rw [hQ]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have hOneLeQ : 1 ≤ Q := hOneLeN8.trans hN8LeQ
  have hELeQ : (e : ℝ) + 1 ≤ Q := by
    rw [hQ]
    have : (c0 + 1) * ((N : ℝ) ^ 4) ^ 2 = c0 * ((N : ℝ) ^ 4) ^ 2 + ((N : ℝ) ^ 4) ^ 2 := by ring
    linarith
  have hN4LeQ : (N : ℝ) ^ 4 ≤ Q := by
    have : (N : ℝ) ^ 4 ≤ ((N : ℝ) ^ 4) ^ 2 := le_self_pow₀ hOneLeN4 (by norm_num)
    linarith
  have hNLeQ : (N : ℝ) ≤ Q := by
    have : (N : ℝ) ≤ (N : ℝ) ^ 4 := by
      calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (N : ℝ) ^ 4 := pow_le_pow_right₀ hN1 (by norm_num)
    linarith
  have hQLeSq : Q ≤ Q ^ 2 := le_self_pow₀ hOneLeQ (by norm_num)
  have hBLe : B ≤ K * (2 + 3 * hTwoLeC) * Q ^ 2 := by
    rw [hB]
    have hSumLe : 1 + ((e : ℝ) + 1) + hTwoLeC * (((e : ℝ) + 1) + N + 1) ≤ (2 + 3 * hTwoLeC) * Q := by
      have : hTwoLeC * (((e : ℝ) + 1) + N + 1) ≤ hTwoLeC * (3 * Q) :=
        mul_le_mul_of_nonneg_left (by linarith) hConstBound9.le
      have : (2 + 3 * hTwoLeC) * Q = 2 * Q + hTwoLeC * (3 * Q) := by ring
      linarith
    have hKMulLe : K * (1 + ((e : ℝ) + 1) + hTwoLeC * (((e : ℝ) + 1) + N + 1)) ≤ K * ((2 + 3 * hTwoLeC) * Q) :=
      mul_le_mul_of_nonneg_left hSumLe hK0
    calc (N : ℝ) ^ 4 * (K * (1 + ((e : ℝ) + 1) + hTwoLeC * (((e : ℝ) + 1) + N + 1)))
        ≤ Q * (K * ((2 + 3 * hTwoLeC) * Q)) := mul_le_mul hN4LeQ hKMulLe hBoundNonneg (by linarith)
      _ = K * (2 + 3 * hTwoLeC) * Q ^ 2 := by ring
  have hLogLeQ : Real.log ((e : ℝ) + 2) ≤ Q := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (e : ℝ) + 2)
    linarith
  have t1 : ((e : ℝ) + 1) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (by positivity) hELeQ 2
  have t2 : B + Real.log ((e : ℝ) + 2) ≤ coeffConst * Q ^ 2 := by
    rw [hCoeffConstEq]
    have : (K * (2 + 3 * hTwoLeC) + 1) * Q ^ 2 = K * (2 + 3 * hTwoLeC) * Q ^ 2 + Q ^ 2 := by ring
    linarith
  have hQuarterMinLe : boundConst ≤ approxConst * (Q ^ 2 * (coeffConst * Q ^ 2)) := by
    rw [hbc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul t1 t2 (by positivity) (by positivity)) hKeyIneq.le
  have hfin : ((e : ℝ) + 1) * boundConst + e ≤ Q * (approxConst * (Q ^ 2 * (coeffConst * Q ^ 2))) + Q := by
    have := mul_le_mul hELeQ hQuarterMinLe hBoundConstNonneg (by linarith)
    linarith
  have hProdEq : Q * (approxConst * (Q ^ 2 * (coeffConst * Q ^ 2))) = approxConst * coeffConst * (c0 + 1) ^ 5 * (N : ℝ) ^ 40 := by
    rw [hQ]
    ring
  have hQUpper6 : Q ≤ (c0 + 1) * (N : ℝ) ^ 40 := by
    rw [hQ]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    calc ((N : ℝ) ^ 4) ^ 2 = (N : ℝ) ^ 8 := by ring
      _ ≤ (N : ℝ) ^ 40 := pow_le_pow_right₀ hN1 (by norm_num)
  rw [hProdEq] at hfin
  have : (approxConst * coeffConst * (c0 + 1) ^ 5 + (c0 + 1)) * (N : ℝ) ^ 40 =
      approxConst * coeffConst * (c0 + 1) ^ 5 * (N : ℝ) ^ 40 + (c0 + 1) * (N : ℝ) ^ 40 := by ring
  linarith

end

end ModularFiniteness.ZilberPinkReductionInterfaces.CurveHeightBounds2

namespace ModularFiniteness.ZilberPinkReductionInterfaces.CurveHeightBounds2

open Polynomial ModularFiniteness

noncomputable section

def evalAtCoordinatePair {n k : ℕ} (a b : Fin n ⊕ Fin k) : Polynomial (Polynomial ModularUnlikelyIntersections.AlgNumbers) →+* AlgPolyRing n k :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (algebraMap ModularUnlikelyIntersections.AlgNumbers (AlgPolyRing n k)) (MvPolynomial.X a)) (MvPolynomial.X b)

theorem aeval_evalHom {n k : ℕ} (a b : Fin n ⊕ Fin k) (P : Fin n ⊕ Fin k → ℂ)
    (Ψ : Polynomial (Polynomial ModularUnlikelyIntersections.AlgNumbers)) :
    MvPolynomial.aeval P (evalAtCoordinatePair a b Ψ) = evalEval (P a) (P b) (ModularUnlikelyIntersections.C.mapBivariate ModularUnlikelyIntersections.AlgNumbers Ψ) := by
  simp only [ModularUnlikelyIntersections.C.mapBivariate, Polynomial.coe_mapRingHom]
  rw [ModularFiniteness.ZilberPinkReductionInterfaces.CurveProjectionProofs.evalEval_map_eq_eval2]
  have h := Polynomial.hom_eval₂ Ψ
    (Polynomial.eval₂RingHom (algebraMap ModularUnlikelyIntersections.AlgNumbers (AlgPolyRing n k)) (MvPolynomial.X a))
    ((MvPolynomial.aeval P : AlgPolyRing n k →ₐ[ModularUnlikelyIntersections.AlgNumbers] ℂ) : AlgPolyRing n k →+* ℂ) (MvPolynomial.X b)
  simp only [RingHom.coe_coe] at h
  simp only [evalAtCoordinatePair, Polynomial.coe_eval₂RingHom]
  rw [h, MvPolynomial.aeval_X]
  congr 1
  apply Polynomial.ringHom_ext
  · intro c
    simp
  · simp

theorem isAlgebraic_mapBivariate_coeff (G : Polynomial (Polynomial ModularUnlikelyIntersections.AlgNumbers)) (i j : ℕ) :
    IsAlgebraic ℚ (((ModularUnlikelyIntersections.C.mapBivariate ModularUnlikelyIntersections.AlgNumbers G).coeff i).coeff j) := by
  simp only [ModularUnlikelyIntersections.C.mapBivariate, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
  exact is_algebraic_algebraic_numbers_cast _

theorem coord_const_of_not_mem {n k : ℕ} (p : Ideal (AlgPolyRing n k)) (v : Fin n ⊕ Fin k) (hWitness : v ∉ nonconstantCoordinates p) :
    ∃ a : ModularUnlikelyIntersections.AlgNumbers, ∀ P ∈ algebraicPoints p, P v = algebraMap ModularUnlikelyIntersections.AlgNumbers ℂ a := by
  have hv' : ∃ a : ModularUnlikelyIntersections.AlgNumbers, (MvPolynomial.X v - MvPolynomial.C a : AlgPolyRing n k) ∈ p := by
    by_contra hc
    push_neg at hc
    exact hWitness hc
  obtain ⟨a, ha⟩ := hv'
  refine ⟨a, fun P hP => ?_⟩
  have h := mem_points_of_mem_algebraicPoints p P hP _ ha
  simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at h
  exact sub_eq_zero.mp h

theorem exists_irreducible_relation2 {n k : ℕ} (p : Ideal (AlgPolyRing n k)) (hp : isTorusCurveIdeal p)
    (a b : Fin n ⊕ Fin k) (ha : a ∈ nonconstantCoordinates p) (hb : b ∈ nonconstantCoordinates p) :
    ∃ G : Polynomial (Polynomial ModularUnlikelyIntersections.AlgNumbers), Irreducible G ∧ G.natDegree ≠ 0 ∧ evalAtCoordinatePair a b G ∈ p := by
  classical
  have hpr : p.IsPrime := hp.1
  have hI : (Ideal.comap (evalAtCoordinatePair a b) p).IsPrime := Ideal.comap_isPrime _ _
  have hXNotMem : (MvPolynomial.X b : AlgPolyRing n k) ∉ p := by
    have hb' : ∀ c : ModularUnlikelyIntersections.AlgNumbers, (MvPolynomial.X b - MvPolynomial.C c : AlgPolyRing n k) ∉ p := hb
    simpa using hb' 0
  obtain ⟨w0, hG7, hw0, hG⟩ := ModularFiniteness.ZilberPinkReductionInterfaces.CurveProjectionProofs.galois_transport_holds n k p hp a ha (MvPolynomial.X b) hXNotMem
  have hRelEq : evalAtCoordinatePair a b (constSubXMul w0 hG7) = Polynomial.aeval (MvPolynomial.X a : AlgPolyRing n k) w0 -
      MvPolynomial.X b * evalEval (MvPolynomial.X a) (MvPolynomial.X b)
        (hG7.map (Polynomial.mapRingHom (algebraMap ModularUnlikelyIntersections.AlgNumbers (AlgPolyRing n k)))) := by
    rw [ModularFiniteness.ZilberPinkReductionInterfaces.CurveProjectionProofs.evalEval_map_eq_eval2]
    simp [evalAtCoordinatePair, constSubXMul, Polynomial.aeval_def]
  have hrel : constSubXMul w0 hG7 ∈ Ideal.comap (evalAtCoordinatePair a b) p := by
    rw [Ideal.mem_comap, hRelEq]
    exact hG
  have hNonzero : constSubXMul w0 hG7 ≠ 0 := by
    intro h0
    have h1 := congrArg (fun q => q.coeff 0) h0
    simp only [constSubXMul, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
      Polynomial.coeff_X_mul_zero, sub_zero, Polynomial.coeff_zero] at h1
    exact hw0 h1
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hNonzero
  have hFactorsMem : (UniqueFactorizationMonoid.factors (constSubXMul w0 hG7)).prod ∈
      Ideal.comap (evalAtCoordinatePair a b) p := by
    have e : (UniqueFactorizationMonoid.factors (constSubXMul w0 hG7)).prod =
        constSubXMul w0 hG7 * ↑u⁻¹ := (Units.eq_mul_inv_iff_mul_eq u).mpr hu
    rw [e]
    exact Ideal.mul_mem_right _ _ hrel
  obtain ⟨q, hq, hqMem2⟩ := (hI.multiset_prod_mem_iff_exists_mem _).1 hFactorsMem
  have hqIrred := UniqueFactorizationMonoid.irreducible_of_factor q hq
  refine ⟨q, hqIrred, ?_, hqMem2⟩
  intro hd
  have hC := Polynomial.eq_C_of_natDegree_eq_zero hd
  have hc0 : q.coeff 0 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hC
    exact hqIrred.ne_zero hC
  have hmem : evalAtCoordinatePair a b (Polynomial.C (q.coeff 0)) ∈ p := by
    rw [← hC]
    exact hqMem2
  have : evalAtCoordinatePair a b (Polynomial.C (q.coeff 0)) = Polynomial.aeval (MvPolynomial.X a : AlgPolyRing n k) (q.coeff 0) := by
    simp [evalAtCoordinatePair, Polynomial.aeval_def]
  rw [this] at hmem
  exact aeval_X_not_mem_of_ne_zero p hpr a ha _ hc0 hmem

theorem exists_bezout_relation (G Ψ : Polynomial (Polynomial ModularUnlikelyIntersections.AlgNumbers)) (hG : Irreducible G)
    (hd : G.natDegree ≠ 0) (hnd : ¬ G ∣ Ψ) :
    ∃ (u v : Polynomial (Polynomial ModularUnlikelyIntersections.AlgNumbers)) (w : Polynomial ModularUnlikelyIntersections.AlgNumbers), w ≠ 0 ∧
      G * u + Ψ * v = Polynomial.C w := by
  obtain ⟨u, v, -, -, huv⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant G Ψ le_rfl le_rfl (Or.inl hd)
  refine ⟨u, v, _, ?_, huv⟩
  intro h0
  have hinj := IsFractionRing.injective (Polynomial ModularUnlikelyIntersections.AlgNumbers) (FractionRing (Polynomial ModularUnlikelyIntersections.AlgNumbers))
  have hprim := hG.isPrimitive hd
  have hIrred : Irreducible (G.map (algebraMap (Polynomial ModularUnlikelyIntersections.AlgNumbers)
      (FractionRing (Polynomial ModularUnlikelyIntersections.AlgNumbers)))) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map
      (K := FractionRing (Polynomial ModularUnlikelyIntersections.AlgNumbers))).1 hG
  have hMapNotDvd : ¬ (G.map (algebraMap (Polynomial ModularUnlikelyIntersections.AlgNumbers) (FractionRing (Polynomial ModularUnlikelyIntersections.AlgNumbers)))) ∣
      (Ψ.map (algebraMap (Polynomial ModularUnlikelyIntersections.AlgNumbers) (FractionRing (Polynomial ModularUnlikelyIntersections.AlgNumbers)))) :=
    fun h => hnd (hprim.dvd_of_fraction_map_dvd_fraction_map h)
  have hcop := (hIrred.coprime_iff_not_dvd).2 hMapNotDvd
  have hres := Polynomial.resultant_ne_zero _ _ hcop
  rw [Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.natDegree_map_eq_of_injective hinj,
    Polynomial.resultant_map_map, h0, map_zero] at hres
  exact hres rfl

end

end ModularFiniteness.ZilberPinkReductionInterfaces.CurveHeightBounds2

namespace ModularFiniteness.ZilberPinkReductionInterfaces.CurveHeightBounds2

open Polynomial ModularFiniteness

noncomputable section

theorem resultant_ne_zero_nonspecial {n k : ℕ} (p : Ideal (AlgPolyRing n k)) (hpAux8 : isNonSpecialCurve p) (i i' : Fin n)
    (hii : i ≠ i') (G : Polynomial (Polynomial ModularUnlikelyIntersections.AlgNumbers)) (hG : Irreducible G) (hd : G.natDegree ≠ 0)
    (hMemIdeal6 : evalAtCoordinatePair (Sum.inl i) (Sum.inl i') G ∈ p) (N : ℕ) (hN : 1 ≤ N)
    (Φ : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic)
    (hiff : ∀ x y : ℂ, evalEval x y Φ = 0 ↔ ModularUnlikelyIntersections.IsModularRelated N x y) :
    Polynomial.resultant Φ (ModularUnlikelyIntersections.C.mapBivariate ModularUnlikelyIntersections.AlgNumbers G) ≠ 0 := by
  intro h0
  obtain ⟨q, Ψ, hΨ⟩ := ModularUnlikelyIntersections.C.field_embedding_transfer4 N hN
  obtain ⟨Q, hQ, hEvalNe24⟩ := hpAux8.2.1 i i' N hii
  have hj : ∃ j, evalEval (Q (Sum.inl i)) (Q (Sum.inl i')) (ModularUnlikelyIntersections.C.mapBivariate ModularUnlikelyIntersections.AlgNumbers (Ψ j)) ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hEvalNe24 ((hΨ _ _).2 hc)
  obtain ⟨j, hj⟩ := hj
  have hnd : ¬ G ∣ Ψ j := by
    rintro ⟨c, hc⟩
    apply hj
    rw [← aeval_evalHom, hc, map_mul, map_mul, mem_points_of_mem_algebraicPoints p Q hQ _ hMemIdeal6, zero_mul]
  obtain ⟨u, v, w, hw, huv⟩ := exists_bezout_relation G (Ψ j) hG hd hnd
  have hEvalZero34 : ∀ a : ℂ, (w.map (algebraMap ModularUnlikelyIntersections.AlgNumbers ℂ)).eval a = 0 := by
    intro a
    obtain ⟨y, h1, h2⟩ := exists_common_root_of_resultant_zero Φ _ hΦ h0 a
    have hψ := (hΨ a y).mp ((hiff a y).mp h1) j
    have h3 : evalEval a y (ModularUnlikelyIntersections.C.mapBivariate ModularUnlikelyIntersections.AlgNumbers (G * u + Ψ j * v)) =
        evalEval a y (ModularUnlikelyIntersections.C.mapBivariate ModularUnlikelyIntersections.AlgNumbers (Polynomial.C w)) := by rw [huv]
    rw [map_add, map_mul, map_mul, evalEval_add, evalEval_mul, evalEval_mul, h2, hψ, zero_mul,
      zero_mul, add_zero] at h3
    have h4 : evalEval a y (ModularUnlikelyIntersections.C.mapBivariate ModularUnlikelyIntersections.AlgNumbers (Polynomial.C w)) =
        (w.map (algebraMap ModularUnlikelyIntersections.AlgNumbers ℂ)).eval a := by
      simp [ModularUnlikelyIntersections.C.mapBivariate, Polynomial.evalEval_C]
    rw [← h4, ← h3]
  have hw0 : w.map (algebraMap ModularUnlikelyIntersections.AlgNumbers ℂ) = 0 :=
    Polynomial.funext (fun a => by rw [hEvalZero34 a, eval_zero])
  exact hw ((Polynomial.map_eq_zero_iff (algebraMap ModularUnlikelyIntersections.AlgNumbers ℂ).injective).mp hw0)

theorem one_le_of_isModularRelated {N : ℕ} {x y : ℂ} (h : ModularUnlikelyIntersections.IsModularRelated N x y) : 1 ≤ N := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0
    exact absurd h (ModularUnlikelyIntersections.not_isModularRelated_zero x y)
  · exact h0

theorem log_bound_le_pow_forty (N : ℕ) (hN : 1 ≤ N) (h0 : ℝ) (hLogEq11 : 0 ≤ h0) :
    h0 + Real.log (N : ℝ) + 1 ≤ (h0 + 2) * (N : ℝ) ^ 40 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hLogNLe : Real.log (N : ℝ) ≤ N := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < N)
    linarith
  have hNN : (N : ℝ) ≤ (N : ℝ) ^ 40 := le_self_pow₀ hN1 (by norm_num)
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ 40 := one_le_pow₀ hN1
  have := le_mul_of_one_le_right hLogEq11 h1
  linarith

theorem modular_pair_height_bound (h2 : HeightBoundStatement6) {n k : ℕ} (p : Ideal (AlgPolyRing n k)) (hp : isTorusCurveIdeal p) (hpAux8 : isNonSpecialCurve p)
    (i i' : Fin n) :
    ∃ C : ℝ, 0 < C ∧ ∀ P ∈ algebraicPoints p, ∀ N : ℕ, ModularUnlikelyIntersections.IsTranslationBound N (modularCoords P) i i' →
      ∃ v : Fin n, (v = i ∨ v = i') ∧ Sum.inl v ∈ nonconstantCoordinates p ∧
        CyclicIsogenyBounds.affineHeight2 (P (Sum.inl v)) ≤ C * (N : ℝ) ^ 40 := by
  classical
  obtain ⟨hTwoLeC, hConstBound9, hModularHeight⟩ := h2
  by_cases hii : i = i'
  · subst hii
    by_cases hi : Sum.inl i ∈ nonconstantCoordinates p
    · have hXSubC : (Polynomial.X - Polynomial.C Polynomial.X : Polynomial (Polynomial ℂ)) =
          ModularUnlikelyIntersections.C.mapBivariate ModularUnlikelyIntersections.AlgNumbers (Polynomial.X - Polynomial.C Polynomial.X) := by
        simp [ModularUnlikelyIntersections.C.mapBivariate]
      obtain ⟨C, hC, hHeightBound42⟩ := modular_point_height_bound hTwoLeC hConstBound9 hModularHeight
        (Polynomial.X - Polynomial.C Polynomial.X) (by rw [hXSubC]; exact isAlgebraic_mapBivariate_coeff _)
      refine ⟨C, hC, fun P hP N hrel => ⟨i, Or.inl rfl, hi, ?_⟩⟩
      obtain ⟨hModRel, hN2⟩ := hrel
      have hN2Rfl := hN2 rfl
      obtain ⟨m, Φ, hm, hMonic23, hdeg, hCoeffExpand, hiff⟩ :=
        ModularFiniteness.ZilberPinkReductionInterfaces.ModularPolynomialConstruction.modular_poly_exists_holds N (by omega)
      exact hHeightBound42 N Φ (by omega) hMonic23 (hdeg.trans hm) (fun j => (hCoeffExpand j).trans hm) hiff
        (resultant_modular_diagonal_ne_zero N hN2Rfl Φ hMonic23 hiff) _ _ hModRel
        (by simp only [evalEval_sub, evalEval_X, evalEval_C, eval_X, modularCoords, sub_self])
    · obtain ⟨a, ha⟩ := coord_const_of_not_mem p _ hi
      refine ⟨1, one_pos, fun P hP N hrel => ?_⟩
      exfalso
      obtain ⟨hModRel, hN2⟩ := hrel
      have hx : modularCoords P i = algebraMap ModularUnlikelyIntersections.AlgNumbers ℂ a := ha P hP
      rw [hx] at hModRel
      have hAlgA : ModularUnlikelyIntersections.IsCM2 (algebraMap ModularUnlikelyIntersections.AlgNumbers ℂ a) := (ModularUnlikelyIntersections.J.cm_iff_self_isogeny_spec _).2 ⟨N, hN2 rfl, hModRel⟩
      obtain ⟨P', hP', hNonzero⟩ := hpAux8.1 i _ hAlgA
      exact hNonzero (ha P' hP')
  · by_cases hi : Sum.inl i ∈ nonconstantCoordinates p
    · by_cases hi' : Sum.inl i' ∈ nonconstantCoordinates p
      · obtain ⟨G, hG, hd, hMemIdeal6⟩ := exists_irreducible_relation2 p hp _ _ hi hi'
        obtain ⟨C, hC, hHeightBound42⟩ := modular_point_height_bound hTwoLeC hConstBound9 hModularHeight (ModularUnlikelyIntersections.C.mapBivariate ModularUnlikelyIntersections.AlgNumbers G) (isAlgebraic_mapBivariate_coeff G)
        refine ⟨C, hC, fun P hP N hrel => ⟨i, Or.inl rfl, hi, ?_⟩⟩
        obtain ⟨hModRel, -⟩ := hrel
        have hN := one_le_of_isModularRelated hModRel
        obtain ⟨m, Φ, hm, hMonic23, hdeg, hCoeffExpand, hiff⟩ := ModularFiniteness.ZilberPinkReductionInterfaces.ModularPolynomialConstruction.modular_poly_exists_holds N hN
        have hEvalZero : evalEval (P (Sum.inl i)) (P (Sum.inl i')) (ModularUnlikelyIntersections.C.mapBivariate ModularUnlikelyIntersections.AlgNumbers G) = 0 := by
          rw [← aeval_evalHom]
          exact mem_points_of_mem_algebraicPoints p P hP _ hMemIdeal6
        exact hHeightBound42 N Φ hN hMonic23 (hdeg.trans hm) (fun j => (hCoeffExpand j).trans hm) hiff
          (resultant_ne_zero_nonspecial p hpAux8 i i' hii G hG hd hMemIdeal6 N hN Φ hMonic23 hiff) _ _ hModRel hEvalZero
      · obtain ⟨a', ha'⟩ := coord_const_of_not_mem p _ hi'
        have h0 := ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightProperties.affineHeight_nonneg _ (is_algebraic_algebraic_numbers_cast a')
        refine ⟨hTwoLeC * (CyclicIsogenyBounds.affineHeight2 (algebraMap ModularUnlikelyIntersections.AlgNumbers ℂ a') + 2), mul_pos hConstBound9 (by linarith),
          fun P hP N hrel => ⟨i, Or.inl rfl, hi, ?_⟩⟩
        obtain ⟨hModRel, -⟩ := hrel
        have hN := one_le_of_isModularRelated hModRel
        have hsym := ModularUnlikelyIntersections.J.isogeny_symm_spec N _ _ hModRel
        have hx : modularCoords P i' = algebraMap ModularUnlikelyIntersections.AlgNumbers ℂ a' := ha' P hP
        rw [hx] at hsym
        have hb := hModularHeight N _ _ hsym (is_algebraic_algebraic_numbers_cast a')
        have hl := log_bound_le_pow_forty N hN _ h0
        calc CyclicIsogenyBounds.affineHeight2 (P (Sum.inl i)) ≤
            hTwoLeC * (CyclicIsogenyBounds.affineHeight2 (algebraMap ModularUnlikelyIntersections.AlgNumbers ℂ a') + Real.log (N : ℝ) + 1) := hb
          _ ≤ hTwoLeC * ((CyclicIsogenyBounds.affineHeight2 (algebraMap ModularUnlikelyIntersections.AlgNumbers ℂ a') + 2) * (N : ℝ) ^ 40) :=
            mul_le_mul_of_nonneg_left hl hConstBound9.le
          _ = hTwoLeC * (CyclicIsogenyBounds.affineHeight2 (algebraMap ModularUnlikelyIntersections.AlgNumbers ℂ a') + 2) * (N : ℝ) ^ 40 := by ring
    · obtain ⟨a, ha⟩ := coord_const_of_not_mem p _ hi
      by_cases hi' : Sum.inl i' ∈ nonconstantCoordinates p
      · have h0 := ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightProperties.affineHeight_nonneg _ (is_algebraic_algebraic_numbers_cast a)
        refine ⟨hTwoLeC * (CyclicIsogenyBounds.affineHeight2 (algebraMap ModularUnlikelyIntersections.AlgNumbers ℂ a) + 2), mul_pos hConstBound9 (by linarith),
          fun P hP N hrel => ⟨i', Or.inr rfl, hi', ?_⟩⟩
        obtain ⟨hModRel, -⟩ := hrel
        have hN := one_le_of_isModularRelated hModRel
        have hx : modularCoords P i = algebraMap ModularUnlikelyIntersections.AlgNumbers ℂ a := ha P hP
        rw [hx] at hModRel
        have hb := hModularHeight N _ _ hModRel (is_algebraic_algebraic_numbers_cast a)
        have hl := log_bound_le_pow_forty N hN _ h0
        calc CyclicIsogenyBounds.affineHeight2 (P (Sum.inl i')) ≤
            hTwoLeC * (CyclicIsogenyBounds.affineHeight2 (algebraMap ModularUnlikelyIntersections.AlgNumbers ℂ a) + Real.log (N : ℝ) + 1) := hb
          _ ≤ hTwoLeC * ((CyclicIsogenyBounds.affineHeight2 (algebraMap ModularUnlikelyIntersections.AlgNumbers ℂ a) + 2) * (N : ℝ) ^ 40) :=
            mul_le_mul_of_nonneg_left hl hConstBound9.le
          _ = hTwoLeC * (CyclicIsogenyBounds.affineHeight2 (algebraMap ModularUnlikelyIntersections.AlgNumbers ℂ a) + 2) * (N : ℝ) ^ 40 := by ring
      · obtain ⟨a', ha'⟩ := coord_const_of_not_mem p _ hi'
        refine ⟨1, one_pos, fun P hP N hrel => ?_⟩
        exfalso
        obtain ⟨hModRel, -⟩ := hrel
        obtain ⟨Q, hQ, hEvalNe24⟩ := hpAux8.2.1 i i' N hii
        apply hEvalNe24
        have e1 : Q (Sum.inl i) = P (Sum.inl i) := (ha Q hQ).trans (ha P hP).symm
        have e2 : Q (Sum.inl i') = P (Sum.inl i') := (ha' Q hQ).trans (ha' P hP).symm
        rw [e1, e2]
        exact hModRel

theorem modular_height_bound_of_rank (h2 : HeightBoundStatement6) : ModularFiniteness.ZilberPinkReductionInterfaces.MinpolyLiftBound := by
  intro n k p hp hpAux8
  classical
  choose C hC hb using fun ii : Fin n × Fin n => modular_pair_height_bound h2 p hp hpAux8 ii.1 ii.2
  have hS : 0 ≤ ∑ ii, C ii := Finset.sum_nonneg fun ii _ => (hC ii).le
  refine ⟨∑ ii, C ii + 1, by linarith, fun P hP i i' N hrel => ?_⟩
  obtain ⟨v, hWitness, hvSpec3, hh⟩ := hb (i, i') P hP N hrel
  refine ⟨v, hWitness, hvSpec3, hh.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  have := Finset.single_le_sum (f := C) (fun ii _ => (hC ii).le) (Finset.mem_univ (i, i'))
  linarith

end

end ModularFiniteness.ZilberPinkReductionInterfaces.CurveHeightBounds2

namespace ModularFiniteness.ZilberPinkReductionInterfaces.CurveHeightBounds2

theorem modular_height_bound_holds : ModularFiniteness.ZilberPinkReductionInterfaces.MinpolyLiftBound := modular_height_bound_of_rank ModularFiniteness.ZilberPinkReductionInterfaces.rank_bound_holds

end ModularFiniteness.ZilberPinkReductionInterfaces.CurveHeightBounds2
