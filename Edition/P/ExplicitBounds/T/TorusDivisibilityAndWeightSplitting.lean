/- Reading edition
Proves divisibility of evaluated polynomials by powers of torus variables under vanishing
conditions, a cancellation law for Frobenius torus powers, and splits uniform weight
bounds into indicator weights.
-/

import P.ExplicitBounds.A.AlgebraicStepDefinitions
import P.ExplicitBounds.W.WittPolynomialWeightFiltration
import P.CoordinateModels.S.SevenSlotEmbeddingControl
import P.CoordinateModels.W.WittAdditionPullbackVariables

section

noncomputable section

namespace ArithBounds.AlgebraicStep

open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithBounds.WittPolynomials
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)
open AuxiliaryTheory.CoordinateModels (sig)

section Division

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem map_aeval_int {A B ι : Type} [CommRing A] [CommRing B] (φ : A →+* B) (u : ι → A)
    (f : MvPolynomial ι ℤ) : φ (aeval u f) = aeval (fun i => φ (u i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

private theorem ev_comp_aeval_wittVariables2 {ι κ S : Type} [CommRing S] [Algebra K S] {n : ℕ} (z : CoordinateFamily p ι S)
    (f : κ → MvPolynomial ι ℤ) (Q : CoordPolynomial K fun _ : κ => n) :
    ev K (fun _ : ι => n) z
        (ev K (fun _ : κ => n) (fun k => aeval (wittVariables p (fun _ : ι => n) K) (f k)) Q) =
      ev K (fun _ : κ => n) (fun k => aeval z (f k)) Q := by
  rw [ev_map_eq]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun k => ?_) Q
  rw [CoordinateFamily.map, map_aeval_int, map_aeval_int, map_aeval_int]
  congr 2
  funext i
  exact truncate_map_ev_genericWitt (K := K) (dep := fun _ : ι => n) z i

private theorem le_exponent_of_X_pow_dvd2 {ι : Type} {dep : ι → ℕ} {A : CoordPolynomial K dep} {v : CoordIndex dep} {M : ℕ}
    (h : X v ^ M ∣ A) {a : WittMultiIndex dep} (ha : a ∈ A.support) : M ≤ a v := by
  classical
  obtain ⟨B, rfl⟩ := h
  obtain ⟨b, hb, c, -, rfl⟩ := exists_add_of_mem_mul_support ha
  rw [X_pow_eq_monomial] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp

private theorem single_add_mem_support_X_pow_mul {ι : Type} {dep : ι → ℕ} {Q : CoordPolynomial K dep}
    (v : CoordIndex dep) (k : ℕ) {a : WittMultiIndex dep} (ha : a ∈ Q.support) :
    Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
  rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
  exact mem_support_iff.1 ha

private theorem coeff_zero_pow_dvd_ev_sig {S : Type} [CommRing S] [Algebra K S] {m e M : ℕ} {v : Fin 3}
    {g : ℝ} (z : CoordinateFamily p (Fin 3) S) {Q : CoordPolynomial K (constantDepth 2 (m + 1))}
    (hQ : ev K _ (localJetTuple p K m v e) Q ∈ supportLowerBound p K m g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    (z 1).coeff 0 ^ M ∣ ev K (constantDepth 2 (m + 1)) (fun k => sig v e z (SevenSlotEmbedding.selectedCoordinates k)) Q := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : X (parameterCoord m) ^ M ∣ ev K _ (localJetTuple p K m v e) Q := SevenSlotEmbedding.exists_X_pow_mul_of_support_le fun a ha => by
    have h2 : g ≤ (a (parameterCoord m) : ℝ) / (p : ℝ) ^ m := hQ ha
    rw [le_div_iff₀ (by positivity)] at h2
    exact_mod_cast hM.trans h2
  have h2 := map_dvd (ev K (constantDepth 3 (m + 1)) z) h1
  have key : ∀ {A : Type} [CommRing A] (y : Fin 3 → A) (k : Fin 2),
      aeval y (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (SevenSlotEmbedding.selectedCoordinates k)) =
        sig v e y (SevenSlotEmbedding.selectedCoordinates k) := by
    intro A _ y k
    simpa using SevenSlotEmbedding.map_sig v e (aeval y : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] A).toRingHom X k
  have h3 : localJetTuple p K m v e = fun k => aeval (wittVariables p (constantDepth 3 (m + 1)) K)
      (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (SevenSlotEmbedding.selectedCoordinates k)) := by
    funext k
    rw [key]
    fin_cases k <;> rfl
  rw [map_pow, ev_X, h3, ev_comp_aeval_wittVariables2] at h2
  simp only [key] at h2
  exact h2

private theorem sig_vector_explicit {A : Type} [CommRing A] (e : ℕ) (x y z : A) :
    (fun k => sig 0 e ![x, y, z] (SevenSlotEmbedding.selectedCoordinates k)) = ![y ^ e * z, x] ∧
      (fun k => sig 1 e ![x, y, z] (SevenSlotEmbedding.selectedCoordinates k)) = ![x, y ^ e * z] := by
  refine ⟨?_, ?_⟩ <;> funext k <;> fin_cases k <;> rfl

variable {r m : ℕ}

omit [Fact p.Prime] in
private theorem witt_variables_coeff_zero (y : ArithmeticCore.HeightElimination.AuxVar2 r) :
    (wittVariables p (uniformDepth r m) K y).coeff 0 = X (zeroCoordIdx y) := by
  simp [wittVariables, WittVector.coeff_mk, zeroCoordIdx]

omit [Fact p.Prime] in
private theorem frobeniusVar_eq_X_pow (y : ArithmeticCore.HeightElimination.AuxVar2 r) :
    frobeniusVar p K r m y = X (zeroCoordIdx y) ^ p ^ m := by
  rw [frobeniusVar, transferMap, aeval_X, witt_variables_coeff_zero]
  rfl

private theorem zeroCoordIdx_torus_ne :
    (zeroCoordIdx (m := m) (ArithmeticCore.HeightElimination.AuxVar2.unitA : ArithmeticCore.HeightElimination.AuxVar2 r)) ≠ zeroCoordIdx
        ArithmeticCore.HeightElimination.AuxVar2.unitB := by
  intro h
  have := congrArg (fun v : CoordIndex (uniformDepth r m) => v.1.1) h
  simp [zeroCoordIdx] at this

private theorem X_pow_dvd_ev_of_vanishing_first {M : ℕ} {g : ℝ} {P : CoordPolynomial K (constantDepth 2 (m + 1))}
    (hWitness : P ∈ vanishingConditions p K m 0 r g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    X (zeroCoordIdx ArithmeticCore.HeightElimination.AuxVar2.unitA) ^ M ∣ ev K (constantDepth 2 (m + 1)) (torusPairFamily p K r m) P := by
  have h0 := mem_vanishingConditions_iff.1 hWitness 0
  have hd : indexWeight p (1 : Fin 2 → ℝ) (0 : WittMultiIndex (constantDepth 2 (m + 1))) = 0 := map_zero _
  rw [D_zero, Module.End.one_apply, hd, mul_zero, sub_zero] at h0
  have h := coeff_zero_pow_dvd_ev_sig (![torusPairFamily p K r m 1, wittVariables p (uniformDepth r m) K
      ArithmeticCore.HeightElimination.AuxVar2.unitA,
    wittVariables p (uniformDepth r m) K ArithmeticCore.HeightElimination.AuxVar2.prodA] : CoordinateFamily p (Fin 3) (CoordPolynomial K (uniformDepth r m))) h0 hM
  rw [(sig_vector_explicit r _ _ _).1] at h
  rw [← witt_variables_coeff_zero (p := p) (K := K)]
  exact h

private theorem X_pow_dvd_ev_of_vanishing_second {M : ℕ} {g : ℝ} {P : CoordPolynomial K (constantDepth 2 (m + 1))}
    (hWitness : P ∈ vanishingConditions p K m 1 r g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    X (zeroCoordIdx ArithmeticCore.HeightElimination.AuxVar2.unitB) ^ M ∣ ev K (constantDepth 2 (m + 1)) (torusPairFamily p K r m) P := by
  have h0 := mem_vanishingConditions_iff.1 hWitness 0
  have hd : indexWeight p (1 : Fin 2 → ℝ) (0 : WittMultiIndex (constantDepth 2 (m + 1))) = 0 := map_zero _
  rw [D_zero, Module.End.one_apply, hd, mul_zero, sub_zero] at h0
  have h := coeff_zero_pow_dvd_ev_sig (![torusPairFamily p K r m 0, wittVariables p (uniformDepth r m) K
      ArithmeticCore.HeightElimination.AuxVar2.unitB,
    wittVariables p (uniformDepth r m) K ArithmeticCore.HeightElimination.AuxVar2.prodB] : CoordinateFamily p (Fin 3) (CoordPolynomial K (uniformDepth r m))) h0 hM
  rw [(sig_vector_explicit r _ _ _).2] at h
  rw [← witt_variables_coeff_zero (p := p) (K := K)]
  exact h

private theorem wittVariable_degree_indicator (U : Finset (ArithmeticCore.HeightElimination.AuxVar2 r)) (y : ArithmeticCore.HeightElimination.AuxVar2 r) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (uniformDepth r m) K (m + 1) U) (if y ∈ U then 1 else 0) m
      (wittVariables p (uniformDepth r m) K y) := by
  simpa [uniformDepth] using
    genericWitt_degreeBound (p := p) (dep := uniformDepth r m) (K := K) (n := m + 1) U y m

private theorem wittVariable_pow_mul_degree (U : Finset (ArithmeticCore.HeightElimination.AuxVar2 r)) (y y' : ArithmeticCore.HeightElimination.AuxVar2 r) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (uniformDepth r m) K (m + 1) U)
      ((r : ℤ) * (if y ∈ U then 1 else 0) + (if y' ∈ U then 1 else 0)) m
      (wittVariables p (uniformDepth r m) K y ^ r * wittVariables p (uniformDepth r m) K y') :=
  ((wittVariable_degree_indicator U y).pow r).mul (wittVariable_degree_indicator U y')

private theorem ev_torusPair_mem_weightAtMost (U : Finset (ArithmeticCore.HeightElimination.AuxVar2 r)) (c0 c1 : ℕ)
    (h0 : WittAuxiliary.HasWittDegreeBound (weightFiltration p (uniformDepth r m) K (m + 1) U) (c0 : ℤ) m (torusPairFamily p K r m 0))
    (h1 : WittAuxiliary.HasWittDegreeBound (weightFiltration p (uniformDepth r m) K (m + 1) U) (c1 : ℤ) m (torusPairFamily p K r m 1))
    {B : ℝ} {P : CoordPolynomial K (constantDepth 2 (m + 1))} (hP : ∀ i : Fin 2, P ∈ weightAtMost p _ K (indicatorWeight2 {i}) B) :
    ev K (constantDepth 2 (m + 1)) (torusPairFamily p K r m) P ∈
      weightAtMost p (uniformDepth r m) K (indicatorWeight2 U) (((c0 + c1 : ℕ) : ℝ) * B) := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hc : ∀ i : Fin 2, WittAuxiliary.HasWittDegreeBound (weightFiltration p (uniformDepth r m) K (m + 1) U)
      ((![(c0 : ℤ), (c1 : ℤ)] : Fin 2 → ℤ) i) m (torusPairFamily p K r m i) := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
  have hSupportBound : ∀ a ∈ P.support, ∀ i : Fin 2, (slotDegree p a i : ℝ) ≤ B * (p : ℝ) ^ m := by
    intro a ha i
    have h := mem_weightAtMost_iff.1 (hP i) a ha
    rw [indexWeight_eq_sum, Finset.sum_eq_single i (fun b _ hb => by simp [indicatorWeight2, hb]) (by simp)] at h
    simp only [indicatorWeight2, Finset.mem_singleton_self, ↓reduceIte, one_mul, constantDepth] at h
    rw [div_le_iff₀ (pow_pos hp _), pow_succ] at h
    nlinarith
  have hPolynomialEstimate := ev_mem_filtration_of_slot_bound (Q := P) (weightFiltration p (uniformDepth r m) K (m + 1) U)
    SevenSlotEmbedding.filtration_mono SevenSlotEmbedding.algebraMap_mem_weightFiltration_zero (z := torusPairFamily p K r m)
    (g := ![(c0 : ℤ), (c1 : ℤ)]) (fun l j hj => hc l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊((c0 + c1 : ℕ) : ℝ) * B * (p : ℝ) ^ m⌋) fun a ha => by
      rw [Int.le_floor, Fin.sum_univ_two]
      have hScaledFirstBound := mul_le_mul_of_nonneg_left (hSupportBound a ha 0) (Nat.cast_nonneg (α := ℝ) c0)
      have f1 := mul_le_mul_of_nonneg_left (hSupportBound a ha 1) (Nat.cast_nonneg (α := ℝ) c1)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      nlinarith
  have h3 := SevenSlotEmbedding.mem_weightAtMost_of_filtration (fun _ => le_refl _) hPolynomialEstimate
  refine mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h3 a ha).trans ?_
  have hfl := mul_le_mul_of_nonneg_right (Int.floor_le (((c0 + c1 : ℕ) : ℝ) * B * (p : ℝ) ^ m))
    hp.le
  rw [div_le_iff₀ (pow_pos hp _), pow_succ]
  nlinarith

private theorem indexWeight_single_zeroCoord (ω : ArithmeticCore.HeightElimination.AuxVar2 r → ℝ) (y : ArithmeticCore.HeightElimination.AuxVar2 r) (g : ℕ) :
    indexWeight p ω (Finsupp.single (zeroCoordIdx (m := m) y) (p ^ m * g)) = ω y * g := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [SevenSlotEmbedding.multiIndexWeight_single, coordWeight]
  simp only [zeroCoordIdx, uniformDepth, zero_add, pow_one]
  push_cast
  field_simp
  ring

end Division

theorem exists_preimage_of_auxiliarySpace (p : ℕ) [Fact p.Prime] (r s l m : ℕ)
    (P : CoordPolynomial (PrimeFieldClosure p) (constantDepth 2 (m + 1))) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p)
    (hP : P ∈ hasSizeBound p (PrimeFieldClosure p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s) :
    ∃ CoordinateFamily : CoordPolynomial (PrimeFieldClosure p) (uniformDepth r m),
      ev (p := p) (PrimeFieldClosure p) (constantDepth 2 (m + 1)) (torusPairFamily p (PrimeFieldClosure p) r m) P =
      (frobeniusVar p _ r m ArithmeticCore.HeightElimination.AuxVar2.unitA * frobeniusVar p _ r m ArithmeticCore.HeightElimination.AuxVar2.unitB) ^ gapExponent
          r s l m * CoordinateFamily ∧
      CoordinateFamily ∈ weightAtMost p (uniformDepth r m) _ (indicatorWeight2 {ArithmeticCore.HeightElimination.AuxVar2.prodA}) ((ArithmeticCore.HeightElimination.baseMultiplicity m * (l + s)
          : ℕ) : ℝ) ∧
      CoordinateFamily ∈ weightAtMost p (uniformDepth r m) _ (indicatorWeight2 {ArithmeticCore.HeightElimination.AuxVar2.prodB}) ((ArithmeticCore.HeightElimination.baseMultiplicity m * (l + s)
          : ℕ) : ℝ) ∧
      CoordinateFamily ∈ weightAtMost p (uniformDepth r m) _ (indicatorWeight2 {ArithmeticCore.HeightElimination.AuxVar2.unitA}) ((ArithmeticCore.HeightElimination.baseMultiplicity m * (l + 2 * s
          * r) : ℕ) : ℝ) ∧
      CoordinateFamily ∈ weightAtMost p (uniformDepth r m) _ (indicatorWeight2 {ArithmeticCore.HeightElimination.AuxVar2.unitB}) ((ArithmeticCore.HeightElimination.baseMultiplicity m * (l + 2 * s *
          r) : ℕ) : ℝ) ∧
      CoordinateFamily ∈ weightAtMost p (uniformDepth r m) _ (indicatorWeight2 ({ArithmeticCore.HeightElimination.AuxVar2.prodA, ArithmeticCore.HeightElimination.AuxVar2.prodB,
          ArithmeticCore.HeightElimination.AuxVar2.unitA, ArithmeticCore.HeightElimination.AuxVar2.unitB}ᶜ)) 0 := by
  classical
  obtain ⟨hPi, hWitness⟩ := mem_auxiliary_space_iff.1 hP
  have hr1 : 1 ≤ r := by omega
  have hle : s * r ≤ (r - 1) * l := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
    rw [show k + 2 - 1 = k + 1 by omega]
    nlinarith [Nat.mul_le_mul_left (k + 1) hl]
  set g := gapExponent r s l m
  have hg : ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((r : ℝ) - 1) * (l : ℝ) - (s : ℝ) * (r : ℝ)) = g := by
    simp only [g, gapExponent, ArithmeticCore.HeightElimination.baseMultiplicity]
    push_cast [Nat.cast_sub hle, Nat.cast_sub hr1]
    ring
  have hFirstBound := hWitness 0 r hr1 (by nlinarith)
  have hv1 := hWitness 1 r hr1 (by nlinarith)
  rw [hg] at hFirstBound hv1
  have hM : ((p ^ m * g : ℕ) : ℝ) ≤ (g : ℝ) * (p : ℝ) ^ m := by
    push_cast
    rw [mul_comm]
  obtain ⟨F, hF⟩ := X_pow_dvd_ev_of_vanishing_first hFirstBound hM
  have hSupportExponentLower : ∀ b ∈ F.support, p ^ m * g ≤ b (zeroCoordIdx ArithmeticCore.HeightElimination.AuxVar2.unitB) := by
    intro b hb
    have h := le_exponent_of_X_pow_dvd2 (X_pow_dvd_ev_of_vanishing_second hv1 hM)
      (by rw [hF]; exact single_add_mem_support_X_pow_mul _ _ hb)
    simpa [Finsupp.single_apply, zeroCoordIdx_torus_ne] using h
  obtain ⟨CoordinateFamily, hFamilyEq⟩ := SevenSlotEmbedding.exists_X_pow_mul_of_support_le hSupportExponentLower
  rw [hFamilyEq] at hF
  have hB : ∀ (U : Finset (ArithmeticCore.HeightElimination.AuxVar2 r)) (c0 c1 : ℕ),
      WittAuxiliary.HasWittDegreeBound (weightFiltration p (uniformDepth r m) (PrimeFieldClosure p) (m + 1) U) (c0 : ℤ) m
        (torusPairFamily p (PrimeFieldClosure p) r m 0) →
      WittAuxiliary.HasWittDegreeBound (weightFiltration p (uniformDepth r m) (PrimeFieldClosure p) (m + 1) U) (c1 : ℤ) m
        (torusPairFamily p (PrimeFieldClosure p) r m 1) →
      ∀ b ∈ CoordinateFamily.support, indicatorWeight2 U ArithmeticCore.HeightElimination.AuxVar2.unitA * (g : ℝ) + (indicatorWeight2 U ArithmeticCore.HeightElimination.AuxVar2.unitB * (g : ℝ) +
          indexWeight p (indicatorWeight2 U) b) ≤
        ((c0 + c1 : ℕ) : ℝ) * (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * ((l : ℝ) + (s : ℝ))) := by
    intro U c0 c1 h0 h1 b hb
    have h := mem_weightAtMost_iff.1 (ev_torusPair_mem_weightAtMost U c0 c1 h0 h1 hPi) _ (by
      rw [hF]
      exact single_add_mem_support_X_pow_mul _ _ (single_add_mem_support_X_pow_mul _ _ hb))
    rwa [multiIndexWeight_add, multiIndexWeight_add, indexWeight_single_zeroCoord, indexWeight_single_zeroCoord] at h
  have eT : ∀ x : ℕ, ((ArithmeticCore.HeightElimination.baseMultiplicity m * x : ℕ) : ℝ) = ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (x : ℝ) :=
      by
    intro x; rw [ArithmeticCore.HeightElimination.baseMultiplicity, Nat.cast_mul]
  refine ⟨CoordinateFamily, by rw [hF, frobeniusVar_eq_X_pow, frobeniusVar_eq_X_pow, mul_pow, ← pow_mul, ← pow_mul, mul_assoc],
    ?_, ?_, ?_, ?_, ?_⟩
  · refine mem_weightAtMost_iff.2 fun b hb => ?_
    have h := hB {ArithmeticCore.HeightElimination.AuxVar2.prodA} 1 0 ((wittVariable_pow_mul_degree _ ArithmeticCore.HeightElimination.AuxVar2.unitA
        ArithmeticCore.HeightElimination.AuxVar2.prodA).of_eq2 (by simp))
      ((wittVariable_pow_mul_degree _ ArithmeticCore.HeightElimination.AuxVar2.unitB ArithmeticCore.HeightElimination.AuxVar2.prodB).of_eq2 (by simp)) b hb
    have one_le_I_two : indicatorWeight2 ({ArithmeticCore.HeightElimination.AuxVar2.prodA} : Finset (ArithmeticCore.HeightElimination.AuxVar2 r)) ArithmeticCore.HeightElimination.AuxVar2.unitA = 0 :=
        by simp [indicatorWeight2]
    have alpha_add_three_le_two_pow_I_two : indicatorWeight2 ({ArithmeticCore.HeightElimination.AuxVar2.prodA} : Finset (ArithmeticCore.HeightElimination.AuxVar2 r)) ArithmeticCore.HeightElimination.AuxVar2.unitB = 0 :=
        by simp [indicatorWeight2]
    rw [one_le_I_two, alpha_add_three_le_two_pow_I_two] at h
    rw [eT]
    push_cast at h ⊢
    linarith
  · refine mem_weightAtMost_iff.2 fun b hb => ?_
    have h := hB {ArithmeticCore.HeightElimination.AuxVar2.prodB} 0 1 ((wittVariable_pow_mul_degree _ ArithmeticCore.HeightElimination.AuxVar2.unitA
        ArithmeticCore.HeightElimination.AuxVar2.prodA).of_eq2 (by simp))
      ((wittVariable_pow_mul_degree _ ArithmeticCore.HeightElimination.AuxVar2.unitB ArithmeticCore.HeightElimination.AuxVar2.prodB).of_eq2 (by simp)) b hb
    have one_le_I_two : indicatorWeight2 ({ArithmeticCore.HeightElimination.AuxVar2.prodB} : Finset (ArithmeticCore.HeightElimination.AuxVar2 r)) ArithmeticCore.HeightElimination.AuxVar2.unitA = 0 :=
        by simp [indicatorWeight2]
    have alpha_add_three_le_two_pow_I_two : indicatorWeight2 ({ArithmeticCore.HeightElimination.AuxVar2.prodB} : Finset (ArithmeticCore.HeightElimination.AuxVar2 r)) ArithmeticCore.HeightElimination.AuxVar2.unitB = 0 :=
        by simp [indicatorWeight2]
    rw [one_le_I_two, alpha_add_three_le_two_pow_I_two] at h
    rw [eT]
    push_cast at h ⊢
    linarith
  · refine mem_weightAtMost_iff.2 fun b hb => ?_
    have h := hB {ArithmeticCore.HeightElimination.AuxVar2.unitA} r 0 ((wittVariable_pow_mul_degree _ ArithmeticCore.HeightElimination.AuxVar2.unitA
        ArithmeticCore.HeightElimination.AuxVar2.prodA).of_eq2 (by simp))
      ((wittVariable_pow_mul_degree _ ArithmeticCore.HeightElimination.AuxVar2.unitB ArithmeticCore.HeightElimination.AuxVar2.prodB).of_eq2 (by simp)) b hb
    have one_le_I_two : indicatorWeight2 ({ArithmeticCore.HeightElimination.AuxVar2.unitA} : Finset (ArithmeticCore.HeightElimination.AuxVar2 r)) ArithmeticCore.HeightElimination.AuxVar2.unitA = 1 :=
        by simp [indicatorWeight2]
    have alpha_add_three_le_two_pow_I_two : indicatorWeight2 ({ArithmeticCore.HeightElimination.AuxVar2.unitA} : Finset (ArithmeticCore.HeightElimination.AuxVar2 r)) ArithmeticCore.HeightElimination.AuxVar2.unitB = 0 :=
        by simp [indicatorWeight2]
    rw [one_le_I_two, alpha_add_three_le_two_pow_I_two, ← hg] at h
    rw [eT]
    push_cast at h ⊢
    nlinarith
  · refine mem_weightAtMost_iff.2 fun b hb => ?_
    have h := hB {ArithmeticCore.HeightElimination.AuxVar2.unitB} 0 r ((wittVariable_pow_mul_degree _ ArithmeticCore.HeightElimination.AuxVar2.unitA
        ArithmeticCore.HeightElimination.AuxVar2.prodA).of_eq2 (by simp))
      ((wittVariable_pow_mul_degree _ ArithmeticCore.HeightElimination.AuxVar2.unitB ArithmeticCore.HeightElimination.AuxVar2.prodB).of_eq2 (by simp)) b hb
    have one_le_I_two : indicatorWeight2 ({ArithmeticCore.HeightElimination.AuxVar2.unitB} : Finset (ArithmeticCore.HeightElimination.AuxVar2 r)) ArithmeticCore.HeightElimination.AuxVar2.unitA = 0 :=
        by simp [indicatorWeight2]
    have alpha_add_three_le_two_pow_I_two : indicatorWeight2 ({ArithmeticCore.HeightElimination.AuxVar2.unitB} : Finset (ArithmeticCore.HeightElimination.AuxVar2 r)) ArithmeticCore.HeightElimination.AuxVar2.unitB = 1 :=
        by simp [indicatorWeight2]
    rw [one_le_I_two, alpha_add_three_le_two_pow_I_two, ← hg] at h
    rw [eT]
    push_cast at h ⊢
    nlinarith
  · refine mem_weightAtMost_iff.2 fun b hb => ?_
    have h := hB {ArithmeticCore.HeightElimination.AuxVar2.prodA, ArithmeticCore.HeightElimination.AuxVar2.prodB, ArithmeticCore.HeightElimination.AuxVar2.unitA, ArithmeticCore.HeightElimination.AuxVar2.unitB}ᶜ
        0 0 ((wittVariable_pow_mul_degree _ ArithmeticCore.HeightElimination.AuxVar2.unitA ArithmeticCore.HeightElimination.AuxVar2.prodA).of_eq2 (by simp))
      ((wittVariable_pow_mul_degree _ ArithmeticCore.HeightElimination.AuxVar2.unitB ArithmeticCore.HeightElimination.AuxVar2.prodB).of_eq2 (by simp)) b hb
    have one_le_I_two : indicatorWeight2 ({ArithmeticCore.HeightElimination.AuxVar2.prodA, ArithmeticCore.HeightElimination.AuxVar2.prodB, ArithmeticCore.HeightElimination.AuxVar2.unitA,
        ArithmeticCore.HeightElimination.AuxVar2.unitB}ᶜ : Finset (ArithmeticCore.HeightElimination.AuxVar2 r)) ArithmeticCore.HeightElimination.AuxVar2.unitA = 0 := by simp [indicatorWeight2]
    have alpha_add_three_le_two_pow_I_two : indicatorWeight2 ({ArithmeticCore.HeightElimination.AuxVar2.prodA, ArithmeticCore.HeightElimination.AuxVar2.prodB, ArithmeticCore.HeightElimination.AuxVar2.unitA,
        ArithmeticCore.HeightElimination.AuxVar2.unitB}ᶜ : Finset (ArithmeticCore.HeightElimination.AuxVar2 r)) ArithmeticCore.HeightElimination.AuxVar2.unitB = 0 := by simp [indicatorWeight2]
    rw [one_le_I_two, alpha_add_three_le_two_pow_I_two] at h
    push_cast at h
    linarith

theorem eq_of_torus_pow_mul_eq (p : ℕ) [Fact p.Prime] (r m g : ℕ)
    (CoordinateFamily wittFamily2 : CoordPolynomial (PrimeFieldClosure p) (uniformDepth r m))
    (h : (frobeniusVar p _ r m ArithmeticCore.HeightElimination.AuxVar2.unitA * frobeniusVar p _ r m ArithmeticCore.HeightElimination.AuxVar2.unitB) ^ g * CoordinateFamily =
      (frobeniusVar p _ r m ArithmeticCore.HeightElimination.AuxVar2.unitA * frobeniusVar p _ r m ArithmeticCore.HeightElimination.AuxVar2.unitB) ^ g * wittFamily2) : CoordinateFamily
          = wittFamily2 := by
  refine mul_left_cancel₀ (pow_ne_zero _ (mul_ne_zero ?_ ?_)) h <;>
    simp [frobeniusVar_eq_X_pow, X_ne_zero]

private theorem one_le_indicator_sum {r : ℕ} (y : ArithmeticCore.HeightElimination.AuxVar2 r) :
    (1 : ArithmeticCore.HeightElimination.AuxVar2 r → ℝ) y ≤ indicatorWeight2 {ArithmeticCore.HeightElimination.AuxVar2.prodA} y + indicatorWeight2 {ArithmeticCore.HeightElimination.AuxVar2.prodB} y + indicatorWeight2
        {ArithmeticCore.HeightElimination.AuxVar2.unitA} y + indicatorWeight2 {ArithmeticCore.HeightElimination.AuxVar2.unitB} y +
      indicatorWeight2 ({ArithmeticCore.HeightElimination.AuxVar2.prodA, ArithmeticCore.HeightElimination.AuxVar2.prodB, ArithmeticCore.HeightElimination.AuxVar2.unitA, ArithmeticCore.HeightElimination.AuxVar2.unitB}ᶜ) y :=
          by
  simp only [indicatorWeight2, Pi.one_apply, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> simp_all

private theorem indicator_pair_le_sum {r : ℕ} (y : ArithmeticCore.HeightElimination.AuxVar2 r) :
    indicatorWeight2 ({ArithmeticCore.HeightElimination.AuxVar2.prodA, ArithmeticCore.HeightElimination.AuxVar2.prodB} : Finset (ArithmeticCore.HeightElimination.AuxVar2 r)) y ≤ indicatorWeight2
        {ArithmeticCore.HeightElimination.AuxVar2.prodA} y + indicatorWeight2 {ArithmeticCore.HeightElimination.AuxVar2.prodB} y := by
  simp only [indicatorWeight2, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> simp_all

private theorem indexWeight_add_weights {p : ℕ} {ι : Type} {dep : ι → ℕ} (ω₁ ω₂ : ι → ℝ) (a : WittMultiIndex dep) :
    indexWeight p (ω₁ + ω₂) a = indexWeight p ω₁ a + indexWeight p ω₂ a := by
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by simp only [Pi.add_apply]; ring

theorem weightAtMost_pair_of_singletons (p : ℕ) [Fact p.Prime] (r s l m : ℕ)
    (CoordinateFamily : CoordPolynomial (PrimeFieldClosure p) (uniformDepth r m)) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l)
    (h₁ : CoordinateFamily ∈ weightAtMost p (uniformDepth r m) _ (indicatorWeight2 {ArithmeticCore.HeightElimination.AuxVar2.prodA}) ((ArithmeticCore.HeightElimination.baseMultiplicity m * (l +
        s) : ℕ) : ℝ))
    (h₂ : CoordinateFamily ∈ weightAtMost p (uniformDepth r m) _ (indicatorWeight2 {ArithmeticCore.HeightElimination.AuxVar2.prodB}) ((ArithmeticCore.HeightElimination.baseMultiplicity m * (l +
        s) : ℕ) : ℝ))
    (h₃ : CoordinateFamily ∈ weightAtMost p (uniformDepth r m) _ (indicatorWeight2 {ArithmeticCore.HeightElimination.AuxVar2.unitA}) ((ArithmeticCore.HeightElimination.baseMultiplicity m * (l + 2
        * s * r) : ℕ) : ℝ))
    (h₄ : CoordinateFamily ∈ weightAtMost p (uniformDepth r m) _ (indicatorWeight2 {ArithmeticCore.HeightElimination.AuxVar2.unitB}) ((ArithmeticCore.HeightElimination.baseMultiplicity m * (l + 2 *
        s * r) : ℕ) : ℝ))
    (h₅ : CoordinateFamily ∈ weightAtMost p (uniformDepth r m) _ (indicatorWeight2 ({ArithmeticCore.HeightElimination.AuxVar2.prodA, ArithmeticCore.HeightElimination.AuxVar2.prodB,
        ArithmeticCore.HeightElimination.AuxVar2.unitA, ArithmeticCore.HeightElimination.AuxVar2.unitB}ᶜ)) 0) :
    CoordinateFamily ∈ weightAtMost p (uniformDepth r m) _ 1 (((r + 1) * (2 * ArithmeticCore.HeightElimination.baseMultiplicity m * (l + s)) : ℕ) : ℝ) ∧
      CoordinateFamily ∈ weightAtMost p (uniformDepth r m) _ (indicatorWeight2 {ArithmeticCore.HeightElimination.AuxVar2.prodA, ArithmeticCore.HeightElimination.AuxVar2.prodB}) ((2 *
          ArithmeticCore.HeightElimination.baseMultiplicity m * (l + s) : ℕ) : ℝ) := by
  have hA : ArithmeticCore.HeightElimination.baseMultiplicity m * (l + s) + ArithmeticCore.HeightElimination.baseMultiplicity m * (l + s) + ArithmeticCore.HeightElimination.baseMultiplicity m * (l
      + 2 * s * r) + ArithmeticCore.HeightElimination.baseMultiplicity m * (l + 2 * s * r) ≤
      (r + 1) * (2 * ArithmeticCore.HeightElimination.baseMultiplicity m * (l + s)) := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
    obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le hl
    have key : 2 * s + 1 + l' + 2 * s * (2 + r') ≤ (2 + r') * (2 * s + 1 + l') + (2 + r') * s := by
      ring_nf; nlinarith
    nlinarith [Nat.mul_le_mul_left (2 * ArithmeticCore.HeightElimination.baseMultiplicity m) key]
  refine ⟨mem_weightAtMost_iff.2 fun a ha => ?_, mem_weightAtMost_iff.2 fun a ha => ?_⟩
  · have hm := indexWeight_mono (p := p) one_le_indicator_sum a
    simp only [← Pi.add_def, indexWeight_add_weights] at hm
    have hA' : ((ArithmeticCore.HeightElimination.baseMultiplicity m * (l + s) : ℕ) : ℝ) + ((ArithmeticCore.HeightElimination.baseMultiplicity m * (l + s) : ℕ) : ℝ)
        +
        ((ArithmeticCore.HeightElimination.baseMultiplicity m * (l + 2 * s * r) : ℕ) : ℝ) + ((ArithmeticCore.HeightElimination.baseMultiplicity m * (l + 2 * s * r)
            : ℕ) : ℝ) ≤
        (((r + 1) * (2 * ArithmeticCore.HeightElimination.baseMultiplicity m * (l + s)) : ℕ) : ℝ) := by exact_mod_cast hA
    linarith [mem_weightAtMost_iff.1 h₁ a ha, mem_weightAtMost_iff.1 h₂ a ha, mem_weightAtMost_iff.1 h₃ a ha, mem_weightAtMost_iff.1 h₄ a ha,
      mem_weightAtMost_iff.1 h₅ a ha]
  · have hm := indexWeight_mono (p := p) indicator_pair_le_sum a
    simp only [← Pi.add_def, indexWeight_add_weights] at hm
    have hA' : ((ArithmeticCore.HeightElimination.baseMultiplicity m * (l + s) : ℕ) : ℝ) + ((ArithmeticCore.HeightElimination.baseMultiplicity m * (l + s) : ℕ) : ℝ)
        =
        ((2 * ArithmeticCore.HeightElimination.baseMultiplicity m * (l + s) : ℕ) : ℝ) := by push_cast; ring
    linarith [mem_weightAtMost_iff.1 h₁ a ha, mem_weightAtMost_iff.1 h₂ a ha]

end ArithBounds.AlgebraicStep
