/- Reading edition
Shows weighted homogeneous components multiply with homogeneous factors, and combines
bounded generator data to select equations with a nonvanishing Jacobian determinant
multiplied into their span.
-/

module
public import P.AbelianHeights.C.ChartDataToConeDatum

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem bounded_mono191 {σ : Type} {a b : ℕ} {p : MvPolynomial σ ℤ} (hab : a ≤ b) (hp : Bounded2 a p) :
    Bounded2 b p :=
  ⟨hp.1.trans hab, hp.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem bounded_weighted_homogeneous_component {σ : Type} (w : σ → ℕ) {b : ℕ} {p : MvPolynomial σ ℤ}
    (hp : Bounded2 b p) (d : ℕ) : Bounded2 b (weightedHomogeneousComponent w d p) := by
  have hsub : (weightedHomogeneousComponent w d p).support ⊆ p.support := by
    intro a ha
    rw [mem_support_iff, coeff_weightedHomogeneousComponent] at ha
    rw [mem_support_iff]
    split_ifs at ha
    · exact ha
    · exact absurd rfl ha
  refine ⟨(totalDegree_le_of_support_subset hsub).trans hp.1, le_trans ?_ hp.2⟩
  calc ∑ a ∈ (weightedHomogeneousComponent w d p).support, ((weightedHomogeneousComponent w d p).coeff a).natAbs
      = ∑ a ∈ (weightedHomogeneousComponent w d p).support, (p.coeff a).natAbs := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [mem_support_iff, coeff_weightedHomogeneousComponent] at ha
        rw [coeff_weightedHomogeneousComponent]
        split_ifs at ha ⊢ <;> simp_all
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

private theorem weighted_homogeneous_component_mem_span {σ ι : Type} (w : σ → ℕ) (e : ι → MvPolynomial σ ℤ)
    (he : ∀ i, ∃ n, (e i).IsWeightedHomogeneous w n) {F : MvPolynomial σ ℤ}
    (hF : F ∈ Ideal.span (Set.range e)) (n : ℕ) :
    weightedHomogeneousComponent w n F ∈ Ideal.span (Set.range e) := by
  let _ := weightedGradedAlgebra ℤ w
  have hI : (Ideal.span (Set.range e)).IsHomogeneous (weightedHomogeneousSubmodule ℤ w) := by
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨m, hm⟩ := he i
    exact ⟨m, hm⟩
  have key : (DirectSum.decompose (weightedHomogeneousSubmodule ℤ w) F n : MvPolynomial σ ℤ) =
      weightedHomogeneousComponent w n F := decompose'_apply ℤ w F n
  rw [← key]
  exact hI.mem_iff.1 hF n

private theorem weightedComponent_mul_homogeneous {σ : Type} (w : σ → ℕ) (p : MvPolynomial σ ℤ)
    {q : MvPolynomial σ ℤ} {e : ℕ} (hq : q.IsWeightedHomogeneous w e) (n : ℕ) :
    weightedHomogeneousComponent w (n + e) (p * q) = weightedHomogeneousComponent w n p * q := by
  let _ := weightedGradedAlgebra ℤ w
  have key : ∀ (u : MvPolynomial σ ℤ) (m : ℕ),
      (DirectSum.decompose (weightedHomogeneousSubmodule ℤ w) u m : MvPolynomial σ ℤ) =
        weightedHomogeneousComponent w m u := fun u m => decompose'_apply ℤ w u m
  have h := DirectSum.coe_decompose_mul_add_of_right_mem (weightedHomogeneousSubmodule ℤ w) (a := p) (i := n)
    (show q ∈ weightedHomogeneousSubmodule ℤ w e from hq)
  rwa [key, key] at h

theorem exists_selected_nonvanishing_jacobian {G : ℕ → ℕ} (hG : Good G) (hT : IsAdmissibleGrowth G) {P : NormalThetaPresentation g M}
    {s B : ℕ} (hP : BoundedPresentation2 P s) (hsB : s ≤ B) (hGood : IsAdmissibleLevel g M)
    (f : Fin B → MvPolynomial P.PresentationVariable2 ℤ)
    (hf : ∀ j, f j ∈ P.relationIdeal2 ∧ Bounded2 B (f j) ∧ ∃ e, (f j).IsWeightedHomogeneous P.lossWeight e)
    (hPowSpan : ∀ F ∈ P.relationIdeal2, ∃ a : ℕ, B ! ^ a • F ∈ Ideal.span (Set.range f))
    {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.PresentationVariable2 ℤ)
    (hW : ∀ f, aeval P.generator4 (W f) = c * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (frameJacobianForm M f))
    (hWBound22 : ∀ f, Bounded2 B (W f)) (D : (Fin g → ThetaCharacteristic g M) → MvPolynomial P.PresentationVariable2 ℤ)
    (hD : ∀ E, aeval P.generator4 (D E) = c * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (scaledGradientDet M E))
    (hDBound6 : ∀ E, Bounded2 B (D E)) {r : ℕ} (ch : Fin r → MvPolynomial P.PresentationVariable2 ℤ)
    (hch : ∀ k, ∃ n : (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ℤ, (∀ σ, n σ ≠ 0 → IsParityLift σ) ∧
      aeval P.generator4 (ch k) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (thetaProductLinearCombination M n))
    (hChBound : ∀ k, Bounded2 B (ch k))
    (hDerivativeSpec : ∀ f, (W f).IsWeightedHomogeneous P.lossWeight (thetaFrameExponent g))
    (hDHomog : ∀ E, (D E).IsWeightedHomogeneous P.lossWeight (g + 2))
    (hCLe3 : ∀ k, (ch k).IsWeightedHomogeneous P.lossWeight (4 ^ g))
    (x : P.PresentationVariable2 → ℂ) (hx : ∀ F ∈ P.relationIdeal2, aeval x F = 0) {k : Fin r} {fr : Frame g M}
    {E : Fin g → ThetaCharacteristic g M} (hNonzero : aeval x (ch k * D E * W fr) ≠ 0) :
    ∃ (k' : Fin r) (fr' : Frame g M) (E' : Fin g → ThetaCharacteristic g M) (selectionMatrix : complementVariables P fr' → Fin B)
      (h : MvPolynomial P.PresentationVariable2 ℤ), W fr' ∉ P.relationIdeal2 ∧ D E' ∉ P.relationIdeal2 ∧ aeval x (ch k' * D E' * W fr') ≠ 0 ∧
      Bounded2 (G^[2] B) h ∧ (∃ e, h.IsWeightedHomogeneous P.lossWeight e) ∧
      (∀ F ∈ Ideal.span (Set.range f), h * F ∈ Ideal.span (Set.range (f ∘ selectionMatrix))) ∧
      aeval x (h * (Matrix.of fun i j : complementVariables P fr' => pderiv (j : P.PresentationVariable2) (f (selectionMatrix i))).det) ≠ 0 := by
  obtain ⟨-, -, -, hfin, hGoodAux, -, -, hGoodTail, -⟩ := hGood
  obtain ⟨a, m, chart, eqn, Δ, ha, hVPrimeSq, -, hEqnData, hSpan, hdvd, hRadLe, -⟩ :=
    P.exists_etale_localized_chart hfin hGoodAux hGoodTail hc W hDerivativeSpec hW D hDHomog hD ch hCLe3 hch
  obtain ⟨α, hα⟩ : ∃ α, aeval x (Δ α) ≠ 0 := by
    by_contra imported_bound_spec
    push Not at imported_bound_spec
    have hle : P.relationIdeal2 ⊔ Ideal.span (Set.range Δ) ≤ RingHom.ker (aeval x : MvPolynomial P.PresentationVariable2 ℤ →ₐ[ℤ] ℂ) := by
      refine sup_le (fun F hF => RingHom.mem_ker.2 (hx F hF)) ?_
      rw [Ideal.span_le]
      rintro _ ⟨β, rfl⟩
      exact RingHom.mem_ker.2 (imported_bound_spec β)
    have hmem := Ideal.radical_mono hle (hRadLe k fr E)
    rw [(RingHom.ker_isPrime _).radical] at hmem
    have h0 := RingHom.mem_ker.1 hmem
    rw [map_mul, mul_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact ha (by simpa using h0)
    · exact hNonzero h0
  change ∀ α, (Matrix.of fun i j : complementVariables P (chart α).2.1 =>
    pderiv (j : P.PresentationVariable2) (eqn α i)).det ∣ Δ α at hEqnData
  obtain ⟨quotPoly, hQuotSpec, hDivisor2⟩ := hdvd α
  have hEvalNeZero : aeval x (ch (chart α).1 * D (chart α).2.2 * W (chart α).2.1) ≠ 0 := by
    intro h0
    apply hα
    have := map_dvd (aeval x) hDivisor2
    rw [map_mul, h0, mul_zero, zero_dvd_iff] at this
    exact this
  have hJacEval : aeval x (Matrix.of fun i j : complementVariables P (chart α).2.1 =>
      pderiv (j : P.PresentationVariable2) (eqn α i)).det ≠ 0 := by
    intro h0
    apply hα
    have := map_dvd (aeval x) (hEqnData α)
    rw [h0, zero_dvd_iff] at this
    exact this
  choose powExp2 hai using fun i : complementVariables P (chart α).2.1 => hPowSpan (eqn α i) (hVPrimeSq α i)
  set A := ∑ i, powExp2 i with hADef
  set K : MvPolynomial P.PresentationVariable2 ℤ := ((B ! ^ A : ℕ) : MvPolynomial P.PresentationVariable2 ℤ) with hKDef
  have hKx : aeval x K ≠ 0 := by
    simp only [K, map_natCast]
    exact_mod_cast (pow_pos (Nat.factorial_pos B) A).ne'
  let e : complementVariables P (chart α).2.1 → MvPolynomial P.PresentationVariable2 ℤ := fun i => K * eqn α i
  have he : ∀ i, e i ∈ Ideal.span (Set.range f) := by
    intro i
    have hsplit : B ! ^ A = B ! ^ (A - powExp2 i) * B ! ^ powExp2 i := by
      rw [← pow_add, Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))]
    have : (B ! ^ A) • eqn α i ∈ Ideal.span (Set.range f) := by
      rw [hsplit, mul_smul]
      exact nsmul_mem (hai i) _
    simpa only [e, K, nsmul_eq_mul] using this
  have hfI : Ideal.span (Set.range f) ≤ P.relationIdeal2 := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact (hf j).1
  have hSpanMul : ∀ F ∈ Ideal.span (Set.range f), K * Δ α * F ∈ Ideal.span (Set.range e) := by
    intro F hF
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hSpan α F (hfI hF))
    refine Ideal.mem_span_range_iff_exists_fun.2 ⟨c, ?_⟩
    rw [mul_assoc, ← hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [e]
    ring
  have hpd : ∀ (j : P.PresentationVariable2) (p : MvPolynomial P.PresentationVariable2 ℤ), pderiv j (K * p) = K * pderiv j p := by
    intro j p
    simp [K, Derivation.leibniz]
  have hDetEq : (Matrix.of fun i j : complementVariables P (chart α).2.1 => pderiv (j : P.PresentationVariable2) (e i)).det =
      K ^ card (complementVariables P (chart α).2.1) *
        (Matrix.of fun i j : complementVariables P (chart α).2.1 => pderiv (j : P.PresentationVariable2) (eqn α i)).det := by
    have : (Matrix.of fun i j : complementVariables P (chart α).2.1 => pderiv (j : P.PresentationVariable2) (e i)) =
        Matrix.of fun i j => (fun _ => K) i *
          (Matrix.of fun i j : complementVariables P (chart α).2.1 => pderiv (j : P.PresentationVariable2) (eqn α i)) i j := by
      ext i j
      simp only [Matrix.of_apply, e, hpd]
    rw [this, Matrix.det_mul_column, Finset.prod_const, Finset.card_univ]
  have hCertificate : IsLocalJacobianPresentation (Ideal.span (Set.range f)) (complementVariables P (chart α).2.1) e (K * Δ α) x := by
    refine ⟨he, hSpanMul, ?_⟩
    rw [hDetEq, map_mul, map_mul, map_mul, map_pow]
    exact mul_ne_zero (mul_ne_zero hKx hα) (mul_ne_zero (pow_ne_zero _ hKx) hJacEval)
  have hCardLe : card P.PresentationVariable2 ≤ B := by
    obtain ⟨τ, _, y, hy, hSized⟩ := hP.sized
    have := hSized.2.1
    rw [Fintype.card_sum] at this
    omega
  have hgB : card P.PresentationVariable2 + B ≤ G B := by
    have h1 : (B + 2) ^ 2 ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 B
    nlinarith
  obtain ⟨selectionMatrix, h, hSpec, -, hSelectionAux, hSelectionBound⟩ := hT.2.1.2.2.2.2.2.2.2.2 (card P.PresentationVariable2 + B) P.PresentationVariable2 (Fin B) f
    (complementVariables P (chart α).2.1) x (by simp) (fun j => bounded_mono191 (by omega) (hf j).2.1)
    (fun j => hx _ (hf j).1) ⟨e, K * Δ α, hCertificate⟩
  have hIterBound : Bounded2 (G^[2] B) h := bounded_mono191 (hG.1 hgB) hSpec
  rw [map_mul] at hSelectionBound
  have hhx : aeval x h ≠ 0 := left_ne_zero_of_mul hSelectionBound
  have hdx := right_ne_zero_of_mul hSelectionBound
  obtain ⟨d, hd⟩ : ∃ d, aeval x (weightedHomogeneousComponent P.lossWeight d h) ≠ 0 := by
    by_contra imported_bound_spec
    push Not at imported_bound_spec
    apply hhx
    rw [← sum_weightedHomogeneousComponent P.lossWeight h, finsum_eq_sum _ (weightedHomogeneousComponent_finsupp h),
      map_sum]
    exact Finset.sum_eq_zero fun d _ => imported_bound_spec d
  have hfh : ∀ i, ∃ n, ((f ∘ selectionMatrix) i).IsWeightedHomogeneous P.lossWeight n := fun i => (hf (selectionMatrix i)).2.2
  refine ⟨(chart α).1, (chart α).2.1, (chart α).2.2, selectionMatrix, weightedHomogeneousComponent P.lossWeight d h, quotPoly, hQuotSpec,
    hEvalNeZero, bounded_weighted_homogeneous_component _ hIterBound d,
    ⟨d, weightedHomogeneousComponent_isWeightedHomogeneous d h⟩, ?_, ?_⟩
  · intro F hF
    have hsum := sum_weightedHomogeneousComponent P.lossWeight F
    rw [finsum_eq_sum _ (weightedHomogeneousComponent_finsupp F)] at hsum
    rw [← hsum, Finset.mul_sum]
    refine Ideal.sum_mem _ fun n _ => ?_
    have hFn := weighted_homogeneous_component_mem_span P.lossWeight f (fun j => (hf j).2.2) hF n
    have hmem := weighted_homogeneous_component_mem_span P.lossWeight (f ∘ selectionMatrix) hfh (hSelectionAux _ hFn) (d + n)
    rwa [weightedComponent_mul_homogeneous P.lossWeight h
      (weightedHomogeneousComponent_isWeightedHomogeneous n F) d] at hmem
  · rw [map_mul]
    exact mul_ne_zero hd hdx

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
