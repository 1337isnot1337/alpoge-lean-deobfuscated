import EffectiveRoth.WitnessSpecs
import RationalAbc.Membership.WeightTransfer
import RationalAbc.Membership.Weights

/-!
# First-stage witness membership from separated factors and coordinate transfer

Reading edition of project 11 (`P.M27913`, lines 11–147), Alpöge–Anonymous–Claude.

Combines `SeparatedFactorsProp`, `DerivativeShiftProp`, and `CoordinateTransferProp`
to show that for any multi-index `I` within the approximation budget, the embedded
product `embedTwoToThree p n (liftForm p _ _ (X 1) ^ K * wittDerivative p _ I Q)`
agrees modulo `relationSpace * weightAtMost (K + e)` with a witness polynomial `P`
lying in stage 1 of `nullFiltration`.
-/

namespace EffectiveRothReading

open MvPolynomial
open RationalAbcReading
open RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates
open RationalAbcReading.Membership
open RationalAbcReading.WeightedCount.Support
open RationalAbcReading.WeightedPoint

noncomputable section

-- Project 11 · P.M27913 · lines 11–44
private theorem approximationIdeal_congr {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {dep : ι → ℕ} {n : ℕ} {f g : WittVector p (WittCoordinatePolynomial K dep)}
    (h : ∀ j < n, f.coeff j = g.coeff j) (t : ℝ) :
    approximationIdeal p K dep n f t = approximationIdeal p K dep n g t := by
  have he : evalWitt K (fun _ : Unit => n) (fun _ => f) =
      evalWitt K (fun _ : Unit => n) (fun _ => g) :=
    MvPolynomial.algHom_ext fun v => by
      simp only [evalWitt, aeval_X]
      exact h v.1.2 v.2
  rw [approximationIdeal, approximationIdeal, he]

private theorem relationSpace_mono {ι κ : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {n k k' : ℕ} (r : WittFamily p κ (WittCoordinatePolynomial K fun _ : ι => n)) (h : k ≤ k') :
    relationSpace p K n k r ≤ relationSpace p K n k' r := by
  have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
  exact Submodule.map_mono (inf_le_inf_left _ fun _ hx =>
    relax_weight_bound (fun _ => le_rfl) hk hx)

private theorem submodule_mul_mono {ι : Type} {K : Type} [Field K] {dep : ι → ℕ}
    {M N M' N' : Submodule K (WittCoordinatePolynomial K dep)}
    (hM : M ≤ M') (hN : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun _ hm _ hx => Submodule.mul_mem_mul (hM hm) (hN hx)

private theorem embedTwoToThree_liftForm_X_one_pow {p : ℕ} [Fact p.Prime] {n : ℕ} (K : ℕ) :
    embedTwoToThree p n (liftForm p (constantDepth 2 n) (PrimeFieldClosure p) (X 1) ^ K) =
      liftForm p (constantDepth 3 n) (PrimeFieldClosure p) (X 1) ^ K := by
  have hu : embedTwoToThree p n
        ((wittVariables p (constantDepth 2 n) (PrimeFieldClosure p) 1).coeff 0) =
      (wittVariables p (constantDepth 3 n) (PrimeFieldClosure p) 1).coeff 0 := by
    have := congrArg (fun w => WittVector.coeff w 0)
      (map_rename_variables (p := p) (K := PrimeFieldClosure p) (φ := Fin.castSucc)
        (dep := constantDepth 3 n) (depthIn := constantDepth 2 n) (fun _ => rfl) 1)
    simp only [WittVector.map_coeff] at this
    exact this
  rw [map_pow, liftForm, liftForm, aeval_X, aeval_X, map_pow, hu]

-- Project 11 · P.M27913 · lines 46–147
/-- Stage-one witness membership: converts a bounded-weight Witt derivative of `Q`
into a witness polynomial in stage 1 of `nullFiltration`. -/
theorem witness_stage_one (hTransfer : CoordinateTransferProp) (hSep : SeparatedFactorsProp)
    (hDeriv : DerivativeShiftProp) {p : ℕ} [Fact p.Prime]
    {n d k K g e t₀ ν : ℕ} {κ lam s γ₁ : ℝ} {F : MvPolynomial (Fin 2) ℤ}
    {α β : Fin d → WittVector p (PrimeFieldClosure p)}
    {Q : WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n)} {τ : Fin 3 → ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hF : F.IsHomogeneous d)
    (hCoeff : ∀ j < n, (wittEvalForm p n F).coeff j = (∏ i, linearWittForm p n (α i) (β i)).coeff j)
    (hPrim : ∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0)
    (hInd : ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0)
    (hQ : Q ∈ exactWeight p (constantDepth 2 n) (PrimeFieldClosure p) 1 e)
    (hApprox : ∀ i, Q ∈ approximationIdeal p (PrimeFieldClosure p) (constantDepth 2 n) n
      (linearWittForm p n (α i) (β i)) ν)
    (hK : (d - 1) * (n + 2) * (t₀ + 1) ≤ K) (hk : K + e ≤ k) (hκ : 0 ≤ κ)
    (hLam : 0 ≤ lam) (hs : 0 ≤ s)
    (hτ0_nonneg : 0 ≤ τ 0) (hτ0_le : τ 0 ≤ (1 + s) * lam)
    (hτ1_nonneg : 0 ≤ τ 1) (hτ1_le : τ 1 ≤ (1 + s) * lam)
    (hτ2_nonneg : 0 ≤ τ 2) (hτ2_le : τ 2 ≤ (d * (1 + s) - κ) * lam)
    (I : WittMultiIndex (constantDepth 2 n)) (hI : (t₀ : ℝ) + indexWeight p 1 I ≤ ν) :
    ∃ P ∈ nullFiltration p (PrimeFieldClosure p) n k (valueRelationWitt p n F) τ
        (witnessStageWeight (lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1))) γ₁)
        (fun j f => liftForm p _ _ (MvPolynomial.map (Int.castRingHom _) (witnessStageFactor j f)) ^
          witnessStageExponent K g j f) 1,
      embedTwoToThree p n
          (liftForm p (constantDepth 2 n) (PrimeFieldClosure p) (X 1) ^ K *
            wittDerivative p (PrimeFieldClosure p) I Q) - P ∈
        relationSpace p (PrimeFieldClosure p) n (K + e) (valueRelationWitt p n F) *
          weightAtMost p (constantDepth 3 n) (PrimeFieldClosure p) 1 (K + e) := by
  have h0 : ∀ l, 1 ≤ constantDepth 2 n l := fun _ => hn
  have hI_nonneg : 0 ≤ indexWeight p 1 I := indexWeight_nonneg (fun _ => zero_le_one) I
  have hk' : (K : ℝ) + e ≤ k := by exact_mod_cast hk
  have hDerivApprox : ∀ i, wittDerivative p (PrimeFieldClosure p) I Q ∈
      approximationIdeal p (PrimeFieldClosure p) (constantDepth 2 n) n
        (linearWittForm p n (α i) (β i)) (t₀ : ℝ) := by
    intro i
    have := hDeriv p n (α i) (β i) Q ν ((ν : ℝ) - t₀) I (hApprox i) (by linarith)
    rwa [sub_sub_cancel] at this
  have hDerivWeight : wittDerivative p (PrimeFieldClosure p) I Q ∈
      exactWeight p (constantDepth 2 n) (PrimeFieldClosure p) 1 ((e : ℝ) - indexWeight p 1 I) :=
    derivative_exactWeight I hQ
  have hA : liftForm p (constantDepth 2 n) (PrimeFieldClosure p) (X 1) ^ K *
        wittDerivative p (PrimeFieldClosure p) I Q ∈
      approximationIdeal p (PrimeFieldClosure p) (constantDepth 2 n) n (wittEvalForm p n F) (t₀ : ℝ) := by
    rw [approximationIdeal_congr hCoeff]
    have hProd := hSep p n d t₀ α β (wittDerivative p (PrimeFieldClosure p) I Q)
      ((e : ℝ) - indexWeight p 1 I) hn hd hPrim hInd hDerivWeight hDerivApprox
    rw [← Nat.sub_add_cancel hK, pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ hProd
  have hXK : liftForm p (constantDepth 2 n) (PrimeFieldClosure p) (X 1) ^ K ∈
      exactWeight p (constantDepth 2 n) (PrimeFieldClosure p) 1 (K : ℝ) := by
    rw [← map_pow]
    exact homogeneous_lift_exactWeight h0 (isHomogeneous_X_pow _ _)
  have hAWeight := exactWeight_mul hXK hDerivWeight
  obtain ⟨P, hP, hR⟩ := hTransfer p n d (K + e) t₀ F _ _ κ lam s τ hn hF hAWeight
    (by push_cast; linarith) hA hκ hLam hs hτ0_nonneg hτ0_le hτ1_nonneg hτ1_le hτ2_nonneg hτ2_le
  rw [Nat.cast_add] at hP
  have hWeightShrink : (K : ℝ) + ((e : ℝ) - indexWeight p 1 I) ≤ (K : ℝ) + e := by linarith
  refine ⟨P, ?_, submodule_mul_mono le_rfl (fun _ hx => relax_weight_bound (fun _ => le_rfl) hWeightShrink hx) hR⟩
  have hP_deg : P ∈ weightAtMost p (constantDepth 3 n) (PrimeFieldClosure p) 1 (k : ℝ) :=
    relax_weight_bound (fun _ => le_rfl) hk' (Submodule.mem_inf.1 hP).1
  have hP_wt : P ∈ weightAtMost p (constantDepth 3 n) (PrimeFieldClosure p) τ
      (lam * ((1 + s) * ((K : ℝ) + e) - κ * ((t₀ : ℝ) - 1))) :=
    relax_weight_bound (fun _ => le_rfl)
      (mul_le_mul_of_nonneg_left (by nlinarith) hLam) (Submodule.mem_inf.1 hP).2
  have hDerivEmb : embedTwoToThree p n (wittDerivative p (PrimeFieldClosure p) I Q) ∈
      weightAtMost p (constantDepth 3 n) (PrimeFieldClosure p) 1 (k : ℝ) :=
    rename_mem_weightAtMost (φ := Fin.castSucc) (fun _ => rfl)
      (relax_weight_bound (fun _ => le_rfl) (by linarith)
        (exactWeight_implies_upper_bound hDerivWeight))
  have hcases : ∀ (M : Submodule (PrimeFieldClosure p)
        (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 3 n)))
      (u : WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 3 n)),
      (u = liftForm p (constantDepth 3 n) (PrimeFieldClosure p) (X 1) ^ K ∨ u = 1) →
      P ∈ (Submodule.span (PrimeFieldClosure p) {u} ⊔
          relationSpace p (PrimeFieldClosure p) n k (valueRelationWitt p n F) ⊔ M) *
        weightAtMost p (constantDepth 3 n) (PrimeFieldClosure p) 1 (k : ℝ) := by
    intro M u hu
    rcases hu with rfl | rfl
    · have h1 : embedTwoToThree p n
            (liftForm p (constantDepth 2 n) (PrimeFieldClosure p) (X 1) ^ K *
              wittDerivative p (PrimeFieldClosure p) I Q) ∈
          (Submodule.span (PrimeFieldClosure p)
              {liftForm p (constantDepth 3 n) (PrimeFieldClosure p) (X 1) ^ K} ⊔
            relationSpace p (PrimeFieldClosure p) n k (valueRelationWitt p n F) ⊔ M) *
            weightAtMost p (constantDepth 3 n) (PrimeFieldClosure p) 1 (k : ℝ) := by
        rw [map_mul, embedTwoToThree_liftForm_X_one_pow]
        exact submodule_mul_mono (le_sup_left.trans le_sup_left) le_rfl
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) hDerivEmb)
      have h2 : embedTwoToThree p n
            (liftForm p (constantDepth 2 n) (PrimeFieldClosure p) (X 1) ^ K *
              wittDerivative p (PrimeFieldClosure p) I Q) - P ∈
          (Submodule.span (PrimeFieldClosure p)
              {liftForm p (constantDepth 3 n) (PrimeFieldClosure p) (X 1) ^ K} ⊔
            relationSpace p (PrimeFieldClosure p) n k (valueRelationWitt p n F) ⊔ M) *
            weightAtMost p (constantDepth 3 n) (PrimeFieldClosure p) 1 (k : ℝ) :=
        submodule_mul_mono
          ((relationSpace_mono (valueRelationWitt p n F) hk).trans (le_sup_right.trans le_sup_left))
          (fun _ hx => relax_weight_bound (fun _ => le_rfl) (hWeightShrink.trans hk') hx) hR
      have h3 := sub_mem h1 h2
      rwa [sub_sub_cancel] at h3
    · have hOne := Submodule.mul_mem_mul
        (Submodule.mem_span_singleton_self
          (1 : WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 3 n))) hP_deg
      rw [one_mul] at hOne
      exact submodule_mul_mono (le_sup_left.trans le_sup_left) le_rfl hOne
  simp only [nullFiltration]
  refine Submodule.mem_sup_right
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hP_deg, hP_wt⟩, (Submodule.mem_iInf _).2 fun f => ?_⟩)
  refine hcases _ _ ?_
  fin_cases f <;> simp [witnessStageFactor, witnessStageExponent]

end

end EffectiveRothReading
