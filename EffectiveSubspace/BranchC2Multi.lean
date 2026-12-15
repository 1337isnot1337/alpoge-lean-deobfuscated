import EffectiveSubspace.BranchC2MultiHelpers

/-!
# Effective Subspace Branch C2 Multi-Unit Evaluation Reductions

Reading edition of project 11 Branch C2 multi-unit root modules:
- `P.M82449` (lines 16–501): `multiUnit_exactWeightEvalReduction` (`MultiUnitExactWeightEvalReduction`)
- `P.M58293` (lines 15–497): `multiUnit_weightedEvalReduction_of_specs` and
  `multiUnit_weightedEvalReduction` (`MultiUnitWeightedEvalReduction`)
-/

open scoped BigOperators Classical
open MvPolynomial
open RationalAbcReading
open RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates
open RationalAbcReading.Membership
open RationalAbcReading.Preliminary
open RationalAbcReading.WeightedCount.Support
open RationalAbcReading.WeightedPoint

noncomputable section

namespace EffectiveSubspaceReading

open EffectiveSubspaceReading.BranchC2MultiHelpers

/-! ## Exact-Weight Evaluation Reduction (`P.M82449`) -/

section ExactWeightEvalReduction

section HeadFactorExtraction

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K]

-- Project 11 · P.M82449 · lines 16–61
private theorem extract_head_factor (m N G : ℕ) {s γ : ℝ} (hG : (G : ℝ) ≤ s)
    {Q : WittCoordinatePolynomial K fun _ : Fin (N + 1) => m + 1}
    (hQ : Q ∈ headExponentAtLeast p K m N s) (hγ : Q ∈ weightAtMost p _ K 1 γ) :
    ∃ Q' : WittCoordinatePolynomial K fun _ : Fin (N + 1) => m + 1,
      Q = X ⟨(0, 0), Nat.succ_pos m⟩ ^ (p ^ m * G) * Q' ∧ Q' ∈ weightAtMost p _ K 1 (γ - G) := by
  classical
  set v₀ : WittCoordIdx fun _ : Fin (N + 1) => m + 1 := ⟨(0, 0), Nat.succ_pos m⟩
  set s₀ : WittMultiIndex fun _ : Fin (N + 1) => m + 1 := Finsupp.single v₀ (p ^ m * G)
  have hpPowPos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  have hle : ∀ a ∈ Q.support, s₀ ≤ a := by
    intro a ha
    have h1 : s ≤ (a v₀ : ℝ) / (p : ℝ) ^ m := ((mem_restrictSupport_iff K).1 hQ) ha
    intro v
    by_cases hv : v = v₀
    · subst hv
      simp only [s₀, Finsupp.single_eq_same]
      have h2 : ((p ^ m * G : ℕ) : ℝ) ≤ a v₀ := by
        push_cast
        rw [le_div_iff₀ hpPowPos] at h1
        nlinarith
      exact_mod_cast h2
    · simp only [s₀]
      rw [Finsupp.single_apply, ite_eq_right (fun h => hv h.symm)]
      exact Nat.zero_le _
  have hw0 : indexWeight p 1 s₀ = G := by
    simp only [s₀, indexWeight, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul, coordWeight]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    push_cast
    field_simp
    ring
  refine ⟨∑ a ∈ Q.support, monomial (a - s₀) (Q.coeff a), ?_, ?_⟩
  · rw [X_pow_eq_monomial, Finset.mul_sum]
    conv_lhs => rw [Q.as_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [monomial_mul_monomial, one_mul, add_tsub_cancel_of_le (hle a ha)]
  · rw [mem_weightAtMost_iff]
    intro b hb
    obtain ⟨a, ha, hba⟩ : ∃ a ∈ Q.support, b = a - s₀ := by
      have := Finset.mem_of_subset support_sum hb
      simp only [Finset.mem_biUnion] at this
      obtain ⟨a, ha, hb'⟩ := this
      exact ⟨a, ha, Finset.mem_singleton.1 (support_monomial_subset hb')⟩
    have hsum : a = b + s₀ := by rw [hba, tsub_add_cancel_of_le (hle a ha)]
    have := (mem_weightAtMost_iff.1 hγ) a ha
    rw [hsum, indexWeight_add, hw0] at this
    linarith

end HeadFactorExtraction

section SubmoduleMonotonicity

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

-- Project 11 · P.M82449 · lines 67–91
omit [Fact p.Prime] in
private theorem weightAtMost_one_mono {a b : ℝ} (h : a ≤ b) :
    weightAtMost p dep K 1 a ≤ weightAtMost p dep K 1 b :=
  fun _ hQ => mem_weightAtMost_iff.2 fun c hc => (mem_weightAtMost_iff.1 hQ c hc).trans h

private theorem weightAtMost_one_mul_le (a b : ℝ) :
    weightAtMost p dep K 1 a * weightAtMost p dep K 1 b ≤ weightAtMost p dep K 1 (a + b) :=
  Submodule.mul_le.2 fun _ hx _ hy => mul_mem_weightAtMost hx hy

omit [Fact p.Prime] in
private theorem span_sup_ideal_mul_weightAtMost_mono (v : WittCoordinatePolynomial K dep)
    (J : Submodule K (WittCoordinatePolynomial K dep)) {D D' : ℝ} (h : D ≤ D') :
    Submodule.span K {v} * weightAtMost p dep K 1 D ⊔ J * weightAtMost p dep K 1 D ≤
      Submodule.span K {v} * weightAtMost p dep K 1 D' ⊔ J * weightAtMost p dep K 1 D' :=
  sup_le_sup (mul_le_mul' le_rfl (weightAtMost_one_mono p h)) (mul_le_mul' le_rfl (weightAtMost_one_mono p h))

private theorem liftForm_X_mem_weightAtMost_one (m : ℕ) (l : ι) :
    liftForm p (fun _ : ι => m + 1) K (X l) ∈ weightAtMost p _ K 1 1 :=
  weightAtMost_one_mono p (le_of_eq (Pi.one_apply l)) (liftForm_X_mem_weightAtMost m (1 : ι → ℝ) l)

end SubmoduleMonotonicity

section ExactEvalNumerics

-- Project 11 · P.M82449 · lines 94–152
private theorem multiUnitEvalWeightBound_ineq (N q d t : ℕ) :
    (frameMaxExponent N t + 1) * (framePolyDegreeBound N q d t + 1) +
      (frameUnitIndexCard N q t + 1) * frameInitialExponent N q d t *
        (1 + frameUnitIndexCard N q t * frameTotalShiftBound N q t) +
      frameInitialExponent N q d t ≤ multiUnitEvalWeightBound N q d t := by
  unfold multiUnitEvalWeightBound
  have hr : frameMaxExponent N t + 1 ≤ frameInitialExponent N q d t := by
    unfold frameInitialExponent
    nlinarith [Nat.zero_le ((4 * frameWittDepth N q t + 3) * (frameWittDepth N q t + 1) * (frameMaxExponent N t + 1)),
      Nat.zero_le (frameWittDepth N q t)]
  set T := frameInitialExponent N q d t
  set D := framePolyDegreeBound N q d t
  set G := frameTotalShiftBound N q t
  set x := frameUnitIndexCard N q t
  set e := frameScaleExponent N q d t
  set B := T * (e + 1) + D + G + x + 4 with hB
  have hTB : T ≤ B := by nlinarith [Nat.zero_le (T * e)]
  have hxB : x + 1 ≤ B := by omega
  have hgB : G + 1 ≤ B := by omega
  have hDXB : D + x + 3 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have hB3 : B ≤ B ^ 3 := by nlinarith [Nat.one_le_pow 2 B hB1]
  have h1 : (frameMaxExponent N t + 1) * (D + 1) ≤ B ^ 3 * (D + 1) :=
    Nat.mul_le_mul_right _ ((hr.trans hTB).trans hB3)
  have h2 : (x + 1) * T * (1 + x * G) ≤ B ^ 3 * (x + 1) := by
    have e1 : 1 + x * G ≤ (x + 1) * (G + 1) := by nlinarith
    have e2 : T * ((x + 1) * (G + 1)) ≤ B * (B * B) := Nat.mul_le_mul hTB (Nat.mul_le_mul hxB hgB)
    calc (x + 1) * T * (1 + x * G)
        ≤ (x + 1) * (T * ((x + 1) * (G + 1))) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e1)
      _ ≤ (x + 1) * (B * (B * B)) := Nat.mul_le_mul_left _ e2
      _ = B ^ 3 * (x + 1) := by ring
  have h3 : T ≤ B ^ 3 := hTB.trans hB3
  calc (frameMaxExponent N t + 1) * (D + 1) + (x + 1) * T * (1 + x * G) + T
      ≤ B ^ 3 * (D + 1) + B ^ 3 * (x + 1) + B ^ 3 := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    _ = B ^ 3 * (D + x + 3) := by ring
    _ ≤ B ^ 3 * B := Nat.mul_le_mul_left _ hDXB
    _ = B ^ 4 := by ring

private theorem framePolyDegreeBound_le_primeCutoff (N q d t u : ℕ) :
    framePolyDegreeBound N q d t ≤ framePrimeCutoff N q d t u := by
  unfold framePrimeCutoff
  refine le_trans ?_ (Nat.le_self_pow (by norm_num) _)
  omega

private theorem one_le_framePrimeCutoff' (N q d t u : ℕ) : 1 ≤ framePrimeCutoff N q d t u := by
  unfold framePrimeCutoff
  exact Nat.one_le_pow _ _ (by omega)

private theorem frameUnitPower_le_totalShiftBound (N q t : ℕ)
    (g : UnitExponentIndex N q (frameMaxExponent N t)) :
    frameUnitPower N q t g ≤ frameTotalShiftBound N q t := by
  unfold frameUnitPower frameTotalShiftBound
  have h : (∑ i, (g.2 i : ℕ)) ≤ N * frameMaxExponent N t := by
    calc (∑ i, (g.2 i : ℕ)) ≤ ∑ _i : Fin N, frameMaxExponent N t :=
          Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (g.2 i).isLt
      _ = N * frameMaxExponent N t := by simp
  calc frameSeriesShift N q t * ((∑ i, (g.2 i : ℕ)) - 1) - frameOverheadParam N q
      ≤ frameSeriesShift N q t * ((∑ i, (g.2 i : ℕ)) - 1) := Nat.sub_le _ _
    _ ≤ frameSeriesShift N q t * (N * frameMaxExponent N t) :=
        Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) h)
    _ = frameSeriesShift N q t * N * frameMaxExponent N t := by ring

end ExactEvalNumerics

section RelationMem

variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ) (j₁ j₂ : Fin N) (i : Fin d)

-- Project 11 · P.M82449 · lines 160–185
private theorem liftForm_prodScale_sub_mem :
    liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
        (PrimeFieldClosure p) (X (MultiUnitElimVar.prodScale, i)) -
      liftForm p _ (PrimeFieldClosure p) (X (MultiUnitElimVar.powScale, i)) *
        ∏ g : UnitExponentIndex N q (frameMaxExponent N t),
          liftForm p _ (PrimeFieldClosure p) (X (MultiUnitElimVar.unitDenom g, i)) ^ frameUnitPower N q t g ∈
      relationSpace p (PrimeFieldClosure p) (frameWittDepth N q t + 1) (framePrimeCutoff N q d t u)
        (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1)) := by
  have h := multiUnit_liftedRelationsMembership N q d t u p R σ B frameSel M M₀ s j₁ j₂ (.inr (.inr (.inl 1))) i
    (one_le_framePrimeCutoff' N q d t u)
  convert h using 1
  simp [multiUnitSystem, multiUnitElimEquations, map_sub, map_mul, map_prod, map_pow]

private theorem sum_coprimeCoeff_otherProd_sub_mem :
    (∑ g : UnitExponentIndex N q (frameMaxExponent N t),
        liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (MultiUnitElimVar.coprimeCoeff g, i)) *
        ∏ g' ∈ Finset.univ.erase g,
          liftForm p _ (PrimeFieldClosure p) (X (MultiUnitElimVar.unitDenom g', i)) ^ frameUnitPower N q t g') -
      C ((M : PrimeFieldClosure p) ^ frameTotalShiftBound N q t) ∈
      relationSpace p (PrimeFieldClosure p) (frameWittDepth N q t + 1) (framePrimeCutoff N q d t u)
        (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1)) := by
  have h := multiUnit_liftedRelationsMembership N q d t u p R σ B frameSel M M₀ s j₁ j₂
    (.inr (.inr (.inr (.inr 0)))) i (one_le_framePrimeCutoff' N q d t u)
  convert h using 1
  simp [multiUnitSystem, multiUnitElimEquations, multiUnitOtherProdPoly,
    map_sub, map_mul, map_prod, map_pow, map_sum]

end RelationMem

section PhiTransfer

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

-- Project 11 · P.M82449 · lines 190–246
private theorem mul_pow_span_transfer (J : Submodule K (WittCoordinatePolynomial K dep))
    {φ' ψ' V : WittCoordinatePolynomial K dep} {S D : ℝ} (T : ℕ) (hS : 0 ≤ S) (_hD : 0 ≤ D)
    (hφ : φ' ∈ weightAtMost p dep K 1 1) (hψ : ψ' ∈ weightAtMost p dep K 1 1)
    (hV : V ∈ weightAtMost p dep K 1 S) (hrel : φ' - ψ' * V ∈ J) {Z : WittCoordinatePolynomial K dep}
    (hZ : Z ∈ Submodule.span K {V ^ T} * weightAtMost p dep K 1 D ⊔ J * weightAtMost p dep K 1 D) :
    ψ' ^ T * Z ∈ Submodule.span K {φ' ^ T} * weightAtMost p dep K 1 (D + T * (1 + S)) ⊔
      J * weightAtMost p dep K 1 (D + T * (1 + S)) := by
  have hTS : (0 : ℝ) ≤ T * (1 + S) := by positivity
  have hψT : ψ' ^ T ∈ weightAtMost p dep K 1 T := by simpa using pow_mem_weightAtMost hψ T
  have hGeomSum :
      (∑ j ∈ Finset.range T, φ' ^ j * (ψ' * V) ^ (T - 1 - j)) ∈ weightAtMost p dep K 1 (T * (1 + S)) := by
    refine Submodule.sum_mem _ fun j hj => ?_
    have hj' : j < T := Finset.mem_range.1 hj
    have h1 := mul_mem_weightAtMost (pow_mem_weightAtMost hφ j) (pow_mem_weightAtMost (mul_mem_weightAtMost hψ hV) (T - 1 - j))
    refine weightAtMost_one_mono p ?_ h1
    have hle : (j : ℝ) + ((T - 1 - j : ℕ) : ℝ) ≤ T := by
      have : j + (T - 1 - j) ≤ T := by omega
      exact_mod_cast this
    have hj0 : (0 : ℝ) ≤ ((T - 1 - j : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hdiff : φ' ^ T - (ψ' * V) ^ T ∈ J * weightAtMost p dep K 1 (T * (1 + S)) := by
    rw [(geom_sum₂_mul φ' (ψ' * V) T).symm.trans (mul_comm _ _)]
    exact Submodule.mul_mem_mul hrel hGeomSum
  have hspan : Submodule.span K {(ψ' * V) ^ T} ≤
      Submodule.span K {φ' ^ T} ⊔ J * weightAtMost p dep K 1 (T * (1 + S)) := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    have e : (ψ' * V) ^ T = φ' ^ T - (φ' ^ T - (ψ' * V) ^ T) := by ring
    rw [SetLike.mem_coe, e]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right hdiff)
  have hle :
      Submodule.span K {ψ' ^ T} *
          (Submodule.span K {V ^ T} * weightAtMost p dep K 1 D ⊔ J * weightAtMost p dep K 1 D) ≤
        Submodule.span K {φ' ^ T} * weightAtMost p dep K 1 (D + T * (1 + S)) ⊔
          J * weightAtMost p dep K 1 (D + T * (1 + S)) := by
    rw [Submodule.mul_sup, ← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton, ← mul_pow]
    refine sup_le ?_ ?_
    · calc Submodule.span K {(ψ' * V) ^ T} * weightAtMost p dep K 1 D
          ≤ (Submodule.span K {φ' ^ T} ⊔ J * weightAtMost p dep K 1 (T * (1 + S))) * weightAtMost p dep K 1 D :=
            mul_le_mul' hspan le_rfl
        _ = Submodule.span K {φ' ^ T} * weightAtMost p dep K 1 D ⊔
              J * (weightAtMost p dep K 1 (T * (1 + S)) * weightAtMost p dep K 1 D) := by
            rw [Submodule.sup_mul, mul_assoc]
        _ ≤ _ := by
            refine sup_le_sup (mul_le_mul' le_rfl (weightAtMost_one_mono p (by linarith)))
              (mul_le_mul' le_rfl ?_)
            exact (weightAtMost_one_mul_le p _ _).trans (weightAtMost_one_mono p (by linarith))
    · calc Submodule.span K {ψ' ^ T} * (J * weightAtMost p dep K 1 D)
          = J * (Submodule.span K {ψ' ^ T} * weightAtMost p dep K 1 D) := by
            rw [← mul_assoc, mul_comm (Submodule.span K {ψ' ^ T}) J, mul_assoc]
        _ ≤ J * weightAtMost p dep K 1 (T + D) := by
            refine mul_le_mul' le_rfl ((mul_le_mul' ?_ le_rfl).trans (weightAtMost_one_mul_le p _ _))
            rw [Submodule.span_le, Set.singleton_subset_iff]
            exact hψT
        _ ≤ _ := le_sup_of_le_right (mul_le_mul' le_rfl (weightAtMost_one_mono p (by nlinarith)))
  exact hle (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) hZ)

end PhiTransfer

section PerIndexEval

variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ) (j₁ j₂ : Fin N)

-- Project 11 · P.M82449 · lines 254–420
private theorem evalWitt_unitTargetEval_eq (i : Fin d) (g : UnitExponentIndex N q (frameMaxExponent N t))
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    (Q : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => frameWittDepth N q t + 1) :
    evalWitt (PrimeFieldClosure p) _ (unitTargetEval p N q d t σ B M i g a) Q =
      evalWitt (PrimeFieldClosure p) _ (homogenizedUnitTarget p N q d t M i g a)
        (evalWitt (PrimeFieldClosure p) _
          (monomialShiftFamily p (PrimeFieldClosure p) (frameWittDepth N q t) N fun k => (g.2 k : ℕ))
          (evalWitt (PrimeFieldClosure p) _
            (wittMatrixFamily p (PrimeFieldClosure p) (frameWittDepth N q t) N (inverseMappedMatrix p N q d σ B i g.1))
            Q)) := by
  rw [unitTargetEval]
  simp only [AlgHom.toRingHom_eq_coe]
  rw [← map_evalWitt, ← map_evalWitt]

private theorem unitDenom_head_eq (i : Fin d) (g : UnitExponentIndex N q (frameMaxExponent N t))
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p)) :
    evalWitt (PrimeFieldClosure p) (fun _ : Fin (N + 1) => frameWittDepth N q t + 1)
        (homogenizedUnitTarget p N q d t M i g a) (X ⟨(0, 0), Nat.succ_pos (frameWittDepth N q t)⟩) =
      X (⟨((MultiUnitElimVar.unitDenom g, i), 0), Nat.succ_pos (frameWittDepth N q t)⟩ :
        WittCoordIdx fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1) := by
  refine (evalWitt_X (K := PrimeFieldClosure p) (dep := fun _ : Fin (N + 1) => frameWittDepth N q t + 1) _ _).trans ?_
  simp [homogenizedUnitTarget, wittVariables]
  rfl

private theorem prod_liftForm_unitDenom_pow_mem (i : Fin d)
    (s' : Finset (UnitExponentIndex N q (frameMaxExponent N t))) :
    (∏ g ∈ s',
        liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (MultiUnitElimVar.unitDenom g, i)) ^ frameUnitPower N q t g) ∈
      weightAtMost p _ (PrimeFieldClosure p) 1 (∑ g ∈ s', (frameUnitPower N q t g : ℝ)) := by
  classical
  induction s' using Finset.induction_on with
  | empty =>
    simpa using pow_mem_weightAtMost
      (liftForm_X_mem_weightAtMost_one p (K := PrimeFieldClosure p)
        (ι := MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d)
        (frameWittDepth N q t) (MultiUnitElimVar.powScale, i)) 0
  | insert g s' hg ih =>
    rw [Finset.prod_insert hg, Finset.sum_insert hg]
    have h := pow_mem_weightAtMost
      (liftForm_X_mem_weightAtMost_one p (K := PrimeFieldClosure p)
        (ι := MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d)
        (frameWittDepth N q t) (MultiUnitElimVar.unitDenom g, i))
      (frameUnitPower N q t g)
    rw [mul_one] at h
    exact mul_mem_weightAtMost h ih

private theorem evalWitt_rowComb_mem_unitDenom_span (hD : MonomialShiftDerivativeSpec)
    (hM : ¬ (p : ℤ) ∣ M) (hDet : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0)
    (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    (P : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => frameWittDepth N q t + 1)
    (γ : ℝ) (hP : P ∈ exactWeight p _ _ 1 γ) (hγ0 : 0 ≤ γ) (hγ : γ ≤ framePrimeCutoff N q d t u)
    (hHead : ∀ f (e : Fin N → ℕ), e ≠ 0 → (∀ j, e j ≤ frameMaxExponent N t) →
      evalWitt (PrimeFieldClosure p) _ (monomialShiftFamily p (PrimeFieldClosure p) (frameWittDepth N q t) N e)
          (evalWitt (PrimeFieldClosure p) _
            (wittMatrixFamily p (PrimeFieldClosure p) (frameWittDepth N q t) N (inverseMappedMatrix p N q d σ B i f))
            P) ∈
        headExponentAtLeast p (PrimeFieldClosure p) (frameWittDepth N q t) N
          ((frameSeriesShift N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - frameOverheadParam N q) *
              frameInitialExponent N q d t +
            (frameWittDepth N q t + 1) * (frameMaxExponent N t + 1)))
    (g : UnitExponentIndex N q (frameMaxExponent N t)) :
    evalWitt (PrimeFieldClosure p) _ (multiUnitRowCombination p N q d t (frameWittDepth N q t + 1) i a) P ∈
      Submodule.span (PrimeFieldClosure p)
          {liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
              (PrimeFieldClosure p) (X (MultiUnitElimVar.unitDenom g, i)) ^
            (frameUnitPower N q t g * frameInitialExponent N q d t)} *
          weightAtMost p _ _ 1 ((frameMaxExponent N t + 1) * (γ + 1)) ⊔
        relationSpace p (PrimeFieldClosure p) (frameWittDepth N q t + 1) (framePrimeCutoff N q d t u)
          (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1)) *
          weightAtMost p _ _ 1 ((frameMaxExponent N t + 1) * (γ + 1)) := by
  classical
  have : CharP (PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeFieldClosure p)).injective p
  have hr0 : (0 : ℝ) ≤ (frameMaxExponent N t : ℝ) + 1 := by positivity
  have hP' : P ∈ weightAtMost p _ (PrimeFieldClosure p) 1 γ :=
    mem_weightAtMost_iff.2 fun b hb => (mem_exactWeight_iff.1 hP b hb).le
  have hPx :
      evalWitt (PrimeFieldClosure p) _ (multiUnitRowCombination p N q d t (frameWittDepth N q t + 1) i a) P ∈
        weightAtMost p _ (PrimeFieldClosure p) 1 γ := by
    have h := evalWitt_mem_weightAtMost_of_scaled (fun _ : Fin N => frameWittDepth N q t + 1)
      (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
      (multiUnitRowCombination p N q d t (frameWittDepth N q t + 1) i a) zero_le_one
      (fun j l hl => by simpa using multiUnitRowCombination_coeff_mem_weightAtMost p N q d t i a j hl) hP'
    simpa using h
  by_cases hG : frameUnitPower N q t g = 0
  · rw [hG, zero_mul, pow_zero]
    refine Submodule.mem_sup_left ?_
    rw [← one_mul (evalWitt (PrimeFieldClosure p) _ (multiUnitRowCombination p N q d t (frameWittDepth N q t + 1) i a) P)]
    exact Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) (weightAtMost_one_mono p (by nlinarith) hPx)
  set e : Fin N → ℕ := fun k => (g.2 k : ℕ) with heDef
  have heBound : ∀ k, e k ≤ frameMaxExponent N t := fun k => Nat.lt_succ_iff.1 (g.2 k).isLt
  have hPowerDef : frameUnitPower N q t g = frameSeriesShift N q t * ((∑ k, e k) - 1) - frameOverheadParam N q := rfl
  have hsum : 1 ≤ ∑ k, e k := by
    by_contra h
    push Not at h
    apply hG
    rw [hPowerDef, Nat.lt_one_iff.1 h]
    simp
  have he0 : e ≠ 0 := by
    intro h
    rw [h] at hsum
    simp at hsum
  have hSubLe : frameOverheadParam N q ≤ frameSeriesShift N q t * ((∑ k, e k) - 1) := by
    by_contra h
    push Not at h
    exact hG (by rw [hPowerDef]; omega)
  have hPowerCast : ((frameUnitPower N q t g * frameInitialExponent N q d t : ℕ) : ℝ) =
      (frameSeriesShift N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - frameOverheadParam N q) * frameInitialExponent N q d t := by
    rw [hPowerDef, Nat.cast_mul, Nat.cast_sub hSubLe, Nat.cast_mul, Nat.cast_sub hsum]
    push_cast
    ring
  have hx :
      evalWitt (PrimeFieldClosure p) _ (multiUnitRowCombination p N q d t (frameWittDepth N q t + 1) i a) P =
      evalWitt (PrimeFieldClosure p) _
        (unitTargetEval p N q d t σ B M i g a +
          unitRelationError p N q d t σ B frameSel M M₀ s j₁ j₂ i g a) P :=
    DFunLike.congr_fun
      (evalWitt_congr fun j => truncate_multiUnitRowCombination_eq p N q d t σ B frameSel M M₀ s j₁ j₂ hM hDet i g a j) P
  have hsplit := evalWitt_add_sub_lowOrder_mem_relationSpace_mul (k := framePrimeCutoff N q d t u) P hP hγ hr0
    (unitTargetEval p N q d t σ B M i g a) (unitRelationError p N q d t σ B frameSel M M₀ s j₁ j₂ i g a)
    (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1))
    (unitRelationErrorPoly p N q d t σ B M i g a)
    (fun j l hl => unitTargetEval_coeff_mem_weightAtMost p N q d t σ B M i g a j hl)
    (fun j l hl => unitRelationErrorPoly_coeff_mem_exactWeight p N q d t σ B M i g a j hl)
    (fun j => rfl)
  rw [hx, ← sub_add_cancel
    (evalWitt (PrimeFieldClosure p) _
      (unitTargetEval p N q d t σ B M i g a + unitRelationError p N q d t σ B frameSel M M₀ s j₁ j₂ i g a) P)
    (∑ I ∈ (expandAtSum p _ (PrimeFieldClosure p) P).support with indexWeight p 1 I < 1,
      evalWitt (PrimeFieldClosure p) _ (unitTargetEval p N q d t σ B M i g a) (wittDerivative p (PrimeFieldClosure p) I P) *
        evalWitt (PrimeFieldClosure p) _ (unitRelationError p N q d t σ B frameSel M M₀ s j₁ j₂ i g a) (monomial I 1))]
  refine Submodule.add_mem _ (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left ?_)
  · exact mul_le_mul' le_rfl (weightAtMost_one_mono p (by nlinarith)) hsplit
  refine Submodule.sum_mem _ fun I hI => ?_
  have hI1 : indexWeight p 1 I < 1 := (Finset.mem_filter.1 hI).2
  have hI0 : 0 ≤ indexWeight p 1 I := indexWeight_nonneg (fun _ => zero_le_one) I
  have hDerivHead := hD p (PrimeFieldClosure p) N (frameMaxExponent N t) (frameWittDepth N q t) 1
    (inverseMappedMatrix p N q d σ B i g.1) e P _
    (inverseMappedMatrix_det_coeff_zero_ne_zero p N q d σ B hDet i g.1) heBound (hHead g.1 e he0 heBound) I
    (by exact_mod_cast hI1.le)
  have hHeadBound :
      evalWitt (PrimeFieldClosure p) _
          (monomialShiftFamily p (PrimeFieldClosure p) (frameWittDepth N q t) N e)
          (evalWitt (PrimeFieldClosure p) _
            (wittMatrixFamily p (PrimeFieldClosure p) (frameWittDepth N q t) N (inverseMappedMatrix p N q d σ B i g.1))
            (wittDerivative p (PrimeFieldClosure p) I P)) ∈
        headExponentAtLeast p (PrimeFieldClosure p) (frameWittDepth N q t) N
          ((frameUnitPower N q t g * frameInitialExponent N q d t : ℕ) : ℝ) := by
    rw [hPowerCast]
    convert hDerivHead using 2
    push_cast
    ring
  have hDerivWeight := evalWitt_monomialShift_wittMatrix_mem_weightAtMost p N t (frameWittDepth N q t) e heBound
    (inverseMappedMatrix p N q d σ B i g.1)
    (mem_weightAtMost_iff.2 fun b hb => (mem_exactWeight_iff.1 (derivative_exactWeight I hP) b hb).le)
  obtain ⟨Q', hQ', hQ'Weight⟩ := extract_head_factor p (frameWittDepth N q t) N
    (frameUnitPower N q t g * frameInitialExponent N q d t) le_rfl hHeadBound hDerivWeight
  have hbase :
      evalWitt (PrimeFieldClosure p) _ (unitTargetEval p N q d t σ B M i g a)
          (wittDerivative p (PrimeFieldClosure p) I P) =
        liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
            (PrimeFieldClosure p) (X (MultiUnitElimVar.unitDenom g, i)) ^
            (frameUnitPower N q t g * frameInitialExponent N q d t) *
          evalWitt (PrimeFieldClosure p) _ (homogenizedUnitTarget p N q d t M i g a) Q' := by
    rw [evalWitt_unitTargetEval_eq, hQ', map_mul, map_pow, unitDenom_head_eq, liftForm_X_eq_head_pow]
    exact congrArg (· * evalWitt (PrimeFieldClosure p) _ (homogenizedUnitTarget p N q d t M i g a) Q')
      (pow_mul _ _ _)
  have hQ'Eval :
      evalWitt (PrimeFieldClosure p) _ (homogenizedUnitTarget p N q d t M i g a) Q' ∈
        weightAtMost p _ (PrimeFieldClosure p) 1 ((frameMaxExponent N t + 1) * γ) := by
    have h := evalWitt_mem_weightAtMost_of_scaled (fun _ : Fin (N + 1) => frameWittDepth N q t + 1)
      (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
      (homogenizedUnitTarget p N q d t M i g a) zero_le_one
      (fun k l hl => by simpa using homogenizedUnitTarget_coeff_mem_weightAtMost p N q d t M i g a k hl) hQ'Weight
    refine weightAtMost_one_mono p ?_ h
    have : (0 : ℝ) ≤ ((frameUnitPower N q t g * frameInitialExponent N q d t : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hErrEval :
      evalWitt (PrimeFieldClosure p) _ (unitRelationError p N q d t σ B frameSel M M₀ s j₁ j₂ i g a) (monomial I 1) ∈
        weightAtMost p _ (PrimeFieldClosure p) 1 (frameMaxExponent N t + 1) := by
    have hMon : (monomial I (1 : PrimeFieldClosure p)) ∈
        weightAtMost p (fun _ : Fin N => frameWittDepth N q t + 1) (PrimeFieldClosure p) 1 (indexWeight p 1 I) :=
      mem_weightAtMost_iff.2 fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    have h := evalWitt_mem_weightAtMost_of_scaled (fun _ : Fin N => frameWittDepth N q t + 1)
      (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
      (unitRelationError p N q d t σ B frameSel M M₀ s j₁ j₂ i g a) hr0
      (fun j l hl => unitRelationError_coeff_mem_weightAtMost p N q d t σ B frameSel M M₀ s j₁ j₂ i g a j hl) hMon
    exact weightAtMost_one_mono p (by nlinarith) h
  rw [hbase, mul_assoc]
  refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
  exact weightAtMost_one_mono p (by nlinarith) (mul_mem_weightAtMost hQ'Eval hErrEval)

end PerIndexEval

-- Project 11 · P.M82449 · lines 425–501
theorem multiUnit_exactWeightEvalReduction : MultiUnitExactWeightEvalReduction := by
  intro hD N q d t u hN hd p _ hkp R _ σ B frameSel M M₀ s j₁ j₂ hM hDet i a P γ hP hγ hHead
  classical
  have : CharP (PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeFieldClosure p)).injective p
  by_cases hP0 : P = 0
  · rw [hP0, multiUnitScaledEval, map_zero, mul_zero]
    exact zero_mem _
  have hγ0 : 0 ≤ γ := by
    obtain ⟨b, hb⟩ := MvPolynomial.ne_zero_iff.1 hP0
    rw [← mem_exactWeight_iff.1 hP b (mem_support_iff.2 hb)]
    exact indexWeight_nonneg (fun _ => zero_le_one) b
  have hγCutoff : γ ≤ framePrimeCutoff N q d t u := hγ.trans (by exact_mod_cast framePolyDegreeBound_le_primeCutoff N q d t u)
  have hr0 : (0 : ℝ) ≤ (frameMaxExponent N t : ℝ) := Nat.cast_nonneg _
  set J := relationSpace p (PrimeFieldClosure p) (frameWittDepth N q t + 1) (framePrimeCutoff N q d t u)
    (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1)) with hJ
  set D : ℝ := ((frameMaxExponent N t : ℝ) + 1) * (γ + 1) with hDDef
  have hPx : evalWitt (PrimeFieldClosure p) _ (multiUnitRowCombination p N q d t (frameWittDepth N q t + 1) i a) P ∈
      weightAtMost p _ (PrimeFieldClosure p) 1 D := by
    have hP' : P ∈ weightAtMost p _ (PrimeFieldClosure p) 1 γ :=
      mem_weightAtMost_iff.2 fun b hb => (mem_exactWeight_iff.1 hP b hb).le
    have h := evalWitt_mem_weightAtMost_of_scaled (fun _ : Fin N => frameWittDepth N q t + 1)
      (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
      (multiUnitRowCombination p N q d t (frameWittDepth N q t + 1) i a) zero_le_one
      (fun j l hl => by simpa using multiUnitRowCombination_coeff_mem_weightAtMost p N q d t i a j hl) hP'
    refine weightAtMost_one_mono p ?_ h
    nlinarith
  have hc : ((M : PrimeFieldClosure p) ^ frameTotalShiftBound N q t) ≠ 0 :=
    pow_ne_zero _ fun h => hM ((CharP.intCast_eq_zero_iff (PrimeFieldClosure p) p M).1 h)
  have h4 := mem_span_prod_pow_const_of_mem_each p J
    (fun g => liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
      (PrimeFieldClosure p) (X (MultiUnitElimVar.unitDenom g, i)))
    (fun g => liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
      (PrimeFieldClosure p) (X (MultiUnitElimVar.coprimeCoeff g, i)))
    (frameUnitPower N q t) (frameInitialExponent N q d t) _ hc
    (fun g => liftForm_X_mem_weightAtMost_one p _ _) (fun g => liftForm_X_mem_weightAtMost_one p _ _)
    (sum_coprimeCoeff_otherProd_sub_mem p N q d t u σ B frameSel M M₀ s j₁ j₂ i) hPx
    (fun g => evalWitt_rowComb_mem_unitDenom_span p N q d t u σ B frameSel M M₀ s j₁ j₂ hD hM hDet i a P γ hP hγ0
      hγCutoff hHead g)
  rw [Nat.cast_sum] at h4
  have hS0 : (0 : ℝ) ≤ ∑ g : UnitExponentIndex N q (frameMaxExponent N t), (frameUnitPower N q t g : ℝ) :=
    Finset.sum_nonneg fun g _ => Nat.cast_nonneg _
  have hDTotal0 : (0 : ℝ) ≤ D + Fintype.card (UnitExponentIndex N q (frameMaxExponent N t)) *
      frameInitialExponent N q d t * (1 + ∑ g : UnitExponentIndex N q (frameMaxExponent N t), (frameUnitPower N q t g : ℝ)) := by
    have hD0 : 0 ≤ D := mul_nonneg (by linarith) (by linarith)
    exact add_nonneg hD0 (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith))
  have h5 := mul_pow_span_transfer p J (frameInitialExponent N q d t) hS0 hDTotal0
    (liftForm_X_mem_weightAtMost_one p _ _) (liftForm_X_mem_weightAtMost_one p _ _)
    (prod_liftForm_unitDenom_pow_mem p N q d t i Finset.univ)
    (liftForm_prodScale_sub_mem p N q d t u σ B frameSel M M₀ s j₁ j₂ i) h4
  rw [Submodule.sup_mul]
  refine span_sup_ideal_mul_weightAtMost_mono p _ _ ?_ h5
  have hcard : (Fintype.card (UnitExponentIndex N q (frameMaxExponent N t)) : ℝ) = frameUnitIndexCard N q t := by
    simp [UnitExponentIndex, frameUnitIndexCard, Fintype.card_prod, Fintype.card_fin]
  have hSumLe : ∑ g : UnitExponentIndex N q (frameMaxExponent N t), (frameUnitPower N q t g : ℝ) ≤
      frameUnitIndexCard N q t * frameTotalShiftBound N q t := by
    calc ∑ g : UnitExponentIndex N q (frameMaxExponent N t), (frameUnitPower N q t g : ℝ)
        ≤ ∑ _g : UnitExponentIndex N q (frameMaxExponent N t), (frameTotalShiftBound N q t : ℝ) :=
          Finset.sum_le_sum fun g _ => by exact_mod_cast frameUnitPower_le_totalShiftBound N q t g
      _ = frameUnitIndexCard N q t * frameTotalShiftBound N q t := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
  have hBound : (((frameMaxExponent N t + 1) * (framePolyDegreeBound N q d t + 1) +
      (frameUnitIndexCard N q t + 1) * frameInitialExponent N q d t *
        (1 + frameUnitIndexCard N q t * frameTotalShiftBound N q t) + frameInitialExponent N q d t : ℕ) : ℝ) ≤
      multiUnitEvalWeightBound N q d t := by
    exact_mod_cast multiUnitEvalWeightBound_ineq N q d t
  push_cast at hBound
  rw [hcard, hDDef]
  have hT : (0 : ℝ) ≤ frameInitialExponent N q d t := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ frameUnitIndexCard N q t := Nat.cast_nonneg _
  have h1 : ((frameMaxExponent N t : ℝ) + 1) * (γ + 1) ≤
      ((frameMaxExponent N t : ℝ) + 1) * (framePolyDegreeBound N q d t + 1) := by
    have : γ ≤ framePolyDegreeBound N q d t := hγ
    nlinarith
  have h2 : (frameUnitIndexCard N q t : ℝ) * frameInitialExponent N q d t *
      (1 + ∑ g : UnitExponentIndex N q (frameMaxExponent N t), (frameUnitPower N q t g : ℝ)) ≤
      frameUnitIndexCard N q t * frameInitialExponent N q d t *
        (1 + frameUnitIndexCard N q t * frameTotalShiftBound N q t) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hn hT)
  have h3 : (frameInitialExponent N q d t : ℝ) *
      (1 + ∑ g : UnitExponentIndex N q (frameMaxExponent N t), (frameUnitPower N q t g : ℝ)) ≤
      frameInitialExponent N q d t * (1 + frameUnitIndexCard N q t * frameTotalShiftBound N q t) :=
    mul_le_mul_of_nonneg_left (by linarith) hT
  nlinarith

end ExactWeightEvalReduction

/-! ## Weighted Evaluation Reduction (`P.M58293`) -/

section WeightedEvalReduction

variable {p : ℕ} [Fact p.Prime]

section WeightedHelpers

variable (N q d t u : ℕ) {R : Type} [CommRing R]

-- Project 11 · P.M58293 · lines 15–261
private theorem evalWitt_rowComb_mem_weightAtMost (hL : LinearCombinationWeightSpec) (i : Fin d)
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    {P : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => frameWittDepth N q t + 1} {γ : ℝ}
    (hP : P ∈ weightAtMost p _ (PrimeFieldClosure p) 1 γ) :
    evalWitt (PrimeFieldClosure p) (fun _ : Fin N => frameWittDepth N q t + 1)
        (multiUnitRowCombination p N q d t (frameWittDepth N q t + 1) i a) P ∈
      weightAtMost p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
        (PrimeFieldClosure p) 1 γ := by
  have h := evalWitt_mem_weightAtMost_of_weights (1 : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d → ℝ)
    (1 : Fin N → ℝ) (multiUnitRowCombination p N q d t (frameWittDepth N q t + 1) i a)
    (fun l j hj => mem_weightAtMost_iff.2 fun a' ha' => by
      obtain ⟨_, hd⟩ := hL p (PrimeFieldClosure p) _ (frameWittDepth N q t + 1) (Fin (N - 1)) a
        (fun b => (MultiUnitElimVar.y b l, i)) j hj a' ha'
      rw [hd, Pi.one_apply, one_mul]) hP
  exact h

private theorem fin_cases_one_eq_one {N : ℕ} : (Fin.cases 1 (fun _ => 1) : Fin (N + 1) → ℝ) = 1 := by
  funext l
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩ <;> simp

private theorem scaledRowTerm_approx_mem (hL : LinearCombinationWeightSpec) (hS : HomogenizedSlotDegreeSpec)
    (hF : InverseSubstitutionSpec)
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ) (j₁ j₂ : Fin N) (i ρ₀ : Fin d) (cn : Fin d → ℕ) (W : ℕ)
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    (P : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => frameWittDepth N q t + 1) (γ : ℝ)
    (hDet : (σ i (B (frameSel ρ₀)).det).coeff 0 ≠ 0) (hP : P ∈ exactWeight p _ (PrimeFieldClosure p) 1 γ)
    (_hγ0 : 0 ≤ γ) (hγ : γ ≤ framePolyDegreeBound N q d t)
    (hW : (W : ℝ) = γ * (p : ℝ) ^ frameWittDepth N q t)
    (hWs : ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] (z : WittFamily p (Fin N) S) (x : S),
      evalWitt (PrimeFieldClosure p) (fun _ : Fin N => frameWittDepth N q t + 1)
          (fun j => WittVector.teichmuller p x * z j) P =
        x ^ W * evalWitt (PrimeFieldClosure p) (fun _ : Fin N => frameWittDepth N q t + 1) z P)
    (hcn : (frameWittDepth N q t + 1) * framePolyDegreeBound N q d t + frameInitialExponent N q d t ≤ cn ρ₀)
    (hsum : ∑ ρ, cn ρ = frameScaleExponent N q d t * frameInitialExponent N q d t) :
    (∏ ρ, liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (MultiUnitElimVar.scale ρ, i)) ^ cn ρ) *
        liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (MultiUnitElimVar.baseScale, i)) ^ frameInitialExponent N q d t *
        evalWitt (PrimeFieldClosure p) (fun _ : Fin N => frameWittDepth N q t + 1)
          (multiUnitRowCombination p N q d t (frameWittDepth N q t + 1) i a) P -
      scaledRowTerm p N q d t σ B frameSel M M₀ s j₁ j₂ i ρ₀ cn W a P ∈
      relationSpace p (PrimeFieldClosure p) (frameWittDepth N q t + 1) (framePrimeCutoff N q d t u)
          (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1)) *
        weightAtMost p _ (PrimeFieldClosure p) 1 (multiUnitEvalWeightBound N q d t) := by
  classical
  have hTle : frameInitialExponent N q d t ≤ cn ρ₀ := by omega
  have hWle : (frameWittDepth N q t + 1) * W ≤
      p ^ frameWittDepth N q t * (cn ρ₀ - frameInitialExponent N q d t) := by
    have h1 : (W : ℝ) ≤ framePolyDegreeBound N q d t * (p : ℝ) ^ frameWittDepth N q t := by
      rw [hW]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
    have h2 : W ≤ framePolyDegreeBound N q d t * p ^ frameWittDepth N q t := by exact_mod_cast h1
    have h3 : (frameWittDepth N q t + 1) * framePolyDegreeBound N q d t ≤ cn ρ₀ - frameInitialExponent N q d t := by omega
    calc (frameWittDepth N q t + 1) * W
        ≤ (frameWittDepth N q t + 1) * (framePolyDegreeBound N q d t * p ^ frameWittDepth N q t) :=
          Nat.mul_le_mul_left _ h2
      _ = p ^ frameWittDepth N q t * ((frameWittDepth N q t + 1) * framePolyDegreeBound N q d t) := by ring
      _ ≤ p ^ frameWittDepth N q t * (cn ρ₀ - frameInitialExponent N q d t) := Nat.mul_le_mul_left _ h3
  have hLiftScale :
      liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (MultiUnitElimVar.scale ρ₀, i)) =
        X (multiUnitHeadIdx N q d t (MultiUnitElimVar.scale ρ₀, i)) ^ p ^ frameWittDepth N q t :=
    liftForm_X_eq_head_pow _ _
  have hSplitExp :
      p ^ frameWittDepth N q t * cn ρ₀ =
        (p ^ frameWittDepth N q t * (cn ρ₀ - frameInitialExponent N q d t) - (frameWittDepth N q t + 1) * W) +
          (frameWittDepth N q t + 1) * W + p ^ frameWittDepth N q t * frameInitialExponent N q d t := by
    rw [Nat.sub_add_cancel hWle, ← Nat.mul_add, Nat.sub_add_cancel hTle]
  have hsplit :
      (∏ ρ, liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
            (PrimeFieldClosure p) (X (MultiUnitElimVar.scale ρ, i)) ^ cn ρ) *
          liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
            (PrimeFieldClosure p) (X (MultiUnitElimVar.baseScale, i)) ^ frameInitialExponent N q d t *
          evalWitt (PrimeFieldClosure p) (fun _ : Fin N => frameWittDepth N q t + 1)
            (multiUnitRowCombination p N q d t (frameWittDepth N q t + 1) i a) P =
        ((∏ ρ ∈ Finset.univ.erase ρ₀,
            liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
              (PrimeFieldClosure p) (X (MultiUnitElimVar.scale ρ, i)) ^ cn ρ) *
          X (multiUnitHeadIdx N q d t (MultiUnitElimVar.scale ρ₀, i)) ^
            (p ^ frameWittDepth N q t * (cn ρ₀ - frameInitialExponent N q d t) - (frameWittDepth N q t + 1) * W)) *
        ((liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
              (PrimeFieldClosure p) (X (MultiUnitElimVar.scale ρ₀, i)) *
            liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
              (PrimeFieldClosure p) (X (MultiUnitElimVar.baseScale, i))) ^ frameInitialExponent N q d t *
          (X (multiUnitHeadIdx N q d t (MultiUnitElimVar.scale ρ₀, i)) ^ ((frameWittDepth N q t + 1) * W) *
            evalWitt (PrimeFieldClosure p) (fun _ : Fin N => frameWittDepth N q t + 1)
              (multiUnitRowCombination p N q d t (frameWittDepth N q t + 1) i a) P)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ρ₀), mul_pow, hLiftScale, ← pow_mul, ← pow_mul,
      hSplitExp, pow_add, pow_add]
    ring
  have hchain := homogenizedInvEval_eq_add_scaledRowRelError N q d t hF σ B frameSel M M₀ s j₁ j₂ i ρ₀
    hDet a P W hWs
  have hInvHomWeight := evalWitt_homogenizedWittFamily_mem_exactWeight hS
    (evalWitt_wittMatrixFamily_mem_exactWeight hL (inverseMappedMatrix p N q d σ B i (frameSel ρ₀)) hP)
  have hγCutoff : ((frameWittDepth N q t : ℝ) + 1) * γ ≤ framePrimeCutoff N q d t u := by
    have h1 : (((frameWittDepth N q t + 1) * framePolyDegreeBound N q d t : ℕ) : ℝ) ≤
        framePrimeCutoff N q d t u := by
      exact_mod_cast frameWittDepth_succ_mul_polyDegreeBound_le_primeCutoff N q d t u
    push_cast at h1
    nlinarith
  have hRowFamCoeff : ∀ j, ∀ l < frameWittDepth N q t + 1,
      (scaledRowFamily p N q d t i ρ₀ a j).coeff l ∈
        weightAtMost p _ (PrimeFieldClosure p) 1 (1 * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (frameWittDepth N q t + 1))) := by
    intro j l hl
    have h := scaledRowFamily_coeff_mem_weightAtMost N q d t hL i ρ₀ a 1 1 (fun _ => 1) rfl (fun _ _ => rfl) j l hl
    rwa [fin_cases_one_eq_one] at h
  have hE : ∀ j, ∀ l < frameWittDepth N q t + 1,
      (scaledRowEqError p N q d t i ρ₀ a j).coeff l ∈
        exactWeight p _ (PrimeFieldClosure p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (frameWittDepth N q t + 1)) := by
    intro j l hl
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · simp only [scaledRowEqError, Fin.cases_zero, WittVector.zero_coeff]
      exact Submodule.zero_mem _
    · simp only [scaledRowEqError, Fin.cases_succ]
      exact mem_exactWeight_iff.2 fun a' ha' =>
        (hL p (PrimeFieldClosure p) _ (frameWittDepth N q t + 1) (Fin (N - 1)) (fun b => -a b)
          (fun b => ((.inl (ρ₀, k, b) : MultiUnitElimEqIdx N q d (frameMaxExponent N t)), i)) l hl a' ha').2
  have hTaylor := evalWitt_add_sub_lowOrder_mem_relationSpace_mul
    (homogenizedInvEval p N q d t σ B i (frameSel ρ₀) P) hInvHomWeight hγCutoff zero_le_one
    (scaledRowFamily p N q d t i ρ₀ a) (scaledRowRelError p N q d t σ B frameSel M M₀ s j₁ j₂ i ρ₀ a)
    (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1))
    (scaledRowEqError p N q d t i ρ₀ a) hRowFamCoeff hE (fun _ => rfl)
  have hDecomp :
      (∏ ρ, liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
            (PrimeFieldClosure p) (X (MultiUnitElimVar.scale ρ, i)) ^ cn ρ) *
          liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
            (PrimeFieldClosure p) (X (MultiUnitElimVar.baseScale, i)) ^ frameInitialExponent N q d t *
          evalWitt (PrimeFieldClosure p) (fun _ : Fin N => frameWittDepth N q t + 1)
            (multiUnitRowCombination p N q d t (frameWittDepth N q t + 1) i a) P -
        scaledRowTerm p N q d t σ B frameSel M M₀ s j₁ j₂ i ρ₀ cn W a P =
      ((∏ ρ ∈ Finset.univ.erase ρ₀,
          liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
            (PrimeFieldClosure p) (X (MultiUnitElimVar.scale ρ, i)) ^ cn ρ) *
        X (multiUnitHeadIdx N q d t (MultiUnitElimVar.scale ρ₀, i)) ^
          (p ^ frameWittDepth N q t * (cn ρ₀ - frameInitialExponent N q d t) - (frameWittDepth N q t + 1) * W)) *
      (((liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
            (PrimeFieldClosure p) (X (MultiUnitElimVar.scale ρ₀, i)) *
          liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
            (PrimeFieldClosure p) (X (MultiUnitElimVar.baseScale, i))) ^ frameInitialExponent N q d t -
        liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
            (PrimeFieldClosure p) (X (MultiUnitElimVar.scaledScalar ρ₀, i)) ^ frameInitialExponent N q d t) *
        (X (multiUnitHeadIdx N q d t (MultiUnitElimVar.scale ρ₀, i)) ^ ((frameWittDepth N q t + 1) * W) *
          evalWitt (PrimeFieldClosure p) (fun _ : Fin N => frameWittDepth N q t + 1)
            (multiUnitRowCombination p N q d t (frameWittDepth N q t + 1) i a) P)) +
      (((∏ ρ ∈ Finset.univ.erase ρ₀,
          liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
            (PrimeFieldClosure p) (X (MultiUnitElimVar.scale ρ, i)) ^ cn ρ) *
        X (multiUnitHeadIdx N q d t (MultiUnitElimVar.scale ρ₀, i)) ^
          (p ^ frameWittDepth N q t * (cn ρ₀ - frameInitialExponent N q d t) - (frameWittDepth N q t + 1) * W)) *
        liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
            (PrimeFieldClosure p) (X (MultiUnitElimVar.scaledScalar ρ₀, i)) ^ frameInitialExponent N q d t) *
      (evalWitt (PrimeFieldClosure p) (fun _ : Fin (N + 1) => frameWittDepth N q t + 1)
        (scaledRowFamily p N q d t i ρ₀ a + scaledRowRelError p N q d t σ B frameSel M M₀ s j₁ j₂ i ρ₀ a)
        (homogenizedInvEval p N q d t σ B i (frameSel ρ₀) P) -
        scaledRowLowOrderSum p N q d t σ B frameSel M M₀ s j₁ j₂ i ρ₀ a P) := by
    rw [hsplit, scaledRowTerm, ← hchain]
    ring
  rw [hDecomp]
  have hDiffDiv := sub_mul_div_pow_eq (p := p) hW hTle hWle
  have hPrefixWeight :
      (∏ ρ ∈ Finset.univ.erase ρ₀,
          liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
            (PrimeFieldClosure p) (X (MultiUnitElimVar.scale ρ, i)) ^ cn ρ) *
        X (multiUnitHeadIdx N q d t (MultiUnitElimVar.scale ρ₀, i)) ^
          (p ^ frameWittDepth N q t * (cn ρ₀ - frameInitialExponent N q d t) - (frameWittDepth N q t + 1) * W) ∈
      weightAtMost p _ (PrimeFieldClosure p) 1
        (((frameScaleExponent N q d t * frameInitialExponent N q d t : ℕ) : ℝ) -
          frameInitialExponent N q d t - ((frameWittDepth N q t : ℝ) + 1) * γ) := by
    have h1 := prod_pow_mem_weightAtMost (K := PrimeFieldClosure p)
      (ω := (1 : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d → ℝ))
      (Finset.univ.erase ρ₀)
      (fun ρ => liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
        (PrimeFieldClosure p) (X (MultiUnitElimVar.scale ρ, i)))
      cn (fun _ => 1) (fun ρ _ => liftForm_X_mem_weightAtMost (p := p) (K := PrimeFieldClosure p)
        (ι := MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d) (frameWittDepth N q t) 1 _)
    have h2 := X_head_pow_mem_weightAtMost (p := p) (K := PrimeFieldClosure p)
      (ι := MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d) (frameWittDepth N q t) 1
      (MultiUnitElimVar.scale ρ₀, i)
      (p ^ frameWittDepth N q t * (cn ρ₀ - frameInitialExponent N q d t) - (frameWittDepth N q t + 1) * W)
    refine weightAtMost_mono (le_of_eq ?_) (mul_mem_weightAtMost h1 h2)
    have hs : (∑ ρ ∈ Finset.univ.erase ρ₀, (cn ρ : ℝ)) =
        ((frameScaleExponent N q d t * frameInitialExponent N q d t : ℕ) : ℝ) - cn ρ₀ := by
      have := Finset.sum_erase_add Finset.univ cn (Finset.mem_univ ρ₀)
      rw [hsum] at this
      have h' : ((∑ ρ ∈ Finset.univ.erase ρ₀, cn ρ : ℕ) : ℝ) + cn ρ₀ =
          ((frameScaleExponent N q d t * frameInitialExponent N q d t : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at h' ⊢
      linarith
    have e1 : ((p ^ frameWittDepth N q t * (cn ρ₀ - frameInitialExponent N q d t) -
          (frameWittDepth N q t + 1) * W : ℕ) : ℝ) *
          ((1 : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d → ℝ) (MultiUnitElimVar.scale ρ₀, i) /
            (p : ℝ) ^ frameWittDepth N q t) =
        (cn ρ₀ : ℝ) - frameInitialExponent N q d t - ((frameWittDepth N q t : ℝ) + 1) * γ := by
      rw [Pi.one_apply, mul_one_div, hDiffDiv]
    rw [e1]
    simp only [mul_one, hs]
    push_cast
    ring
  have hBoundNum := frameInitialExponent_mul_le_multiUnitEvalWeightBound N q d t
  have hBoundReal : (frameInitialExponent N q d t : ℝ) * (frameScaleExponent N q d t + 1) +
      framePolyDegreeBound N q d t + 1 ≤ multiUnitEvalWeightBound N q d t := by
    exact_mod_cast hBoundNum
  have hTGeOne : (1 : ℝ) ≤ frameInitialExponent N q d t := by
    have := four_add_four_mul_le_frameInitialExponent N q d t
    have h4 : 1 ≤ frameInitialExponent N q d t := by omega
    exact_mod_cast h4
  have hETCast : ((frameScaleExponent N q d t * frameInitialExponent N q d t : ℕ) : ℝ) =
      (frameScaleExponent N q d t : ℝ) * frameInitialExponent N q d t := by
    push_cast; ring
  refine add_mem ?_ ?_
  · have hx :
        liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
            (PrimeFieldClosure p) (X (MultiUnitElimVar.scale ρ₀, i)) *
          liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
            (PrimeFieldClosure p) (X (MultiUnitElimVar.baseScale, i)) ∈
          weightAtMost p _ (PrimeFieldClosure p) 1 2 := by
      have h := mul_mem_weightAtMost
        (liftForm_X_mem_weightAtMost (p := p) (K := PrimeFieldClosure p)
          (ι := MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d)
          (frameWittDepth N q t) 1 (MultiUnitElimVar.scale ρ₀, i))
        (liftForm_X_mem_weightAtMost (p := p) (K := PrimeFieldClosure p)
          (ι := MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d)
          (frameWittDepth N q t) 1 (MultiUnitElimVar.baseScale, i))
      refine weightAtMost_mono (le_of_eq ?_) h
      simp only [Pi.one_apply]; norm_num
    have hy :
        liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (MultiUnitElimVar.scaledScalar ρ₀, i)) ∈
          weightAtMost p _ (PrimeFieldClosure p) 1 2 :=
      weightAtMost_mono (by simp only [Pi.one_apply]; norm_num)
        (liftForm_X_mem_weightAtMost (p := p) (K := PrimeFieldClosure p)
          (ι := MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d)
          (frameWittDepth N q t) 1 (MultiUnitElimVar.scaledScalar ρ₀, i))
    have hTailWeight :
        X (multiUnitHeadIdx N q d t (MultiUnitElimVar.scale ρ₀, i)) ^ ((frameWittDepth N q t + 1) * W) *
          evalWitt (PrimeFieldClosure p) (fun _ : Fin N => frameWittDepth N q t + 1)
            (multiUnitRowCombination p N q d t (frameWittDepth N q t + 1) i a) P ∈
          weightAtMost p _ (PrimeFieldClosure p) 1 (((frameWittDepth N q t : ℝ) + 1) * γ + γ) := by
      refine weightAtMost_mono (le_of_eq ?_) (mul_mem_weightAtMost
        (X_head_pow_mem_weightAtMost (p := p) (K := PrimeFieldClosure p)
          (ι := MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d)
          (frameWittDepth N q t) 1 (MultiUnitElimVar.scale ρ₀, i) ((frameWittDepth N q t + 1) * W))
        (evalWitt_rowComb_mem_weightAtMost N q d t hL i a (exactWeight_le_weightAtMost hP)))
      have hp : (p : ℝ) ^ frameWittDepth N q t ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
      rw [Pi.one_apply, Nat.cast_mul, hW]
      push_cast
      field_simp
    have hrel :
        liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
            (PrimeFieldClosure p) (X (MultiUnitElimVar.scale ρ₀, i)) *
          liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
            (PrimeFieldClosure p) (X (MultiUnitElimVar.baseScale, i)) -
        liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
            (PrimeFieldClosure p) (X (MultiUnitElimVar.scaledScalar ρ₀, i)) ∈
          relationSpace p (PrimeFieldClosure p) (frameWittDepth N q t + 1) (framePrimeCutoff N q d t u)
            (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1)) := by
      rw [← neg_sub]
      exact neg_mem (liftForm_scaledScalar_sub_mem_relationSpace N q d t u σ B frameSel M M₀ s j₁ j₂ i ρ₀)
    have h := mul_mem_ideal_mul_weightAtMost
      (pow_sub_pow_mul_mem_ideal_mul_weightAtMost (by norm_num) hx hy hTailWeight hrel
        (frameInitialExponent N q d t))
      hPrefixWeight
    refine mem_ideal_mul_weightAtMost_of_le ?_ h
    nlinarith [hETCast, hBoundReal, hγ, hTGeOne]
  · have hScaledPow := pow_mem_weightAtMost
      (liftForm_X_mem_weightAtMost (p := p) (K := PrimeFieldClosure p)
        (ι := MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d)
        (frameWittDepth N q t) 1 (MultiUnitElimVar.scaledScalar ρ₀, i))
      (frameInitialExponent N q d t)
    have h := mul_mem_ideal_mul_weightAtMost hTaylor (mul_mem_weightAtMost hPrefixWeight hScaledPow)
    refine mem_ideal_mul_weightAtMost_of_le ?_ h
    simp only [Pi.one_apply, mul_one, one_mul]
    nlinarith [hETCast, hBoundReal, hγ, hTGeOne]

end WeightedHelpers

section WeightedMain

-- Project 11 · P.M58293 · lines 265–497
private theorem evalWitt_rowComb_mem_weighted_sum {m N : ℕ}
    {P' : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => m + 1} {D L S0 w : ℝ}
    (c : Fin N → ℝ) (hP' : P' ∈ exactWeight p _ (PrimeFieldClosure p) 1 D)
    (hfr : ∀ k, P' ∈ weightAtLeast p _ (PrimeFieldClosure p) (indicatorWeight {k}) L)
    (hD : D ≤ N * L + S0) (hc1 : ∀ k, c k ≤ 1) :
    P' ∈ weightAtMost p _ (PrimeFieldClosure p) (fun k => w + c k) (w * D + (L * ∑ k, c k + S0)) := by
  refine mem_weightAtMost_iff.2 fun b hb => ?_
  have hd : ∀ k, L ≤ indexWeight p (indicatorWeight {k}) b := fun k => mem_weightAtLeast_iff.1 (hfr k) b hb
  have hsum : ∑ k, indexWeight p (indicatorWeight {k}) b = D := by
    rw [← mem_exactWeight_iff.1 hP' b hb, indexWeight_eq_sum_indicator 1 b]
    simp
  rw [indexWeight_eq_sum_indicator]
  have hk : ∀ k, (w + c k) * indexWeight p (indicatorWeight {k}) b ≤
      w * indexWeight p (indicatorWeight {k}) b + (c k * L + (indexWeight p (indicatorWeight {k}) b - L)) :=
    fun k => by nlinarith [hd k, hc1 k]
  refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
    hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith

theorem multiUnit_weightedEvalReduction_of_specs
    (hL : LinearCombinationWeightSpec) (hS : HomogenizedSlotDegreeSpec) (hR : RelationSlotDegreeSpec)
    (hT : ExactWeightHomogeneitySpec) (hF : InverseSubstitutionSpec) :
    MultiUnitWeightedEvalReduction := by
  intro N q d t u hN hd p _ hpk R _ σ B frameSel M M₀ s j₁ j₂ hDet c h' hc hh' i a P γ hP hγ hfr
  classical
  by_cases hP0 : P = 0
  · refine ⟨0, Submodule.zero_mem _, Submodule.zero_mem _, ?_⟩
    rw [hP0, multiUnitScaledEval, map_zero, mul_zero, sub_zero]
    exact Submodule.zero_mem _
  obtain ⟨W, hW, hWs⟩ := hT p (PrimeFieldClosure p) N (frameWittDepth N q t) P γ hP
  have hW := hW hP0
  have hγ0 : 0 ≤ γ := by
    obtain ⟨b, hb⟩ := Finset.nonempty_of_ne_empty (mt MvPolynomial.support_eq_empty.1 hP0)
    rw [← mem_exactWeight_iff.1 hP b hb]
    exact indexWeight_nonneg (fun _ => zero_le_one) b
  have hFiberSum : ∀ f : Fin (frameScaleExponent N q d t * frameInitialExponent N q d t) → Fin d,
      ∑ ρ, (Finset.univ.filter fun k => f k = ρ).card =
        frameScaleExponent N q d t * frameInitialExponent N q d t := fun f => by
    rw [← Finset.card_eq_sum_card_fiberwise (fun k _ => Finset.mem_univ (f k))]
    simp
  have hPigeonhole : ∀ f : Fin (frameScaleExponent N q d t * frameInitialExponent N q d t) → Fin d, ∃ ρ,
      (frameWittDepth N q t + 1) * framePolyDegreeBound N q d t + frameInitialExponent N q d t ≤
        (Finset.univ.filter fun k => f k = ρ).card := by
    intro f
    by_contra hcon
    push Not at hcon
    have h1 : ∑ ρ, (Finset.univ.filter fun k => f k = ρ).card <
        ∑ _ρ : Fin d, ((frameWittDepth N q t + 1) * framePolyDegreeBound N q d t + frameInitialExponent N q d t) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun ρ _ => hcon ρ
    rw [hFiberSum f, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      frameScaleExponent_mul_frameInitialExponent] at h1
    exact lt_irrefl _ h1
  choose ρ₀ hcn using hPigeonhole
  have he1 := frameScaleExponent_pos N q t hd
  have heR : (0 : ℝ) < frameScaleExponent N q d t := by exact_mod_cast he1
  have hInitLower : (4 : ℝ) + 4 * d * N ≤ frameInitialExponent N q d t := by
    exact_mod_cast four_add_four_mul_le_frameInitialExponent N q d t
  have hBoundNum := frameInitialExponent_mul_le_multiUnitEvalWeightBound N q d t
  have hBoundReal : (frameInitialExponent N q d t : ℝ) * (frameScaleExponent N q d t + 1) +
      framePolyDegreeBound N q d t + 1 ≤ multiUnitEvalWeightBound N q d t := by
    exact_mod_cast hBoundNum
  have hγUpper : γ ≤ framePolyDegreeBound N q d t := hγ
  have hDegEq : (framePolyDegreeBound N q d t : ℝ) =
      N * (frameSeriesShift N q t + frameOverheadParam N q) * frameInitialExponent N q d t := by
    unfold framePolyDegreeBound; push_cast; ring
  refine ⟨∑ f, scaledRowTerm p N q d t σ B frameSel M M₀ s j₁ j₂ i (ρ₀ f)
      (fun ρ => (Finset.univ.filter fun k => f k = ρ).card) W a P, ?_, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun f _ => ?_
    have hLo := scaledRowLowOrderSum_mem_weightAtMost N q d t hL hR σ B frameSel M M₀ s j₁ j₂ i (ρ₀ f) a P
      1 1 (fun _ => 1) 2 1 1 (((frameWittDepth N q t : ℝ) + 1) * γ) rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ => by norm_num) (by norm_num) (by norm_num) (fun l => by rw [fin_cases_one_eq_one]; simp) (by norm_num)
      (by
        rw [fin_cases_one_eq_one]
        exact exactWeight_le_weightAtMost
          (evalWitt_homogenizedWittFamily_mem_exactWeight hS
            (evalWitt_wittMatrixFamily_mem_exactWeight hL (inverseMappedMatrix p N q d σ B i (frameSel (ρ₀ f))) hP)))
    have h := scaledRowTerm_mem_weightAtMost N q d t σ B frameSel M M₀ s j₁ j₂ i (ρ₀ f) _ W a P 1 1 1 _
      (fun _ => rfl) rfl hLo (hFiberSum f)
    refine weightAtMost_mono ?_ h
    have hTle : frameInitialExponent N q d t ≤ (Finset.univ.filter fun k => f k = ρ₀ f).card := by
      have := hcn f; omega
    have hWle : (frameWittDepth N q t + 1) * W ≤
        p ^ frameWittDepth N q t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - frameInitialExponent N q d t) := by
      have h1 : (W : ℝ) ≤ framePolyDegreeBound N q d t * (p : ℝ) ^ frameWittDepth N q t := by
        rw [hW]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
      have h2 : W ≤ framePolyDegreeBound N q d t * p ^ frameWittDepth N q t := by exact_mod_cast h1
      have h3 : (frameWittDepth N q t + 1) * framePolyDegreeBound N q d t ≤
          (Finset.univ.filter fun k => f k = ρ₀ f).card - frameInitialExponent N q d t := by
        have := hcn f; omega
      calc (frameWittDepth N q t + 1) * W
          ≤ (frameWittDepth N q t + 1) * (framePolyDegreeBound N q d t * p ^ frameWittDepth N q t) :=
            Nat.mul_le_mul_left _ h2
        _ = p ^ frameWittDepth N q t * ((frameWittDepth N q t + 1) * framePolyDegreeBound N q d t) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h3
    have hDiffDiv := sub_mul_div_pow_eq (p := p) hW hTle hWle
    have e1 : ((p ^ frameWittDepth N q t * ((Finset.univ.filter fun k => f k = ρ₀ f).card -
            frameInitialExponent N q d t) - (frameWittDepth N q t + 1) * W : ℕ) : ℝ) *
          (1 / (p : ℝ) ^ frameWittDepth N q t) =
        ((Finset.univ.filter fun k => f k = ρ₀ f).card : ℝ) - frameInitialExponent N q d t -
          ((frameWittDepth N q t : ℝ) + 1) * γ := by
      rw [mul_one_div, hDiffDiv]
    rw [e1]
    push_cast
    nlinarith [hBoundReal, hγUpper, hγ0]
  · refine Submodule.sum_mem _ fun f _ => ?_
    set A : ℝ := ((frameHeightScale N q d t : ℕ) : ℝ) with hA
    set t0 : ℝ := 1 / (2 * (frameScaleExponent N q d t : ℝ)) with ht0
    have hA1 : (1 : ℝ) ≤ A := by
      have h : 1 ≤ frameHeightScale N q d t := by unfold frameHeightScale; omega
      rw [hA]; exact_mod_cast h
    have ht0Mul : t0 * frameScaleExponent N q d t = 1 / 2 := by rw [ht0]; field_simp
    have ht0Pos : 0 < t0 := by rw [ht0]; positivity
    set γf : ℝ := ((frameWittDepth N q t : ℝ) + 1) * (2 * A + t0) * γ +
      ((frameSeriesShift N q t : ℝ) * frameInitialExponent N q d t * ∑ k, c (ρ₀ f) k +
        N * frameOverheadParam N q * frameInitialExponent N q d t) with hγf
    have hP' := evalWitt_wittMatrixFamily_mem_exactWeight hL (inverseMappedMatrix p N q d σ B i (frameSel (ρ₀ f))) hP
    have hHomMem : homogenizedInvEval p N q d t σ B i (frameSel (ρ₀ f)) P ∈
        weightAtMost p _ (PrimeFieldClosure p)
          (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) : Fin (N + 1) → ℝ) γf := by
      refine evalWitt_homogenizedWittFamily_mem_weightAtMost hS _ ?_
      have hw : (fun k : Fin N =>
            (frameWittDepth N q t : ℝ) *
              (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) : Fin (N + 1) → ℝ) 0 +
              (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) : Fin (N + 1) → ℝ) k.succ) =
          fun k => ((frameWittDepth N q t : ℝ) + 1) * (2 * A + t0) + c (ρ₀ f) k := by
        funext k; simp only [Fin.cases_zero, Fin.cases_succ]; ring
      rw [hw]
      have h := evalWitt_rowComb_mem_weighted_sum (w := ((frameWittDepth N q t : ℝ) + 1) * (2 * A + t0)) (c (ρ₀ f))
        hP' (L := (frameSeriesShift N q t : ℝ) * frameInitialExponent N q d t)
        (S0 := N * frameOverheadParam N q * frameInitialExponent N q d t)
        (fun k => by have := hfr (frameSel (ρ₀ f)) k; exact this)
        (by rw [hDegEq] at hγUpper; nlinarith) (fun k => (hc (ρ₀ f) k).2)
      refine weightAtMost_mono (le_of_eq ?_) h
      rw [hγf]
    have hLo := scaledRowLowOrderSum_mem_weightAtMost N q d t hL hR σ B frameSel M M₀ s j₁ j₂ i (ρ₀ f) a P
      (fun x => frameVarWeight N q d t c h' x.1) (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0)
      (2 * A + t0 + 2) 2 (2 * A + t0 - 2 * d * N) γf rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (fun k => by linarith [(hc (ρ₀ f) k).2]) (le_refl _) (by linarith)
      (fun l => by
        rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
        · simp only [Fin.cases_zero]; nlinarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) N]
        · simp only [Fin.cases_succ]; linarith [(hc (ρ₀ f) k).1])
      (by nlinarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) N]) hHomMem
    have h := scaledRowTerm_mem_weightAtMost N q d t σ B frameSel M M₀ s j₁ j₂ i (ρ₀ f) _ W a P
      (fun x => frameVarWeight N q d t c h' x.1) (2 * A + t0)
      (3 * A - ((frameSeriesShift N q t : ℝ) * ∑ k, c (ρ₀ f) k + N * frameOverheadParam N q) + t0) _
      (fun _ => rfl) rfl hLo (hFiberSum f)
    refine weightAtMost_mono ?_ h
    rw [frameStageTargetWeight_zero_div N q t u hd h']
    have hTle : frameInitialExponent N q d t ≤ (Finset.univ.filter fun k => f k = ρ₀ f).card := by
      have := hcn f; omega
    have hWle : (frameWittDepth N q t + 1) * W ≤
        p ^ frameWittDepth N q t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - frameInitialExponent N q d t) := by
      have h1 : (W : ℝ) ≤ framePolyDegreeBound N q d t * (p : ℝ) ^ frameWittDepth N q t := by
        rw [hW]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
      have h2 : W ≤ framePolyDegreeBound N q d t * p ^ frameWittDepth N q t := by exact_mod_cast h1
      have h3 : (frameWittDepth N q t + 1) * framePolyDegreeBound N q d t ≤
          (Finset.univ.filter fun k => f k = ρ₀ f).card - frameInitialExponent N q d t := by
        have := hcn f; omega
      calc (frameWittDepth N q t + 1) * W
          ≤ (frameWittDepth N q t + 1) * (framePolyDegreeBound N q d t * p ^ frameWittDepth N q t) :=
            Nat.mul_le_mul_left _ h2
        _ = p ^ frameWittDepth N q t * ((frameWittDepth N q t + 1) * framePolyDegreeBound N q d t) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h3
    have hDiffDiv := sub_mul_div_pow_eq (p := p) hW hTle hWle
    have e1 : ((p ^ frameWittDepth N q t * ((Finset.univ.filter fun k => f k = ρ₀ f).card -
            frameInitialExponent N q d t) - (frameWittDepth N q t + 1) * W : ℕ) : ℝ) *
          ((2 * A + t0) / (p : ℝ) ^ frameWittDepth N q t) =
        (((Finset.univ.filter fun k => f k = ρ₀ f).card : ℝ) - frameInitialExponent N q d t -
          ((frameWittDepth N q t : ℝ) + 1) * γ) * (2 * A + t0) := by
      rw [← hDiffDiv]; ring
    rw [e1, hγf, ← hA]
    push_cast
    have ht0Total : (frameScaleExponent N q d t : ℝ) * frameInitialExponent N q d t * t0 =
        frameInitialExponent N q d t / 2 := by
      rw [mul_comm (frameScaleExponent N q d t : ℝ), mul_assoc,
        mul_comm (frameScaleExponent N q d t : ℝ) t0, ht0Mul]
      ring
    linarith [ht0Total, hInitLower]
  · have hSumPow :
        (∑ ρ, liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
            (PrimeFieldClosure p) (X (MultiUnitElimVar.scale ρ, i))) ^
          (frameScaleExponent N q d t * frameInitialExponent N q d t) =
        ∑ f : Fin (frameScaleExponent N q d t * frameInitialExponent N q d t) → Fin d,
          ∏ ρ, liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
              (PrimeFieldClosure p) (X (MultiUnitElimVar.scale ρ, i)) ^
            (Finset.univ.filter fun k => f k = ρ).card := by
      rw [← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.prod_fiberwise Finset.univ f]
      refine Finset.prod_congr rfl fun ρ _ => ?_
      rw [Finset.prod_congr rfl (fun k hk => by rw [(Finset.mem_filter.1 hk).2]), Finset.prod_const]
    have hDecomp :
        multiUnitScaledEval p N q d t (frameWittDepth N q t + 1) i a P -
          ∑ f, scaledRowTerm p N q d t σ B frameSel M M₀ s j₁ j₂ i (ρ₀ f)
            (fun ρ => (Finset.univ.filter fun k => f k = ρ).card) W a P =
        (liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
              (PrimeFieldClosure p) (X (MultiUnitElimVar.powScale, i)) ^ frameInitialExponent N q d t -
            ((∑ ρ, liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
                (PrimeFieldClosure p) (X (MultiUnitElimVar.scale ρ, i))) ^ frameScaleExponent N q d t *
              liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
                (PrimeFieldClosure p) (X (MultiUnitElimVar.baseScale, i))) ^ frameInitialExponent N q d t) *
            evalWitt (PrimeFieldClosure p) (fun _ : Fin N => frameWittDepth N q t + 1)
              (multiUnitRowCombination p N q d t (frameWittDepth N q t + 1) i a) P +
          ∑ f : Fin (frameScaleExponent N q d t * frameInitialExponent N q d t) → Fin d,
            ((∏ ρ, liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
                  (PrimeFieldClosure p) (X (MultiUnitElimVar.scale ρ, i)) ^
                (Finset.univ.filter fun k => f k = ρ).card) *
              liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
                  (PrimeFieldClosure p) (X (MultiUnitElimVar.baseScale, i)) ^ frameInitialExponent N q d t *
              evalWitt (PrimeFieldClosure p) (fun _ : Fin N => frameWittDepth N q t + 1)
                (multiUnitRowCombination p N q d t (frameWittDepth N q t + 1) i a) P -
              scaledRowTerm p N q d t σ B frameSel M M₀ s j₁ j₂ i (ρ₀ f)
                (fun ρ => (Finset.univ.filter fun k => f k = ρ).card) W a P) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← hSumPow, multiUnitScaledEval, mul_pow,
        ← pow_mul]
      ring
    rw [hDecomp]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => scaledRowTerm_approx_mem N q d t u hL hS hF σ B frameSel
      M M₀ s j₁ j₂ i (ρ₀ f) _ W a P γ (hDet i (frameSel (ρ₀ f))) hP hγ0 hγ hW hWs (hcn f) (hFiberSum f))
    have hx :
        liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
            (PrimeFieldClosure p) (X (MultiUnitElimVar.powScale, i)) ∈
          weightAtMost p _ (PrimeFieldClosure p) 1 ((frameScaleExponent N q d t : ℝ) + 1) :=
      weightAtMost_mono (by simp only [Pi.one_apply]; linarith)
        (liftForm_X_mem_weightAtMost (p := p) (K := PrimeFieldClosure p)
          (ι := MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d) (frameWittDepth N q t) 1 _)
    have hs :
        ∑ ρ, liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
            (PrimeFieldClosure p) (X (MultiUnitElimVar.scale ρ, i)) ∈
          weightAtMost p _ (PrimeFieldClosure p) 1 1 :=
      Submodule.sum_mem _ fun ρ _ => weightAtMost_mono (by simp only [Pi.one_apply]; rfl)
        (liftForm_X_mem_weightAtMost (p := p) (K := PrimeFieldClosure p)
          (ι := MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d) (frameWittDepth N q t) 1 _)
    have hy :
        (∑ ρ, liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
              (PrimeFieldClosure p) (X (MultiUnitElimVar.scale ρ, i))) ^ frameScaleExponent N q d t *
          liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
              (PrimeFieldClosure p) (X (MultiUnitElimVar.baseScale, i)) ∈
          weightAtMost p _ (PrimeFieldClosure p) 1 ((frameScaleExponent N q d t : ℝ) + 1) :=
      weightAtMost_mono (by simp only [Pi.one_apply, mul_one]; rfl)
        (mul_mem_weightAtMost (pow_mem_weightAtMost hs (frameScaleExponent N q d t))
          (liftForm_X_mem_weightAtMost (p := p) (K := PrimeFieldClosure p)
            (ι := MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d)
            (frameWittDepth N q t) 1 (MultiUnitElimVar.baseScale, i)))
    have h := pow_sub_pow_mul_mem_ideal_mul_weightAtMost (by positivity) hx hy
      (evalWitt_rowComb_mem_weightAtMost N q d t hL i a (exactWeight_le_weightAtMost hP))
      (liftForm_powScale_sub_mem_relationSpace N q d t u σ B frameSel M M₀ s j₁ j₂ i)
      (frameInitialExponent N q d t)
    refine mem_ideal_mul_weightAtMost_of_le ?_ h
    nlinarith [hBoundReal, hγUpper, hγ0]

theorem multiUnit_weightedEvalReduction : MultiUnitWeightedEvalReduction :=
  multiUnit_weightedEvalReduction_of_specs linearCombinationWeight_spec homogenizedSlotDegree_spec
    relationSlotDegree_spec exactWeightHomogeneity_spec inverseSubstitution_spec

end WeightedMain

end WeightedEvalReduction

end EffectiveSubspaceReading
