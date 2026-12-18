/- Reading edition
This module proves private lemmas about weight-bounded polynomial spaces. The weight
spaces are monotone in the bound. Products of weight spaces land in the weight space
for the sum of the bounds. Frobenius lifts of variables have weight at most one. Two
explicit combinations lie in the relation space. The module then proves the
exact-weight evaluation reduction, assuming a derivative vanishing-order loss lemma.
It also assumes the prime does not divide the integer parameter, a determinant
coefficient is nonzero, and the stated evaluation weight bound holds. The evaluation
then lies in a supremum of two products. One product is the span of a Frobenius-lift
power times a bounded-weight space. The other is the relation space times a
bounded-weight space. The final weight bound is `relationMultiplierWeightBound`.
-/

module
public import P.Roth.S.ScaledWittMatrixSubstitutions
public import P.Roth.W.WittFrobeniusLiftSubstitution
public import P.Roth.W.WittMatrixSubstitutionAndCorrection
public import P.Roth.W.WittEvaluationWeightsAndRemainder
public import P.Roth.C.CombiningWeightedDivisibilityConditions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore

section chart2
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K]

private theorem exists_factor_of_mem_vanishing_order (m N G : ℕ) {s γ : ℝ} (hG : (G : ℝ) ≤ s)
    {Q : CoordPolynomial K fun _ : Fin (N + 1) => m + 1} (hQ : Q ∈ firstCoordinateWeightAtLeast p K m N s) (hγ : Q ∈ weightAtMost p _ K 1 γ) :
    ∃ Q' : CoordPolynomial K fun _ : Fin (N + 1) => m + 1,
      Q = X ⟨(0, 0), Nat.succ_pos m⟩ ^ (p ^ m * G) * Q' ∧ Q' ∈ weightAtMost p _ K 1 (γ - G) := by
  classical
  set v₀ : CoordIndex fun _ : Fin (N + 1) => m + 1 := ⟨(0, 0), Nat.succ_pos m⟩
  set s₀ : WittMultiIndex fun _ : Fin (N + 1) => m + 1 := Finsupp.single v₀ (p ^ m * G)
  have hPPowPos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  have hle : ∀ a ∈ Q.support, s₀ ≤ a := by
    intro a ha
    have h1 : s ≤ (a v₀ : ℝ) / (p : ℝ) ^ m := ((mem_restrictSupport_iff K).1 hQ) ha
    intro v
    by_cases hWitness : v = v₀
    · subst hWitness
      simp only [s₀, Finsupp.single_eq_same]
      have h2 : ((p ^ m * G : ℕ) : ℝ) ≤ a v₀ := by
        push_cast
        rw [le_div_iff₀ hPPowPos] at h1
        nlinarith
      exact_mod_cast h2
    · simp only [s₀]
      rw [Finsupp.single_apply, if_neg (fun h => hWitness h.symm)]
      exact Nat.zero_le _
  have hWeightEqG : indexWeight p 1 s₀ = G := by
    simp only [s₀, indexWeight, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul, coordWeight]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    push_cast
    field_simp
    ring
  refine ⟨∑ a ∈ Q.support, monomial (a - s₀) (Q.coeff a), ?_, ?_⟩
  · rw [X_pow_eq_monomial, Finset.mul_sum]
    conv_lhs => rw [Q.as_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [monomial_mul, one_mul, add_tsub_cancel_of_le (hle a ha)]
  · rw [mem_weightAtMost_iff]
    intro b hb
    obtain ⟨a, ha, hba⟩ : ∃ a ∈ Q.support, b = a - s₀ := by
      have := Finset.mem_of_subset (support_sum) hb
      simp only [Finset.mem_biUnion] at this
      obtain ⟨a, ha, hb'⟩ := this
      exact ⟨a, ha, Finset.mem_singleton.1 (support_monomial_subset hb')⟩
    have hsum : a = b + s₀ := by rw [hba, tsub_add_cancel_of_le (hle a ha)]
    have := (mem_weightAtMost_iff.1 hγ) a ha
    rw [hsum, multiIndexWeight_add, hWeightEqG] at this
    linarith
end chart2


section sub
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem weight_at_most_one_mono {a b : ℝ} (h : a ≤ b) : weightAtMost p dep K 1 a ≤ weightAtMost p dep K 1 b :=
  fun _ hQ => mem_weightAtMost_iff.2 fun c hc => (mem_weightAtMost_iff.1 hQ c hc).trans h

private theorem weight_at_most_mul_le (a b : ℝ) : weightAtMost p dep K 1 a * weightAtMost p dep K 1 b ≤ weightAtMost p dep K 1 (a + b) :=
  Submodule.mul_le.2 fun _ hx _ hy => mul_mem_weightAtMost hx hy

private theorem span_mul_weight_sup_mono (v : CoordPolynomial K dep) (J : Submodule K (CoordPolynomial K dep)) {D D' : ℝ} (h : D ≤ D') :
    Submodule.span K {v} * weightAtMost p dep K 1 D ⊔ J * weightAtMost p dep K 1 D ≤
      Submodule.span K {v} * weightAtMost p dep K 1 D' ⊔ J * weightAtMost p dep K 1 D' :=
  sup_le_sup (mul_le_mul' le_rfl (weight_at_most_one_mono p h)) (mul_le_mul' le_rfl (weight_at_most_one_mono p h))

private theorem frobenius_lift_X_eq_zeroth_coord_pow (m : ℕ) (l : ι) :
    wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X l) = X (zerothWittCoordinate m l) ^ p ^ m := by
  rw [wittFrobeniusSubstitution, aeval_X, Nat.add_sub_cancel]
  congr 1

private theorem frobenius_lift_X_mem_weight_at_most_one (m : ℕ) (l : ι) : wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X l) ∈ weightAtMost p _ K 1 1 := by
  rw [frobenius_lift_X_eq_zeroth_coord_pow, X_pow_eq_monomial, mem_weightAtMost_iff]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), index_weight_single_pow_eq_one2]
end sub

section num
private theorem multi_index_sum_le_evaluation_weight_bound (N q d t : ℕ) :
    (rankBound2 N t + 1) * (degreeProduct N q d t + 1) + (controlCount N q t + 1) * relationDegree N q d t * (1 + controlCount N q t * maxExponent2 N q t) +
      relationDegree N q d t ≤ relationMultiplierWeightBound N q d t := by
  unfold relationMultiplierWeightBound
  have hr : rankBound2 N t + 1 ≤ relationDegree N q d t := by
    unfold relationDegree
    nlinarith [Nat.zero_le ((4 * wittLength N q t) * (wittLength N q t + 1) * (rankBound2 N t + 1)), Nat.zero_le (wittLength N q t)]
  set T := relationDegree N q d t
  set degreeBound := degreeProduct N q d t
  set kappaFifteen := maxExponent2 N q t
  set x := controlCount N q t
  set e := approxDenominator N q d t
  set B := T * (e + 1) + degreeBound + kappaFifteen + x + 4 with hB
  have hTLeB : T ≤ B := by nlinarith [Nat.zero_le (T * e)]
  have hxB : x + 1 ≤ B := by omega
  have hgB : kappaFifteen + 1 ≤ B := by omega
  have hSumAddThreeLeB : degreeBound + x + 3 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have hBLeCube : B ≤ B ^ 3 := by nlinarith [Nat.one_le_pow 2 B hB1]
  have h1 : (rankBound2 N t + 1) * (degreeBound + 1) ≤ B ^ 3 * (degreeBound + 1) :=
    Nat.mul_le_mul_right _ ((hr.trans hTLeB).trans hBLeCube)
  have h2 : (x + 1) * T * (1 + x * kappaFifteen) ≤ B ^ 3 * (x + 1) := by
    have e1 : 1 + x * kappaFifteen ≤ (x + 1) * (kappaFifteen + 1) := by nlinarith
    have e2 : T * ((x + 1) * (kappaFifteen + 1)) ≤ B * (B * B) := Nat.mul_le_mul hTLeB (Nat.mul_le_mul hxB hgB)
    calc (x + 1) * T * (1 + x * kappaFifteen) ≤ (x + 1) * (T * ((x + 1) * (kappaFifteen + 1))) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e1)
      _ ≤ (x + 1) * (B * (B * B)) := Nat.mul_le_mul_left _ e2
      _ = B ^ 3 * (x + 1) := by ring
  have h3 : T ≤ B ^ 3 := hTLeB.trans hBLeCube
  calc (rankBound2 N t + 1) * (degreeBound + 1) + (x + 1) * T * (1 + x * kappaFifteen) + T
      ≤ B ^ 3 * (degreeBound + 1) + B ^ 3 * (x + 1) + B ^ 3 := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    _ = B ^ 3 * (degreeBound + x + 3) := by ring
    _ ≤ B ^ 3 * B := Nat.mul_le_mul_left _ hSumAddThreeLeB
    _ = B ^ 4 := by ring

private theorem degree_bound_le_relation_bound (N q d t u : ℕ) : degreeProduct N q d t ≤ totalSize N q d t u := by
  unfold totalSize
  refine le_trans ?_ (Nat.le_self_pow (by norm_num) _)
  omega

private theorem one_le_relation_bound (N q d t u : ℕ) : 1 ≤ totalSize N q d t u := by
  unfold totalSize
  exact Nat.one_le_pow _ _ (by omega)

private theorem multi_index_product_exponent_le_kappa (N q t : ℕ) (g : ControlIndex N q (rankBound2 N t)) : controlExponent N q t g ≤ maxExponent2 N q t := by
  unfold controlExponent maxExponent2
  have h : (∑ i, (g.2 i : ℕ)) ≤ N * rankBound2 N t := by
    calc (∑ i, (g.2 i : ℕ)) ≤ ∑ _i : Fin N, rankBound2 N t :=
          Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (g.2 i).isLt
      _ = N * rankBound2 N t := by simp
  calc exponentScale N q t * ((∑ i, (g.2 i : ℕ)) - 1) - logOffset2 N q ≤ exponentScale N q t * ((∑ i, (g.2 i : ℕ)) - 1) := Nat.sub_le _ _
    _ ≤ exponentScale N q t * (N * rankBound2 N t) := Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) h)
    _ = exponentScale N q t * N * rankBound2 N t := by ring
end num


section rel
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)

private theorem square_interp_sub_energy_prod_mem_relations :
    wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.squareInterp, i)) -
            wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.energy, i)) *
              ∏ g : ControlIndex N q (rankBound2 N t), wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.u g, i)) ^ controlExponent N q t g ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t + 1) (totalSize N q d t u)
        (specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t + 1)) := by
  have h := lifted_relations_membership N q d t u p R σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (.inr (.inr (.inl 1))) i (one_le_relation_bound N q d t u)
  convert h using 1
  simp [presentationRelations, relationFamily2, map_sub, map_mul, map_prod, map_pow]

private theorem sum_lift_mul_erased_prod_sub_mem_relations :
    (∑ g : ControlIndex N q (rankBound2 N t), wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
        (X (VariableIndex2.A g, i)) * ∏ g' ∈ Finset.univ.erase g, wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.u g', i)) ^ controlExponent N q t g') -
        C ((M : PrimeCoordinates.PrimeFieldClosure p) ^ maxExponent2 N q t) ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t + 1) (totalSize N q d t u)
        (specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t + 1)) := by
  have h := lifted_relations_membership N q d t u p R σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (.inr (.inr (.inr (.inr 0)))) i
    (one_le_relation_bound N q d t u)
  convert h using 1
  simp [presentationRelations, relationFamily2, complementControlMonomial, map_sub, map_mul, map_prod, map_pow, map_sum]
end rel

section phi
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem pow_mul_mem_span_sup_of_mul_relation (J : Submodule K (CoordPolynomial K dep)) {φ' ψ' V : CoordPolynomial K dep} {S D : ℝ} (T : ℕ) (hS : 0 ≤ S)
    (hD : 0 ≤ D) (hφ : φ' ∈ weightAtMost p dep K 1 1) (hψ : ψ' ∈ weightAtMost p dep K 1 1) (hV : V ∈ weightAtMost p dep K 1 S)
    (hrel : φ' - ψ' * V ∈ J) {Z : CoordPolynomial K dep}
    (hDataZ : Z ∈ Submodule.span K {V ^ T} * weightAtMost p dep K 1 D ⊔ J * weightAtMost p dep K 1 D) :
    ψ' ^ T * Z ∈ Submodule.span K {φ' ^ T} * weightAtMost p dep K 1 (D + T * (1 + S)) ⊔
      J * weightAtMost p dep K 1 (D + T * (1 + S)) := by
  have hWeightBoundNonneg : (0 : ℝ) ≤ T * (1 + S) := by positivity
  have hPsiPowWeight : ψ' ^ T ∈ weightAtMost p dep K 1 T := by simpa using pow_mem_weight_le hψ T
  have hSumMem : (∑ j ∈ Finset.range T, φ' ^ j * (ψ' * V) ^ (T - 1 - j)) ∈ weightAtMost p dep K 1 (T * (1 + S)) := by
    refine Submodule.sum_mem _ fun j hj => ?_
    have hj' : j < T := Finset.mem_range.1 hj
    have h1 := mul_mem_weightAtMost (pow_mem_weight_le hφ j) (pow_mem_weight_le (mul_mem_weightAtMost hψ hV) (T - 1 - j))
    refine weight_at_most_one_mono p ?_ h1
    have hExponentSumLe : (j : ℝ) + ((T - 1 - j : ℕ) : ℝ) ≤ T := by
      have : j + (T - 1 - j) ≤ T := by omega
      exact_mod_cast this
    have hj0 : (0 : ℝ) ≤ ((T - 1 - j : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hdiff : φ' ^ T - (ψ' * V) ^ T ∈ J * weightAtMost p dep K 1 (T * (1 + S)) := by
    rw [(geom_sum₂_mul φ' (ψ' * V) T).symm.trans (mul_comm _ _)]
    exact Submodule.mul_mem_mul hrel hSumMem
  have hPowSpanLe : Submodule.span K {(ψ' * V) ^ T} ≤
      Submodule.span K {φ' ^ T} ⊔ J * weightAtMost p dep K 1 (T * (1 + S)) := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    have e : (ψ' * V) ^ T = φ' ^ T - (φ' ^ T - (ψ' * V) ^ T) := by ring
    rw [SetLike.mem_coe, e]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right hdiff)
  have hle : Submodule.span K {ψ' ^ T} * (Submodule.span K {V ^ T} * weightAtMost p dep K 1 D ⊔ J * weightAtMost p dep K 1 D) ≤
      Submodule.span K {φ' ^ T} * weightAtMost p dep K 1 (D + T * (1 + S)) ⊔ J * weightAtMost p dep K 1 (D + T * (1 + S)) := by
    rw [Submodule.mul_sup, ← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton, ← mul_pow]
    refine sup_le ?_ ?_
    · calc Submodule.span K {(ψ' * V) ^ T} * weightAtMost p dep K 1 D
          ≤ (Submodule.span K {φ' ^ T} ⊔ J * weightAtMost p dep K 1 (T * (1 + S))) * weightAtMost p dep K 1 D :=
            mul_le_mul' hPowSpanLe le_rfl
        _ = Submodule.span K {φ' ^ T} * weightAtMost p dep K 1 D ⊔
              J * (weightAtMost p dep K 1 (T * (1 + S)) * weightAtMost p dep K 1 D) := by rw [Submodule.sup_mul, mul_assoc]
        _ ≤ _ := by
          refine sup_le_sup (mul_le_mul' le_rfl (weight_at_most_one_mono p (by linarith))) (mul_le_mul' le_rfl ?_)
          refine (weight_at_most_mul_le p _ _).trans (weight_at_most_one_mono p (by linarith))
    · calc Submodule.span K {ψ' ^ T} * (J * weightAtMost p dep K 1 D) = J * (Submodule.span K {ψ' ^ T} * weightAtMost p dep K 1 D) := by
            rw [← mul_assoc, mul_comm (Submodule.span K {ψ' ^ T}) J, mul_assoc]
        _ ≤ J * weightAtMost p dep K 1 (T + D) := by
            refine mul_le_mul' le_rfl ((mul_le_mul' ?_ le_rfl).trans (weight_at_most_mul_le p _ _))
            rw [Submodule.span_le, Set.singleton_subset_iff]
            exact hPsiPowWeight
        _ ≤ _ := le_sup_of_le_right (mul_le_mul' le_rfl (weight_at_most_one_mono p (by nlinarith)))
  exact hle (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) hDataZ)
end phi


section type
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N)

private theorem ev_multi_index_family_eq_iterated_ev (i : Fin d) (g : ControlIndex N q (rankBound2 N t)) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p))
    (Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin N => wittLength N q t + 1) :
    ev (PrimeCoordinates.PrimeFieldClosure p) _ (multiIndexInverseTwistFamily p N q d t σ B M i g a) Q =
      ev (PrimeCoordinates.PrimeFieldClosure p) _ (scaledMultiIndexFamily p N q d t M i g a)
        (ev (PrimeCoordinates.PrimeFieldClosure p) _ (weightedHomogenizedWittFamily p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t) N fun k => (g.2 k : ℕ))
          (ev (PrimeCoordinates.PrimeFieldClosure p) _ (matrixWittFamily p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t) N (inverseMappedMatrix p N q d σ B i g.1)) Q)) := by
  rw [multiIndexInverseTwistFamily]
  simp only [AlgHom.toRingHom_eq_coe]
  rw [← ev_map_eq, ← ev_map_eq]

private theorem ev_multi_index_origin_eq_u_coord (i : Fin d) (g : ControlIndex N q (rankBound2 N t))
    (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin (N + 1) => wittLength N q t + 1) (scaledMultiIndexFamily p N q d t M i g a)
        (X ⟨(0, 0), Nat.succ_pos (wittLength N q t)⟩) = X (zerothWittCoordinate (wittLength N q t) (VariableIndex2.u g, i)) := by
  refine (ev_X (K := PrimeCoordinates.PrimeFieldClosure p) (dep := fun _ : Fin (N + 1) => wittLength N q t + 1) _ _).trans ?_
  simp [scaledMultiIndexFamily, wittVariables, zerothWittCoordinate]

private theorem prod_frobenius_lift_pow_mem_weight_at_most (i : Fin d) (s : Finset (ControlIndex N q (rankBound2 N t))) :
    (∏ g ∈ s, wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.u g, i)) ^
        controlExponent N q t g) ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 (∑ g ∈ s, (controlExponent N q t g : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (pow_mem_weight_le (frobenius_lift_X_mem_weight_at_most_one p (K := PrimeCoordinates.PrimeFieldClosure p) (ι := VariableIndex2 N q d (rankBound2 N t) × Fin d) (wittLength N q t)
      (VariableIndex2.energy, i)) 0 :)
  | insert g s hg ih =>
    rw [Finset.prod_insert hg, Finset.sum_insert hg]
    have h := pow_mem_weight_le (frobenius_lift_X_mem_weight_at_most_one p (K := PrimeCoordinates.PrimeFieldClosure p) (ι := VariableIndex2 N q d (rankBound2 N t) × Fin d) (wittLength N q t)
      (VariableIndex2.u g, i)) (controlExponent N q t g)
    rw [mul_one] at h
    exact mul_mem_weightAtMost h ih

private theorem exact_weight_eval_mem_span_sup_relation_mul_weight (hRelationLemma : DerivativeVanishingOrderLoss) (hM : ¬ (p : ℤ) ∣ M)
    (hDetCoeff : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p))
    (P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin N => wittLength N q t + 1) (γ : ℝ) (hP : P ∈ exactWeight p _ _ 1 γ)
    (hGammaNonneg : 0 ≤ γ) (hγ : γ ≤ totalSize N q d t u)
    (hEvalVanish : ∀ f (e : Fin N → ℕ), e ≠ 0 → (∀ j, e j ≤ rankBound2 N t) →
      ev (PrimeCoordinates.PrimeFieldClosure p) _ (weightedHomogenizedWittFamily p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t) N e)
          (ev (PrimeCoordinates.PrimeFieldClosure p) _ (matrixWittFamily p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t) N (inverseMappedMatrix p N q d σ B i f)) P) ∈
        firstCoordinateWeightAtLeast p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t) N ((exponentScale N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - logOffset2 N q) * relationDegree N q d t +
          (wittLength N q t + 1) * (rankBound2 N t + 1)))
    (g : ControlIndex N q (rankBound2 N t)) :
    ev (PrimeCoordinates.PrimeFieldClosure p) _ (wittRowCombination p N q d t (wittLength N q t + 1) i a) P ∈
      Submodule.span (PrimeCoordinates.PrimeFieldClosure p)
          {wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.u g, i)) ^
            (controlExponent N q t g * relationDegree N q d t)} * weightAtMost p _ _ 1 ((rankBound2 N t + 1) * (γ + 1)) ⊔
        relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t + 1) (totalSize N q d t u)
          (specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t + 1)) * weightAtMost p _ _ 1 ((rankBound2 N t + 1) * (γ + 1)) := by
  classical
  haveI : CharP (PrimeCoordinates.PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeCoordinates.PrimeFieldClosure p)).injective p
  have hr0 : (0 : ℝ) ≤ (rankBound2 N t : ℝ) + 1 := by positivity
  have hr1 : (0 : ℝ) ≤ (rankBound2 N t : ℝ) := Nat.cast_nonneg _
  have hWeightMem : P ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 γ := mem_weightAtMost_iff.2 fun b hb => (mem_exactWeight_iff.1 hP b hb).le
  have hPx : ev (PrimeCoordinates.PrimeFieldClosure p) _ (wittRowCombination p N q d t (wittLength N q t + 1) i a) P ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 γ := by
    have h := ev_mem_weight_at_most_scale (fun _ : Fin N => wittLength N q t + 1)
      (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1)
      (wittRowCombination p N q d t (wittLength N q t + 1) i a) zero_le_one
      (fun j l hl => by simpa using wittRowCombination_coeff_mem p N q d t i a j hl) hWeightMem
    simpa using h
  by_cases hG : controlExponent N q t g = 0
  · rw [hG, zero_mul, pow_zero]
    refine Submodule.mem_sup_left ?_
    rw [← one_mul (ev (PrimeCoordinates.PrimeFieldClosure p) _ (wittRowCombination p N q d t (wittLength N q t + 1) i a) P)]
    exact Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) (weight_at_most_one_mono p (by nlinarith) hPx)
  set e : Fin N → ℕ := fun k => (g.2 k : ℕ) with heDef2
  have hELeKappa : ∀ k, e k ≤ rankBound2 N t := fun k => Nat.lt_succ_iff.1 (g.2 k).isLt
  have hIndexEq : controlExponent N q t g = exponentScale N q t * ((∑ k, e k) - 1) - logOffset2 N q := rfl
  have hsum : 1 ≤ ∑ k, e k := by
    by_contra h
    push_neg at h
    apply hG
    rw [hIndexEq, Nat.lt_one_iff.1 h]
    simp
  have he0 : e ≠ 0 := by
    intro h
    rw [h] at hsum
    simp at hsum
  have hSubtrahendLe : logOffset2 N q ≤ exponentScale N q t * ((∑ k, e k) - 1) := by
    by_contra h
    push_neg at h
    exact hG (by rw [hIndexEq]; omega)
  have hProdCastEq : ((controlExponent N q t g * relationDegree N q d t : ℕ) : ℝ) =
      (exponentScale N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - logOffset2 N q) * relationDegree N q d t := by
    rw [hIndexEq, Nat.cast_mul, Nat.cast_sub hSubtrahendLe, Nat.cast_mul, Nat.cast_sub hsum]
    push_cast
    ring
  have hx : ev (PrimeCoordinates.PrimeFieldClosure p) _ (wittRowCombination p N q d t (wittLength N q t + 1) i a) P =
      ev (PrimeCoordinates.PrimeFieldClosure p) _ (multiIndexInverseTwistFamily p N q d t σ B M i g a + evaluatedMultiIndexCorrection p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i g a) P :=
    DFunLike.congr_fun (ev_eq_of_truncate_eq fun j => truncate_rowCombination_decomposition p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ hM hDetCoeff i g a j) P
  have hsplit := ev_sub_low_weight_sum_mem_relation_mul (k := totalSize N q d t u) P hP hγ hr0
    (multiIndexInverseTwistFamily p N q d t σ B M i g a) (evaluatedMultiIndexCorrection p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i g a)
    (specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t + 1)) (multiIndexRelationCombination p N q d t σ B M i g a)
    (fun j l hl => composedWittMatrixFamily_coeff_mem p N q d t σ B M i g a j hl)
    (fun j l hl => scaledInverseMatrixFamily_coeff_mem p N q d t σ B M i g a j hl) (fun j => rfl)
  rw [hx, ← sub_add_cancel (ev (PrimeCoordinates.PrimeFieldClosure p) _ (multiIndexInverseTwistFamily p N q d t σ B M i g a +
    evaluatedMultiIndexCorrection p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i g a) P) (∑ I ∈ (wittAdditionPullback p _ (PrimeCoordinates.PrimeFieldClosure p) P).support with indexWeight p 1 I < 1,
      ev (PrimeCoordinates.PrimeFieldClosure p) _ (multiIndexInverseTwistFamily p N q d t σ B M i g a) (D p (PrimeCoordinates.PrimeFieldClosure p) I P) *
        ev (PrimeCoordinates.PrimeFieldClosure p) _ (evaluatedMultiIndexCorrection p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i g a) (monomial I 1))]
  refine Submodule.add_mem _ (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left ?_)
  · exact mul_le_mul' le_rfl (weight_at_most_one_mono p (by nlinarith)) hsplit
  refine Submodule.sum_mem _ fun I hI => ?_
  have hI1 : indexWeight p 1 I < 1 := (Finset.mem_filter.1 hI).2
  have hI0 : 0 ≤ indexWeight p 1 I := indexWeight_nonneg (fun _ => zero_le_one) I
  have hEvalEstimate := hRelationLemma p (PrimeCoordinates.PrimeFieldClosure p) N (rankBound2 N t) (wittLength N q t) 1 (inverseMappedMatrix p N q d σ B i g.1) e P _
    (inverseMappedMatrix_det_coeff_ne_zero (p := p) (N := N) (q := q) (d := d) σ B hDetCoeff i g.1) hELeKappa (hEvalVanish g.1 e he0 hELeKappa) I
    (by exact_mod_cast hI1.le)
  have hEvalE : ev (PrimeCoordinates.PrimeFieldClosure p) _ (weightedHomogenizedWittFamily p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t) N e)
      (ev (PrimeCoordinates.PrimeFieldClosure p) _ (matrixWittFamily p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t) N (inverseMappedMatrix p N q d σ B i g.1))
        (D p (PrimeCoordinates.PrimeFieldClosure p) I P)) ∈
      firstCoordinateWeightAtLeast p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t) N ((controlExponent N q t g * relationDegree N q d t : ℕ) : ℝ) := by
    rw [hProdCastEq]
    convert hEvalEstimate using 2
    push_cast
    ring
  have hApply := twist_matrixAction_mem_weightAtMost (p := p) (N := N) (t := t) (wittLength N q t) e hELeKappa (inverseMappedMatrix p N q d σ B i g.1)
    (mem_weightAtMost_iff.2 fun b hb => (mem_exactWeight_iff.1 (diff_mem_weight_eq I hP) b hb).le)
  obtain ⟨Q', hQ', hQBound⟩ := exists_factor_of_mem_vanishing_order p (wittLength N q t) N (controlExponent N q t g * relationDegree N q d t)
    le_rfl hEvalE hApply
  have hbase : ev (PrimeCoordinates.PrimeFieldClosure p) _ (multiIndexInverseTwistFamily p N q d t σ B M i g a) (D p (PrimeCoordinates.PrimeFieldClosure p) I P) =
      wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.u g, i)) ^
              (controlExponent N q t g * relationDegree N q d t) *
        ev (PrimeCoordinates.PrimeFieldClosure p) _ (scaledMultiIndexFamily p N q d t M i g a) Q' := by
    rw [ev_multi_index_family_eq_iterated_ev, hQ', map_mul, map_pow, ev_multi_index_origin_eq_u_coord, frobenius_lift_X_eq_zeroth_coord_pow, ← pow_mul]
  have hEvalQMem : ev (PrimeCoordinates.PrimeFieldClosure p) _ (scaledMultiIndexFamily p N q d t M i g a) Q' ∈
      weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 ((rankBound2 N t + 1) * γ) := by
    have h := ev_mem_weight_at_most_scale (fun _ : Fin (N + 1) => wittLength N q t + 1)
      (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (scaledMultiIndexFamily p N q d t M i g a) zero_le_one
      (fun k l hl => by simpa using scaledWittInputFamily_coeff_mem p N q d t M i g a k hl) hQBound
    refine weight_at_most_one_mono p ?_ h
    have : (0 : ℝ) ≤ ((controlExponent N q t g * relationDegree N q d t : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hEvalMonomialMem : ev (PrimeCoordinates.PrimeFieldClosure p) _ (evaluatedMultiIndexCorrection p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i g a) (monomial I 1) ∈
      weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 (rankBound2 N t + 1) := by
    have hMonoMem : (monomial I (1 : PrimeCoordinates.PrimeFieldClosure p)) ∈ weightAtMost p (fun _ : Fin N => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1
        (indexWeight p 1 I) := mem_weightAtMost_iff.2 fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    have h := ev_mem_weight_at_most_scale (fun _ : Fin N => wittLength N q t + 1)
      (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (evaluatedMultiIndexCorrection p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i g a) hr0
      (fun j l hl => substitutedInverseMatrixFamily_coeff_mem p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i g a j hl) hMonoMem
    exact weight_at_most_one_mono p (by nlinarith) h
  rw [hbase, mul_assoc]
  refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
  exact weight_at_most_one_mono p (by nlinarith) (mul_mem_weightAtMost hEvalQMem hEvalMonomialMem)
end type


section top

theorem exact_weight_evaluation_reduction : DerivativeLossRelationMembership := by
  intro hRelationLemma N q d t u hN hd p _ hkp R _ σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ hM hDetCoeff i a P γ hP hγ hEvalVanish
  classical
  haveI : CharP (PrimeCoordinates.PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeCoordinates.PrimeFieldClosure p)).injective p
  by_cases hP0 : P = 0
  · rw [hP0, energyWeightedEvaluation2, map_zero, mul_zero]
    exact zero_mem _
  have hGammaNonneg : 0 ≤ γ := by
    obtain ⟨b, hb⟩ := MvPolynomial.ne_zero_iff.1 hP0
    rw [← mem_exactWeight_iff.1 hP b (mem_support_iff.2 hb)]
    exact indexWeight_nonneg (fun _ => zero_le_one) b
  have hGammaLe : γ ≤ totalSize N q d t u := hγ.trans (by exact_mod_cast degree_bound_le_relation_bound N q d t u)
  have hr0 : (0 : ℝ) ≤ (rankBound2 N t : ℝ) := Nat.cast_nonneg _
  set J := relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t + 1) (totalSize N q d t u)
    (specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t + 1)) with hIndexJ
  set D : ℝ := ((rankBound2 N t : ℝ) + 1) * (γ + 1) with hD
  have hPx : ev (PrimeCoordinates.PrimeFieldClosure p) _ (wittRowCombination p N q d t (wittLength N q t + 1) i a) P ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 D := by
    have hWeightMem : P ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 γ := mem_weightAtMost_iff.2 fun b hb => (mem_exactWeight_iff.1 hP b hb).le
    have h := ev_mem_weight_at_most_scale (fun _ : Fin N => wittLength N q t + 1)
      (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1)
      (wittRowCombination p N q d t (wittLength N q t + 1) i a) zero_le_one
      (fun j l hl => by simpa using wittRowCombination_coeff_mem p N q d t i a j hl) hWeightMem
    refine weight_at_most_one_mono p ?_ h
    nlinarith
  have hc : ((M : PrimeCoordinates.PrimeFieldClosure p) ^ maxExponent2 N q t) ≠ 0 :=
    pow_ne_zero _ fun h => hM ((CharP.intCast_eq_zero_iff (PrimeCoordinates.PrimeFieldClosure p) p M).1 h)
  have h4 := pow_mem_weightAtMost_sup_of_relation p J
    (fun g => wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.u g, i)))
    (fun g => wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.A g, i)))
    (controlExponent N q t) (relationDegree N q d t) _ hc (fun g => frobenius_lift_X_mem_weight_at_most_one p _ _) (fun g => frobenius_lift_X_mem_weight_at_most_one p _ _)
    (sum_lift_mul_erased_prod_sub_mem_relations p N q d t u σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i) hPx
    (fun g => exact_weight_eval_mem_span_sup_relation_mul_weight p N q d t u σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ hRelationLemma hM hDetCoeff i a P γ hP hGammaNonneg hGammaLe hEvalVanish g)
  rw [Nat.cast_sum] at h4
  have hS0 : (0 : ℝ) ≤ ∑ g : ControlIndex N q (rankBound2 N t), (controlExponent N q t g : ℝ) :=
    Finset.sum_nonneg fun g _ => Nat.cast_nonneg _
  have hDegreeSumNonneg : (0 : ℝ) ≤ D + Fintype.card (ControlIndex N q (rankBound2 N t)) * relationDegree N q d t *
      (1 + ∑ g : ControlIndex N q (rankBound2 N t), (controlExponent N q t g : ℝ)) := by
    have hD0 : 0 ≤ D := mul_nonneg (by linarith) (by linarith)
    exact add_nonneg hD0 (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith))
  have h5 := pow_mul_mem_span_sup_of_mul_relation p J (relationDegree N q d t) hS0 hDegreeSumNonneg (frobenius_lift_X_mem_weight_at_most_one p _ _) (frobenius_lift_X_mem_weight_at_most_one p _ _)
    (prod_frobenius_lift_pow_mem_weight_at_most p N q d t i Finset.univ) (square_interp_sub_energy_prod_mem_relations p N q d t u σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i) h4
  rw [Submodule.sup_mul]
  refine span_mul_weight_sup_mono p _ _ ?_ h5
  have hcard : (Fintype.card (ControlIndex N q (rankBound2 N t)) : ℝ) = controlCount N q t := by
    simp [ControlIndex, controlCount, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hIndexSumLe : ∑ g : ControlIndex N q (rankBound2 N t), (controlExponent N q t g : ℝ) ≤ controlCount N q t * maxExponent2 N q t := by
    calc ∑ g : ControlIndex N q (rankBound2 N t), (controlExponent N q t g : ℝ) ≤ ∑ _g : ControlIndex N q (rankBound2 N t), (maxExponent2 N q t : ℝ) :=
          Finset.sum_le_sum fun g _ => by exact_mod_cast multi_index_product_exponent_le_kappa N q t g
      _ = controlCount N q t * maxExponent2 N q t := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
  have hCombinedBound : (((rankBound2 N t + 1) * (degreeProduct N q d t + 1) + (controlCount N q t + 1) * relationDegree N q d t *
      (1 + controlCount N q t * maxExponent2 N q t) + relationDegree N q d t : ℕ) : ℝ) ≤ relationMultiplierWeightBound N q d t := by
    exact_mod_cast multi_index_sum_le_evaluation_weight_bound N q d t
  push_cast at hCombinedBound
  rw [hcard, hD]
  have hT : (0 : ℝ) ≤ relationDegree N q d t := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ controlCount N q t := Nat.cast_nonneg _
  have h1 : ((rankBound2 N t : ℝ) + 1) * (γ + 1) ≤ ((rankBound2 N t : ℝ) + 1) * (degreeProduct N q d t + 1) := by
    have : γ ≤ degreeProduct N q d t := hγ
    nlinarith
  have h2 : (controlCount N q t : ℝ) * relationDegree N q d t * (1 + ∑ g : ControlIndex N q (rankBound2 N t), (controlExponent N q t g : ℝ)) ≤
      controlCount N q t * relationDegree N q d t * (1 + controlCount N q t * maxExponent2 N q t) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hn hT)
  have h3 : (relationDegree N q d t : ℝ) * (1 + ∑ g : ControlIndex N q (rankBound2 N t), (controlExponent N q t g : ℝ)) ≤
      relationDegree N q d t * (1 + controlCount N q t * maxExponent2 N q t) := mul_le_mul_of_nonneg_left (by linarith) hT
  nlinarith
end top

end ArithmeticCore.Roth2.Subspace2
