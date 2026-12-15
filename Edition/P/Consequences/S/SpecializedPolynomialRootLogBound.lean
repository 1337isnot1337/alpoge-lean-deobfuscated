/- Reading edition
Uses coefficient estimates for products of linear factors to bound the logarithmic norm of
a specialized polynomial root in terms of N, p, and the specialization values.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements
public import P.Consequences.N.NormalizedSpecializationAndRootValuations
public import P.Consequences.G.GaloisConjugatesOfModularPolynomials
public import P.Consequences.R.RootBoundForNormalizedSpecialization
import P.Consequences.C.CyclotomicSubringAutomorphismLifts
import P.Consequences.M.ModularJSurjectivityAndOrbits

@[expose] public section

namespace ArithmeticResults.DegreeTheory


open Polynomial UpperHalfPlane Real
open scoped MatrixGroups

private theorem norm_coeff_prod_linear_factors_le {ι : Type*} (S : Finset ι) (g : ι → ℂ) {M : ℝ}
    (hM : 0 ≤ M) (hg : ∀ ψ ∈ S, ‖g ψ‖ ≤ M) (i : ℕ) :
    ‖(∏ ψ ∈ S, (X - C (g ψ))).coeff i‖ ≤ (S.card.choose i : ℝ) * M ^ (S.card - i) := by
  classical
  induction S using Finset.induction_on generalizing i with
  | empty =>
    rcases i with _ | j
    · simp
    · simp [coeff_one]
  | insert a S ha ih =>
    have hS : ∀ ψ ∈ S, ‖g ψ‖ ≤ M := fun ψ h => hg ψ (Finset.mem_insert_of_mem h)
    have ha' : ‖g a‖ ≤ M := hg a (Finset.mem_insert_self a S)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, mul_comm]
    rcases i with _ | j
    · have h0 := ih hS 0
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero] at h0 ⊢
      rw [mul_coeff_zero]
      calc ‖(∏ ψ ∈ S, (X - C (g ψ))).coeff 0 * (X - C (g a)).coeff 0‖
          = ‖(∏ ψ ∈ S, (X - C (g ψ))).coeff 0‖ * ‖g a‖ := by simp
        _ ≤ M ^ S.card * M := mul_le_mul h0 ha' (norm_nonneg _) (pow_nonneg hM _)
        _ = M ^ (S.card + 1) := (pow_succ M _).symm
    · rw [coeff_mul_X_sub_C, Nat.choose_succ_succ, Nat.add_sub_add_right]
      have h1 := ih hS j
      have h2 := ih hS (j + 1)
      have h3 : (S.card.choose (j + 1) : ℝ) * M ^ (S.card - (j + 1)) * M ≤
          (S.card.choose (j + 1) : ℝ) * M ^ (S.card - j) := by
        by_cases hj : j + 1 ≤ S.card
        · rw [mul_assoc, ← pow_succ, Nat.sub_add_eq, Nat.sub_add_cancel (by omega)]
        · rw [Nat.choose_eq_zero_of_lt (by omega)]
          simp
      calc ‖(∏ ψ ∈ S, (X - C (g ψ))).coeff j - (∏ ψ ∈ S, (X - C (g ψ))).coeff (j + 1) * g a‖
          ≤ ‖(∏ ψ ∈ S, (X - C (g ψ))).coeff j‖ +
              ‖(∏ ψ ∈ S, (X - C (g ψ))).coeff (j + 1)‖ * ‖g a‖ := by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_mul]
        _ ≤ (S.card.choose j : ℝ) * M ^ (S.card - j) +
              (S.card.choose (j + 1) : ℝ) * M ^ (S.card - (j + 1)) * M := by
            gcongr
        _ ≤ ((S.card.choose j + S.card.choose (j + 1) : ℕ) : ℝ) * M ^ (S.card - j) := by
            push_cast
            linarith

theorem log_norm_specialized_root_le {p : ℕ} [Fact p.Prime] (hp : 10 ^ 40 ≤ p)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomicIntegers p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomicIntegers p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ModularExpansionData t N A r b β n m R)
    (Q : Polynomial (MvPolynomial (Fin 2) (cyclotomicIntegers p))) (hQ : Q.Monic)
    (hφ : ∀ σ : cyclotomicIntegers p ≃+* cyclotomicIntegers p,
      ∃ φ : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p),
        (∀ ψ, ψ.det = t → (φ ψ).det = t) ∧
        ∀ z₁ z₂ : ℍ, Q.map (MvPolynomial.eval₂Hom ((cyclotomicIntegers p).subtype.comp σ.toRingHom)
            ![modularJ z₁, modularJ z₂]) =
          ∏ ψ ∈ Finset.univ.filter (fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t),
            (X - C (R (φ ψ) z₁ z₂)))
    (E : Subfield ℂ) (hE : ∀ x ∈ cyclotomicIntegers p, x ∈ E) (x₀ x₁ y : E) (e : ℕ)
    (hDivEq2 : ∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣
      (specializeFirstVariable (cyclotomicToSubfield p E hE) Q x₀).coeff i)
    (hy : (normalizedSpecialization2 (specializeFirstVariable (cyclotomicToSubfield p E hE) Q x₀) x₁ e).IsRoot y) (s : E →+* ℂ) :
    log ‖s y‖ ≤ 10 ^ 30 * ((2 * N : ℕ) : ℝ) * (log⁺ ‖s x₀‖ + log⁺ ‖s x₁‖ + log p ^ 3) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_cyclotomic_aut_of_embedding E hE s
  obtain ⟨φ, hPhiSpec20, hMemR⟩ := hφ σ
  set S := Finset.univ.filter (fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t) with hS4
  set P := specializeFirstVariable (cyclotomicToSubfield p E hE) Q x₀ with hPEq
  have hPm : P.Monic := hQ.map _
  have hPdeg : P.natDegree = Q.natDegree := hQ.natDegree_map _
  set P' := P.map (mapRingHom s) with hPPrimeDef
  have hPPrimeMonic : P'.Monic := hPm.map _
  have hPPrimeDegree : P'.natDegree = Q.natDegree := by rw [hPm.natDegree_map, hPdeg]
  have hy' : (normalizedSpecialization2 P' (s x₁) e).IsRoot (s y) := by
    have := hy.map (f := s)
    rwa [map_normalized_specialization] at this
  have hRealization : ∀ u : ℂ, (Polynomial.evalRingHom u).comp ((mapRingHom s).comp
      (MvPolynomial.eval₂Hom (Polynomial.C.comp (cyclotomicToSubfield p E hE))
        ![Polynomial.C x₀, Polynomial.X])) =
      MvPolynomial.eval₂Hom ((cyclotomicIntegers p).subtype.comp σ.toRingHom) ![s x₀, u] := by
    intro u
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa [cyclotomicToSubfield] using hσ a.1 a.2
    · intro i
      fin_cases i <;> simp
  have hcoeff : ∀ i (z₀ z : ℍ), modularJ z₀ = s x₀ →
      (P'.coeff i).eval (modularJ z) = (∏ ψ ∈ S, (X - C (R (φ ψ) z₀ z))).coeff i := by
    intro i z₀ z h0
    rw [← hMemR z₀ z, coeff_map, h0, ← hRealization (modularJ z)]
    rw [coeff_map, hPEq, specializeFirstVariable, coeff_map]
    rfl
  obtain ⟨z₀, hz₀⟩ := j_surjective_and_orbits.1 (s x₀)
  have hQProp : Q.natDegree = S.card := by
    have h := congrArg Polynomial.natDegree (hMemR z₀ z₀)
    rwa [hQ.natDegree_map, natDegree_finsetProd_X_sub_C_eq_card] at h
  have hSp : (S.card : ℝ) ≤ (p : ℝ) ^ 4 := by
    have : S.card ≤ p ^ 4 := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_univ]
      change Fintype.card (Fin 2 → Fin 2 → ZMod p) ≤ p ^ 4
      simp [ZMod.card, ← pow_mul]
    exact_mod_cast this
  set L := log⁺ ‖s x₀‖ + log⁺ ‖s x₁‖ + log 2 + log p ^ 3 with hLDef
  set M := exp (10 ^ 30 * N * L) with hMDef
  have hMBound : 0 ≤ M := (exp_pos _).le
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hSqrtBound2 : ∀ z : ℍ, ‖modularJ z - s x₁‖ = 1 → ∀ ψ ∈ S, ‖R (φ ψ) z₀ z‖ ≤ M := by
    intro z hz ψ hψ
    have hDetAux4 : (φ ψ).det = t := hPhiSpec20 ψ (Finset.mem_filter.1 hψ).2
    have hAtomCount2 := hR.size (φ ψ) z₀ z hDetAux4
    have hu : log⁺ ‖modularJ z‖ ≤ log⁺ ‖s x₁‖ + log 2 := by
      have hle : ‖modularJ z‖ ≤ ‖s x₁‖ + 1 := by
        calc ‖modularJ z‖ = ‖(modularJ z - s x₁) + s x₁‖ := by rw [sub_add_cancel]
          _ ≤ ‖modularJ z - s x₁‖ + ‖s x₁‖ := norm_add_le _    _
          _ = ‖s x₁‖ + 1 := by rw [hz, add_comm]
      calc log⁺ ‖modularJ z‖ ≤ log⁺ (‖s x₁‖ + 1) :=
            posLog_le_posLog (by linarith [norm_nonneg (modularJ z)]) hle
        _ ≤ log 2 + log⁺ ‖s x₁‖ + log⁺ 1 := posLog_add
        _ = log⁺ ‖s x₁‖ + log 2 := by rw [posLog_one]; ring
    by_cases h0 : R (φ ψ) z₀ z = 0
    · rw [h0, norm_zero]
      exact hMBound
    · rw [← exp_log (norm_pos_iff.2 h0), hMDef]
      apply exp_le_exp.2
      rw [hz₀] at hAtomCount2
      refine hAtomCount2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [hLDef]
      linarith
  have hUnitRelation : ∀ i, (X - C (s x₁)) ^ ((P'.natDegree - i) * e) ∣ P'.coeff i := by
    intro i
    rw [hPPrimeDegree, hPPrimeDef, coeff_map, coe_mapRingHom]
    simpa [Polynomial.map_pow, Polynomial.map_sub] using Polynomial.map_dvd s (hDivEq2 i)
  have hBoundary3 : ∀ i (u : ℂ), ‖u - s x₁‖ = 1 →
      ‖(P'.coeff i).eval u‖ ≤ (P'.natDegree.choose i : ℝ) * M ^ (P'.natDegree - i) := by
    intro i u hu
    obtain ⟨z, rfl⟩ := j_surjective_and_orbits.1 u
    rw [hcoeff i z₀ z hz₀, hPPrimeDegree, hQProp]
    exact norm_coeff_prod_linear_factors_le S _ hMBound (hSqrtBound2 z hu) i
  have hbound := norm_root_normalized_specialization_le hPPrimeMonic (s x₁) e M hMBound hUnitRelation hBoundary3 (s y) hy'
  rw [hPPrimeDegree, hQProp] at hbound
  have hpLarge : (8 : ℝ) ≤ p := by
    have : 8 ≤ p := le_trans (by norm_num) hp
    exact_mod_cast this
  have hLogP3 : 2 ≤ log p := by
    have hAuxBound : log 8 = 3 * log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
    have := log_le_log (by norm_num) hpLarge
    linarith [log_two_gt_d9]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hR.pos.1
  have hA : 0 ≤ log⁺ ‖s x₀‖ := posLog_nonneg
  have hB : 0 ≤ log⁺ ‖s x₁‖ := posLog_nonneg
  have hLogTwo3 : log 2 < 1 := by linarith [log_two_lt_d9]
  have hLogProdQPrime : 0 < log 2 := by linarith [log_two_gt_d9]
  have hNAux3 : 0 ≤ 10 ^ 30 * ((2 * N : ℕ) : ℝ) * (log⁺ ‖s x₀‖ + log⁺ ‖s x₁‖ + log p ^ 3) := by
    positivity
  by_cases hsy : s y = 0
  · rw [hsy, norm_zero, log_zero]
    exact hNAux3
  have hpos : 0 < ‖s y‖ := norm_pos_iff.2 hsy
  have hp0 : (0 : ℝ) < p := by linarith
  calc log ‖s y‖ ≤ log (2 * (p : ℝ) ^ 4 * M) := by
        refine log_le_log hpos (hbound.trans ?_)
        gcongr
    _ = log 2 + 4 * log p + 10 ^ 30 * N * L := by
        rw [log_mul (by positivity) (exp_pos _).ne', log_mul (by norm_num) (by positivity),
          log_pow, log_exp]
        push_cast
        ring
    _ ≤ 10 ^ 30 * ((2 * N : ℕ) : ℝ) * (log⁺ ‖s x₀‖ + log⁺ ‖s x₁‖ + log p ^ 3) := by
        rw [hLDef]
        push_cast
        have hsq : 4 ≤ log p ^ 2 := by nlinarith
        have hp3 : 4 * log p ≤ log p ^ 3 := by
          have := mul_le_mul_of_nonneg_right hsq (by linarith : (0 : ℝ) ≤ log p)
          linarith [show log p ^ 3 = log p ^ 2 * log p by ring]
        have hLogCube2 : 8 ≤ log p ^ 3 := by linarith
        have hK : (2 : ℝ) ≤ 10 ^ 30 * N := by nlinarith
        have hK0 : (0 : ℝ) ≤ 10 ^ 30 * N := by linarith
        have f1 := mul_le_mul_of_nonneg_left hp3 hK0
        have f2 := mul_le_mul_of_nonneg_left hLogCube2 hK0
        have hCombined3 := mul_le_mul_of_nonneg_right hK (by linarith : (0 : ℝ) ≤ log p)
        have hConstraint := mul_le_mul_of_nonneg_left hLogTwo3.le hK0
        have hSpec12 : 0 ≤ 10 ^ 30 * (N : ℝ) * (log⁺ ‖s x₀‖ + log⁺ ‖s x₁‖) := by positivity
        nlinarith

end ArithmeticResults.DegreeTheory
