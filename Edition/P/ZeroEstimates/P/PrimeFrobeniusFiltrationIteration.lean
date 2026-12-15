/- Reading edition
Shows that iterated prime Frobenius preserves finite degree, norms, and pairings with
constant lifts, describes its action on fibers, and scales degree by pʲ.
-/

module
public import P.ZeroEstimates.I.IteratedFrobeniusFiltrationIdentities
public import P.ZeroEstimates.P.ProjectiveFiltrationReduction

@[expose] public section

noncomputable section

open scoped NNReal

namespace ZeroEstimates.Field.Quantitative2.LowerBound.PrimeFrobeniusIteration

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field ZeroEstimates.Field.LowerBound

variable {P : Nat.Primes} {M : FiniteRankModel.{0} (algClosureZMod P)} (j : ℕ)

theorem hasFiniteDegree {ξ : ProjectiveFiltration (primeFrobeniusData P) M} (hξ : ξ.HasFiniteDegree2) :
    ((ProjectiveFiltration.iterateFrobenius2 (Λ := primeFrobeniusData P) (M := M))^[j] ξ).HasFiniteDegree2 := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact finiteDegree_iterate_frobenius (K := algClosureZMod P) (p := (P : ℕ)) j hξ

theorem eval2 (ξ : ProjectiveFiltration (primeFrobeniusData P) M) (s : OnePoint (algClosureZMod P)) :
    ((ProjectiveFiltration.iterateFrobenius2 (Λ := primeFrobeniusData P) (M := M))^[j] ξ).eval2 s = ξ.eval2 ((primeFrobeniusData P).up j s) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact up_add_eq_up_comp (K := algClosureZMod P) (p := (P : ℕ)) j ξ s

theorem norm_eq2 (ξ : ProjectiveFiltration (primeFrobeniusData P) M) : norm2 ((ProjectiveFiltration.iterateFrobenius2 (Λ := primeFrobeniusData P) (M := M))^[j] ξ) = norm2 ξ := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact norm_iterate_frobenius (K := algClosureZMod P) (p := (P : ℕ)) j ξ

theorem gram_iterate_frobenius_constant_lift (ξ : ProjectiveFiltration (primeFrobeniusData P) M) (y : M.F) :
    pairing2 ((ProjectiveFiltration.iterateFrobenius2 (Λ := primeFrobeniusData P) (M := M))^[j] ξ) (ProjectiveFiltration.constantLift (primeFrobeniusData P) y) = pairing2 ξ (ProjectiveFiltration.constantLift (primeFrobeniusData P) y) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact gram_iterate_frobenius_constantLift (K := algClosureZMod P) (p := (P : ℕ)) j ξ y

theorem local_pairing_eq2 (ξ : ProjectiveFiltration (primeFrobeniusData P) M) (s : OnePoint (algClosureZMod P)) (z : M.F) (r : ℝ≥0) :
    ProjectiveFiltration.localPairing s (r • z) ((ProjectiveFiltration.iterateFrobenius2 (Λ := primeFrobeniusData P) (M := M))^[j] ξ) =
      (P : ℝ) ^ j * ProjectiveFiltration.localPairing ((primeFrobeniusData P).up j s) ((r / (((P : ℕ) ^ j : ℕ) : ℝ≥0)) • z) ξ := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hP : (((P : ℕ) ^ j : ℕ) : ℝ≥0) ≠ 0 := by
    have := P.2.pos
    positivity
  have hr : r • z = (((P : ℕ) ^ j : ℕ) : ℝ≥0) • ((r / (((P : ℕ) ^ j : ℕ) : ℝ≥0)) • z) := by
    rw [← mul_smul, mul_div_cancel₀ _ hP]
  rw [hr]
  have h := localPairing_scaled_iterate_frobenius (K := algClosureZMod P) (p := (P : ℕ)) j ξ s ((r / (((P : ℕ) ^ j : ℕ) : ℝ≥0)) • z)
  rw [frobenius_q_eq_p] at h
  exact h

theorem up_zero : (primeFrobeniusData P).up j ((0 : algClosureZMod P) : OnePoint (algClosureZMod P)) = ((0 : algClosureZMod P) : OnePoint (algClosureZMod P)) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h := iterate_up_coe_eq_pow (K := algClosureZMod P) (p := (P : ℕ)) j (0 : algClosureZMod P)
  rw [zero_pow (pow_ne_zero _ P.2.ne_zero)] at h
  exact h

theorem up_pointToModel_eq (a : algClosureZMod P) :
    (primeFrobeniusData P).up j (a : OnePoint (algClosureZMod P)) = ((a ^ ((P : ℕ) ^ j) : algClosureZMod P) : OnePoint (algClosureZMod P)) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact iterate_up_coe_eq_pow (K := algClosureZMod P) (p := (P : ℕ)) j a

theorem up_infty : (primeFrobeniusData P).up j (OnePoint.infty : OnePoint (algClosureZMod P)) = OnePoint.infty := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact frobenius_up_infty (K := algClosureZMod P) (p := (P : ℕ)) j

theorem eq_of_definition {ξ : ProjectiveFiltration (primeFrobeniusData P) M} (hξ : ξ.HasFiniteDegree2) :
    ((ProjectiveFiltration.iterateFrobenius2 (Λ := primeFrobeniusData P) (M := M))^[j] ξ).degree4 = (P : ℝ) ^ j * ξ.degree4 := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h := pull_degree_eq (K := algClosureZMod P) (p := (P : ℕ)) j hξ
  rw [frobenius_q_eq_p] at h
  exact h

end ZeroEstimates.Field.Quantitative2.LowerBound.PrimeFrobeniusIteration
