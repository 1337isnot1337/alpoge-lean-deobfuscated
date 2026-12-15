/- Reading edition
For a σ-stable unit subgroup between congruence levels at primes above p, the σ action on
its quotient has finite Tate cohomology and Herbrand quotient equal to order over the
number of primes above.
-/

import Mathlib
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.C.CyclicTateCohomologyQuotient
import P.Analytic.H.HerbrandQuotientShortExactSequence
import P.Analytic.H.HerbrandQuotientOfFiniteModule
import P.Analytic.S.SUnitHerbrandSetup
import P.Analytic.P.PermutationModuleHerbrandQuotient
import P.Analytic.C.CyclicPermutationOfPrimesAbove
import P.Analytic.E.EquivariantPrimeValuationMap
import P.Analytic.P.PrimePowerLocalUnitIndex

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace CyclicFiltration

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

open Deduction2.RayNormReciprocity.CyclicCohomology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma restrictAddEnd_pow_apply2 {B : Type*} [AddCommGroup B] (ψ : AddMonoid.End B)
    (H : AddSubgroup B) (h : ∀ x ∈ H, ψ x ∈ H) (n : ℕ) (a : H) :
    (((Deduction2.RayNormReciprocity.NormIndex.PrimeSet.restrictAddEnd ψ H h) ^ n) a : B) = (ψ ^ n) a := by
  induction n generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, pow_succ]
    show (((Deduction2.RayNormReciprocity.NormIndex.PrimeSet.restrictAddEnd ψ H h) ^ m)
      (Deduction2.RayNormReciprocity.NormIndex.PrimeSet.restrictAddEnd ψ H h a) : B) = (ψ ^ m) (ψ a)
    rw [ih]
    rfl

theorem herbrandQuotient_unit_quotient_eq (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ)
    (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (W : Subgroup Mˣ)
    (hStable6 : ∀ w ∈ W, Units.map (σ : M →* M) w ∈ W)
    (hLeUnitGroup : ∀ Q : Ideal (𝓞 M), Q.IsMaximal → Q.under (𝓞 K) = p → W ≤ localCongruenceSubgroup M Q 0)
    (hExistsLevel : ∃ k : ℕ,
      (⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), localCongruenceSubgroup M Q k) ≤ W) :
    hasFiniteTateCohomology (toAdditiveEnd (QuotientGroup.map W W (Units.map (σ : M →* M)) fun w hw => hStable6 w hw))
        (orderOf σ) ∧
      herbrandQuotient (toAdditiveEnd (QuotientGroup.map W W (Units.map (σ : M →* M)) fun w hw => hStable6 w hw))
        (orderOf σ) = ((orderOf σ / primesAboveCount K M p : ℕ) : ℚ) := by
  obtain ⟨π, hπ, hPiAux, hStepError, hfin, hgPos, hPiFinal⟩ := PrimesAbove.exists_transitive_perm_primesAbove σ hσ p hp
  obtain ⟨φ, hPhiSpec, hPhiComm, hPhiProp⟩ := PrimesAbove.exists_equivariant_valuation_map σ p hp π hπ
  obtain ⟨k, hk⟩ := hExistsLevel
  set n := orderOf σ with hnDef
  have hn : 0 < n := orderOf_pos σ
  set sigmaQuotMap : Mˣ ⧸ W →* Mˣ ⧸ W := QuotientGroup.map W W (Units.map (σ : M →* M)) fun w hw => hStable6 w hw
    with hSigmaMap
  have hWLeKer : W ≤ φ.ker := by
    intro w hw
    rw [MonoidHom.mem_ker, hPhiComm]
    intro Q
    exact hLeUnitGroup Q.1 Q.2.1 Q.2.2 hw
  set L : Mˣ ⧸ W →* Multiplicative ({Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → ℤ) :=
    QuotientGroup.lift W φ hWLeKer with hL
  let valuationMap : Additive (Mˣ ⧸ W) →+ ({Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → ℤ) :=
    { toFun := fun x => Multiplicative.toAdd (L (Additive.toMul x))
      map_zero' := by simp
      map_add' := fun x y => by simp }
  have hgB : ∀ x : Mˣ, valuationMap (Additive.ofMul (QuotientGroup.mk x)) = Multiplicative.toAdd (φ x) := by
    intro x
    rfl
  have hMapMk : ∀ x : Mˣ, toAdditiveEnd sigmaQuotMap (Additive.ofMul (QuotientGroup.mk x)) =
      Additive.ofMul (QuotientGroup.mk (Units.map (σ : M →* M) x)) := fun x => rfl
  have hPowMapMk : ∀ (m : ℕ) (x : Mˣ), ((toAdditiveEnd sigmaQuotMap) ^ m) (Additive.ofMul (QuotientGroup.mk x)) =
      Additive.ofMul (QuotientGroup.mk (Units.map (((σ ^ m : Gal(M/K)) : M →* M)) x)) := by
    intro m
    induction m with
    | zero =>
      intro x
      have : Units.map (((σ ^ 0 : Gal(M/K)) : M →* M)) x = x := by
        ext
        simp
      rw [this]
      rfl
    | succ m ih =>
      intro x
      rw [pow_succ]
      show ((toAdditiveEnd sigmaQuotMap) ^ m) (toAdditiveEnd sigmaQuotMap (Additive.ofMul (QuotientGroup.mk x))) = _
      rw [hMapMk, ih]
      congr 2
  have hB : (toAdditiveEnd sigmaQuotMap) ^ n = 1 := by
    ext b
    induction b using QuotientGroup.induction_on with
    | H x =>
      show ((toAdditiveEnd sigmaQuotMap) ^ n) (Additive.ofMul (QuotientGroup.mk x)) = Additive.ofMul (QuotientGroup.mk x)
      rw [hPowMapMk]
      congr 2
      ext
      simp [hnDef, pow_orderOf_eq_one]
  have hGridComm : ∀ b, valuationMap (toAdditiveEnd sigmaQuotMap b) = Deduction2.RayNormReciprocity.NormIndex.PrimeSet.permComposeEnd π (valuationMap b) := by
    intro b
    induction b using QuotientGroup.induction_on with
    | H x =>
      show valuationMap (toAdditiveEnd sigmaQuotMap (Additive.ofMul (QuotientGroup.mk x))) =
        Deduction2.RayNormReciprocity.NormIndex.PrimeSet.permComposeEnd π (valuationMap (Additive.ofMul (QuotientGroup.mk x)))
      rw [hMapMk, hgB, hgB, hPhiProp]
      rfl
  set A : AddSubgroup (Additive (Mˣ ⧸ W)) := valuationMap.ker with hADef2
  have hAStable : ∀ a ∈ A, toAdditiveEnd sigmaQuotMap a ∈ A := by
    intro a ha
    rw [AddMonoidHom.mem_ker] at ha ⊢
    rw [hGridComm, ha, map_zero]
  set σA := Deduction2.RayNormReciprocity.NormIndex.PrimeSet.restrictAddEnd (toAdditiveEnd sigmaQuotMap) A hAStable with hSigmaAux4
  have hA : σA ^ n = 1 := by
    refine AddMonoidHom.ext fun a => Subtype.ext ?_
    have h := restrictAddEnd_pow_apply2 (toAdditiveEnd sigmaQuotMap) A hAStable n a
    rw [hB] at h
    exact h
  have hAFinite : Finite A := by
    have := PrimesAbove.finiteIndex_primes_above_congruence (K := K) (M := M) p hp k
    let U := ⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), localCongruenceSubgroup M Q 0
    let V := ⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), localCongruenceSubgroup M Q k
    let unitsToQuot : U →* Mˣ ⧸ W := (QuotientGroup.mk' W).comp U.subtype
    have hV : V.subgroupOf U ≤ unitsToQuot.ker := by
      intro u hu
      rw [Subgroup.mem_subgroupOf] at hu
      rw [MonoidHom.mem_ker]
      exact (QuotientGroup.eq_one_iff _).mpr (hk hu)
    let liftMap := QuotientGroup.lift (V.subgroupOf U) unitsToQuot hV
    have hrange : (Additive.ofMul '' Set.range liftMap).Finite := (Set.finite_range liftMap).image _
    have hsub : (A : Set (Additive (Mˣ ⧸ W))) ⊆ Additive.ofMul '' Set.range liftMap := by
      intro a ha
      induction a using QuotientGroup.induction_on with
      | H x =>
        have h0 : valuationMap (Additive.ofMul (QuotientGroup.mk x)) = 0 := AddMonoidHom.mem_ker.mp ha
        rw [hgB] at h0
        have h1 : φ x = 1 := h0
        have hx : x ∈ U := by
          rw [Subgroup.mem_iInf]
          intro Q
          rw [Subgroup.mem_iInf]
          intro hQ
          exact (hPhiComm x).mp h1 ⟨Q, hQ⟩
        exact ⟨QuotientGroup.mk x, ⟨QuotientGroup.mk ⟨x, hx⟩, rfl⟩, rfl⟩
    exact (hrange.subset hsub).to_subtype
  have := hAFinite
  have := hfin
  have hIdealNonempty : Nonempty {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} :=
    (Nat.card_pos_iff.mp hgPos).1
  have hAApp := Deduction2.RayNormReciprocity.CyclicCohomology.herbrandQuotient_finite_eq_one σA n hA
  have hNonexcApp := Deduction2.RayNormReciprocity.NormIndex.PrimeSet.herbrandQuotient_permutation_module π n hn hPiAux (fun _ => ())
    (fun _ => rfl) (fun _ => ⟨hIdealNonempty.some, rfl⟩) (fun x y _ => hStepError x y)
  have hgsurj : Function.Surjective valuationMap := by
    intro v
    obtain ⟨x, hx⟩ := hPhiSpec (Multiplicative.ofAdd v)
    exact ⟨Additive.ofMul (QuotientGroup.mk x), by rw [hgB, hx]; rfl⟩
  have hExact : Function.Exact A.subtype valuationMap := by
    intro y
    constructor
    · intro h
      exact ⟨⟨y, h⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact a.2
  have hex := (Deduction2.RayNormReciprocity.CyclicCohomology.herbrandQuotient_mul_of_short_exact σA (toAdditiveEnd sigmaQuotMap) (Deduction2.RayNormReciprocity.NormIndex.PrimeSet.permComposeEnd π)
    n A.subtype valuationMap Subtype.val_injective hgsurj hExact (fun a => rfl) hGridComm hA hB hNonexcApp.1).1
    hAApp.1 hNonexcApp.2.1
  refine ⟨hex.1, ?_⟩
  rw [hex.2, hAApp.2, hNonexcApp.2.2, one_mul, Fintype.prod_unique]
  have hc : Nat.card {x : {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} //
      (fun _ => ()) x = (default : Unit)} = primesAboveCount K M p :=
    Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => rfl))
  rw [hc, Nat.cast_div hPiFinal (by exact_mod_cast hgPos.ne')]

end CyclicFiltration

end NormIndex

end RayNormReciprocity

end Deduction2
