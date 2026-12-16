/- Reading edition
Assume the local Tate and Tamagawa estimates. For a globally minimal model, show that the local index
is between 1 and max(1, vₚ(Δ)). Bound the product of the indices by the number of divisors of |Δ|.
-/

module

public import P.Consequences.T.TamagawaConductorStatements

@[expose] public section

namespace ArithmeticResults

open ArithmeticResults.ConductorCount2 WeierstrassCurve

private theorem valuation_intCast_eq_padicValInt {p : ℕ} [Fact p.Prime] (n : ℤ) :
    (n : ℤ_[p]).valuation = padicValInt p n := by
  have h := PadicInt.valuation_coe (n : ℤ_[p])
  rw [PadicInt.coe_intCast, Padic.valuation_intCast] at h
  exact_mod_cast h.symm

private theorem local_index_bounds (hT : TateNormalFormExists) (hA : AdditiveDiscValuationBound)
    (hL : TamagawaIndexInvariant) (hAI : AdditiveTamagawaBound) (hN : MultiplicativeTamagawaBound)
    {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) (hW : ImportedIsGloballyMinimal W) (p : ℕ) [Fact p.Prime] :
    1 ≤ importedLocalIndex (W.baseChange ℤ_[p]) ∧
      importedLocalIndex (W.baseChange ℤ_[p]) ≤ max 1 (padicValInt p W.Δ) := by
  obtain ⟨C, κ, hu, hκ⟩ := hT W p hΔ hW
  have hDeltaEq : (C • W.baseChange ℤ_[p]).Δ = (W.Δ : ℤ_[p]) := by
    simp [variableChange_Δ, hu, baseChange, map_Δ]
  have hDeltaNe : (W.Δ : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hΔ
  rw [← hL p (W.baseChange ℤ_[p]) C]
  by_cases hI : ∃ n, κ = .importedTypeI n
  · obtain ⟨n, rfl⟩ := hI
    obtain ⟨h1, h2⟩ := hN p _ n hκ
    have hn : n ≤ padicValInt p W.Δ := by
      rw [← valuation_intCast_eq_padicValInt, ← PadicInt.mem_span_pow_iff_le_valuation _ hDeltaNe,
        Ideal.mem_span_singleton, ← hDeltaEq]
      exact hκ.1
    exact ⟨h1, h2.trans (max_le (le_max_of_le_right hn) (le_max_left _ _))⟩
  · push Not at hI
    have hne' : (C • W.baseChange ℤ_[p]).Δ ≠ 0 := hDeltaEq ▸ hDeltaNe
    obtain ⟨h1, h2⟩ := hAI p _ κ hne' hκ hI
    have h3 := (hA p _ κ hne' hκ hI).2.1
    rw [hDeltaEq, valuation_intCast_eq_padicValInt] at h3
    exact ⟨h1, h2.trans ((min_le_right _ _).trans (le_max_of_le_right (by omega)))⟩

private noncomputable def localIndexAt (W : WeierstrassCurve ℤ) (n : ℕ) : ℕ :=
  if h : n.Prime then
    haveI : Fact n.Prime := ⟨h⟩
    importedLocalIndex (W.baseChange ℤ_[n])
  else 1

private theorem localIndexAt_prime (W : WeierstrassCurve ℤ) {p : ℕ} [hp : Fact p.Prime] :
    localIndexAt W p = importedLocalIndex (W.baseChange ℤ_[p]) := by
  simp [localIndexAt, hp.out]

theorem global_index_bounds : tamagawaDivisorReduction := by
  intro hT hA hL hAI hN W hΔ hW
  have hloc (p : ℕ) [Fact p.Prime] := local_index_bounds hT hA hL hAI hN hΔ hW p
  refine ⟨fun p _ ↦ hloc p, ?_⟩
  have hsupp : Function.mulSupport (fun p : {p : ℕ // p.Prime} ↦ localIndexAt W p) ⊆
      (W.Δ.natAbs.primeFactors.subtype Nat.Prime : Set {p : ℕ // p.Prime}) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_subtype, Nat.mem_primeFactors]
    refine ⟨p.2, ?_, Int.natAbs_ne_zero.mpr hΔ⟩
    by_contra hdvd
    have : Fact (p : ℕ).Prime := ⟨p.2⟩
    have h0 : padicValInt p W.Δ = 0 := padicValNat.eq_zero_of_not_dvd hdvd
    have h := hloc p
    rw [h0] at h
    exact hp (by dsimp only; rw [localIndexAt_prime]; omega)
  have hfin : importedTamagawaProduct W = ∏ᶠ p : {p : ℕ // p.Prime}, localIndexAt W p :=
    finprod_congr fun p ↦ by simp [localIndexAt, p.2]
  rw [hfin, finprod_eq_prod_of_mulSupport_subset _ hsupp,
    Finset.prod_subtype_eq_prod_filter (localIndexAt W),
    Finset.filter_true_of_mem fun p hp ↦ Nat.prime_of_mem_primeFactors hp,
    Nat.card_divisors (Int.natAbs_ne_zero.mpr hΔ)]
  refine Finset.prod_le_prod fun p hp ↦ ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hpr⟩
  rw [localIndexAt_prime, Nat.factorization_def _ hpr]
  exact (hloc p).2.trans (max_le (Nat.le_add_left 1 _) (Nat.le_succ _))

end ArithmeticResults
