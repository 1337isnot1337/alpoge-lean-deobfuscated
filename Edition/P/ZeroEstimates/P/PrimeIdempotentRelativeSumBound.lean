/- Reading edition
Establishes orthogonality inclusions between idempotent submodule families at distinct
primes above a rational prime and bounds the sum of localized relative distances by the
global relative distance.
-/

module
public import P.ZeroEstimates.I.IdempotentSplittingDistributivity

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem regSmul_base_pow_le2 (a : O) : regSmul T ω a (T.o.pow (κ × D)) ≤ T.o.pow (κ × D) := by
  have h := ClosedSubmoduleTheory.map_shifted_unit_le (T := T) (0 : ℝ) (reg2 ω (a • (1 : Matrix κ κ O)))
  rw [Closed2.shift_zero Closed2.base_pow_mem_closed] at h
  exact h

theorem regSmul_le_of_sub_mem_pow_span {P : Nat.Primes} (hT : T.isPadicScaling P) {a b : O} (N : ℕ)
    (h : a - b ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    regSmul T ω a (T.o.pow (κ × D)) ≤ regSmul T ω b (T.o.pow (κ × D)) ⊔ T.scale2 N (T.o.pow (κ × D)) := by
  have h2 := EvaluationDefects.map_le_sup_of_entrywise_dvd_sub (T := T) hT (c := ((P : ℕ) : ℤ) ^ N)
    (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero))
    (t := reg2 ω (a • (1 : Matrix κ κ O))) (t' := reg2 ω (b • (1 : Matrix κ κ O)))
    (fun k i => pow_dvd_reg_smul_sub ω h k i) (le_refl (T.o.pow (κ × D)))
  rw [padicValInt_prime_pow] at h2
  exact h2

theorem regSmul_le_shift_of_mem_pow_span {P : Nat.Primes} (hT : T.isPadicScaling P) {a : O} (N : ℕ)
    (h : a ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    regSmul T ω a (T.o.pow (κ × D)) ≤ T.scale2 N (T.o.pow (κ × D)) := by
  refine (regSmul_le_of_sub_mem_pow_span T ω hT (b := 0) N (by rwa [sub_zero])).trans (sup_le ?_ le_rfl)
  rw [regSmul_zero]
  exact bot_le

theorem idempotentFamily_le_compl_of_ne_prime [IsDedekindDomain O] {P : Nat.Primes} (hT : T.isPadicScaling P)
    (hPowMem19 : ∀ (N : ℕ) (a : O), (∀ 𝔔 : Ideal O, 𝔔.IsPrime → ((P : ℕ) : O) ∈ 𝔔 → a ∈ 𝔔 ^ N) →
      a ∈ Ideal.span {((P : ℕ) : O) ^ N})
    {𝔓 ideal2 : Ideal O} [𝔓.IsPrime] [ideal2.IsPrime] (hP' : ((P : ℕ) : O) ∈ ideal2) (hNonzero : ideal2 ≠ 𝔓) {ε ε' : ℕ → O}
    (hε : IsApproxIdempotentSeq P ε) (hkAux4 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (𝔔 : Ideal O), 𝔔.IsPrime → ((P : ℕ) : O) ∈ 𝔔 → 𝔔 ≠ 𝔓 → ε N ∈ 𝔔 ^ N)
    (hε' : IsApproxIdempotentSeq P ε') (hEpsPrimeLeOne : ∀ N : ℕ, ε' N - 1 ∈ ideal2 ^ N)
    (hε'0 : ∀ (N : ℕ) (𝔔 : Ideal O), 𝔔.IsPrime → ((P : ℕ) : O) ∈ 𝔔 → 𝔔 ≠ ideal2 → ε' N ∈ 𝔔 ^ N)
    {v u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hWitness : IsIdempotentFamily2 T ω ε' v)
    (hu' : IsIdempotentFamily2 T ω (fun N => 1 - ε N) u') :
    v κ ≤ u' κ := by
  have hProdMemPowSpan : ∀ N : ℕ, ε' N * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N} := fun N =>
    hPowMem19 N _ fun 𝔔 hPrime18 hPMemQ => by
      by_cases h : 𝔔 = 𝔓
      · have hPMemIdeal : ((P : ℕ) : O) ∈ 𝔓 := h ▸ hPMemQ
        rw [h]
        exact Ideal.mul_mem_right _ _ (hε'0 N 𝔓 inferInstance hPMemIdeal hNonzero.symm)
      · exact Ideal.mul_mem_left _ _ (hε0 N 𝔔 hPrime18 hPMemQ h)
  refine Closed2.le_of_le_joinShiftedUnit (hWitness κ).1 (hu' κ).1 fun N => ?_
  show v κ ≤ u' κ ⊔ T.scale2 (N : ℝ) (T.o.pow (κ × D))
  rw [(hu' κ).2 N]
  show v κ ≤ regSmul T ω (1 - ε N) (T.o.pow (κ × D)) ⊔ T.scale2 (N : ℝ) (T.o.pow (κ × D))
  have hv1 : v κ ≤ regSmul T ω (ε' N) (T.o.pow (κ × D)) ⊔ T.scale2 (N : ℝ) (T.o.pow (κ × D)) := by
    rw [← (hWitness κ).2 N]
    exact le_sup_left
  refine hv1.trans (sup_le ?_ le_sup_right)
  calc regSmul T ω (ε' N) (T.o.pow (κ × D))
      ≤ regSmul T ω (ε' N) (regSmul T ω (1 - ε N) (T.o.pow (κ × D)) ⊔ regSmul T ω (ε N) (T.o.pow (κ × D))) :=
        regSmul_mono T ω _ (le_regSmul_sup_of_add_eq_one T ω (1 - ε N) (ε N) (sub_add_cancel _ _) _)
    _ = regSmul T ω ((1 - ε N) * ε' N) (T.o.pow (κ × D)) ⊔ regSmul T ω (ε' N * ε N) (T.o.pow (κ × D)) := by
        rw [regSmul_sup, regSmul_regSmul, regSmul_regSmul, mul_comm (ε' N) (1 - ε N)]
    _ ≤ regSmul T ω (1 - ε N) (T.o.pow (κ × D)) ⊔ T.scale2 (N : ℝ) (T.o.pow (κ × D)) := by
        refine sup_le_sup ?_ (regSmul_le_shift_of_mem_pow_span T ω hT N (hProdMemPowSpan N))
        rw [← regSmul_regSmul]
        exact regSmul_mono T ω _ (regSmul_base_pow_le2 T ω _)

theorem isScalarInvariant_inf2 {S S' : T.Sub (κ × D)} (hS : IsScalarInvariant T ω S) (hS' : IsScalarInvariant T ω S') :
    IsScalarInvariant T ω (S ⊓ S') := fun a =>
  (SubmoduleModel.Sub.map_inf_le2 _ _ _).trans (inf_le_inf (hS a) (hS' a))

theorem sum_rel_inf_idempotentFamily_le [IsDedekindDomain O] {P : Nat.Primes} (hT : T.isPadicScaling P)
    (hPowMem19 : ∀ (N : ℕ) (a : O), (∀ 𝔔 : Ideal O, 𝔔.IsPrime → ((P : ℕ) : O) ∈ 𝔔 → a ∈ 𝔔 ^ N) →
      a ∈ Ideal.span {((P : ℕ) : O) ^ N})
    (s : Finset (Ideal O)) (hs : ∀ 𝔓 ∈ s, 𝔓.IsPrime ∧ ((P : ℕ) : O) ∈ 𝔓) (ε : Ideal O → ℕ → O)
    (hε : ∀ 𝔓 ∈ s, IsApproxIdempotentSeq P (ε 𝔓)) (hkAux4 : ∀ 𝔓 ∈ s, ∀ N : ℕ, ε 𝔓 N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ 𝔓 ∈ s, ∀ (N : ℕ) (𝔔 : Ideal O), 𝔔.IsPrime → ((P : ℕ) : O) ∈ 𝔔 → 𝔔 ≠ 𝔓 → ε 𝔓 N ∈ 𝔔 ^ N)
    (u : Ideal O → ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)) (hu : ∀ 𝔓 ∈ s, IsIdempotentFamily2 T ω (ε 𝔓) (u 𝔓))
    (S S' : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (hSubAdmissible : IsScalarInvariant T ω S) (hSo : S ≤ T.o.pow (κ × D))
    (hS' : S' ∈ T.C (κ × D)) (hSPrimeCondition : IsScalarInvariant T ω S') (hSPrimeLePow : S' ≤ T.o.pow (κ × D)) :
    ∑ 𝔓 ∈ s, T.rel (S ⊓ u 𝔓 κ) (S' ⊓ u 𝔓 κ) ≤ T.rel S S' := by
  classical
  revert S S' hS hSubAdmissible hSo hS' hSPrimeCondition hSPrimeLePow hs hε hkAux4 hε0 hu
  induction s using Finset.induction_on with
  | empty => intros; simp
  | @insert 𝔓 s hPMem2 ih =>
    intro hs hε hkAux4 hε0 hu S S' hS hSubAdmissible hSo hS' hSPrimeCondition hSPrimeLePow
    have hMemInsert : 𝔓 ∈ insert 𝔓 s := Finset.mem_insert_self _ _
    have ms : ∀ 𝔔 ∈ s, 𝔔 ∈ insert 𝔓 s := fun 𝔔 h => Finset.mem_insert_of_mem h
    haveI : 𝔓.IsPrime := (hs 𝔓 hMemInsert).1
    obtain ⟨u', hu'⟩ := exists_idempotentFamily T ω hT (isApproxIdempotentSeq_one_sub (hε 𝔓 hMemInsert))
    have hIdealAux := idempotentFamily_sat_and_invariant T ω hT (isApproxIdempotentSeq_one_sub (hε 𝔓 hMemInsert)) hu' (κ := κ)
    have hle : ∀ 𝔔 ∈ s, u 𝔔 κ ≤ u' κ := by
      intro 𝔔 hPrime18
      haveI : 𝔔.IsPrime := (hs 𝔔 (ms 𝔔 hPrime18)).1
      have hNonzero : 𝔔 ≠ 𝔓 := fun e => hPMem2 (e ▸ hPrime18)
      exact idempotentFamily_le_compl_of_ne_prime T ω hT hPowMem19 (hs 𝔔 (ms 𝔔 hPrime18)).2 hNonzero (hε 𝔓 hMemInsert) (hkAux4 𝔓 hMemInsert) (hε0 𝔓 hMemInsert)
        (hε 𝔔 (ms 𝔔 hPrime18)) (hkAux4 𝔔 (ms 𝔔 hPrime18)) (hε0 𝔔 (ms 𝔔 hPrime18)) (hu 𝔔 (ms 𝔔 hPrime18)) hu'
    have hrw : ∀ 𝔔 ∈ s, T.rel (S ⊓ u 𝔔 κ) (S' ⊓ u 𝔔 κ)
        = T.rel ((S ⊓ u' κ) ⊓ u 𝔔 κ) ((S' ⊓ u' κ) ⊓ u 𝔔 κ) := by
      intro 𝔔 hPrime18
      rw [inf_assoc S, inf_assoc S', inf_eq_right.mpr (hle 𝔔 hPrime18)]
    have hInductiveStep := ih (fun 𝔔 h => hs 𝔔 (ms 𝔔 h)) (fun 𝔔 h => hε 𝔔 (ms 𝔔 h))
      (fun 𝔔 h => hkAux4 𝔔 (ms 𝔔 h)) (fun 𝔔 h => hε0 𝔔 (ms 𝔔 h)) (fun 𝔔 h => hu 𝔔 (ms 𝔔 h))
      (S ⊓ u' κ) (S' ⊓ u' κ) ((T.C _).inf_mem hS (hu' κ).1) (isScalarInvariant_inf2 T ω hSubAdmissible hIdealAux.2)
      (inf_le_left.trans hSo) ((T.C _).inf_mem hS' (hu' κ).1) (isScalarInvariant_inf2 T ω hSPrimeCondition hIdealAux.2)
      (inf_le_left.trans hSPrimeLePow)
    rw [Finset.sum_insert hPMem2, Finset.sum_congr rfl hrw,
      rel_eq_add_inf_idempotent T ω hT (hε 𝔓 hMemInsert) (hu 𝔓 hMemInsert) hu' S S' hS hSubAdmissible hSo hS' hSPrimeCondition hSPrimeLePow]
    exact add_le_add le_rfl hInductiveStep

end ZeroEstimates.Field
