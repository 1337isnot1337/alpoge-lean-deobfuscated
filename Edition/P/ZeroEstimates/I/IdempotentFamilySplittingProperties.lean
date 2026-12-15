/- Reading edition
Constructs idempotent submodule families from approximate idempotent sequences and proves
their saturation, scalar and group-action invariance, complementary lattice splitting, and
valuation-controlled or trivial scalar multiplication on each factor.
-/

module
public import P.ZeroEstimates.R.RegularRepresentationIdempotents
public import P.ZeroEstimates.I.IdempotentFamilyExistence
public import P.ZeroEstimates.I.IdempotentFamilyScalarInvariance
public import P.ZeroEstimates.I.IdempotentFamilyInvariance
public import P.ZeroEstimates.C.ComplementaryIdempotentFamilySplitting
public import P.ZeroEstimates.R.RegSmulAlgebraAndPadicDivisibility
public import P.ZeroEstimates.I.IntegerRegularScalarScalingIdentities
public import P.ZeroEstimates.D.DedekindPrimePowerApproxAssociates
public import P.ZeroEstimates.A.ApproxIdempotentCoprimeInversion

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem exists_idempotentFamily {P : Nat.Primes} (hT : T.isPadicScaling P) {ε : ℕ → O} (hε : IsApproxIdempotentSeq P ε) :
    ∃ u, IsIdempotentFamily2 T ω ε u :=
  exists_idempotentFamily2 T ω hT hε

theorem idempotentFamily_sat_and_invariant {P : Nat.Primes} (hT : T.isPadicScaling P) {ε : ℕ → O} (hε : IsApproxIdempotentSeq P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentFamily2 T ω ε u) :
    T.isIntegralSaturated (u κ) ∧ IsScalarInvariant T ω (u κ) :=
  idempotentFamily_saturated_invariant T ω hT hε hu

theorem regMap_idempotentFamily_le {P : Nat.Primes} (hT : T.isPadicScaling P) {ε : ℕ → O} (hε : IsApproxIdempotentSeq P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentFamily2 T ω ε u) (t : Matrix κ' κ O) :
    regMap T ω t (u κ) ≤ u κ' :=
  isIdempotentFamily_regMap_le T ω hT hε hu t

theorem groupAction_idempotentFamily_eq {P : Nat.Primes} (hT : T.isPadicScaling P) {ε : ℕ → O} (hε : IsApproxIdempotentSeq P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentFamily2 T ω ε u) {Γ : Type} [Group Γ]
    (a : T.GroupAction2 Γ) (g : Γ) : a.app g (u κ) = u κ :=
  isIdempotentFamily_groupAction_eq T ω hT hε hu a g

theorem idempotentFamily_sup_inf_compl {P : Nat.Primes} (hT : T.isPadicScaling P) {ε : ℕ → O} (hε : IsApproxIdempotentSeq P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentFamily2 T ω ε u)
    (hu' : IsIdempotentFamily2 T ω (fun N => 1 - ε N) u') :
    u κ ⊔ u' κ = T.o.pow (κ × D) ∧ u κ ⊓ u' κ = ⊥ :=
  idempotentFamily_sup_inf_compl2 T ω hT hε hu hu'

theorem regSmul_eq_tensorPow_val_on_factor [IsDedekindDomain O] {P : Nat.Primes} (hT : T.isPadicScaling P) {ε : ℕ → O}
    (hε : IsApproxIdempotentSeq P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (hValEq14 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (hkAux4 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (ideal2 : Ideal O), ideal2.IsPrime → ((P : ℕ) : O) ∈ ideal2 → ideal2 ≠ 𝔓 → ε N ∈ ideal2 ^ N)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentFamily2 T ω ε u) (S : T.Sub (κ × D))
    (hS : S ∈ T.C (κ × D)) (hst : IsScalarInvariant T ω S) (φ : ℝ) (hle : S ≤ T.scale2 (-φ) (u κ)) (a : O) (ha : a ≠ 0) :
    regSmul T ω a S = T.scale2 (val a : ℝ) S := by
  have hP0 : ((P : ℕ) : ℤ) ^ val a ≠ 0 := pow_ne_zero _ (by exact_mod_cast P.prop.pos.ne')
  have hTensorPowEq : regSmul T ω (((P : ℕ) : O) ^ val a) S = T.scale2 (val a : ℝ) S := by
    have h := regSmul_intCast_eq_padic_shift T ω hT S hS (((P : ℕ) : ℤ) ^ val a) hP0
    have : Fact (P : ℕ).Prime := ⟨P.prop⟩
    push_cast at h
    rw [h]
    congr 1
    simp [padicValInt]
  apply le_antisymm
  · rw [← hTensorPowEq]
    exact regSmul_le_of_idempotent_div T ω hT hu S hS hst φ hle a _
      (fun N => (approx_associate_prime_pow hε 𝔓 val hValEq14 hP hkAux4 hε0 a ha N).1)
  · rw [← hTensorPowEq]
    exact regSmul_le_of_idempotent_div T ω hT hu S hS hst φ hle _ a
      (fun N => (approx_associate_prime_pow hε 𝔓 val hValEq14 hP hkAux4 hε0 a ha N).2)

theorem regSmul_eq_self_on_compl_factor [IsDedekindDomain O] {P : Nat.Primes} (hT : T.isPadicScaling P) {ε : ℕ → O}
    (hε : IsApproxIdempotentSeq P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (hkAux4 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (ideal2 : Ideal O), ideal2.IsPrime → ((P : ℕ) : O) ∈ ideal2 → ideal2 ≠ 𝔓 → ε N ∈ ideal2 ^ N)
    {u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu' : IsIdempotentFamily2 T ω (fun N => 1 - ε N) u')
    (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (hst : IsScalarInvariant T ω S) (φ : ℝ) (hle : S ≤ T.scale2 (-φ) (u' κ))
    (a : O) (ha : ∀ ideal2 : Ideal O, ideal2.IsPrime → ((P : ℕ) : O) ∈ ideal2 → ideal2 ≠ 𝔓 → a ∉ ideal2) :
    regSmul T ω a S = S := by
  refine le_antisymm (hst a) ?_
  have h1 := regSmul_le_of_idempotent_div T ω hT hu' S hS hst φ hle 1 a
    (fun N => exists_decomp_mul_one_sub_mem_pow hε 𝔓 hkAux4 hε0 a ha N)
  rwa [regSmul_one2] at h1

end ZeroEstimates.Field
