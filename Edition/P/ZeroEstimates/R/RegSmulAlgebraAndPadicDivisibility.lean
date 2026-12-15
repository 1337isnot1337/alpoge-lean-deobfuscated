/- Reading edition
Establishes algebraic, monotonicity, and scaling rules for regular-representation scalar
actions on closed subobjects, then combines idempotent approximation bounds to prove
scalar-action comparison from p-adic divisibility modulo prime powers.
-/

module
public import P.ZeroEstimates.R.RegularRepresentationIdempotents
public import P.ZeroEstimates.R.RegularRepresentationAlgebra
public import P.Auxiliary.L.LatticeGrowthRateViaShifts

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory

namespace ClosedOps

theorem map_add_le2 (T : Closed2) {ι μ : Type} [Fintype ι] [Fintype μ] (g h : Matrix μ ι ℤ) (S : T.Sub ι) :
    S.map (g + h) ≤ S.map g ⊔ S.map h := by
  rw [SubmoduleModel.Sub.le_iff_pointwise, SubmoduleModel.Sub.val_sup]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hy
  convert Submodule.add_mem_sup (SubmoduleModel.Sub.mem_map2.2 ⟨x, hx, rfl⟩) (SubmoduleModel.Sub.mem_map2.2 ⟨x, hx, rfl⟩) using 1
  funext k
  simp only [act2, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Matrix.add_apply, add_smul,
    Finset.sum_add_distrib]

theorem reg_natCast_smul_one {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (n : ℕ) :
    reg2 ω ((n : O) • (1 : Matrix κ κ O)) = (n : ℤ) • (1 : Matrix (κ × D) (κ × D) ℤ) := by
  induction n with
  | zero =>
    have h := reg_add2 ω (0 : Matrix κ κ O) 0
    rw [add_zero] at h
    simpa using h
  | succ n ih =>
    rw [Nat.cast_succ, add_smul, one_smul, reg_add2, ih, reg_one, Nat.cast_succ, add_smul, one_smul]

theorem padicValInt_prime_pow2 (P : Nat.Primes) (N : ℕ) :
    padicValInt P (((P : ℕ) ^ N : ℕ) : ℤ) = N := by
  have := Fact.mk P.2
  rw [padicValInt.of_nat, padicValNat.prime_pow]

theorem regSmul_add_le {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a b : O) (S : T.Sub (κ × D)) :
    regSmul T ω (a + b) S ≤ regSmul T ω a S ⊔ regSmul T ω b S := by
  classical
  simp only [regSmul, regMap]
  rw [add_smul, reg_add2]
  exact map_add_le2 T _ _ S

theorem regSmul_mul {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a b : O) (S : T.Sub (κ × D)) :
    regSmul T ω (a * b) S = regSmul T ω a (regSmul T ω b S) := by
  classical
  simp only [regSmul, regMap]
  rw [SubmoduleModel.Sub.map_map2, ← reg_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul]

theorem regSmul_natCast {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} (hT : T.isPadicScaling P) (n : ℕ) (hn : n ≠ 0)
    {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) :
    regSmul T ω (n : O) S = T.scale2 (padicValInt P n) S := by
  classical
  simp only [regSmul, regMap]
  rw [reg_natCast_smul_one]
  exact hT S hS n (by exact_mod_cast hn)

theorem regSmul_mem_C {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) :
    regSmul T ω a S ∈ T.C (κ × D) := T.mapMem _ S hS

theorem regSmul_mono {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) {S S' : T.Sub (κ × D)} (h : S ≤ S') :
    regSmul T ω a S ≤ regSmul T ω a S' := SubmoduleModel.Sub.map_mono2 _ h

theorem regSmul_sup {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) (S S' : T.Sub (κ × D)) :
    regSmul T ω a (S ⊔ S') = regSmul T ω a S ⊔ regSmul T ω a S' := SubmoduleModel.Sub.map_sup2 _ _ _

theorem regSmul_tensorPow {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) (r : ℝ) {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) :
    regSmul T ω a (T.scale2 r S) = T.scale2 r (regSmul T ω a S) :=
  (Closed2.shift_map r _ hS).symm

theorem regSmul_le_o_pow {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) {S : T.Sub (κ × D)} (h : S ≤ T.o.pow (κ × D)) :
    regSmul T ω a S ≤ T.o.pow (κ × D) := RelShift.map_le_pow_of_le _ h

theorem regSmul_le_tensorPow_of_prime_pow {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2)
    (ω : Module.Basis D ℤ O) {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} (hT : T.isPadicScaling P)
    {N : ℕ} {c : O} (hc : c ∈ Ideal.span {((P : ℕ) : O) ^ N}) {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D))
    (ho : S ≤ T.o.pow (κ × D)) :
    regSmul T ω c S ≤ T.scale2 N (T.o.pow (κ × D)) := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hc
  have hy := regSmul_mem_C T ω y hS
  rw [mul_comm, ← Nat.cast_pow, regSmul_mul, regSmul_natCast T ω hT _ (pow_ne_zero _ P.2.ne_zero) hy,
    padicValInt_prime_pow2]
  exact (Closed2.shift_le_shift_iff _ hy Closed2.base_pow_mem_closed).2 (regSmul_le_o_pow T ω y ho)

theorem regSmul_idempotent_le_tensorPow {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2)
    (ω : Module.Basis D ℤ O) {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} (hT : T.isPadicScaling P)
    {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentFamily2 T ω ε u) {N : ℕ} {c : O}
    (hc : c * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    regSmul T ω c (u κ) ≤ T.scale2 N (T.o.pow (κ × D)) := by
  have hBasePowMem3 : T.o.pow (κ × D) ∈ T.C (κ × D) := Closed2.base_pow_mem_closed
  calc regSmul T ω c (u κ)
      ≤ regSmul T ω c (regSmul T ω (ε N) (T.o.pow (κ × D)) ⊔ T.scale2 N (T.o.pow (κ × D))) :=
        regSmul_mono T ω c (le_sup_left.trans ((hu κ).2 N).le)
    _ = regSmul T ω (c * ε N) (T.o.pow (κ × D)) ⊔ T.scale2 N (regSmul T ω c (T.o.pow (κ × D))) := by
        rw [regSmul_sup, regSmul_mul, regSmul_tensorPow T ω c _ hBasePowMem3]
    _ ≤ T.scale2 N (T.o.pow (κ × D)) :=
        sup_le (regSmul_le_tensorPow_of_prime_pow T ω hT hc hBasePowMem3 le_rfl)
          ((Closed2.shift_le_shift_iff _ (regSmul_mem_C T ω c hBasePowMem3) hBasePowMem3).2 (regSmul_le_o_pow T ω c le_rfl))

end ClosedOps

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

open ClosedOps in
theorem regSmul_le_of_idempotent_div {P : Nat.Primes} (hT : T.isPadicScaling P) {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentFamily2 T ω ε u) (S : T.Sub (κ × D))
    (hS : S ∈ T.C (κ × D)) (hst : IsScalarInvariant T ω S) (φ : ℝ) (hle : S ≤ T.scale2 (-φ) (u κ)) (a b : O)
    (h : ∀ N : ℕ, ∃ c x : O, a = b * c + x ∧ x * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    regSmul T ω a S ≤ regSmul T ω b S := by
  have hBasePowMem3 : T.o.pow (κ × D) ∈ T.C (κ × D) := Closed2.base_pow_mem_closed
  have hUKappaMem : u κ ∈ T.C (κ × D) := (hu κ).1
  refine Closed2.le_of_le_joinShiftedUnit (regSmul_mem_C T ω a hS) (regSmul_mem_C T ω b hS) fun n => ?_
  obtain ⟨c, x, rfl, hx⟩ := h (n + ⌈φ⌉₊)
  have hxS : regSmul T ω x S ≤ T.scale2 n (T.o.pow (κ × D)) :=
    calc regSmul T ω x S ≤ regSmul T ω x (T.scale2 (-φ) (u κ)) := regSmul_mono T ω x hle
      _ = T.scale2 (-φ) (regSmul T ω x (u κ)) := regSmul_tensorPow T ω x _ hUKappaMem
      _ ≤ T.scale2 (-φ) (T.scale2 ((n + ⌈φ⌉₊ : ℕ) : ℝ) (T.o.pow (κ × D))) :=
          (Closed2.shift_le_shift_iff _ (regSmul_mem_C T ω x hUKappaMem) (T.tensorPow_mem _ _ hBasePowMem3)).2 (regSmul_idempotent_le_tensorPow T ω hT hu hx)
      _ = T.scale2 (-φ + ((n + ⌈φ⌉₊ : ℕ) : ℝ)) (T.o.pow (κ × D)) := (Closed2.shift_add5 _ _ hBasePowMem3).symm
      _ ≤ T.scale2 n (T.o.pow (κ × D)) :=
          Closed2.shift_antitone (by push_cast; linarith [Nat.le_ceil φ]) hBasePowMem3
  simp only [Closed2.joinShiftedUnit]
  calc regSmul T ω (b * c + x) S ≤ regSmul T ω (b * c) S ⊔ regSmul T ω x S := regSmul_add_le T ω _ _ S
    _ ≤ regSmul T ω b S ⊔ T.scale2 n (T.o.pow (κ × D)) := by
        rw [regSmul_mul]
        exact sup_le_sup (regSmul_mono T ω b (hst c)) hxS

end ZeroEstimates.Field
