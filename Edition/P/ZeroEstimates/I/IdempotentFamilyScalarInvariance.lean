/- Reading edition
Establishes algebraic rules for regular scalar multiplication on submodule powers and
deduces that an idempotent family of submodules associated with an approximate idempotent
sequence is saturated and scalar-invariant.
-/

module
public import P.ZeroEstimates.R.RegularRepresentationIdempotents
public import P.ZeroEstimates.R.RegularRepresentationAlgebra

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem base_pow_map_le {ι μ : Type} [Fintype ι] [Fintype μ] (g : Matrix μ ι ℤ) :
    (T.o.pow ι).map g ≤ T.o.pow μ := by
  rw [SubmoduleModel.Sub.le_iff_pointwise]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hy
  rw [SubmoduleModel.Sub.mem_step_iff_fixed] at hx ⊢
  intro k
  convert Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (g k i) (hx i) using 1
  funext v
  simp [arithmeticAction_apply, Finset.sum_apply]

theorem regSmul_one (S : T.Sub (κ × D)) : regSmul T ω 1 S = S := by
  classical
  show SubmoduleModel.Sub.map _ _ = _
  rw [one_smul, reg_one, SubmoduleModel.Sub.map_one2]

theorem map_add_le_sup2 {R : Type} [CommRing R] {M : SubmoduleModel R} {ι μ : Type} [Fintype ι] [Fintype μ]
    (s t : Matrix μ ι R) (A : M.Sub ι) : A.map (s + t) ≤ A.map s ⊔ A.map t := by
  rw [SubmoduleModel.Sub.le_iff_pointwise, SubmoduleModel.Sub.val_sup]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hy
  rw [arithmeticAction_add_apply]
  exact Submodule.add_mem_sup (SubmoduleModel.Sub.mem_map2.2 ⟨x, hx, rfl⟩) (SubmoduleModel.Sub.mem_map2.2 ⟨x, hx, rfl⟩)

theorem regSmul_add_le_sup (a b : O) (S : T.Sub (κ × D)) :
    regSmul T ω (a + b) S ≤ regSmul T ω a S ⊔ regSmul T ω b S := by
  classical
  show SubmoduleModel.Sub.map _ _ ≤ SubmoduleModel.Sub.map _ _ ⊔ SubmoduleModel.Sub.map _ _
  rw [add_smul, reg_add2]
  exact map_add_le_sup2 _ _ S

theorem regSmul_regSmul2 (a b : O) (S : T.Sub (κ × D)) :
    regSmul T ω a (regSmul T ω b S) = regSmul T ω (a * b) S := by
  classical
  show SubmoduleModel.Sub.map _ (SubmoduleModel.Sub.map _ _) = SubmoduleModel.Sub.map _ _
  rw [SubmoduleModel.Sub.map_map2, ← reg_mul]
  congr 2
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]

omit [Fintype κ] in
theorem reg_intCast_smul_one2 [DecidableEq D] (q : ℤ) :
    reg2 ω ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix (κ × D) (κ × D) ℤ) := by
  have h : ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix κ κ O) := Int.cast_smul_eq_zsmul O q 1
  rw [h, ← reg_one ω]
  exact map_zsmul (AddMonoidHom.mk' (reg2 ω (ι := κ) (κ := κ)) (reg_add2 ω)) q 1

theorem regSmul_shift_base_pow_le (a : O) (r : ℝ) :
    regSmul T ω a (T.scale2 r (T.o.pow (κ × D))) ≤ T.scale2 r (T.o.pow (κ × D)) := by
  have hBasePowMem : T.o.pow (κ × D) ∈ T.C (κ × D) := Closed2.base_pow_mem_closed
  show SubmoduleModel.Sub.map _ _ ≤ _
  rw [← Closed2.shift_map r _ hBasePowMem]
  exact (Closed2.shift_le_shift_iff r (T.mapMem _ _ hBasePowMem) hBasePowMem).2 (base_pow_map_le T _)

theorem regSmul_prime_pow_ideal_le {p : ℕ} (hp : p.Prime) (hT : T.isPadicScaling p) (N : ℕ) {c : O}
    (hc : c ∈ Ideal.span {((p : ℕ) : O) ^ N}) :
    regSmul T ω c (T.o.pow (κ × D)) ≤ T.scale2 (N : ℝ) (T.o.pow (κ × D)) := by
  classical
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hc
  have hBasePowMem : T.o.pow (κ × D) ∈ T.C (κ × D) := Closed2.base_pow_mem_closed
  have hMapDMem : regSmul T ω d (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.mapMem _ _ hBasePowMem
  have hq : ((p : ℤ) ^ N) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have key := hT _ hMapDMem _ hq
  have hPadicValPrimePow : padicValInt p ((p : ℤ) ^ N) = N := by
    have : Fact p.Prime := ⟨hp⟩
    have h2 : padicValInt p ((p : ℤ) ^ N) = padicValNat p (p ^ N) := by
      simp [padicValInt, Int.natAbs_pow]
    rw [h2, padicValNat.prime_pow]
  have hP : ((p : ℕ) : O) ^ N = (((p : ℤ) ^ N : ℤ) : O) := by push_cast; rfl
  have e1 : regSmul T ω (((p : ℤ) ^ N : ℤ) : O) (regSmul T ω d (T.o.pow (κ × D))) =
      T.scale2 (N : ℝ) (regSmul T ω d (T.o.pow (κ × D))) := by
    show SubmoduleModel.Sub.map _ _ = _
    rw [reg_intCast_smul_one2, key, hPadicValPrimePow]
  rw [mul_comm, ← regSmul_regSmul2, hP, e1]
  exact (Closed2.shift_le_shift_iff _ hMapDMem hBasePowMem).2 (base_pow_map_le T _)

theorem idempotentFamily_le_regSmul_sup {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)}
    (hu : IsIdempotentFamily2 T ω ε u) (N : ℕ) :
    u κ ≤ regSmul T ω (ε N) (T.o.pow (κ × D)) ⊔ T.scale2 (N : ℝ) (T.o.pow (κ × D)) :=
  le_sup_left.trans ((hu κ).2 N).le

theorem idempotentFamily_le_base_pow {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentFamily2 T ω ε u) :
    u κ ≤ T.o.pow (κ × D) := by
  have hBasePowMem : T.o.pow (κ × D) ∈ T.C (κ × D) := Closed2.base_pow_mem_closed
  have hTensorPowZero : T.scale2 ((0 : ℕ) : ℝ) (T.o.pow (κ × D)) = T.o.pow (κ × D) := by
    rw [Nat.cast_zero]; exact Closed2.shift_zero hBasePowMem
  exact (idempotentFamily_le_regSmul_sup T ω hu 0).trans (sup_le (base_pow_map_le T _) hTensorPowZero.le)

theorem idempotentFamily_isScalarInvariant {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)}
    (hu : IsIdempotentFamily2 T ω ε u) : IsScalarInvariant T ω (u κ) := by
  intro a
  have huMem5 : u κ ∈ T.C (κ × D) := (hu κ).1
  refine Closed2.le_of_le_joinShiftedUnit (T.mapMem _ _ huMem5) huMem5 fun n => ?_
  show _ ≤ u κ ⊔ T.scale2 (n : ℝ) (T.o.pow (κ × D))
  rw [(hu κ).2 n]
  have h1 : regSmul T ω a (u κ) ≤ regSmul T ω a (regSmul T ω (ε n) (T.o.pow (κ × D))) ⊔
      regSmul T ω a (T.scale2 (n : ℝ) (T.o.pow (κ × D))) :=
    (SubmoduleModel.Sub.map_mono2 _ (idempotentFamily_le_regSmul_sup T ω hu n)).trans (SubmoduleModel.Sub.map_sup2 _ _ _).le
  refine h1.trans (sup_le_sup ?_ (regSmul_shift_base_pow_le T ω a _))
  rw [regSmul_regSmul2, mul_comm, ← regSmul_regSmul2]
  exact SubmoduleModel.Sub.map_mono2 _ (base_pow_map_le T _)

theorem idempotentFamily_saturated_invariant {P : Nat.Primes} (hT : T.isPadicScaling P) {ε : ℕ → O} (hε : IsApproxIdempotentSeq P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentFamily2 T ω ε u) :
    T.isIntegralSaturated (u κ) ∧ IsScalarInvariant T ω (u κ) := by
  have hBasePowMem : T.o.pow (κ × D) ∈ T.C (κ × D) := Closed2.base_pow_mem_closed
  have huMem5 : u κ ∈ T.C (κ × D) := (hu κ).1
  have huo : u κ ≤ T.o.pow (κ × D) := idempotentFamily_le_base_pow T ω hu
  refine ⟨⟨huMem5, huo, fun t ht => ?_⟩, idempotentFamily_isScalarInvariant T ω hu⟩
  have hTensorPowBaseMem : T.scale2 t (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.tensorPow_mem t _ hBasePowMem
  have hSC : u κ ⊓ T.scale2 t (T.o.pow (κ × D)) ∈ T.C (κ × D) := (T.C (κ × D)).infClosed huMem5 hTensorPowBaseMem
  have hTensorPowUMem : T.scale2 t (u κ) ∈ T.C (κ × D) := T.tensorPow_mem t _ huMem5
  refine le_antisymm ?_ (le_inf (T.pow_le_pow_of_le t ht _ huMem5) ((Closed2.shift_le_shift_iff t huMem5 hBasePowMem).2 huo))
  refine Closed2.le_of_le_joinShiftedUnit hSC hTensorPowUMem fun n => ?_
  show _ ≤ T.scale2 t (u κ) ⊔ T.scale2 (n : ℝ) (T.o.pow (κ × D))
  set S := u κ ⊓ T.scale2 t (T.o.pow (κ × D)) with hS
  have hTensorPowNatMem : T.scale2 (n : ℝ) (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.tensorPow_mem _ _ hBasePowMem
  have hMapEpsilonMem : regSmul T ω (ε n) (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.mapMem _ _ hBasePowMem
  have hEpsilonMulSubMem : ε n * (1 - ε n) ∈ Ideal.span {((P : ℕ) : O) ^ n} := by
    rw [show ε n * (1 - ε n) = -(ε n * ε n - ε n) by ring]
    exact neg_mem (hε n).1
  have hB : regSmul T ω (1 - ε n) S ≤ T.scale2 (n : ℝ) (T.o.pow (κ × D)) := by
    refine (SubmoduleModel.Sub.map_mono2 _ (inf_le_left.trans (idempotentFamily_le_regSmul_sup T ω hu n))).trans ?_
    refine (SubmoduleModel.Sub.map_sup2 _ _ _).le.trans (sup_le ?_ (regSmul_shift_base_pow_le T ω _ _))
    show regSmul T ω (1 - ε n) (regSmul T ω (ε n) (T.o.pow (κ × D))) ≤ _
    rw [regSmul_regSmul2, mul_comm]
    exact regSmul_prime_pow_ideal_le T ω P.prop hT n hEpsilonMulSubMem
  have hA : regSmul T ω (ε n) S ≤ T.scale2 t (u κ) ⊔ T.scale2 (n : ℝ) (T.o.pow (κ × D)) := by
    have h1 : regSmul T ω (ε n) S ≤ T.scale2 t (regSmul T ω (ε n) (T.o.pow (κ × D))) := by
      refine (SubmoduleModel.Sub.map_mono2 _ inf_le_right).trans (le_of_eq ?_)
      exact (Closed2.shift_map t _ hBasePowMem).symm
    have h2 : T.scale2 t (regSmul T ω (ε n) (T.o.pow (κ × D))) ≤
        T.scale2 t (u κ ⊔ T.scale2 (n : ℝ) (T.o.pow (κ × D))) :=
      (Closed2.shift_le_shift_iff t hMapEpsilonMem ((T.C (κ × D)).supClosed huMem5 hTensorPowNatMem)).2
        (le_sup_left.trans ((hu κ).2 n).symm.le)
    have h3 : T.scale2 t (u κ ⊔ T.scale2 (n : ℝ) (T.o.pow (κ × D))) ≤
        T.scale2 t (u κ) ⊔ T.scale2 (n : ℝ) (T.o.pow (κ × D)) := by
      rw [Closed2.shift_sup t huMem5 hTensorPowNatMem, ← Closed2.shift_add5 t _ hBasePowMem]
      exact sup_le_sup_left (Closed2.shift_antitone (by linarith) hBasePowMem) _
    exact h1.trans (h2.trans h3)
  have hsplit : S ≤ regSmul T ω (ε n) S ⊔ regSmul T ω (1 - ε n) S := by
    have h1 : ε n + (1 - ε n) = 1 := by ring
    calc S = regSmul T ω (ε n + (1 - ε n)) S := by rw [h1, regSmul_one]
      _ ≤ _ := regSmul_add_le_sup T ω _ _ S
  exact hsplit.trans (sup_le hA (hB.trans le_sup_right))

end ZeroEstimates.Field
