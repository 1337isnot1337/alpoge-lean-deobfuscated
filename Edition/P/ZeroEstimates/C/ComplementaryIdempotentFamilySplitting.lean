/- Reading edition
Combines regular scalar action identities with prime-power ideal bounds to prove that
complementary idempotent submodule families associated with an approximate idempotent
sequence have full join and trivial meet.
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

theorem base_pow_map_le2 {ι μ : Type} [Fintype ι] [Fintype μ] (g : Matrix μ ι ℤ) :
    (T.o.pow ι).map g ≤ T.o.pow μ := by
  rw [SubmoduleModel.Sub.le_iff_pointwise]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hy
  rw [SubmoduleModel.Sub.mem_step_iff_fixed] at hx ⊢
  intro k
  convert Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (g k i) (hx i) using 1
  funext v
  simp [arithmeticAction_apply, Finset.sum_apply]

theorem regSmul_one3 (S : T.Sub (κ × D)) : regSmul T ω 1 S = S := by
  classical
  show SubmoduleModel.Sub.map _ _ = _
  rw [one_smul, reg_one, SubmoduleModel.Sub.map_one2]

theorem map_add_le_sup4 {R : Type} [CommRing R] {M : SubmoduleModel R} {ι μ : Type} [Fintype ι] [Fintype μ]
    (s t : Matrix μ ι R) (A : M.Sub ι) : A.map (s + t) ≤ A.map s ⊔ A.map t := by
  rw [SubmoduleModel.Sub.le_iff_pointwise, SubmoduleModel.Sub.val_sup]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hy
  rw [arithmeticAction_add_apply]
  exact Submodule.add_mem_sup (SubmoduleModel.Sub.mem_map2.2 ⟨x, hx, rfl⟩) (SubmoduleModel.Sub.mem_map2.2 ⟨x, hx, rfl⟩)

theorem regSmul_add_le_sup2 (a b : O) (S : T.Sub (κ × D)) :
    regSmul T ω (a + b) S ≤ regSmul T ω a S ⊔ regSmul T ω b S := by
  classical
  show SubmoduleModel.Sub.map _ _ ≤ SubmoduleModel.Sub.map _ _ ⊔ SubmoduleModel.Sub.map _ _
  rw [add_smul, reg_add2]
  exact map_add_le_sup4 _ _ S

theorem regSmul_regSmul3 (a b : O) (S : T.Sub (κ × D)) :
    regSmul T ω a (regSmul T ω b S) = regSmul T ω (a * b) S := by
  classical
  show SubmoduleModel.Sub.map _ (SubmoduleModel.Sub.map _ _) = SubmoduleModel.Sub.map _ _
  rw [SubmoduleModel.Sub.map_map2, ← reg_mul]
  congr 2
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]

omit [Fintype κ] in
theorem reg_intCast_smul_one3 [DecidableEq D] (q : ℤ) :
    reg2 ω ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix (κ × D) (κ × D) ℤ) := by
  have h : ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix κ κ O) := Int.cast_smul_eq_zsmul O q 1
  rw [h, ← reg_one ω]
  exact map_zsmul (AddMonoidHom.mk' (reg2 ω (ι := κ) (κ := κ)) (reg_add2 ω)) q 1

theorem regSmul_shift_base_pow_le2 (a : O) (r : ℝ) :
    regSmul T ω a (T.scale2 r (T.o.pow (κ × D))) ≤ T.scale2 r (T.o.pow (κ × D)) := by
  have hBasePowMem : T.o.pow (κ × D) ∈ T.C (κ × D) := Closed2.base_pow_mem_closed
  show SubmoduleModel.Sub.map _ _ ≤ _
  rw [← Closed2.shift_map r _ hBasePowMem]
  exact (Closed2.shift_le_shift_iff r (T.mapMem _ _ hBasePowMem) hBasePowMem).2 (base_pow_map_le2 T _)

theorem regSmul_prime_pow_ideal_le2 {p : ℕ} (hp : p.Prime) (hT : T.isPadicScaling p) (N : ℕ) {c : O}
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
    rw [reg_intCast_smul_one3, key, hPadicValPrimePow]
  rw [mul_comm, ← regSmul_regSmul3, hP, e1]
  exact (Closed2.shift_le_shift_iff _ hMapDMem hBasePowMem).2 (base_pow_map_le2 T _)

theorem regSmul_mul_mem_pow_span_le {P : Nat.Primes} (hT : T.isPadicScaling P) (N : ℕ) {a b : O}
    (hab : a * b ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    regSmul T ω a (regSmul T ω b (T.o.pow (κ × D)) ⊔ T.scale2 (N : ℝ) (T.o.pow (κ × D))) ≤
      T.scale2 (N : ℝ) (T.o.pow (κ × D)) := by
  have hsup : regSmul T ω a (regSmul T ω b (T.o.pow (κ × D)) ⊔ T.scale2 (N : ℝ) (T.o.pow (κ × D))) =
      regSmul T ω a (regSmul T ω b (T.o.pow (κ × D))) ⊔ regSmul T ω a (T.scale2 (N : ℝ) (T.o.pow (κ × D))) :=
    SubmoduleModel.Sub.map_sup2 _ _ _
  rw [hsup, regSmul_regSmul3]
  exact sup_le (regSmul_prime_pow_ideal_le2 T ω P.prop hT N hab) (regSmul_shift_base_pow_le2 T ω a _)

theorem idempotentFamily_sup_inf_compl2 {P : Nat.Primes} (hT : T.isPadicScaling P) {ε : ℕ → O} (hε : IsApproxIdempotentSeq P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentFamily2 T ω ε u)
    (hu' : IsIdempotentFamily2 T ω (fun N => 1 - ε N) u') :
    u κ ⊔ u' κ = T.o.pow (κ × D) ∧ u κ ⊓ u' κ = ⊥ := by
  have hBasePowMem : T.o.pow (κ × D) ∈ T.C (κ × D) := Closed2.base_pow_mem_closed
  obtain ⟨hUKappa, huw⟩ := hu κ
  obtain ⟨huLeft2, huRight⟩ := hu' κ
  have hEpsilonProductMemSpan : ∀ N : ℕ, ε N * (1 - ε N) ∈ Ideal.span {((P : ℕ) : O) ^ N} := by
    intro N
    have h : ε N * (1 - ε N) = -(ε N * ε N - ε N) := by ring
    rw [h]
    exact neg_mem (hε N).1
  have hIdemRev : ∀ N : ℕ, (1 - ε N) * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N} := fun N => by
    rw [mul_comm]; exact hEpsilonProductMemSpan N
  have hwu : ∀ N : ℕ, u κ ≤ regSmul T ω (ε N) (T.o.pow (κ × D)) ⊔ T.scale2 (N : ℝ) (T.o.pow (κ × D)) :=
    fun N => le_sup_left.trans (huw N).le
  have hUPrimeLeSup : ∀ N : ℕ, u' κ ≤ regSmul T ω (1 - ε N) (T.o.pow (κ × D)) ⊔ T.scale2 (N : ℝ) (T.o.pow (κ × D)) :=
    fun N => le_sup_left.trans (huRight N).le
  have hTensorPowZero : T.scale2 ((0 : ℕ) : ℝ) (T.o.pow (κ × D)) = T.o.pow (κ × D) := by
    rw [Nat.cast_zero]; exact Closed2.shift_zero hBasePowMem
  have hULeBasePow : u κ ≤ T.o.pow (κ × D) :=
    (hwu 0).trans (sup_le (base_pow_map_le2 T _) hTensorPowZero.le)
  have huLePow : u' κ ≤ T.o.pow (κ × D) :=
    (hUPrimeLeSup 0).trans (sup_le (base_pow_map_le2 T _) hTensorPowZero.le)
  have hsplit : ∀ (N : ℕ) (S : T.Sub (κ × D)),
      S ≤ regSmul T ω (ε N) S ⊔ regSmul T ω (1 - ε N) S := by
    intro N S
    have h1 : ε N + (1 - ε N) = 1 := by ring
    calc S = regSmul T ω (ε N + (1 - ε N)) S := by rw [h1, regSmul_one3]
      _ ≤ _ := regSmul_add_le_sup2 T ω _ _ S
  refine ⟨le_antisymm (sup_le hULeBasePow huLePow) ?_, ?_⟩
  · refine Closed2.le_of_le_joinShiftedUnit hBasePowMem ((T.C (κ × D)).supClosed hUKappa huLeft2) fun n => ?_
    show _ ≤ (u κ ⊔ u' κ) ⊔ T.scale2 (n : ℝ) (T.o.pow (κ × D))
    refine (hsplit n _).trans (sup_le ?_ ?_)
    · exact le_sup_left.trans ((huw n).symm.le.trans (sup_le_sup_right le_sup_left _))
    · exact le_sup_left.trans ((huRight n).symm.le.trans (sup_le_sup_right le_sup_right _))
  · have hXC : u κ ⊓ u' κ ∈ T.C (κ × D) := (T.C (κ × D)).infClosed hUKappa huLeft2
    refine le_antisymm (Closed2.le_of_le_joinShiftedUnit hXC (T.bot_mem' (κ × D)) fun n => ?_) bot_le
    show _ ≤ ⊥ ⊔ T.scale2 (n : ℝ) (T.o.pow (κ × D))
    rw [bot_sup_eq]
    refine (hsplit n _).trans (sup_le ?_ ?_)
    · exact (SubmoduleModel.Sub.map_mono2 _ (inf_le_right.trans (hUPrimeLeSup n))).trans
        (regSmul_mul_mem_pow_span_le T ω hT n (hEpsilonProductMemSpan n))
    · exact (SubmoduleModel.Sub.map_mono2 _ (inf_le_left.trans (hwu n))).trans
        (regSmul_mul_mem_pow_span_le T ω hT n (hIdemRev n))

end ZeroEstimates.Field
