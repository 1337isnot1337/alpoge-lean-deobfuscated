/- Reading edition
Proves linearity and closedness properties of the regular matrix representation and
constructs a closed idempotent family of submodules realizing any approximate idempotent
sequence under prime scaling.
-/

module
public import P.ZeroEstimates.R.RegularRepresentationIdempotents

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

omit [Fintype D] in
theorem reg_add {ι μ : Type} (t s : Matrix μ ι O) : reg2 ω (t + s) = reg2 ω t + reg2 ω s := by
  ext p q
  simp [reg2, add_mul]

omit [Fintype D] in
theorem reg_intCast_smul2 {ι μ : Type} (m : ℤ) (t : Matrix μ ι O) :
    reg2 ω ((m : O) • t) = m • reg2 ω t := by
  ext p q
  simp only [reg2, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [← zsmul_eq_mul, map_zsmul]
  rfl

theorem map_add_le_sup3 {R : Type} [CommRing R] {M : SubmoduleModel R} {ι μ : Type} [Fintype ι] [Fintype μ]
    (t s : Matrix μ ι R) (S : M.Sub ι) : S.map (t + s) ≤ S.map t ⊔ S.map s := by
  rw [SubmoduleModel.Sub.le_iff_pointwise, SubmoduleModel.Sub.val_sup, SubmoduleModel.Sub.val_map, SubmoduleModel.Sub.val_map, SubmoduleModel.Sub.val_map]
  rintro y ⟨x, hx, rfl⟩
  rw [arithmeticAction_add, LinearMap.add_apply]
  exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hx) (Submodule.mem_map_of_mem hx)

theorem map_le_pow_of_le_pow {R : Type} [CommRing R] {M : SubmoduleModel R} {ι μ : Type} [Fintype ι] [Fintype μ]
    (g : Matrix μ ι R) {U : M.Sub Unit} {S : M.Sub ι} (h : S ≤ U.pow ι) : S.map g ≤ U.pow μ := by
  rw [SubmoduleModel.Sub.le_iff_pointwise] at h ⊢
  rw [SubmoduleModel.Sub.val_map]
  rintro y ⟨x, hx, rfl⟩
  have hx' := SubmoduleModel.Sub.mem_step_iff_fixed.1 (h hx)
  refine SubmoduleModel.Sub.mem_step_iff_fixed.2 fun k => ?_
  have hsum : (fun _ : Unit => act2 M.W g x k) = ∑ i, g k i • (fun _ : Unit => x i) := by
    funext u
    simp [arithmeticAction_apply, Finset.sum_apply]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx' i)

theorem regSmul_base_pow_le (a : O) : regSmul T ω a (T.o.pow (κ × D)) ≤ T.o.pow (κ × D) :=
  map_le_pow_of_le_pow _ le_rfl

theorem regSmul_base_pow_mem_closed (a : O) : regSmul T ω a (T.o.pow (κ × D)) ∈ T.C (κ × D) :=
  T.mapMem _ _ Closed2.base_pow_mem_closed

theorem regSmul_add_prime_pow_mul_le {P : Nat.Primes} (hT : T.isPadicScaling P) (N : ℕ) (a c : O) :
    regSmul T ω (a + (((P : ℕ) : ℤ) ^ N : ℤ) * c) (T.o.pow (κ × D)) ≤
      regSmul T ω a (T.o.pow (κ × D)) ⊔ T.scale2 (N : ℝ) (T.o.pow (κ × D)) := by
  classical
  have hsum : regSmul T ω (a + (((P : ℕ) : ℤ) ^ N : ℤ) * c) (T.o.pow (κ × D)) ≤
      regSmul T ω a (T.o.pow (κ × D)) ⊔ regSmul T ω ((((P : ℕ) : ℤ) ^ N : ℤ) * c) (T.o.pow (κ × D)) := by
    unfold regSmul regMap
    rw [add_smul, reg_add]
    exact map_add_le_sup3 _ _ _
  refine hsum.trans (sup_le_sup_left ?_ _)
  have hm : ((P : ℕ) : ℤ) ^ N ≠ 0 := pow_ne_zero _ (by exact_mod_cast P.2.ne_zero)
  have hPrimePowMulEq : regSmul T ω ((((P : ℕ) : ℤ) ^ N : ℤ) * c) (T.o.pow (κ × D)) =
      SubmoduleModel.Sub.map ((((P : ℕ) : ℤ) ^ N) • (1 : Matrix (κ × D) (κ × D) ℤ)) (regSmul T ω c (T.o.pow (κ × D))) := by
    unfold regSmul regMap
    rw [SubmoduleModel.Sub.map_map2, mul_smul, reg_intCast_smul2, Matrix.smul_mul, Matrix.one_mul]
  have hPadicValPrimePow : padicValInt P (((P : ℕ) : ℤ) ^ N) = N := by
    have : Fact (P : ℕ).Prime := ⟨P.2⟩
    simp [padicValInt, Int.natAbs_pow]
  rw [hPrimePowMulEq, hT _ (regSmul_base_pow_mem_closed T ω c) _ hm, hPadicValPrimePow]
  exact (Closed2.shift_le_shift_iff _ (regSmul_base_pow_mem_closed T ω c) Closed2.base_pow_mem_closed).2 (regSmul_base_pow_le T ω c)

theorem exists_closed_idempotent_limit {P : Nat.Primes} (hT : T.isPadicScaling P) {ε : ℕ → O} (hε : IsApproxIdempotentSeq P ε) :
    ∃ U ∈ T.C (κ × D), ∀ N : ℕ, U ⊔ T.scale2 (N : ℝ) (T.o.pow (κ × D)) =
      regSmul T ω (ε N) (T.o.pow (κ × D)) ⊔ T.scale2 (N : ℝ) (T.o.pow (κ × D)) := by
  set o := T.o.pow (κ × D) with ho
  have hSuccSupEq : ∀ N : ℕ, regSmul T ω (ε (N + 1)) o ⊔ T.scale2 (N : ℝ) o = regSmul T ω (ε N) o ⊔ T.scale2 (N : ℝ) o := by
    intro N
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hε N).2
    have h1 : ε (N + 1) = ε N + (((P : ℕ) : ℤ) ^ N : ℤ) * c := by
      push_cast; rw [mul_comm, hc]; ring
    have h2 : ε N = ε (N + 1) + (((P : ℕ) : ℤ) ^ N : ℤ) * (-c) := by
      push_cast; rw [mul_neg, mul_comm, hc]; ring
    apply le_antisymm
    · exact sup_le (h1 ▸ regSmul_add_prime_pow_mul_le T ω hT N _ _) le_sup_right
    · refine sup_le ?_ le_sup_right
      rw [h2]
      exact regSmul_add_prime_pow_mul_le T ω hT N _ _
  obtain ⟨U, hU, hlim⟩ := T.limit (fun N : ℕ => regSmul T ω (ε N) o ⊔ T.scale2 (N : ℝ) o)
    (fun N => T.supShiftedOriginMem _ _ (regSmul_base_pow_mem_closed T ω (ε N)))
    (fun N => by
      have hle : T.scale2 ((N + 1 : ℕ) : ℝ) o ≤ T.scale2 (N : ℝ) o :=
        Closed2.shift_antitone (by push_cast; linarith) Closed2.base_pow_mem_closed
      show _ = regSmul T ω (ε (N + 1)) o ⊔ T.scale2 ((N + 1 : ℕ) : ℝ) o ⊔ T.scale2 (N : ℝ) o
      rw [sup_assoc, sup_eq_right.2 hle, hSuccSupEq])
  exact ⟨U, hU, hlim⟩

theorem exists_idempotentFamily2 {P : Nat.Primes} (hT : T.isPadicScaling P) {ε : ℕ → O} (hε : IsApproxIdempotentSeq P ε) :
    ∃ u, IsIdempotentFamily2 T ω ε u := by
  refine ⟨fun κ _ => Classical.choose
    (@exists_closed_idempotent_limit O _ D _ T ω κ _ (Classical.decEq κ) P hT ε hε), ?_⟩
  intro κ _ inst
  have hChoiceSpec := Classical.choose_spec (@exists_closed_idempotent_limit O _ D _ T ω κ _ (Classical.decEq κ) P hT ε hε)
  obtain rfl : inst = Classical.decEq κ := Subsingleton.elim _ _
  exact ⟨hChoiceSpec.1, hChoiceSpec.2⟩

end ZeroEstimates.Field
