/- Reading edition
Defines the four-point equality indicator and four-cycle contractions of sign tables and
bounds them. Shows invariance under padding, monotonicity and signed reweighting, and
transfers cycle approximations along product decompositions.
-/

module

public import P.Auxiliary.S.SignTableDiagonalApproxHardness
public import P.Auxiliary.B.BoundedExpansionOfRationalArrays

@[expose] public section

open Finset

namespace AuxiliaryTheory.ProductExpansion.CycleContraction

variable {X Y R A B A' B' : Type}

def fourCycleIndicator [DecidableEq X] (x : Fin 4 → X) : ℤ := if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0

def cycleContraction [Fintype A] [Fintype B] (T : Fin 4 → X → A → B → SignType) (x : Fin 4 → X) : ℤ :=
  ∑ hV01, ∑ i₂₃, ∑ cellThree, ∑ indexTwoFour, (T 0 (x 0) hV01 cellThree : ℤ) * (T 1 (x 1) hV01 indexTwoFour : ℤ) *
    (T 2 (x 2) i₂₃ indexTwoFour : ℤ) * (T 3 (x 3) i₂₃ cellThree : ℤ)

theorem eval_eq_table_div_pow {N : ℕ} (t : SignTable N) (x : Fin 4 → Fin (2 ^ N)) :
    t.value2 x = cycleContraction t.table x / 2 ^ t.h := by
  simp [SignTable.value2, cycleContraction]

theorem abs_cycle_contraction_le [Fintype A] [Fintype B] (T : Fin 4 → X → A → B → SignType)
    (x : Fin 4 → X) :
    |cycleContraction T x| ≤ (Fintype.card A * Fintype.card B : ℕ) ^ 2 := by
  have key : ∀ {ι : Type} [Fintype ι] (f : ι → ℤ) c, (∀ i, |f i| ≤ c) →
      |∑ i, f i| ≤ Fintype.card ι * c := fun f c h =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ c fun i _ => h i).trans (by simp))
  unfold cycleContraction
  refine (key _ _ fun _ => key _ _ fun _ => key _ _ fun _ => key _ 1 fun _ => ?_).trans_eq
    (by push_cast; ring)
  simp only [← SignType.coe_mul]
  exact (by decide : ∀ s : SignType, |(s : ℤ)| ≤ 1) _

private theorem sum_eq_sum_of_zero_off_range [Fintype A] [Fintype A'] {e : A → A'} (he : Function.Injective e)
    (f : A' → ℤ) (h : ∀ a', a' ∉ Set.range e → f a' = 0) : ∑ a', f a' = ∑ a, f (e a) :=
  (Fintype.sum_of_injective e he _ f h fun _ => rfl).symm

private theorem cycle_contraction_extend_right [Fintype A] [Fintype B] [Fintype B']
    (T : Fin 4 → X → A → B → SignType) {e : B → B'} (he : Function.Injective e) :
    cycleContraction (fun v x i => Function.extend e (T v x i) 0) = cycleContraction T := by
  funext x
  simp only [cycleContraction]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_eq_sum_of_zero_off_range he _ fun b hb => by simp [Function.extend_apply' _ _ _ hb]]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_eq_sum_of_zero_off_range he _ fun b hb => by simp [Function.extend_apply' _ _ _ hb]]
  simp [he.extend_apply]

private theorem cycle_contraction_extend_left [Fintype A] [Fintype A'] [Fintype B]
    (T : Fin 4 → X → A → B → SignType) {e : A → A'} (he : Function.Injective e) :
    cycleContraction (fun v x => Function.extend e (T v x) 0) = cycleContraction T := by
  funext x
  simp only [cycleContraction]
  rw [sum_eq_sum_of_zero_off_range he _ fun a ha => by simp [Function.extend_apply' _ _ _ ha]]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_sum_of_zero_off_range he _ fun a ha => by simp [Function.extend_apply' _ _ _ ha]]
  simp [he.extend_apply]

def IsCycleContraction (N : ℕ) (f : (Fin 4 → X) → ℤ) : Prop :=
  ∃ p ≤ N, ∃ T : Fin 4 → X → Fin (2 ^ p) → Fin (2 ^ (N - p)) → SignType, f = cycleContraction T

theorem is_cycle_contraction_of_card_le [Fintype A] [Fintype B] (T : Fin 4 → X → A → B → SignType) {p q N : ℕ}
    (hN : p + q ≤ N) (hA : Fintype.card A ≤ 2 ^ p) (hB : Fintype.card B ≤ 2 ^ q) :
    IsCycleContraction N (cycleContraction T) := by
  obtain ⟨eA⟩ := Function.Embedding.nonempty_of_card_le (β := Fin (2 ^ p)) (by simpa using hA)
  obtain ⟨eB⟩ := Function.Embedding.nonempty_of_card_le (β := Fin (2 ^ (N - p)))
    (by simpa using hB.trans (Nat.pow_le_pow_right two_pos (by omega)))
  exact ⟨p, by omega, _, ((cycle_contraction_extend_left _ eA.injective).trans
    (cycle_contraction_extend_right T eB.injective)).symm⟩

theorem IsCycleContraction.mono {N N' : ℕ} {f : (Fin 4 → X) → ℤ} (h : IsCycleContraction N f) (hN : N ≤ N') :
    IsCycleContraction N' f := by
  obtain ⟨p, hp, T, rfl⟩ := h
  exact is_cycle_contraction_of_card_le T (p := p) (q := N - p) (by omega) (by simp) (by simp)

theorem IsCycleContraction.sub2 {N : ℕ} {f : (Fin 4 → X) → ℤ} (h : IsCycleContraction N f) (a : Fin 4 → Y → SignType)
    (g : Y → X) : IsCycleContraction N fun y => (∏ v, (a v (y v) : ℤ)) * f fun v => g (y v) := by
  obtain ⟨p, hp, T, rfl⟩ := h
  refine ⟨p, hp, fun v y i k => a v y * T v (g y) i k, funext fun y => ?_⟩
  simp only [cycleContraction, mul_sum, SignType.coe_mul, Fin.prod_univ_four]
  ring_nf

def HasCycleApproximation (X : Type) [DecidableEq X] (N : ℕ) (J θ acc : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (f : ι → (Fin 4 → X) → ℤ) (h : ι → ℕ) (Z : (Fin 4 → X) → ℤ),
    (Fintype.card ι : ℝ) ≤ J ∧ (∀ i, IsCycleContraction N (f i)) ∧
    ∀ x, |θ * fourCycleIndicator x - ∑ i, (f i x : ℝ) / 2 ^ h i - Z x| ≤ acc

variable {N n : ℕ} {J θ acc : ℝ}

theorem HasCycleApproximation.to_sign_table_approximation (h : HasCycleApproximation (Fin (2 ^ n)) N J θ acc) (hN : N ≤ n) :
    ∃ J' : ℕ, (J' : ℝ) ≤ J ∧ approxBySignTables n J' θ acc := by
  obtain ⟨ι, _, f, hh, Z, hIndexJ, hf, hDataZ⟩ := h
  choose p hp T hT using fun i => (hf i).mono hN
  let t : ι → SignTable n := fun i => ⟨p i, hp i, hh i, T i⟩
  refine ⟨_, hIndexJ, t ∘ (Fintype.equivFin ι).symm, Z, fun x => ?_⟩
  have := hDataZ x
  rw [← (Fintype.equivFin ι).symm.sum_comp] at this
  simpa [eval_eq_table_div_pow, t, hT, fourCycleIndicator, diagonalIndicator2] using this

private theorem sum_pair_indicators_eq_diagonal [Fintype R] [DecidableEq R] (x : Fin 4 → R) :
    ∑ a : R × R, ∏ v, (((if x v = ![a.1, a.2, a.1, a.2] v then 1 else 0 : SignType) : ℤ))
      = fourCycleIndicator x := by
  rw [Fintype.sum_eq_single (x 0, x 1)]
  · rw [fourCycleIndicator, if_congr (and_congr eq_comm eq_comm) rfl rfl]
    by_cases h2 : x 2 = x 0 <;> by_cases h3 : x 3 = x 1 <;> simp [Fin.prod_univ_four, h2, h3]
  · rintro ⟨a, b⟩ hab
    by_cases h0 : x 0 = a <;> by_cases h1 : x 1 = b <;> simp [Fin.prod_univ_four, h0, h1] at hab ⊢

theorem HasCycleApproximation.of_equiv_prod [DecidableEq X] [DecidableEq Y] [Fintype R] [DecidableEq R]
    (h : HasCycleApproximation X N J θ acc) (e : Y ≃ X × R) :
    HasCycleApproximation Y N (J * Fintype.card R ^ 2) θ acc := by
  obtain ⟨ι, _, f, hh, Z, hIndexJ, hf, hDataZ⟩ := h
  let s (a : R × R) (v : Fin 4) (r : R) : SignType := if r = ![a.1, a.2, a.1, a.2] v then 1 else 0
  let p1 (y : Fin 4 → Y) (v : Fin 4) := (e (y v)).1
  let p2 (y : Fin 4 → Y) (v : Fin 4) := (e (y v)).2
  refine ⟨ι × (R × R), inferInstance, fun ia y => (∏ v, (s ia.2 v (p2 y v) : ℤ)) * f ia.1 (p1 y),
    fun ia => hh ia.1, fun y => fourCycleIndicator (p2 y) * Z (p1 y), ?_,
    fun ia => (hf ia.1).sub2 (fun v y => s ia.2 v (e y).2) fun y => (e y).1, fun y => ?_⟩
  · push_cast [Fintype.card_prod, sq]; gcongr
  have hc : (fourCycleIndicator y : ℝ) = fourCycleIndicator (p2 y) * fourCycleIndicator (p1 y) := by
    simp only [fourCycleIndicator, p1, p2, ← e.injective.eq_iff, Prod.ext_iff]
    split_ifs <;> simp_all
  have key : ∑ ia : ι × (R × R), (((∏ v, (s ia.2 v (p2 y v) : ℤ)) * f ia.1 (p1 y) : ℤ) : ℝ) /
      2 ^ hh ia.1 = fourCycleIndicator (p2 y) * ∑ i, (f i (p1 y) : ℝ) / 2 ^ hh i := by
    rw [Fintype.sum_prod_type, mul_sum, ← sum_pair_indicators_eq_diagonal (p2 y)]
    push_cast [s, sum_mul, mul_div_assoc]
    rfl
  have h1 : |(fourCycleIndicator (p2 y) : ℝ)| ≤ 1 := by unfold fourCycleIndicator; split_ifs <;> simp
  rw [key, hc]
  exact Eq.trans_le (by rw [← abs_mul]; push_cast; congr 1; ring)
    ((mul_le_of_le_one_left (abs_nonneg _) h1).trans (hDataZ (p1 y)))

end AuxiliaryTheory.ProductExpansion.CycleContraction
