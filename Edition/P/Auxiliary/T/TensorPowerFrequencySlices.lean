/- Reading edition
Decomposes tensor powers into integer restrictions indexed by coordinate frequencies,
computes their weights, and relates iterated tensor powers to flattened arrays.
-/

module

public import P.Auxiliary.W.WeightedValuationsFromFrequencyProfiles

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {V : Type} {X Y Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {n : ℕ}

set_option linter.unusedSectionVars false

section count
variable {A L : Type} [Fintype A]

open Classical in
def left_independent_input_proof (c : A → L) (a : Fin n → A) (l : L) : ℕ := #{i | c (a i) = l}

open Classical in
theorem count_lt_length_succ (c : A → L) (a : Fin n → A) (l : L) : left_independent_input_proof c a l < n + 1 :=
  Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))

theorem sum_eq_sum_mul_count [Fintype L] (c : A → L) (a : Fin n → A) (f : L → ℝ) :
    ∑ i, f (c (a i)) = ∑ l, f l * left_independent_input_proof c a l := by
  classical
  rw [← sum_fiberwise univ fun i => c (a i)]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_congr rfl fun i hi => congrArg f (mem_filter.1 hi).2, sum_const, nsmul_eq_mul, mul_comm, left_independent_input_proof]

theorem count_eq_of_identity_count_eq (c : A → L) {a b : Fin n → A} (h : left_independent_input_proof (fun x => x) a = left_independent_input_proof (fun x => x) b) :
    left_independent_input_proof c a = left_independent_input_proof c b := by
  classical
  have key : ∀ (a : Fin n → A) l, (left_independent_input_proof c a l : ℝ) = ∑ x, (if c x = l then 1 else 0 : ℝ) * left_independent_input_proof (fun x => x) a x :=
    fun a l => by rw [← sum_eq_sum_mul_count (fun x => x) a fun x => if c x = l then 1 else 0]; simp [left_independent_input_proof]
  funext l
  exact Nat.cast_injective (R := ℝ) (by rw [key, key, h])

end count

theorem int_restricts_of_masked_pullback {R : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (p : ∀ v, X v → Prop)
    (hR : ∀ x, (∀ v, p v (x v)) → R x = T fun v => f v (x v)) (hSizePos2 : ∀ x, ¬(∀ v, p v (x v)) → R x = 0) :
    IntRestricts R T := by
  classical
  refine IntRestricts.sub2 (fun v a => if p v a then 1 else 0) f fun x => ?_
  by_cases hp : ∀ v, p v (x v)
  · simp [hp, hR x hp]
  · obtain ⟨v, hFailure⟩ := not_forall.1 hp
    rw [hSizePos2 x hp, prod_eq_zero (mem_univ v) (by simp [hFailure]), zero_mul]

variable (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ)

theorem slice_eq_pow_of_counts_eq {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : ∀ v, left_independent_input_proof (c v) (z v) = τ v) :
    coordinateSubmodule c T n τ z = scale2 n T z := ite_eq_left fun v l => congrFun (h v) l

theorem slice_eq_zero_of_counts_ne {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : ¬∀ v, left_independent_input_proof (c v) (z v) = τ v) :
    coordinateSubmodule c T n τ z = 0 := ite_eq_right fun h' => h fun v => funext (h' v)

variable {c T}

theorem counts_eq_of_slice_ne_zero {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : coordinateSubmodule c T n τ z ≠ 0) :
    ∀ v, left_independent_input_proof (c v) (z v) = τ v := by_contra fun h' => h (slice_eq_zero_of_counts_ne c T h')

theorem pow_ne_zero_of_slice_ne_zero {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : coordinateSubmodule c T n τ z ≠ 0) : scale2 n T z ≠ 0 :=
  slice_eq_pow_of_counts_eq c T (counts_eq_of_slice_ne_zero h) ▸ h

theorem frequency_weight_eq_sum [∀ v, Fintype (Λ v)] (β : ∀ v, Λ v → ℝ) {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v}
    (h : ∀ v, left_independent_input_proof (c v) (z v) = τ v) : frequencyWeight β τ = ∑ v, ∑ i, β v (c v (z v i)) :=
  sum_congr rfl fun v _ => by rw [sum_eq_sum_mul_count, h]

theorem slice_int_restricts_pow (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, Λ v → ℕ) : IntRestricts (coordinateSubmodule c T n τ) (scale2 n T) :=
  int_restricts_of_masked_pullback (fun _ a => a) (fun v a => left_independent_input_proof (c v) a = τ v) (fun _ => slice_eq_pow_of_counts_eq c T)
    fun _ => slice_eq_zero_of_counts_ne c T

def frequencyProfile (c : ∀ v, X v → Λ v) (z : ∀ v, Fin n → X v) (v : V) (l : Λ v) : Fin (n + 1) := ⟨left_independent_input_proof (c v) (z v) l, count_lt_length_succ ..⟩

theorem frequency_profile_eq_iff {z : ∀ v, Fin n → X v} {τ : ∀ v, Λ v → Fin (n + 1)} :
    frequencyProfile c z = τ ↔ ∀ v, left_independent_input_proof (c v) (z v) = fun l => (τ v l : ℕ) := by
  simp only [funext_iff, Fin.ext_iff, frequencyProfile]

theorem sum_eq_at_frequency_profile [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)]
    (U : (∀ v, Λ v → Fin (n + 1)) → (∀ v, Fin n → X v) → ℚ)
    (hU : ∀ τ z, ¬(∀ v, left_independent_input_proof (c v) (z v) = fun l => (τ v l : ℕ)) → U τ z = 0) (z : ∀ v, Fin n → X v) :
    (∑ τ, U τ) z = U (frequencyProfile c z) z := by
  rw [Finset.sum_apply]
  exact sum_eq_single _ (fun τ _ hτ => hU τ z fun h => hτ (frequency_profile_eq_iff.2 h).symm) (by simp)

theorem sum_slices_eq_tensor_pow [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)] (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ) (n : ℕ) :
    ∑ τ : ∀ v, Λ v → Fin (n + 1), coordinateSubmodule c T n (fun v l => τ v l) = scale2 n T := by
  funext z
  rw [sum_eq_at_frequency_profile (c := c) _ fun _ _ => slice_eq_zero_of_counts_ne c T]
  exact slice_eq_pow_of_counts_eq c T fun _ => rfl

theorem log_card_frequency_profiles [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)] (n : ℕ) :
    Real.log (Fintype.card (∀ v, Λ v → Fin (n + 1))) = (∑ v, (Fintype.card (Λ v) : ℝ)) * Real.log (n + 1) := by
  simp [prod_pow_eq_pow_sum]

def flattenEquiv (X : Type) (m n : ℕ) : (Fin m → Fin n → X) ≃ (Fin (m * n) → X) :=
  (Equiv.curry _ _ _).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl X))

theorem prod_flatten {M : Type} [CommMonoid M] {m : ℕ} (f : (∀ v, X v) → M) (z : ∀ v, Fin m → Fin n → X v) :
    (∏ k, f fun v => flattenEquiv (X v) m n (z v) k) = ∏ j, ∏ i, f fun v => z v j i := by
  rw [← Fintype.prod_prod_type', ← finProdFinEquiv.prod_comp]
  simp [flattenEquiv, Function.uncurry]

theorem tensor_pow_flatten {m : ℕ} (T : (∀ v, X v) → ℚ) (z : ∀ v, Fin m → Fin n → X v) :
    (scale2 (m * n) T fun v => flattenEquiv (X v) m n (z v)) = scale2 m (scale2 n T) z := prod_flatten T z

theorem sum_flatten2 {A : Type} {m : ℕ} (f : A → ℝ) (a : Fin m → Fin n → A) :
    ∑ k, f (flattenEquiv A m n a k) = ∑ j, ∑ i, f (a j i) := by
  rw [← Fintype.sum_prod_type', ← finProdFinEquiv.sum_comp]
  simp [flattenEquiv, Function.uncurry]

end AuxiliaryTheory.PlanarValuation
