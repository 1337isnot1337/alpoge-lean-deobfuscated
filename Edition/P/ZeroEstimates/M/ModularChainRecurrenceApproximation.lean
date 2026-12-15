/- Reading edition
Proves coordinate-reduction compatibilities, builds a bijective backward affine-recurrence
map on modular tuple spaces, and transfers approximations along linear recurrence chains
with an additive error bound.
-/

module
public import P.ZeroEstimates.C.CoordinateReductionMod
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroEstimates.Field
namespace ChainApproximation2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) {m : ℕ}

theorem coordReduce_add (v v' : O) : coordReduce b m (v + v') = coordReduce b m v + coordReduce b m v' := by
  funext j
  simp [coordReduce]

theorem coordReduce_modulus_smul (w : O) : coordReduce b m ((m : ℤ) • w) = 0 := by
  funext j
  simp only [coordReduce, map_zsmul, Finsupp.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_self, zero_mul, Pi.zero_apply]

theorem coordReduce_integerLift [NeZero m] (x : ResidueVector D m) : coordReduce b m (lift2 b x) = x := by
  funext j
  simp only [coordReduce, lift2]
  rw [Module.Basis.repr_sum_self]
  simp

theorem eq_add_smul_of_coordReduce_eq {v v' : O} (h : coordReduce b m v = coordReduce b m v') :
    ∃ w : O, v = v' + (m : ℤ) • w := by
  have hd : ∀ j, (m : ℤ) ∣ b.repr v j - b.repr v' j := fun j =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun h j).symm
  refine ⟨∑ j, ((b.repr v j - b.repr v' j) / m) • b j, b.repr.injective (Finsupp.ext fun j => ?_)⟩
  simp only [map_add, map_zsmul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Module.Basis.repr_sum_self]
  rw [Int.mul_ediv_cancel' (hd j)]
  ring

theorem coordReduce_mul_congr (t : O) {v v' : O} (h : coordReduce b m v = coordReduce b m v') :
    coordReduce b m (t * v) = coordReduce b m (t * v') := by
  obtain ⟨w, rfl⟩ := eq_add_smul_of_coordReduce_eq b h
  rw [mul_add, mul_smul_comm, coordReduce_add, coordReduce_modulus_smul, add_zero]

def mulMod (t : O) (x : ResidueVector D m) : ResidueVector D m := coordReduce b m (t * lift2 b x)

theorem coordReduce_of_eq_add_mul [NeZero m] {v l t v' : O} (h : v = l + t * v') :
    coordReduce b m v = coordReduce b m l + mulMod b t (coordReduce b m v') := by
  rw [h, coordReduce_add]
  unfold mulMod
  rw [coordReduce_mul_congr b t (coordReduce_integerLift b (coordReduce b m v')).symm]

theorem union_bound_finset {ι : Type} (s : Finset ι) (A : ι → SampleDomain → Prop) :
    prob (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, prob (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, FiniteProbability.prob_eq_zero_of_impossible (fun ω h => by simp at h)]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine le_trans (FiniteProbability.event_measure_le_add_of_imp_or (B := A i) (C := fun ω => ∃ i ∈ s, A i ω) ?_) (by linarith)
    intro ω h1 h2 h3
    obtain ⟨i', hi', h⟩ := h3
    rcases Finset.mem_insert.mp hi' with rfl | hi'
    · exact h1 h
    · exact h2 ⟨i', hi', h⟩

variable (n k : ℕ) (a : ℕ → O)

def backwardSumAux (g : ℕ → ResidueVector D m) : ℕ → ResidueVector D m
  | 0 => g n
  | d + 1 => if k < n - (d + 1) then g (n - (d + 1)) + mulMod b (a (n - (d + 1))) (backwardSumAux g d)
      else g (n - (d + 1))

def chainSolve (g : ℕ → ResidueVector D m) (j : ℕ) : ResidueVector D m := backwardSumAux b n k a g (n - j)

theorem chainSolve_top (g : ℕ → ResidueVector D m) : chainSolve b n k a g n = g n := by
  simp [chainSolve, backwardSumAux]

theorem chainSolve_step (g : ℕ → ResidueVector D m) {j : ℕ} (hkj : k < j) (hjn : j < n) :
    chainSolve b n k a g j = g j + mulMod b (a j) (chainSolve b n k a g (j + 1)) := by
  have e1 : n - j = n - (j + 1) + 1 := by omega
  have e2 : n - (n - (j + 1) + 1) = j := by omega
  rw [chainSolve, e1, backwardSumAux, e2, ite_eq_left hkj]
  rfl

theorem chainSolve_of_not_lt (g : ℕ → ResidueVector D m) {j : ℕ} (hkj : ¬ k < j) (hjn : j < n) : chainSolve b n k a g j = g j := by
  have e1 : n - j = n - (j + 1) + 1 := by omega
  have e2 : n - (n - (j + 1) + 1) = j := by omega
  rw [chainSolve, e1, backwardSumAux, e2, ite_eq_right hkj]

def extendFinZero (g : Fin (n + 1) → ResidueVector D m) (j : ℕ) : ResidueVector D m := if h : j < n + 1 then g ⟨j, h⟩ else 0

theorem extendFinZero_of_lt (g : Fin (n + 1) → ResidueVector D m) {j : ℕ} (hj : j < n + 1) : extendFinZero n g j = g ⟨j, hj⟩ := by
  simp [extendFinZero, hj]

def degree_blockSum_ge (g : Fin (n + 1) → ResidueVector D m) : Fin (n + 1) → ResidueVector D m := fun j => chainSolve b n k a (extendFinZero n g) j

def backwardDifference (e : Fin (n + 1) → ResidueVector D m) : Fin (n + 1) → ResidueVector D m := fun j =>
  if k < (j : ℕ) ∧ (j : ℕ) < n then e j - mulMod b (a j) (extendFinZero n e (j + 1)) else e j

theorem backward_difference_backward_sum (g : Fin (n + 1) → ResidueVector D m) : backwardDifference b n k a (degree_blockSum_ge b n k a g) = g := by
  funext ⟨j, hj⟩
  simp only [backwardDifference, degree_blockSum_ge, Fin.val_mk]
  split_ifs with h
  · have h1 : extendFinZero n (degree_blockSum_ge b n k a g) (j + 1) = chainSolve b n k a (extendFinZero n g) (j + 1) := by
      rw [extendFinZero_of_lt n _ (show j + 1 < n + 1 by omega)]
      rfl
    rw [h1, chainSolve_step b n k a _ h.1 h.2, extendFinZero_of_lt n g hj, add_sub_cancel_right]
  · by_cases hjn : j < n
    · rw [chainSolve_of_not_lt b n k a _ (fun hk => h ⟨hk, hjn⟩) hjn, extendFinZero_of_lt n g hj]
    · obtain rfl : j = n := by omega
      rw [chainSolve_top, extendFinZero_of_lt _    g hj]

theorem chainSolveFin_injective : Function.Injective (degree_blockSum_ge b n k a (m := m)) :=
  Function.LeftInverse.injective (backward_difference_backward_sum b n k a)

def chainSolveEquiv [NeZero m] : (Fin (n + 1) → ResidueVector D m) ≃ (Fin (n + 1) → ResidueVector D m) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (chainSolveFin_injective b n k a))

theorem exists_approx_of_chain_recurrence [NeZero m] (hk : k ≤ n) (ℓ H : ℕ → SampleDomain → O) {F : SampleDomain → (Fin (n + 1) → ResidueVector D m)}
    (hF : Uniform2 F) (ε : Fin (n + 1) → ℝ)
    (hErrorBound17 : ∀ j : Fin (n + 1), prob (fun ω => F ω j ≠ coordReduce b m (ℓ j ω)) ≤ ε j) {w : ℝ} (hw : 0 ≤ w)
    (affine_height_le_projection_add_const : ∀ j < k, H j = ℓ j) (htop : k < n → H n = ℓ n)
    (hchain : ∀ j, k < j → j < n → prob (fun ω => H j ω ≠ ℓ j ω + a j * H (j + 1) ω) ≤ w) :
    ∃ E : SampleDomain → (Fin (n + 1) → ResidueVector D m), Uniform2 E ∧
      prob (fun ω => ∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ coordReduce b m (H j ω)) ≤ ∑ j, ε j + n * w := by
  refine ⟨fun ω => chainSolveEquiv b n k a (F ω), Locality.nondegenerate_comp_equiv hF _, ?_⟩
  have key : ∀ ω, (∀ j : Fin (n + 1), F ω j = coordReduce b m (ℓ j ω)) →
      (∀ j ∈ Finset.Ioo k n, H j ω = ℓ j ω + a j * H (j + 1) ω) →
      ∀ d j, n - j = d → j < n + 1 → j ≠ k → chainSolve b n k a (extendFinZero n (F ω)) j = coordReduce b m (H j ω) := by
    intro ω hF' hC d
    induction d with
    | zero =>
      intro j hd hj hjk
      have hKLtN : k < n := by omega
      rw [show j = n by omega, chainSolve_top, htop hKLtN, extendFinZero_of_lt n _ (Nat.lt_succ_self n)]
      exact hF' ⟨n, Nat.lt_succ_self n⟩
    | succ d ih =>
      intro j hd hj hjk
      have hjn : j < n := by omega
      have hComponentEq : extendFinZero n (F ω) j = coordReduce b m (ℓ j ω) := by
        rw [extendFinZero_of_lt n _ hj]
        exact hF' ⟨j, hj⟩
      by_cases hkj : k < j
      · rw [chainSolve_step b n k a _ hkj hjn, ih (j + 1) (by omega) (by omega) (by omega), hComponentEq]
        exact (coordReduce_of_eq_add_mul b (hC j (Finset.mem_Ioo.mpr ⟨hkj, hjn⟩))).symm
      · rw [chainSolve_of_not_lt b n k a _ hkj hjn, hComponentEq, affine_height_le_projection_add_const j (by omega)]
  have hsub : ∀ ω, (∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ chainSolveEquiv b n k a (F ω) j ≠ coordReduce b m (H j ω)) →
      (∃ j ∈ (Finset.univ : Finset (Fin (n + 1))), F ω j ≠ coordReduce b m (ℓ j ω)) ∨
        (∃ j ∈ Finset.Ioo k n, H j ω ≠ ℓ j ω + a j * H (j + 1) ω) := by
    rintro ω ⟨j, hjk, hAtJ⟩
    by_contra hc
    push_neg at hc
    exact hAtJ (key ω (fun j => hc.1 j (Finset.mem_univ _)) hc.2 _ j rfl j.2 hjk)
  refine le_trans (FiniteProbability.prob_mono hsub) (le_trans (FiniteProbability.event_measure_le_add_of_imp_or (fun ω h1 h2 h => h.elim h1 h2)) ?_)
  refine add_le_add ?_ ?_
  · exact le_trans (union_bound_finset Finset.univ (fun j ω => F ω j ≠ coordReduce b m (ℓ j ω)))
      (Finset.sum_le_sum fun j _ => hErrorBound17 j)
  · refine le_trans (union_bound_finset (Finset.Ioo k n) (fun j ω => H j ω ≠ ℓ j ω + a j * H (j + 1) ω))
      (le_trans (Finset.sum_le_sum fun j hj =>
        hchain j (Finset.mem_Ioo.mp hj).1 (Finset.mem_Ioo.mp hj).2) ?_)
    rw [Finset.sum_const, Nat.card_Ioo, nsmul_eq_mul]
    gcongr
    exact_mod_cast (by omega : n - k - 1 ≤ n)

end ChainApproximation2
end ZeroEstimates.Field
