/- Reading edition
Constructs a nondegenerate vector of modular maps agreeing with the reductions of an
approximately affine recurrence chain outside a single skipped coordinate, with a combined
exception bound.
-/

module
public import P.ZeroEstimates.I.IndependentResidueVectorApproximation
public import P.ZeroEstimates.T.TriangularModularRecursion

@[expose] public section

open scoped BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

theorem exists_nondegenerate_chain_approx (n k m : ℕ) [NeZero m] (hk : k ≤ n) (a c : ℤ) (ℓ H : ℕ → SampleDomain → ℤ) (ε : ℕ → ℝ)
    {w : ℝ} (hw : 0 ≤ w)
    (hY : ∀ j < n + 1, ∃ (Q : ℕ) (_ : NeZero Q) (Y : SampleDomain → ZMod Q), Uniform2 Y ∧ ℓ j = lift2 Y ∧ (m : ℝ) / Q ≤ ε j)
    (hI : ∀ j < n + 1, Indep (ℓ j) (integerLiftTail (n + 1) ℓ (j + 1)))
    (affine_height_le_projection_add_const : ∀ j < k, H j = ℓ j) (htop : k < n → H n = ℓ n)
    (hchain : ∀ j, k < j → j < n →
      prob (fun ω => H j ω ≠ ℓ j ω + a * (if j + 1 = n then c * H n ω else H (j + 1) ω)) ≤ w) :
    ∃ E : SampleDomain → (Fin (n + 1) → ZMod m), Uniform2 E ∧
      prob (fun ω => ∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ project2 m (H j) ω) ≤
        ∑ j : Fin (n + 1), ε j + n * w := by
  obtain ⟨G, hGProp, hGSpec⟩ := exists_nondegenerate_residue_vector (n + 1) m ℓ ε hY hI
  refine ⟨fun ω => degree_blockSum_ge n k m a c (G ω), nondegenerate_triangularRec hGProp, ?_⟩
  have hsub : ∀ ω, (∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ degree_blockSum_ge n k m a c (G ω) j ≠ project2 m (H j) ω) →
      (∃ j ∈ (Finset.univ : Finset (Fin (n + 1))), G ω j ≠ project2 m (ℓ j) ω) ∨
        (∃ j ∈ Finset.Ioo k n, H j ω ≠ ℓ j ω + a * (if j + 1 = n then c * H n ω else H (j + 1) ω)) := by
    intro ω ⟨j, hjk, hjProp⟩
    by_contra hcon
    push_neg at hcon
    obtain ⟨h1, h2⟩ := hcon
    apply hjProp
    have hjl := j.isLt
    by_cases hjn : (j : ℕ) = n
    · have hkLtN : k < n := by omega
      have hH : H j = ℓ j := by   rw [hjn]; exact htop hkLtN
      simp only [degree_blockSum_ge]
      rw [if_pos (Or.inr hjn),    h1 j (Finset.mem_univ _), hH]
    · by_cases hJLtK2 : (j : ℕ) < k
      · simp only [degree_blockSum_ge]
        rw [if_pos (Or.inl (by omega)), h1 j (Finset.mem_univ _), affine_height_le_projection_add_const j hJLtK2]
      · have hkj : k < j := by omega
        have hjLtN : (j : ℕ) < n := by omega
        simp only [degree_blockSum_ge]
        rw [if_neg (by omega)]
        refine backwardRec_eq_intCast          (G ω) (fun i => ℓ i ω) (fun i => H i ω) ?_ ?_ ?_ hkj hjLtN
        · rw [h1 (Fin.last n) (Finset.mem_univ _)]
          simp only [project2, Fin.val_last]
          rw [htop (by omega)]
        · intro i hi hki
          rw [h1 ⟨i, by omega⟩ (Finset.mem_univ _)]
          rfl
        · intro i hki hiUpper
          exact h2 i (Finset.mem_Ioo.mpr ⟨hki, hiUpper⟩)
  calc prob (fun ω => ∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ degree_blockSum_ge n k m a c (G ω) j ≠ project2 m (H j) ω)
      ≤ prob (fun ω => (∃ j ∈ (Finset.univ : Finset (Fin (n + 1))), G ω j ≠ project2 m (ℓ j) ω) ∨
          (∃ j ∈ Finset.Ioo k n, H j ω ≠ ℓ j ω + a * (if j + 1 = n then c * H n ω else H (j + 1) ω))) :=
        FiniteProbability.prob_mono hsub
    _ ≤ prob (fun ω => ∃ j ∈ (Finset.univ : Finset (Fin (n + 1))), G ω j ≠ project2 m (ℓ j) ω) +
          prob (fun ω => ∃ j ∈ Finset.Ioo k n,
            H j ω ≠ ℓ j ω + a * (if j + 1 = n then c * H n ω else H (j + 1) ω)) :=
        FiniteProbability.event_measure_le_add_of_imp_or fun ω h1 h2 h => h.elim h1 h2
    _ ≤ ∑ j : Fin (n + 1), ε j + ∑ j ∈ Finset.Ioo k n, w :=
        add_le_add (le_trans (measure_finset_exists_le_sum _ _) (Finset.sum_le_sum fun j _ => hGSpec j))
          (le_trans (measure_finset_exists_le_sum _ _) (Finset.sum_le_sum fun j hj =>
            hchain j (Finset.mem_Ioo.mp hj).1 (Finset.mem_Ioo.mp hj).2))
    _ ≤ ∑ j : Fin (n + 1), ε j + n * w := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioo]
        gcongr
        exact_mod_cast (by omega : n - k - 1 ≤ n)

end ZeroEstimates
