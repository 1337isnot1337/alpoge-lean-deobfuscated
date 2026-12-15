/- Reading edition
Constructs a nondegenerate vector modulo m approximating reductions of integer lifts
coordinatewise, assuming each lift is independent of its subsequent tail.
-/

module
public import P.PrimeCoordinates.I.IntegerLiftsAndBoxPairsOfDigits
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings

@[expose] public section

open scoped BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

def integerLiftTail (n' : ℕ) (ℓ : ℕ → SampleDomain → ℤ) (j : ℕ) : SampleDomain → (Fin (n' - j) → ℤ) := fun ω i => ℓ (j + i) ω

def snocResidueEquiv (j m : ℕ) : (Fin j → ZMod m) × ZMod m ≃ (Fin (j + 1) → ZMod m) where
  toFun p := Fin.snoc (α := fun _ => ZMod m) p.1 p.2
  invFun g := (Fin.init g, g (Fin.last j))
  left_inv p := by simp [Fin.init_snoc, Fin.snoc_last]
  right_inv g := by simp [Fin.snoc_init_self]

theorem head_tail_determined_by_tail {n' : ℕ} {ℓ : ℕ → SampleDomain → ℤ} {j : ℕ} (hj : j < n') :
    determinedBy (pair2 (ℓ j) (integerLiftTail n' ℓ (j + 1))) (integerLiftTail n' ℓ j) := by
  intro ω ω' h
  have h0 := congrFun h ⟨0, by omega⟩
  simp only [integerLiftTail, Nat.add_zero] at h0
  refine Prod.ext h0 (funext fun i => ?_)
  have h3 := congrFun h ⟨(i : ℕ) + 1, by omega⟩
  simp only [integerLiftTail] at h3 ⊢
  rwa [show j + ((i : ℕ) + 1) = j + 1 + i by omega] at h3

theorem determined_by_integer_lift {Q : ℕ} [NeZero Q] (Y : SampleDomain → ZMod Q) : determinedBy Y (lift2 Y) := by
  intro ω ω' h
  simp only [lift2, Nat.cast_inj] at h
  exact ZMod.val_injective Q h

theorem exists_nondegenerate_residue_vector (n' m : ℕ) [NeZero m] (ℓ : ℕ → SampleDomain → ℤ) (ε : ℕ → ℝ)
    (hY : ∀ j < n', ∃ (Q : ℕ) (_ : NeZero Q) (Y : SampleDomain → ZMod Q), Uniform2 Y ∧ ℓ j = lift2 Y ∧ (m : ℝ) / Q ≤ ε j)
    (hI : ∀ j < n', Indep (ℓ j) (integerLiftTail n' ℓ (j + 1))) :
    ∃ G : SampleDomain → (Fin n' → ZMod m), Uniform2 G ∧ ∀ j : Fin n', prob (fun ω => G ω j ≠ project2 m (ℓ j) ω) ≤ ε j := by
  have hloc : ∀ j ≤ n', Loc (integerLiftTail n' ℓ j) := by
    intro j hj
    exact Loc.stack fun i => (hI (j + i) (by omega)).1
  suffices h : ∀ j ≤ n', ∃ G : SampleDomain → (Fin j → ZMod m), Uniform2 G ∧ Indep G (integerLiftTail n' ℓ j) ∧
      ∀ i : Fin j, prob (fun ω => G ω i ≠ project2 m (ℓ i) ω) ≤ ε i by
    obtain ⟨G, hG, -, he⟩ := h n' le_rfl
    exact ⟨G, hG, he⟩
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun _ i => i.elim0, ⟨FiniteProbability.loc_const _, fun c => ?_⟩, ?_, fun i => i.elim0⟩
    · rw [show Fintype.card (Fin 0 → ZMod m) = 1 by simp]
      rw [Locality.prob_eq_one fun ω => Subsingleton.elim _ _]
      norm_num
    · exact (FiniteProbability.indep_const_unit (hloc 0 (Nat.zero_le _))).symm.mono (fun _ _ _ => Subsingleton.elim _ _)
        (fun _ _ h => h)
  | succ j ih =>
    intro hj
    obtain ⟨G, hGFirst, hGSecond, hGFinal⟩ := ih (by omega)
    obtain ⟨Q, hQ, Y, hNondegY, hℓ, hε⟩ := hY j (by omega)
    haveI := hQ
    have h1 : Indep G (pair2 (ℓ j) (integerLiftTail n' ℓ (j + 1))) :=
      hGSecond.mono (fun _ _ h => h) (head_tail_determined_by_tail (by omega))
    obtain ⟨h2, h3⟩ := Indep.box_assoc2 h1 (hI j (by omega))
    have hDetermined5 : determinedBy Y (ℓ j) := by rw [hℓ]; exact determined_by_integer_lift Y
    have h4 : Indep Y (pair2 G (integerLiftTail n' ℓ (j + 1))) := h3.mono hDetermined5 (fun _ _ h => h)
    obtain ⟨E, hNondegE5, hIndepE7, hECompat⟩ : ∃ E : SampleDomain → ZMod m, Uniform2 E ∧ Indep E (pair2 G (integerLiftTail n' ℓ (j + 1))) ∧
        prob (fun ω => E ω ≠ project2 m (ℓ j) ω) ≤ ε j := by
      by_cases hMLeQ : m ≤ Q
      · obtain ⟨E, hNondegE, hu, hi, hp⟩ := exists_splitting_of_ker_le_range hMLeQ hNondegY h4
        refine ⟨E, (nondegenerate_pair_iff.mp hu).1, hi.mono (fun ω ω' h => congrArg Prod.fst h) (fun _ _ h => h), ?_⟩
        refine le_trans (FiniteProbability.prob_mono fun ω hω => ?_) (le_trans hp hε)
        intro heq
        apply hω
        show E ω = ((ℓ j ω : ℤ) : ZMod m)
        rw [hℓ, heq]
        simp [lift2]
      · obtain ⟨E, hNondegE5, hIndepE7⟩ := exists_nondegenerate_indep (ZMod m) h4.2.1
        refine ⟨E, hNondegE5, hIndepE7, le_trans (FiniteProbability.prob_le_one2 _) ?_⟩
        have hQPos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
        have : (1 : ℝ) ≤ m / Q := by
          rw [le_div_iff₀ hQPos, one_mul]
          exact_mod_cast (le_of_lt (not_le.mp hMLeQ))
        linarith
    have hGE : Indep G E := (hIndepE7.mono (fun _ _ h => h) (fun ω ω' h => congrArg Prod.fst h)).symm
    refine ⟨fun ω => snocResidueEquiv j m (G ω, E ω), ?_, ?_, ?_⟩
    · exact Locality.nondegenerate_comp_equiv (nondegenerate_pair_iff.mpr ⟨hGFirst, hNondegE5, hGE⟩) (snocResidueEquiv j m)
    · have h5 : Indep G (integerLiftTail n' ℓ (j + 1)) := h2.mono (fun ω ω' h => congrArg Prod.fst h) (fun _ _ h => h)
      obtain ⟨hIndepFst, -⟩ := Indep.box_assoc2 hIndepE7 h5
      refine hIndepFst.mono (fun ω ω' h => ?_) (fun _ _ h => h)
      simp only [pair2, Prod.mk.injEq] at h
      simp only [h.1, h.2]
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa [snocResidueEquiv, Fin.snoc_last] using hECompat
      · simpa [snocResidueEquiv, Fin.snoc_castSucc] using hGFinal i
end ZeroEstimates
