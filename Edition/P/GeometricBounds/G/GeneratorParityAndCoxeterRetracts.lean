/- Reading edition
Defines a parity homomorphism for each generator and uses omitted labels and retracts of
powers to study closure under column hypotheses.
-/

import P.GeometricBounds.W.WordMonodromyStepAssembly
import P.GeometricBounds.C.CoxeterActionsAndColorPrefixes

open Equiv ArithmeticCore.MilnorWood2.Order ArithmeticCore.MilnorWood2.Monodromy ArithmeticCore.MilnorWood2.Monodromy.Braid.Invariant2.ColorPrefixActions

namespace ArithmeticCore.MilnorWood2.StepBounds.WordMonodromy

section Parity
variable {d : ℕ}

private def generatorParity (p : Fin d) : Order.InvolutionGroup d →* Multiplicative (ZMod 2) :=
  PresentedGroup.toGroup (f := fun i => if i = p then Multiplicative.ofAdd 1 else 1) (by
    rintro _ ⟨i, rfl⟩
    simp only [map_mul, FreeGroup.lift_apply_of]
    split_ifs <;> decide)

private theorem generatorParity_gen (p i : Fin d) :
    generatorParity p (gen i) = if i = p then Multiplicative.ofAdd 1 else 1 :=
  PresentedGroup.toGroup.of _

private theorem generatorParity_eq_one_of_mem_sub {p : Fin d} {S : Finset (Fin d)} (hp : p ∉ S) {g : Order.InvolutionGroup d}
    (hg : g ∈ sub2 S) : generatorParity p g = 1 := by
  have hle : sub2 S ≤ (generatorParity p).ker := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨i, hi, rfl⟩
    have hip : i ≠ p := by rintro rfl; exact hp hi
    simp [generatorParity_gen, hip]
  exact hle hg

private theorem word_mem_subgroup_to_finset (l : List (Fin d)) : wordProduct2 l ∈ sub2 l.toFinset := by
  unfold wordProduct2
  apply Subgroup.list_prod_mem (K := sub2 l.toFinset)
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨i, by simpa using hi, rfl⟩

end Parity

section Paths
variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private theorem retract_parity_eq_one_of_not_mem (hW : wordActionLaws) (ε : Fin (d + 2) → Sym2 V) {p : Fin (d + 2)}
    {l : List (Fin (d + 2))} (hp : p ∉ l) (y : V) : generatorParity p (exists_conjugating ε y (wordProduct2 l)) = 1 :=
  generatorParity_eq_one_of_mem_sub (by simpa using hp)
    (((hW d V ε y).2.2.2.2 (wordProduct2 l)).2.2.2.2.2 _ (word_mem_subgroup_to_finset l)).1

private theorem closed_of_retract_zpow_eq_one (hW : wordActionLaws) (ε : Fin (d + 2) → Sym2 V) (w : V) {z : ℤ}
    (hz : z ≠ 0) (h : exists_conjugating ε w (subsetWord Finset.univ ^ z) = 1) : IsPeriodic2 ε Finset.univ w := by
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · refine ⟨(-z).toNat, by omega, ?_⟩
    have hd : walkEndpoint ε w (subsetWord Finset.univ ^ z) = w := by rw [← act_retract_eq_act2 hW, h, act_one4 hW]
    have h1 := cocycle_mul2 hW ε w (subsetWord Finset.univ ^ z) (subsetWord Finset.univ ^ (-z))
    rw [← zpow_add, add_neg_cancel, zpow_zero, cocycle_one2 hW, h, hd, one_mul] at h1
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    exact h1.symm
  · refine ⟨z.toNat, by omega, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    exact h

private theorem retract_pow_eq_retract_zpow (hW : wordActionLaws) (ε : Fin (d + 2) → Sym2 V) (g δ : Order.InvolutionGroup (d + 2))
    (h : ∀ x, ∃ m : ℤ, exists_conjugating ε x g = exists_conjugating ε x (δ ^ m)) (x : V) (n : ℕ) :
    ∃ M : ℤ, exists_conjugating ε x (g ^ n) = exists_conjugating ε x (δ ^ M) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨m, hm⟩ := h (walkEndpoint ε x (g ^ n))
    have hd : walkEndpoint ε x (g ^ n) = walkEndpoint ε x (δ ^ M) := by
      rw [← act_retract_eq_act2 hW ε x (g ^ n), hM, act_retract_eq_act2 hW]
    refine ⟨M + m, ?_⟩
    rw [pow_succ, cocycle_mul2 hW, hM, hm, hd, zpow_add, cocycle_mul2 hW ε x (δ ^ M)]

end Paths

theorem column_closure_from_parity : DescentStep := by
  intro hCycleAux erase d D V _ _ j ε ε' hHomExt col v hcyc hnc hcol H
  have hW := hCycleAux.hNormal2
  obtain ⟨π, σ, -, -, hErase, hCompat⟩ := erase d D V j ε ε' hHomExt
  have hProjUniv : π (subsetWord (Finset.univ : Finset (Fin (D + 2)))) = subsetWord (Finset.univ : Finset (Fin (d + 2))) := by
    rw [hErase]; congr 1; ext; simp
  have hSquarePointComm : ∀ x g, walkEndpoint ε' x g = walkEndpoint ε x (π g) := fun x g => ((hCompat x).1 g).1.symm
  have hWirtingerComm : ∀ x g, π (exists_conjugating ε' x g) = exists_conjugating ε x (π g) := fun x g => ((hCompat x).1 g).2.symm
  refine ⟨fun n t hoff => ?_, fun p hp => ?_⟩
  · obtain ⟨z, hz⟩ : ∃ z : ℤ, exists_conjugating ε' v (subsetWord Finset.univ ^ n * subsetWord {q | col q ≤ t}) =
        exists_conjugating ε' v (subsetWord Finset.univ ^ z) := by
      have h := H n t
      simp only [NotInPowerOrbit, not_forall, not_not] at h
      exact h
    apply hoff z
    have hπ : π (subsetWord Finset.univ ^ n * subsetWord {q | col q ≤ t}) =
        subsetWord Finset.univ ^ n * subsetWord {i | col (j i) ≤ t} := by
      rw [map_mul, map_pow, hProjUniv, hErase]; congr 2; ext; simp
    rw [← hπ, ← hWirtingerComm, hz, hWirtingerComm, map_zpow, hProjUniv]
  · by_contra hEventuallyFixed
    push Not at hEventuallyFixed
    have hProjColor : π (subsetWord ({q | col q = col p} : Finset (Fin (D + 2)))) = subsetWord {i | col (j i) = col p} := by
      rw [hErase]; congr 1; ext; simp
    have hWirtingerPow : ∀ n t : ℕ, ∃ z : ℤ, exists_conjugating ε' v (subsetWord Finset.univ ^ n * subsetWord {q | col q < t}) =
        exists_conjugating ε' v (subsetWord Finset.univ ^ z) := by
      intro n t
      cases t with
      | zero =>
        refine ⟨n, ?_⟩
        have he : ({q | col q < 0} : Finset (Fin (D + 2))) = ∅ := by ext; simp
        rw [he, coxeter_empty, mul_one, zpow_natCast]
      | succ k =>
        have he : (subsetWord {q | col q < k + 1} : Order.InvolutionGroup (D + 2)) = subsetWord {q | col q ≤ k} := by
          congr 1; ext; simp
        have h := H n k
        simp only [NotInPowerOrbit, not_forall, not_not] at h
        rw [he]
        exact h
    have hColumnWirtinger : ∀ x, ∃ m : ℤ, exists_conjugating ε' x (subsetWord ({q | col q = col p} : Finset (Fin (D + 2)))) =
        exists_conjugating ε' x (subsetWord Finset.univ ^ m) := by
      intro x
      obtain ⟨n, hn⟩ := hcyc v (walkEndpoint ε' x (subsetWord ({q | col q < col p} : Finset (Fin (D + 2))))⁻¹)
      have hx : walkEndpoint ε' v (subsetWord Finset.univ ^ n * subsetWord ({q | col q < col p} : Finset (Fin (D + 2)))) = x := by
        rw [act_mul5 hW, hSquarePointComm v (subsetWord Finset.univ ^ n), map_pow, hProjUniv, hn, ← act_mul5 hW, inv_mul_cancel,
          act_one4 hW]
      obtain ⟨zFirst, h1⟩ := hWirtingerPow n (col p)
      obtain ⟨zSecond, h2⟩ := hWirtingerPow n (col p + 1)
      rw [coxeter_color_lt_succ hcol, ← mul_assoc, cocycle_mul2 hW, hx, h1] at h2
      have hSquarePow : walkEndpoint ε' v (subsetWord Finset.univ ^ zFirst) = x := by
        rw [← act_retract_eq_act2 hW, ← h1, act_retract_eq_act2 hW, hx]
      refine ⟨zSecond - zFirst, mul_left_cancel (h2.trans ?_)⟩
      rw [← hSquarePow, ← cocycle_mul2 hW, ← zpow_add, add_sub_cancel]
    obtain ⟨u, hu⟩ : ∃ u, Sym2.diag u = ε' p := ⟨_, Sym2.diag_diagElem (hHomExt.2 p hp)⟩
    obtain ⟨s, t, hst⟩ := List.append_of_mem (a := p)
      (l := (List.finRange (D + 2)).filter (· ∈ ({q | col q = col p} : Finset (Fin (D + 2))))) (by simp)
    have hnd : (s ++ p :: t).Nodup := hst ▸ (List.nodup_finRange _).filter _
    rw [List.nodup_middle, List.nodup_cons, List.mem_append, not_or] at hnd
    have hC : subsetWord ({q | col q = col p} : Finset (Fin (D + 2))) = wordProduct2 s * gen p * wordProduct2 t := by
      unfold subsetWord
      rw [hst]
      simp [wordProduct2, List.prod_append, mul_assoc]
    have hColumnProj : ∀ y, generatorParity p (exists_conjugating ε' y (subsetWord ({q | col q = col p} : Finset (Fin (D + 2))))) =
        if walkEndpoint ε' y (wordProduct2 s) = u then Multiplicative.ofAdd 1 else 1 := by
      intro y
      rw [hC, cocycle_mul2 hW, cocycle_mul2 hW, map_mul, map_mul, retract_parity_eq_one_of_not_mem hW ε' hnd.1.1,
        retract_parity_eq_one_of_not_mem hW ε' hnd.1.2, one_mul, mul_one, ((hW D V ε' _).2.2.2.1 p).2, ← hu]
      by_cases h : walkEndpoint ε' y (wordProduct2 s) = u
      · simp [h, Sym2.diag, generatorParity_gen]
      · simp [h, Sym2.diag]
    obtain ⟨w₀, hw₀⟩ : ∃ w₀, walkEndpoint ε' w₀ (wordProduct2 s) = u :=
      ⟨walkEndpoint ε' u (wordProduct2 s)⁻¹, by rw [← act_mul5 hW, inv_mul_cancel, act_one4 hW]⟩
    obtain ⟨K, hK, hKSpec8⟩ := hEventuallyFixed w₀
    have hSquareFixed : walkEndpoint ε w₀ (subsetWord {i | col (j i) = col p} ^ K) = w₀ := by
      rw [← act_retract_eq_act2 hW, hKSpec8, act_one4 hW]
    classical
    have hPeriodExists : ∃ n, 0 < n ∧ walkEndpoint ε' w₀ (subsetWord ({q | col q = col p} : Finset (Fin (D + 2))) ^ n) = w₀ :=
      ⟨K, hK, by rw [hSquarePointComm, map_pow, hProjColor, hSquareFixed]⟩
    have hodd : ∀ n, 0 < n → n ≤ Nat.find hPeriodExists →
        generatorParity p (exists_conjugating ε' w₀ (subsetWord ({q | col q = col p} : Finset (Fin (D + 2))) ^ n)) =
          Multiplicative.ofAdd 1 := by
      intro n hn hle
      induction n with
      | zero => omega
      | succ n ih =>
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · rw [pow_one, hColumnProj]
          simp [hw₀]
        · have hNeU : walkEndpoint ε' (walkEndpoint ε' w₀ (subsetWord ({q | col q = col p} : Finset (Fin (D + 2))) ^ n)) (wordProduct2 s) ≠ u :=
            fun heq => Nat.find_min hPeriodExists (show n < Nat.find hPeriodExists by omega)
              ⟨hpos, (endpointPerm hW ε' (wordProduct2 s)).injective (heq.trans hw₀.symm)⟩
          rw [pow_succ, cocycle_mul2 hW, map_mul, ih hpos (by omega), hColumnProj]
          simp [hNeU]
    obtain ⟨hℓ, hFindFixed⟩ := Nat.find_spec hPeriodExists
    obtain ⟨M, hM⟩ := retract_pow_eq_retract_zpow hW ε' _ _ hColumnWirtinger w₀ (Nat.find hPeriodExists)
    have hE : exists_conjugating ε w₀ (subsetWord {i | col (j i) = col p} ^ Nat.find hPeriodExists) =
        exists_conjugating ε w₀ (subsetWord Finset.univ ^ M) := by
      rw [← hProjColor, ← map_pow, ← hWirtingerComm, hM, hWirtingerComm, map_zpow, hProjUniv]
    have hFindPow : walkEndpoint ε w₀ (subsetWord {i | col (j i) = col p} ^ Nat.find hPeriodExists) = w₀ := by
      rw [← hProjColor, ← map_pow, ← hSquarePointComm, hFindFixed]
    have hdU : walkEndpoint ε w₀ (subsetWord Finset.univ ^ M) = w₀ := by
      rw [← act_retract_eq_act2 hW, ← hE, act_retract_eq_act2 hW, hFindPow]
    have hWirtingerOne : exists_conjugating ε w₀ (subsetWord Finset.univ ^ (M * K)) = 1 := by
      calc exists_conjugating ε w₀ (subsetWord Finset.univ ^ (M * K)) = exists_conjugating ε w₀ ((subsetWord Finset.univ ^ M) ^ K) := by
            rw [zpow_mul, zpow_natCast]
        _ = exists_conjugating ε w₀ (subsetWord {i | col (j i) = col p} ^ Nat.find hPeriodExists) ^ K := by
            rw [retract_pow_of_act_eq_self hW ε _ w₀ hdU, hE]
        _ = exists_conjugating ε w₀ ((subsetWord {i | col (j i) = col p} ^ K) ^ Nat.find hPeriodExists) := by
            rw [← retract_pow_of_act_eq_self hW ε _ w₀ hFindPow, ← pow_mul, ← pow_mul, mul_comm]
        _ = 1 := by rw [retract_pow_of_act_eq_self hW ε _ w₀ hSquareFixed, hKSpec8, one_pow]
    have hMZero : M = 0 := by
      by_contra hMZero
      exact not_isPeriodic_of_not hW ⟨fun i => (hHomExt.1 i).2, hcyc⟩ hnc w₀
        (closed_of_retract_zpow_eq_one hW ε w₀ (mul_ne_zero hMZero (by exact_mod_cast hK.ne')) hWirtingerOne)
    have h1 := hodd _ hℓ le_rfl
    rw [hM, hMZero, zpow_zero, cocycle_one2 hW, map_one] at h1
    exact absurd h1 (by decide)

end ArithmeticCore.MilnorWood2.StepBounds.WordMonodromy
