/- Reading edition
Characterizes degree-D exponent vectors and bounds their number by (D+1)^(q−1) through
injectivity of dropping the last coordinate.
-/

import P.Arithmetic.H.HomogeneousHeightLowerBoundSetup

namespace ArithmeticCore.WeightedCopyFamily.MapsToProj

namespace DegreeExponentCount

theorem mem_degreeExponents_iff (q D : ℕ) (μ : Fin q →₀ ℕ) : μ ∈ degreeExponents3 q D ↔ μ.degree = D := by
  rw [degreeExponents3, Finset.mem_map_equiv, Finset.Nat.mem_antidiagonalTuple, Finsupp.degree_eq_sum]
  rfl

theorem injOn_drop_last (q' D : ℕ) :
    Set.InjOn (fun v : Fin (q' + 1) → ℕ => fun i : Fin q' => v i.castSucc)
      (Finset.Nat.antidiagonalTuple (q' + 1) D) := by
  intro v hWitness w hw hvw
  simp only [Finset.mem_coe, Finset.Nat.mem_antidiagonalTuple,
    Fin.sum_univ_castSucc] at hWitness hw
  have hCastSucc : ∀ i : Fin q', v i.castSucc = w i.castSucc := fun i => congrFun hvw i
  have hsum : ∑ i : Fin q', v i.castSucc = ∑ i : Fin q', w i.castSucc :=
    Finset.sum_congr rfl fun i _ => hCastSucc i
  funext i
  refine Fin.lastCases ?_ (fun j => hCastSucc j) i
  omega

theorem card_antidiagonalTuple_le (q' D : ℕ) :
    (Finset.Nat.antidiagonalTuple (q' + 1) D).card ≤ (D + 1) ^ q' := by
  have h := Finset.card_le_card_of_injOn (fun v : Fin (q' + 1) → ℕ => fun i : Fin q' => v i.castSucc)
    (t := Fintype.piFinset fun _ : Fin q' => Finset.range (D + 1)) ?_ (injOn_drop_last q' D)
  · simpa [Fintype.card_piFinset] using h
  · intro v hWitness
    simp only [Finset.mem_coe, Finset.Nat.mem_antidiagonalTuple] at hWitness
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
    intro i
    have := Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i.castSucc)
    omega

end DegreeExponentCount

open DegreeExponentCount in
theorem degree_exponent_count_holds : DegreeExponentCount := by
  intro q D
  refine ⟨mem_degreeExponents_iff q D, fun hq => ?_⟩
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  rw [degreeExponents3, Finset.card_map, Nat.add_sub_cancel]
  exact card_antidiagonalTuple_le q' D

end ArithmeticCore.WeightedCopyFamily.MapsToProj
