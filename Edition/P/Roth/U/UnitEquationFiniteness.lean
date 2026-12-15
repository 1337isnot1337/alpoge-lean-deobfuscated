/- Reading edition
Reindexes sums over a finite set with one element erased and proves finiteness of
solutions for a unit equation by case analysis on whether the distinguished coefficient
vanishes.
-/

module

public import P.Roth.E.ExponentialZeroSetsAndPrimePowerSystems

@[expose] public section

namespace ArithmeticCore.Roth2.Subspace2
open NumberField

private lemma sum_erase_equiv_fin {K : Type} [AddCommMonoid K] {r : ℕ} (I : Finset (Fin r))
    (j₀ : Fin r) (g : Fin r → K) :
    ∑ i, g ((I.erase j₀).equivFin.symm i) = ∑ j ∈ I.erase j₀, g j := by
  rw [Equiv.sum_comp (I.erase j₀).equivFin.symm (fun s => g s)]
  exact Finset.sum_coe_sort _ g

theorem unit_equation_finite : UnitSumFinitenessOfHeightBound := by
  intro exists_bound4 hSecondInput2 K _ _ T r a I j₀ hj0Mem
  classical
  by_cases ha : a j₀ = 0
  · refine Set.finite_empty.subset ?_
    rintro x ⟨-, -, -, hxProps⟩
    exact hxProps.2.1 j₀ hj0Mem (by simp [ha])
  let e : Fin (I.erase j₀).card ≃ {j // j ∈ I.erase j₀} := (I.erase j₀).equivFin.symm
  let a' : Fin (I.erase j₀).card → K := fun i => -a (e i) / a j₀
  obtain ⟨A, hA⟩ := exists_bound4 (I.erase j₀).card (Module.finrank ℚ K)
  let C : ℝ := A * (1 + formHeight2 a' + Real.log |(discr K : ℝ)| + Real.log (placesNormProduct T))
  let f : (Fin r → K) → (Fin (I.erase j₀).card → K) := fun x i => x (e i)
  have hEmbMem : ∀ i, ((e i : {j // j ∈ I.erase j₀}) : Fin r) ∈ I :=
    fun i => Finset.mem_of_mem_erase (e i).2
  refine Set.Finite.of_finite_image (f := f) ((hSecondInput2 K _ C).subset ?_) ?_
  · rintro _ ⟨x, ⟨hx0, -, hxu, hxProps⟩, rfl⟩
    have hSumEq2 : ∑ j ∈ I.erase j₀, a j * x j = -a j₀ := by
      have h := hxProps.2.2.1
      simp only at h
      rw [← Finset.add_sum_erase I _ hj0Mem, hx0, mul_one] at h
      linear_combination h
    have hSumEq : ∀ J : Finset (Fin (I.erase j₀).card),
        ∑ i ∈ J, a' i * f x i = -(a j₀)⁻¹ * ∑ i ∈ J, a (e i) * x (e i) := by
      intro J
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [a', f]
      ring
    refine hA K rfl T a' (f x) (fun i => hxu _ (hEmbMem i)) ?_ ?_
    · rw [hSumEq,
        sum_erase_equiv_fin I j₀ (fun j => a j * x j), hSumEq2, neg_mul_neg, inv_mul_cancel₀ ha]
    · intro J hJSub h
      let emb : Fin (I.erase j₀).card ↪ Fin r :=
        e.toEmbedding.trans (Function.Embedding.subtype _)
      have hMapSsubset : J.map emb ⊂ I := by
        refine (Finset.ssubset_iff_of_subset ?_).2 ⟨j₀, hj0Mem, ?_⟩
        · intro j hj
          obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
          exact hEmbMem i
        · intro hj
          obtain ⟨i, -, hi⟩ := Finset.mem_map.1 hj
          exact Finset.ne_of_mem_erase (e i).2 hi
      have hMinSum := hxProps.2.2.2 _ hMapSsubset (hJSub.map)
      rw [Finset.sum_map] at hMinSum
      rw [hSumEq] at h
      exact hMinSum ((mul_eq_zero.1 h).resolve_left (by simpa using ha))
  · rintro x ⟨hx0, hx1, -, -⟩ y ⟨hy0, hy1, -, -⟩ hxy
    funext j
    by_cases hjMem21 : j ∈ I
    · by_cases hj : j = j₀
      · rw [hj, hx0, hy0]
      · have hm : j ∈ I.erase j₀ := Finset.mem_erase.2 ⟨hj, hjMem21⟩
        have := congrFun hxy (e.symm ⟨j, hm⟩)
        simpa [f] using this
    · rw [hx1 j hjMem21, hy1 j hjMem21]

end ArithmeticCore.Roth2.Subspace2
