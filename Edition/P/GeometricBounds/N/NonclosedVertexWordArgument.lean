/- Reading edition
Uses the word action laws and chain hypotheses to derive a consequence of nonclosure by
contradiction, with the Coxeter word in the generated subgroup.
-/

import P.GeometricBounds.W.WordMonodromyStepAssembly

open ArithmeticCore.MilnorWood2.Order ArithmeticCore.MilnorWood2.Monodromy

namespace ArithmeticCore.MilnorWood2.StepBounds.WordMonodromy

private lemma gen_mul_self {d : ℕ} (i : Fin d) : gen i * gen i = (1 : Order.InvolutionGroup d) :=
  (map_mul (PresentedGroup.mk _) _ _).symm.trans (PresentedGroup.one_of_mem ⟨i, rfl⟩)

private lemma ordered_prod_mem_subgroup {d : ℕ} (S : Finset (Fin d)) : subsetWord S ∈ sub2 S := by
  unfold subsetWord wordProduct2
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨i, by simpa using (List.mem_filter.1 hi).2, rfl⟩

theorem nonclosed_vertex_consequence : AdaptedExistenceStep := by
  intro spec d V _ _ ε S v hnc
  classical
  have hW := spec.hNormal2
  have hC := spec.chain
  by_contra hno
  have hPowerClass : ∀ g ∈ sub2 S, ∃ n : ℤ, exists_conjugating ε v g = exists_conjugating ε v (subsetWord S ^ n) := by
    intro g hg
    by_contra h
    push Not at h
    exact hno ⟨g, hg, h⟩
  have hinj := ((hC d V ε S v).1 hnc).1
  have hmul : ∀ w g h, walkEndpoint ε w (g * h) = walkEndpoint ε (walkEndpoint ε w g) h ∧
      exists_conjugating ε w (g * h) = exists_conjugating ε w g * exists_conjugating ε (walkEndpoint ε w g) h := fun w g h => ((hW d V ε w).2.2.2.2 g).1 h
  have hSquareOne : ∀ w, walkEndpoint ε w 1 = w := fun w => (hW d V ε w).2.1
  have hSquareCongr : ∀ w g g', exists_conjugating ε w g = exists_conjugating ε w g' → walkEndpoint ε w g = walkEndpoint ε w g' := by
    intro w g g' h
    rw [← ((hW d V ε w).2.2.2.2 g).2.1, h, ((hW d V ε w).2.2.2.2 g').2.1]
  have hSquarePow : ∀ w g h (m k : ℤ), exists_conjugating ε w g = exists_conjugating ε w (subsetWord S ^ m) →
      exists_conjugating ε (walkEndpoint ε w g) h = exists_conjugating ε (walkEndpoint ε w g) (subsetWord S ^ k) →
      exists_conjugating ε w (g * h) = exists_conjugating ε w (subsetWord S ^ (m + k)) := by
    intro w g h m k hg hh
    rw [(hmul w g h).2, hg, hh, hSquareCongr w g _ hg, zpow_add, (hmul w _ _).2]
  let O : Finset V := Finset.univ.filter fun w => ∃ a : ℤ, walkEndpoint ε v (subsetWord S ^ a) = w
  have hex : ∀ w ∈ O, ∀ g ∈ sub2 S, ∃ m : ℤ, exists_conjugating ε w g = exists_conjugating ε w (subsetWord S ^ m) := by
    intro w hw g hg
    obtain ⟨a, rfl⟩ := (Finset.mem_filter.1 hw).2
    obtain ⟨b, hb⟩ := hPowerClass (subsetWord S ^ a * g) (mul_mem (zpow_mem (ordered_prod_mem_subgroup S) a) hg)
    refine ⟨b - a, ?_⟩
    have h2 : subsetWord S ^ b = subsetWord S ^ a * subsetWord S ^ (b - a) := by
      rw [← zpow_add, add_sub_cancel]
    rw [(hmul v _ _).2, h2, (hmul v _ _).2] at hb
    exact mul_left_cancel hb
  have huniq : ∀ w ∈ O, ∀ m k : ℤ, exists_conjugating ε w (subsetWord S ^ m) = exists_conjugating ε w (subsetWord S ^ k) → m = k := by
    intro w hw m k h
    obtain ⟨a, rfl⟩ := (Finset.mem_filter.1 hw).2
    have h2 : exists_conjugating ε v (subsetWord S ^ (a + m)) = exists_conjugating ε v (subsetWord S ^ (a + k)) := by
      rw [zpow_add, zpow_add, (hmul v _ _).2, (hmul v _ _).2, h]
    have h3 : a + m = a + k := hinj h2
    omega
  have hO : ∀ w ∈ O, ∀ g ∈ sub2 S, walkEndpoint ε w g ∈ O := by
    intro w hw g hg
    obtain ⟨m, hm⟩ := hex w hw g hg
    obtain ⟨a, rfl⟩ := (Finset.mem_filter.1 hw).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, a + m, ?_⟩
    rw [hSquareCongr _ g _ hm, zpow_add, (hmul v _ _).1]
  let κ : V → Order.InvolutionGroup (d + 2) → ℤ := fun w g =>
    Classical.epsilon fun m : ℤ => exists_conjugating ε w g = exists_conjugating ε w (subsetWord S ^ m)
  have hκ : ∀ w ∈ O, ∀ g (m : ℤ), exists_conjugating ε w g = exists_conjugating ε w (subsetWord S ^ m) → κ w g = m := by
    intro w hw g m hm
    exact huniq w hw _ _ ((Classical.epsilon_spec (p := fun m : ℤ => exists_conjugating ε w g = exists_conjugating ε w (subsetWord S ^ m))
      ⟨m, hm⟩).symm.trans hm)
  have hCocycle : ∀ w ∈ O, ∀ g ∈ sub2 S, ∀ h ∈ sub2 S, κ w (g * h) = κ w g + κ (walkEndpoint ε w g) h := by
    intro w hw g hg h hh
    obtain ⟨m, hm⟩ := hex w hw g hg
    obtain ⟨k, hk⟩ := hex _ (hO w hw g hg) h hh
    rw [hκ w hw g m hm, hκ _ (hO w hw g hg) h k hk]
    exact hκ w hw _ _ (hSquarePow w g h m k hm hk)
  let F : Order.InvolutionGroup (d + 2) → ℤ := fun g => ∑ w ∈ O, κ w g
  have hFAdd : ∀ g ∈ sub2 S, ∀ h ∈ sub2 S, F (g * h) = F g + F h := by
    intro g hg h hh
    simp only [F]
    rw [Finset.sum_congr rfl fun w hw => hCocycle w hw g hg h hh, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_nbij' (fun w => walkEndpoint ε w g) (fun u => walkEndpoint ε u g⁻¹) (fun w hw => hO w hw g hg)
      (fun u hu => hO u hu g⁻¹ (inv_mem hg))
      (fun w _ => by rw [← (hmul w g g⁻¹).1, mul_inv_cancel, hSquareOne])
      (fun u _ => by rw [← (hmul u g⁻¹ g).1, inv_mul_cancel, hSquareOne]) (fun w _ => rfl)
  have hFOne : F 1 = 0 :=
    Finset.sum_eq_zero fun w hw => hκ w hw 1 0 (by rw [zpow_zero])
  have hF : ∀ g ∈ sub2 S, F g = 0 := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      have hgi : gen i ∈ sub2 S := Subgroup.subset_closure ⟨i, hi, rfl⟩
      have h2 := hFAdd _ hgi _ hgi
      rw [gen_mul_self, hFOne] at h2
      omega
    | one => exact hFOne
    | mul x y hx hy ihx ihy => rw [hFAdd x hx y hy, ihx, ihy, add_zero]
    | inv x hx ihx =>
      have h2 := hFAdd _ (inv_mem hx) _ hx
      rw [inv_mul_cancel, hFOne, ihx] at h2
      omega
  have hFc : F (subsetWord S) = O.card := by
    simp only [F]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_congr rfl fun w hw => by rw [hκ w hw _ 1 (by rw [zpow_one])]; simp
  have hvMemO : v ∈ O := Finset.mem_filter.2 ⟨Finset.mem_univ _, 0, by rw [zpow_zero, hSquareOne]⟩
  have hpos := Finset.card_pos.2 ⟨v, hvMemO⟩
  rw [hF _ (ordered_prod_mem_subgroup S)] at hFc
  omega

end ArithmeticCore.MilnorWood2.StepBounds.WordMonodromy
