/- Reading edition
Shows that retracts of words in a closed edge set depend only on their endpoint and
consequently form a finite set.
-/

import P.GeometricBounds.W.WordMonodromyStepAssembly

namespace ArithmeticCore.MilnorWood2.StepBounds.WordMonodromy
open ArithmeticCore.MilnorWood2.Order ArithmeticCore.MilnorWood2.Monodromy

section
variable {d : ℕ} {V : Type}

private theorem gen_mul_self (i : Fin d) : gen i * gen i = (1 : Order.InvolutionGroup d) := by
  have h := PresentedGroup.one_of_mem
    (rels := Set.range fun i : Fin d => FreeGroup.of i * FreeGroup.of i) (Set.mem_range_self i)
  rwa [map_mul] at h

private theorem gen_inv (i : Fin d) : (gen i)⁻¹ = (gen i : Order.InvolutionGroup d) :=
  inv_eq_of_mul_eq_one_right (gen_mul_self i)

private theorem reflect_apply_of_diag [DecidableEq V] {e : Sym2 V} (he : e.IsDiag) (w : V) : edgeSwap e w = w := by
  induction e using Sym2.ind with
  | h a b =>
    rw [Sym2.mk_isDiag_iff] at he
    subst he
    simp [Monodromy.edgeSwap]

private theorem eq_of_mem_diag {e : Sym2 V} (he : e.IsDiag) {u w : V} (hu : u ∈ e) (hw : w ∈ e) :
    u = w := by
  induction e using Sym2.ind with
  | h a b =>
    rw [Sym2.mk_isDiag_iff] at he
    subst he
    rw [Sym2.mem_iff, or_self] at hu hw
    rw [hu, hw]

private theorem ordered_prod_mem_subgroup2 (S : Finset (Fin d)) : subsetWord S ∈ sub2 S := by
  unfold subsetWord wordProduct2
  apply Subgroup.list_prod_mem
  intro x hx
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  exact Subgroup.subset_closure ⟨i, hi, rfl⟩

variable [DecidableEq V] [Fintype V] (hW : wordActionLaws) (ε : Fin (d + 2) → Sym2 V)
include hW

private theorem act_mul8 (v : V) (g h : Order.InvolutionGroup (d + 2)) : walkEndpoint ε v (g * h) = walkEndpoint ε (walkEndpoint ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).1

private theorem retract_mul (v : V) (g h : Order.InvolutionGroup (d + 2)) :
    exists_conjugating ε v (g * h) = exists_conjugating ε v g * exists_conjugating ε (walkEndpoint ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).2

private theorem act_one6 (v : V) : walkEndpoint ε v 1 = v := (hW d V ε v).2.1

private theorem retract_one (v : V) : exists_conjugating ε v 1 = 1 := (hW d V ε v).2.2.1

private theorem act_gen2 (v : V) (i : Fin (d + 2)) : walkEndpoint ε v (gen i) = Monodromy.edgeSwap (ε i) v :=
  ((hW d V ε v).2.2.2.1 i).1

private theorem retract_gen (v : V) (i : Fin (d + 2)) :
    exists_conjugating ε v (gen i) = if v ∈ ε i then gen i else 1 :=
  ((hW d V ε v).2.2.2.1 i).2

private theorem act_retract_eq_act3 (v : V) (g : Order.InvolutionGroup (d + 2)) : walkEndpoint ε v (exists_conjugating ε v g) = walkEndpoint ε v g :=
  ((hW d V ε v).2.2.2.2 g).2.1

private theorem retract_eq_of_act_eq_of_closed (hS : FixedPointTrivialHolonomy) (hε : ∀ i, ¬(ε i).IsDiag) {T : Finset (Fin (d + 2))}
    (hT : ∀ v, IsPeriodic2 ε T v) (w : V) {g g' : Order.InvolutionGroup (d + 2)} (hg : g ∈ sub2 T) (hg' : g' ∈ sub2 T)
    (h : walkEndpoint ε w g = walkEndpoint ε w g') : exists_conjugating ε w g = exists_conjugating ε w g' := by
  have hGEq : g' = g * (g⁻¹ * g') := by group
  have hSquarePointEq : walkEndpoint ε (walkEndpoint ε w g) (g⁻¹ * g') = walkEndpoint ε w g := by
    rw [← act_mul8 hW, ← hGEq, h]
  have hDzOne := hS d V ε T (walkEndpoint ε w g) hε (hT _) (g⁻¹ * g') (mul_mem (inv_mem hg) hg') hSquarePointEq
  rw [hGEq, retract_mul hW, hDzOne, mul_one]

private theorem finite_retract_image_of_closed (hS : FixedPointTrivialHolonomy) (hε : ∀ i, ¬(ε i).IsDiag) {T : Finset (Fin (d + 2))}
    (hT : ∀ v, IsPeriodic2 ε T v) (w : V) : ((fun g => exists_conjugating ε w g) '' (sub2 T : Set (Order.InvolutionGroup (d + 2)))).Finite := by
  apply Set.Finite.of_finite_image (f := walkEndpoint ε w) (Set.toFinite _)
  rintro _ ⟨g, hg, rfl⟩ _ ⟨g', hg', rfl⟩ h
  simp only [act_retract_eq_act3 hW] at h
  exact retract_eq_of_act_eq_of_closed hW ε hS hε hT w hg hg' h

end

theorem closed_edge_reduction : ClosedLiftStep := by
  intro hErase erase cm_totally_imaginary
  unfold ClosedLiftsToExtension ForallDiagonalPadding
  intro d D V _ _ j ε ε' hGrpHom S hclosed hRecAux v
  have hW := hErase.hNormal2
  set T : Finset (Fin (d + 2)) := {i | j i ∈ S} with hFilterMem3
  have hε : ∀ i, ¬(ε i).IsDiag := fun i => (hGrpHom.1 i).2
  obtain ⟨π, σ, hgen, -, -, hSigma⟩ := erase d D V j ε ε' hGrpHom
  have hSigmaMem : ∀ g ∈ sub2 T, σ g ∈ sub2 S := by
    intro g hg
    refine (Subgroup.closure_le ((sub2 S).comap σ)).2 ?_ hg
    rintro _ ⟨i, hi, rfl⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, hFilterMem3] at hi
    simp only [SetLike.mem_coe, Subgroup.mem_comap, (hgen i).2]
    exact Subgroup.subset_closure ⟨j i, hi, rfl⟩
  let Inv : Order.InvolutionGroup (D + 2) → Prop := fun h =>
    (∃ g ∈ sub2 T, walkEndpoint ε v g = walkEndpoint ε' v h ∧ exists_conjugating ε' v h = σ (exists_conjugating ε v g)) ∨
    ∃ p ∈ S, p ∉ Set.range j ∧ ∃ u ∈ ε' p, ∃ g ∈ sub2 T, walkEndpoint ε v g = u ∧ ∃ g' ∈ sub2 T,
      walkEndpoint ε u g' = walkEndpoint ε' v h ∧ exists_conjugating ε' v h = σ (exists_conjugating ε v g) * gen p * σ (exists_conjugating ε u g')
  have step : ∀ h, Inv h → ∀ i ∈ S, Inv (h * gen i) := by
    intro h hh i hi
    have hdm := act_mul8 hW ε' v h (gen i)
    have hlm := retract_mul hW ε' v h (gen i)
    by_cases hr : i ∈ Set.range j
    · obtain ⟨k, rfl⟩ := hr
      have hk : gen k ∈ sub2 T := Subgroup.subset_closure ⟨k, by simpa [hFilterMem3] using hi, rfl⟩
      have hPointEq13 : walkEndpoint ε' (walkEndpoint ε' v h) (gen (j k)) = walkEndpoint ε (walkEndpoint ε' v h) (gen k) := by
        rw [← (hgen k).2]; exact ((hSigma _).2 _).1
      have hDzEq : exists_conjugating ε' (walkEndpoint ε' v h) (gen (j k)) = σ (exists_conjugating ε (walkEndpoint ε' v h) (gen k)) := by
        rw [← (hgen k).2]; exact ((hSigma _).2 _).2
      rcases hh with ⟨g, hg, hd, hx⟩ | ⟨p, hp, hpr, u, hu, g, hg, hgu, g', hg', hd, hx⟩
      · refine Or.inl ⟨g * gen k, mul_mem hg hk, ?_, ?_⟩
        · rw [act_mul8 hW, hdm, hPointEq13, hd]
        · rw [hlm, hDzEq, retract_mul hW, map_mul, hx, hd]
      · refine Or.inr ⟨p, hp, hpr, u, hu, g, hg, hgu, g' * gen k, mul_mem hg' hk, ?_, ?_⟩
        · rw [act_mul8 hW, hdm, hPointEq13, hd]
        · rw [hlm, hDzEq, retract_mul hW, map_mul, hx, hd]
          simp only [mul_assoc]
    · have hdiag := hGrpHom.2 i hr
      have hPointEq13 : walkEndpoint ε' (walkEndpoint ε' v h) (gen i) = walkEndpoint ε' v h := by
        rw [act_gen2 hW, reflect_apply_of_diag hdiag]
      by_cases hm : walkEndpoint ε' v h ∈ ε' i
      · have hDzEq : exists_conjugating ε' (walkEndpoint ε' v h) (gen i) = gen i := by simp [retract_gen hW, hm]
        rcases hh with ⟨g, hg, hd, hx⟩ | ⟨p, hp, hpr, u, hu, g,           hg, hgu, g', hg', hd, hx⟩
        · refine Or.inr ⟨i, hi, hr, walkEndpoint ε' v h, hm, g, hg, hd,        1, one_mem _, ?_, ?_⟩
          · rw [act_one6 hW, hdm, hPointEq13]
          · rw [hlm, hDzEq, hx, retract_one hW, map_one, mul_one]
        · have hpi : p = i := hRecAux p hp i hi hpr hr u hu (σ g')        (hSigmaMem g' hg')
            (by rw [((hSigma u).2 g').1, hd]; exact hm)
          subst hpi
          have hud : u = walkEndpoint ε' v h := eq_of_mem_diag hdiag                  hu hm
          have hDzOne : exists_conjugating ε u g' = 1 := cm_totally_imaginary d V ε T u hε (hclosed u) g' hg' (by rw [hd, hud])
          refine Or.inl ⟨g, hg, ?_, ?_⟩
          · rw [hgu, hdm, hPointEq13, hud]
          · rw [hlm, hDzEq, hx, hDzOne, map_one, mul_one, mul_assoc,   gen_mul_self, mul_one]
      · have hDzEq : exists_conjugating ε' (walkEndpoint ε' v h) (gen i) = 1 := by simp [retract_gen hW, hm]
        have he : exists_conjugating ε' v (h * gen i) = exists_conjugating ε' v h := by rw  [hlm, hDzEq, mul_one]
        have hd' : walkEndpoint ε' v (h * gen i) = walkEndpoint ε' v h := by    rw [hdm, hPointEq13]
        rcases hh with ⟨g, hg, hd, hx⟩ | ⟨p, hp, hpr, u, hu,          g, hg, hgu, g', hg', hd, hx⟩
        · exact Or.inl ⟨g, hg, by rw [hd', hd], by rw [he,            hx]⟩
        · exact Or.inr ⟨p, hp, hpr, u, hu, g, hg, hgu, g',            hg', by rw [hd', hd], by rw [he, hx]⟩
  have hinv : ∀ h ∈ sub2 S, Inv h := by
    intro h hh
    refine Subgroup.closure_induction_right (p := fun h _ => Inv h) ?_ ?_ ?_ hh
    · exact Or.inl ⟨1, one_mem _, by rw [act_one6 hW, act_one6 hW],
        by rw [retract_one hW, retract_one hW, map_one]⟩
    · rintro x - _ ⟨i, hi, rfl⟩ hx
      exact step x hx i hi
    · rintro x - _ ⟨i, hi, rfl⟩ hx
      rw [gen_inv]
      exact step x hx i hi
  have hF : (σ '' ((fun g => exists_conjugating ε v g) '' (sub2 T : Set (Order.InvolutionGroup (d + 2)))) ∪
      ⋃ p : Fin (D + 2), ⋃ u : V, Set.image2 (fun a b => σ a * gen p * σ b)
        ((fun g => exists_conjugating ε v g) '' (sub2 T : Set (Order.InvolutionGroup (d + 2))))
        ((fun g => exists_conjugating ε u g) '' (sub2 T : Set (Order.InvolutionGroup (d + 2))))).Finite :=
    ((finite_retract_image_of_closed hW ε cm_totally_imaginary hε hclosed v).image σ).union
      (Set.finite_iUnion fun _ => Set.finite_iUnion fun u =>
        (finite_retract_image_of_closed hW ε cm_totally_imaginary hε hclosed v).image2 _ (finite_retract_image_of_closed hW ε cm_totally_imaginary hε hclosed u))
  by_contra hnc
  refine Set.infinite_range_of_injective ((hErase.chain D V ε' S v).1 hnc).1 (hF.subset ?_)
  rintro _ ⟨n, rfl⟩
  rcases hinv _ (zpow_mem (ordered_prod_mem_subgroup2 S) n) with
    ⟨g, hg, -, hx⟩ | ⟨p, -, -, u, -, g, hg, rfl, g', hg', -, hx⟩
  · exact Or.inl ⟨_, ⟨g, hg, rfl⟩, hx.symm⟩
  · exact Or.inr (Set.mem_iUnion.2 ⟨p, Set.mem_iUnion.2 ⟨walkEndpoint ε v g,
      ⟨_, ⟨g, hg, rfl⟩, _, ⟨g', hg', rfl⟩, hx.symm⟩⟩⟩)

end ArithmeticCore.MilnorWood2.StepBounds.WordMonodromy
