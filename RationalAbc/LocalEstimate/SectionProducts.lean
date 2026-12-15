import RationalAbc.LocalEstimate.SectionRows
import RationalAbc.LocalEstimate.SectionSpecialization

/-!
# Reduction of the product of node conditions

Project 11, P.M24916:126. Every integral coordinate projection
carries the reduced product into the corresponding reduced step.
Conversely, inserting a vector into its coordinate preserves the
other constraints because they all contain zero. Summing the
insertions proves the reverse inclusion. We only need monotonicity
and the integral image inclusion of field reduction.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts.FieldReduction
open LinearSystems LinearSystems.SubmoduleModel

variable {K : Type} [Field K] {G : ValuedSpace.{0} ℚ} {M : ValuedSpace.{0} K}
  {I : Type} [Fintype I] [DecidableEq I]

private def insertAt (i : I) : Matrix I Unit ℤ := fun j _ => if j = i then 1 else 0

private theorem insertAt_apply (i : I) (x : Unit → M.W) :
    matrixAction M.W ((insertAt i).map (Int.castRingHom K)) x =
      fun j => if j = i then x () else 0 := by
  ext j
  by_cases h : j = i <;> simp [matrixAction_apply, insertAt, h]

private theorem mem_product (V : I → M.Sub Unit) (x : I → M.W) :
    x ∈ (⨅ i, (V i).comap2 (selectionMatrix K fun _ : Unit => i) : M.Sub I).1 ↔
      ∀ i, (fun _ : Unit => x i) ∈ (V i).1 := by
  simp only [← Finset.inf_univ_eq_iInf, Sub.mem_finset_inf, Finset.mem_univ, forall_true_left,
    Sub.mem_comap_reindex, Function.comp_def]

theorem product_steps (D : FieldReduction G M) (V : I → G.Sub Unit) :
    D.red I (⨅ i, (V i).comap2 (selectionMatrix ℚ fun _ : Unit => i)) =
      ⨅ i, (D.red Unit (V i)).comap2 (selectionMatrix K fun _ : Unit => i) := by
  apply le_antisymm
  · refine le_iInf fun i => Sub.map_le_iff_le_comap2.mp ?_
    have map := D.image (selectionMatrix ℤ fun _ : Unit => i)
      (⨅ j, (V j).comap2 (selectionMatrix ℚ fun _ : Unit => j))
    rw [selection_map, selection_map] at map
    exact map.trans ((D.red Unit).monotone (Sub.map_le_iff_le_comap2.mpr (iInf_le _ i)))
  · intro x hx
    have coords := (mem_product (M := M) (fun i => D.red Unit (V i)) x).mp hx
    have split : x = ∑ i : I, fun j : I => if j = i then x i else 0 := by
      ext j
      simp [Finset.sum_apply]
    rw [split]
    refine Submodule.sum_mem _ fun i _ => ?_
    have map := D.image (insertAt i) (V i)
    have input : (V i).map ((insertAt i).map (Int.castRingHom ℚ)) ≤
        ⨅ j, (V j).comap2 (selectionMatrix ℚ fun _ : Unit => j) := by
      intro y hy
      obtain ⟨u, hu, rfl⟩ := Sub.mem_map2.mp hy
      rw [mem_product V, insertAt_apply (M := G)]
      intro j
      by_cases h : j = i
      · subst j
        have same : (fun _ : Unit => u ()) = u := by funext a; cases a; rfl
        simp only [if_pos rfl, same]
        exact hu
      · simp only [if_neg h]
        exact Submodule.zero_mem _
    apply (map.trans ((D.red I).monotone input))
    exact Sub.mem_map2.mpr ⟨fun _ => x i, coords i, insertAt_apply (M := M) i (fun _ => x i)⟩

theorem cutBox_eq (D : FieldReduction G M) {k : ℕ} (N : Fin k → ℤ) (ρ : ℕ)
    (z₀ : OnePoint ℚ → LatticeFiltration (G.Sub Unit))
    (z : OnePoint K → LatticeFiltration (M.Sub Unit))
    (steps : ∀ i a, D.red Unit ((z₀ (N i : ℚ)).step a) = (z (N i : K)).step a) :
    D.red _ (cutBox N ρ z₀) = cutBox N ρ z := by
  have h := D.product_steps (fun i : Fin k × Fin (2 * ρ) =>
    (z₀ (N i.1 : ℚ)).step ((ρ : ℝ) - (i.2 : ℕ)))
  simp only [iInf_prod, steps] at h
  exact h

end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts.FieldReduction
