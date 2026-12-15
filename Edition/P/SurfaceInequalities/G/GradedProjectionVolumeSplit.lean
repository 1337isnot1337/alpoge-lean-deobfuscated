/- Reading edition
Defines kernel filtrations of a submodule by projections, proves endpoint and step
identities with a rank nullity count, and telescopes volumes to obtain the graded
projection splitting.
-/

import P.SurfaceInequalities.U.UnitNormsAndMonomialOrderFacts
import P.SurfaceInequalities.I.InputStatementsForUniformityProof

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace graded_projection_split

def G {Ω Y Y' ι : Type} [Field Ω] [AddCommGroup Y] [Module Ω Y] [AddCommGroup Y'] [Module Ω Y']
    (U : Submodule Ω Y) (p : ι → Y →ₗ[Ω] Y') (S : Set ι) : Submodule Ω Y :=
  U ⊓ ⨅ j ∈ S, LinearMap.ker (p j)

section
variable {Ω Y Y' ι : Type} [Field Ω] [AddCommGroup Y] [Module Ω Y] [AddCommGroup Y']
  [Module Ω Y'] {U : Submodule Ω Y} {p : ι → Y →ₗ[Ω] Y'}

theorem mem_kernel_filtration_iff {S : Set ι} {φ : Y} : φ ∈ G U p S ↔ φ ∈ U ∧ ∀ j ∈ S, p j φ = 0 := by
  simp [G, Submodule.mem_iInf]

theorem kernelFilter_empty : G U p ∅ = U := by
  ext φ; simp [mem_kernel_filtration_iff]

theorem kernelFilter_univ_eq_bot (h : ∀ φ ∈ U, (∀ i, p i φ = 0) → φ = 0) : G U p Set.univ = ⊥ := by
  ext φ
  simp only [mem_kernel_filtration_iff, Set.mem_univ, true_implies, Submodule.mem_bot]
  exact ⟨fun h' => h φ h'.1 h'.2, fun h' => by subst h'; simp⟩

theorem kernelFilter_inf_ker [LinearOrder ι] (i : ι) :
    G U p {j | i < j} ⊓ LinearMap.ker (p i) = G U p {j | i ≤ j} := by
  ext φ
  simp only [Submodule.mem_inf, mem_kernel_filtration_iff, Set.mem_setOf_eq, LinearMap.mem_ker]
  constructor
  · rintro ⟨⟨hU, h⟩, hi⟩
    exact ⟨hU, fun j hj => (lt_or_eq_of_le hj).elim (h j) fun e => e ▸ hi⟩
  · rintro ⟨hU, h⟩
    exact ⟨⟨hU, fun j hj => h j hj.le⟩, h i le_rfl⟩

theorem finrank_map_add_ker2 (W : Submodule Ω Y) [FiniteDimensional Ω W] (f : Y →ₗ[Ω] Y') :
    finrank Ω (W.map f) + finrank Ω (W ⊓ LinearMap.ker f : Submodule Ω Y) = finrank Ω W := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict W)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  exact h

end

theorem telescope {ι M : Type} [Fintype ι] [LinearOrder ι] [AddCommGroup M] (f : Set ι → M) :
    ∑ i, (f {j | i < j} - f {j | i ≤ j}) = f ∅ - f Set.univ := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι = n := ⟨_, rfl⟩
  let e : Fin n ≃o ι := Fintype.orderIsoFinOfCardEq ι hn
  let g : ℕ → M := fun k => f {j | k ≤ ((e.symm j : Fin n) : ℕ)}
  have h1 : ∀ i,
      {j | i < j} = {j | ((e.symm i : Fin n) : ℕ) + 1 ≤ ((e.symm j : Fin n) : ℕ)} := by
    intro i; ext j
    simp only [Set.mem_setOf_eq, Nat.add_one_le_iff, ← Fin.lt_iff_val_lt_val, e.symm.lt_iff_lt]
  have h2 : ∀ i,
      {j | i ≤ j} = {j | ((e.symm i : Fin n) : ℕ) ≤ ((e.symm j : Fin n) : ℕ)} := by
    intro i; ext j
    simp only [Set.mem_setOf_eq, ← Fin.le_iff_val_le_val, e.symm.le_iff_le]
  have h3 : {j : ι | n ≤ ((e.symm j : Fin n) : ℕ)} = ∅ := by
    ext j
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact (e.symm j).isLt
  have h4 : {j : ι | 0 ≤ ((e.symm j : Fin n) : ℕ)} = Set.univ := by
    ext j; simp
  calc ∑ i, (f {j | i < j} - f {j | i ≤ j})
      = ∑ i, (g (((e.symm i : Fin n) : ℕ) + 1) - g ((e.symm i : Fin n) : ℕ)) :=
        Finset.sum_congr rfl fun i _ => by rw [h1, h2]
    _ = ∑ k : Fin n, (g ((k : ℕ) + 1) - g k) :=
        Fintype.sum_equiv e.symm.toEquiv _ _ fun _ => rfl
    _ = ∑ k ∈ Finset.range n, (g (k + 1) - g k) :=
        Fin.sum_univ_eq_sum_range (fun k => g (k + 1) - g k) n
    _ = g n - g 0 := Finset.sum_range_sub g n
    _ = f ∅ - f Set.univ := by simp only [g, h3, h4]

theorem finite_degree_bound {L Ω Y : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup Y]
    [Module Ω Y] (hI : IsPlaceAverage (mean2 (L := L) (t := t))) (ν : NormalizedPlace L t → Y → ℝ≥0) :
    avgLogCovolume ν (⊥ : Submodule Ω Y) = 0 := by
  have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω Y))) := by rw [finrank_bot]; infer_instance
  have h : ∀ b : NormalizedPlace L t, size2 (determinantNorm Ω (ν b) (base_proof (⊥ : Submodule Ω Y))) = 0 := by
    intro b
    simp [determinantNorm, Finset.univ_eq_empty, neg_log_one]
  show mean2 (fun b => size2 (determinantNorm Ω (ν b) (base_proof (⊥ : Submodule Ω Y)))) = 0
  simp_rw [h]
  exact hI.map_zero10

theorem finiteDimensional_of_norm {L Ω Y : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup Y]
    [Module Ω Y] {ν : NormalizedPlace L t → Y → ℝ≥0} {W : Submodule Ω Y} (h : HasGaloisOrthonormalBasis ν W) :
    FiniteDimensional Ω W := by
  obtain ⟨-, N, r, e, hs, -⟩ := h
  rw [← hs]
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

end graded_projection_split

theorem graded_projection_split : GradedSplitFromBase := by
  intro hB L Ω _ _ _ t ht Y Y' ι _ _ _ _ _ _ ν U p hU hinj
  have hD := hB.2.degree L Ω t ht Y Y' Y'
  have hI := (hB.2.mean L Ω t ht).linear2
  let F : ι → Submodule Ω Y := fun i => graded_projection_split.G U p {j | i < j}
  have hF : ∀ i, HasGaloisOrthonormalBasis ν (F i) := fun i => hD.sub ν U _ hU inf_le_left
  have hFinDim : ∀ i, FiniteDimensional Ω (F i) := fun i => graded_projection_split.finiteDimensional_of_norm (hF i)
  have hUFinDim : FiniteDimensional Ω U := graded_projection_split.finiteDimensional_of_norm hU
  refine ⟨fun i b => quotientNorm2 (ν b) (p i) (F i), fun i => (F i).map (p i), ?_, ?_,
    fun i => ⟨(hD.shift_div_gen_eq ν (p i) (F i) (hF i)).1, ?_, ?_⟩⟩
  · have key : ∀ i, (finrank Ω ((F i).map (p i)) : ℤ) =
        (finrank Ω (graded_projection_split.G U p {j | i < j}) : ℤ) -
          finrank Ω (graded_projection_split.G U p {j | i ≤ j}) := by
      intro i
      have := graded_projection_split.finrank_map_add_ker2 (F i) (p i)
      rw [graded_projection_split.kernelFilter_inf_ker] at this
      change (finrank Ω ((F i).map (p i)) : ℤ) = (finrank Ω (F i) : ℤ) - _
      omega
    have hs : ∑ i, ((finrank Ω (graded_projection_split.G U p {j | i < j}) : ℤ) -
        finrank Ω (graded_projection_split.G U p {j | i ≤ j})) =
        (finrank Ω (graded_projection_split.G U p ∅) : ℤ) - finrank Ω (graded_projection_split.G U p Set.univ) :=
      graded_projection_split.telescope (fun S => (finrank Ω (graded_projection_split.G U p S) : ℤ))
    rw [graded_projection_split.kernelFilter_empty, graded_projection_split.kernelFilter_univ_eq_bot hinj, finrank_bot, Nat.cast_zero, sub_zero,
      ← Finset.sum_congr rfl fun i _ => key i] at hs
    exact_mod_cast hs.symm
  · have key : ∀ i, avgLogCovolume (fun b => quotientNorm2 (ν b) (p i) (F i)) ((F i).map (p i)) =
        avgLogCovolume ν (graded_projection_split.G U p {j | i < j}) - avgLogCovolume ν (graded_projection_split.G U p {j | i ≤ j}) := by
      intro i
      rw [(hD.shift_div_gen_eq ν (p i) (F i) (hF i)).2, graded_projection_split.kernelFilter_inf_ker]
    have hs := graded_projection_split.telescope (fun S => avgLogCovolume ν (graded_projection_split.G U p S))
    simp only [← key, graded_projection_split.kernelFilter_empty, graded_projection_split.kernelFilter_univ_eq_bot hinj, graded_projection_split.finite_degree_bound hI, sub_zero] at hs
    exact hs.symm
  · intro φ hφ hWitness
    have hPhiMem : φ ∈ F i := graded_projection_split.mem_kernel_filtration_iff.mpr ⟨hφ, hWitness⟩
    exact ⟨Submodule.mem_map_of_mem hPhiMem, fun b => differenceQuotient_map_le (p i) hPhiMem⟩
  · intro b a ha
    obtain ⟨v, hWitness, hva, heq⟩ :=
      ((hB.2.norm Ω Y Y' b.1).quotient2 (ν b) (p i) (F i) ((hF i).1 b)).2 a ha
    obtain ⟨hvU, hvA⟩ := graded_projection_split.mem_kernel_filtration_iff.mp hWitness
    exact ⟨v, hvU, hvA, hva, heq⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
