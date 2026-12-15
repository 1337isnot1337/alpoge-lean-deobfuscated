/- Reading edition
Records elementary membership lemmas for submodule systems such as top, bottom, meet and
join, the map–comap adjunction, invariance under unit scalar multiples, and triviality
over empty index types.
-/

module

public import P.Auxiliary.L.LatticeOperationsOnSubmoduleSystems

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

section act
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
variable {ι κ μ ν : Type} [Fintype ι] [Fintype κ]

theorem arithmeticAction_of_selection_entries (f : μ → ι) (t : Matrix μ ι R) (h₁ : ∀ k, t k (f k) = 1)
    (h₀ : ∀ k i, i ≠ f k → t k i = 0)
    (x : ι → W) : act2 W t x = fun k => x (f k) := by
  funext k
  rw [arithmeticAction_apply, Finset.sum_eq_single (f k) (fun i _ hi => by rw [h₀ k i hi, zero_smul])
    (fun h => absurd (Finset.mem_univ _) h), h₁, one_smul]

end act

namespace SubmoduleModel.Sub
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem ext2 {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Sub.ext h

theorem le_iff_mem {A B : M.Sub ι} : A ≤ B ↔ ∀ x, x ∈ A.1 → x ∈ B.1 := Iff.rfl

theorem mem_top2 (x : ι → M.W) : x ∈ (⊤ : M.Sub ι).1 := by
  rw [Sub.val_top]; exact Submodule.mem_top

theorem mem_bot2 {x : ι → M.W} : x ∈ (⊥ : M.Sub ι).1 ↔ x = 0 := by
  rw [Sub.val_bot2, Submodule.mem_bot]

theorem mem_inf2 {A B : M.Sub ι} {x : ι → M.W} : x ∈ (A ⊓ B).1 ↔ x ∈ A.1 ∧ x ∈ B.1 := Iff.rfl

theorem mem_sup2 {A B : M.Sub ι} {x : ι → M.W} :
    x ∈ (A ⊔ B).1 ↔ ∃ y ∈ A.1, ∃ z ∈ B.1, y + z = x := by
  rw [Sub.val_sup, Submodule.mem_sup]

theorem map_le_iff_le_comap3 {t : Matrix κ ι R} {A : M.Sub ι} {B : M.Sub κ} :
    A.map t ≤ B ↔ A ≤ B.comap2 t :=
  Sub.map_le_iff_le_comap2

theorem map_smul_of_isUnit {c : R} (hc : IsUnit c) (t : Matrix κ ι R) (A : M.Sub ι) :
    A.map (c • t) = A.map t := by
  obtain ⟨u, rfl⟩ := hc
  ext y
  rw [Sub.mem_map2, Sub.mem_map2]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(u : R) • x, A.1.smul_mem _ hx, by rw [arithmeticAction_smul_apply, map_smul]⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨((u⁻¹ : Rˣ) : R) • x, A.1.smul_mem _ hx, ?_⟩
    rw [arithmeticAction_smul_apply, map_smul, smul_smul, Units.mul_inv, one_smul]

theorem comap_smul_of_isUnit {c : R} (hc : IsUnit c) (t : Matrix κ ι R) (B : M.Sub κ) :
    B.comap2 (c • t) = B.comap2 t := by
  obtain ⟨u, rfl⟩ := hc
  ext x
  rw [Sub.mem_comap2, Sub.mem_comap2, arithmeticAction_smul_apply]
  refine ⟨fun h => ?_, fun h => B.1.smul_mem _ h⟩
  have := B.1.smul_mem ((u⁻¹ : Rˣ) : R) h
  rwa [smul_smul, Units.inv_mul, one_smul] at this

omit [Fintype ι] in
theorem eq_of_isEmpty [IsEmpty ι] (A B : M.Sub ι) : A = B :=
  Sub.ext fun x => by rw [Subsingleton.elim x 0]; exact iff_of_true A.1.zero_mem B.1.zero_mem

end SubmoduleModel.Sub

end AuxiliaryTheory
