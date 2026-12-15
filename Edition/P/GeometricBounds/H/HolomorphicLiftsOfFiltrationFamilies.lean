/- Reading edition
Lifts a holomorphic family of standard filtrations with fixed gaps, two prescribed
generators and selected central fiber elements to the algebra of holomorphic disc
functions.
-/

import P.GeometricBounds.L.LaurentPoleOrderToolkit
import P.GeometricBounds.H.HolomorphicDiscPolynomialEvaluation

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

private theorem exists_lift_of_surjective_map (cl : StandardFiltrationSpan) {g : ℕ} {R : Type} [CommRing R] {C₀ : SaturatedFiltration R g}
    (ρ : R →+* ℂ) (hρ : Function.Surjective ρ) (hWitness : (C₀.map ρ).IsStandard) {y : ℂ⸨X⸩} (hy : y ∈ (C₀.map ρ).ring) :
    ∃ y₀ ∈ C₀.ring, laurentMap4 ρ y₀ = y := by
  rw [(cl g ℂ _ hWitness).1] at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact ⟨C₀.f j, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
  | zero => exact ⟨0, zero_mem _, map_zero _⟩
  | add y z _ _ hy hz =>
    obtain ⟨y₀, hy, rfl⟩ := hy
    obtain ⟨z₀, hz, rfl⟩ := hz
    exact ⟨y₀ + z₀, add_mem hy hz, map_add _ _ _⟩
  | smul c y _ hy =>
    obtain ⟨y₀, hy, rfl⟩ := hy
    obtain ⟨c₀, rfl⟩ := hρ c
    exact ⟨c₀ • y₀, smul_mem4 c₀ hy, mapLattice_smul ρ c₀ y₀⟩

private theorem shift_map2 {g k : ℕ} {R : Type} [CommRing R] (C₀ : SaturatedFiltration R g) (ρ : R →+* ℂ) (a : Fin k → R) :
    (shift C₀ k a).map ρ = shift (C₀.map ρ) k (fun j => ρ (a j)) := by
  rw [← laurentMap_apply, shift, map_add, map_sum]
  simp only [mapLattice_smul]
  rfl

theorem exists_analytic_lift_family (cl : StandardFiltrationSpan) (fa : WeightedCopyFamily) {g k : ℕ} {C : ℂ → SaturatedFiltration ℂ g} {r : ℝ} (hr : (0 : ℂ) ∈ ball 0 r)
    (hd : ∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r))
    (hWitness : ∀ s ∈ ball (0 : ℂ) r, (C s).order_nonpos_and_gap_encard_eq = (C 0).order_nonpos_and_gap_encard_eq ∧ (C s).IsStandard) (hk : 2 * g ≤ k) (a : Fin k → ℂ)
    (h : Fin k → (C 0).ring) : ∃ (C₀ : SaturatedFiltration (holomorphicDiscAlgebra r) g) (φ₀ f₀ : (holomorphicDiscAlgebra r)⸨X⸩)
      (h₀ : Fin k → (holomorphicDiscAlgebra r)⸨X⸩), C₀.IsStandard ∧ φ₀ ∈ C₀.ring ∧ f₀ ∈ C₀.ring ∧ IsMonicPole k φ₀ ∧ IsMonicPole (k + 1) f₀ ∧
      (∀ i, h₀ i ∈ C₀.ring) ∧ (∀ p : ball (0 : ℂ) r, C₀.map (evalAtPoint p) = C p ∧ φ₀.map (evalAtPoint p) = shift (C p) k a ∧
        f₀.map (evalAtPoint p) = (C p).f (k + 1)) ∧ ∀ i, (h₀ i).map (evalAtPoint ⟨0, hr⟩) = (h i).1 := by
  have : Nonempty (ball (0 : ℂ) r) := ⟨⟨0, hr⟩⟩
  obtain ⟨C₀, hC₀, hC0Bound⟩ := fa g _ (holomorphicDiscAlgebra r) (C 0).order_nonpos_and_gap_encard_eq (fun p : ball (0 : ℂ) r => C p)
    (fun p => (hWitness p p.2).symm) fun j w => ⟨_, hd j w, fun _ => rfl⟩
  replace hC0Bound : ∀ p : ball (0 : ℂ) r, C₀.map (evalAtPoint p) = C p := hC0Bound
  obtain ⟨-, -, -, hshift, -⟩ := cl g _ C₀ hC₀
  obtain ⟨hφ, hφ'⟩ := (hshift k hk _).2 ⟨fun j => algebraMap ℂ _ (a j), rfl⟩
  obtain ⟨hf, hf'⟩ := (hshift (k + 1) (by omega) (C₀.f (k + 1))).2 ⟨0, by simp [shift]⟩
  have hlift : ∀ i, ∃ y₀ ∈ C₀.ring, laurentMap4 (evalAtPoint ⟨0, hr⟩) y₀ = (h i).1 := fun i =>
    exists_lift_of_surjective_map cl _ (fun c => ⟨algebraMap ℂ _ c, rfl⟩) (hC0Bound _ ▸ (hWitness 0 hr).2) (hC0Bound _ ▸ (h i).2)
  choose h₀ hmem hh₀ using hlift
  refine ⟨C₀, _, _, h₀, hC₀, hφ, hf, hφ', hf', hmem, fun p => ⟨hC0Bound p, ?_, ?_⟩, hh₀⟩
  · rw [shift_map2, hC0Bound]
    rfl
  · rw [← hC0Bound]
    rfl

end ArithmeticCore.MilnorWood2.LaurentBasics
