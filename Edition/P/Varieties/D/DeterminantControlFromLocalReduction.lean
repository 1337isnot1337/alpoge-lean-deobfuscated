/- Reading edition
Derives the determinant control property for finitely generated subalgebras from the
imported foundations and a local transcendence reduction principle.
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Varieties.I.IntegralExtensionsAndResidues
set_option autoImplicit false

open Polynomial

namespace ProjectiveVarieties2.B
open TangentLift

theorem det_controlled_of_local_reduction : ImportedFoundations → LocalTranscendenceReduction → IntegralSpecializationExists := fun _ ad K Ω _ _ _ _ _ _ p τ E f hfSpec hE σ _ _ O u i B ι _ s fg hGen hs => by
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have : IsAlgClosed E := by
    rw [show E = (algebraicClosure (IntermediateField.adjoin ℚ (Set.range (algebraMap K Ω ∘ τ))) Ω).restrictScalars ℚ from
      IntermediateField.ext fun z => (hE z).trans mem_algebraicClosure_iff.symm]
    exact (algebraicClosure.isAlgClosure _ Ω).isAlgClosed
  rcases ad K Ω p τ E f hfSpec hE σ O u i hGen with h | ⟨q, w, θ, V, χ, ev, a1, a2, a3, hMemIff22, hRel28, hCond14, a7, hProd13, hEval59, hFactor39, hDerivMem16⟩
  · obtain ⟨φ⟩ := nonempty_algHom_of_finiteType2 (B.fg_iff_finiteType.1 fg)
    refine ⟨φ, fun a => ?_⟩
    generalize φ (s a) = e
    have i := ((hE e).1 e.2).isIntegral
    have l : ∀ y : IntermediateField.adjoin ℚ (Set.range (algebraMap K Ω ∘ τ)), algebraMap _ Ω y ∈ E := fun y =>
      (hE _).2 (isAlgebraic_algebraMap y)
    exact ⟨h e.2, fun D k => shiftDerivation D (fun y => k _ (IntermediateField.adjoin_le_iff (T := (algebraMap K Ω).toRatAlgHom.fieldRange).2
      (Set.range_comp_subset_range τ _) y.2) (h (l y))) (h e.2) (minpoly.aeval _ _)
      ((minpoly.irreducible i).separable.aeval_derivative_ne_zero (minpoly.aeval _ _)) (h (inv_mem (pm l e.2 _)))⟩
  have := Fintype.ofFinite ι
  choose k hk using fun a => (hs a).2
  choose a b c1 c2 using fun j => hFactor39 (k j) (hk j ▸ (hs j).1)
  obtain ⟨φ, ρ, x, d1, d2, ⟨d3, hDerivSpec⟩, hEvalSpec⟩ := exists_residue_specialization (g := χ.derivative * ∏ j, b j) (fun n => by
    by_cases z : n = 0
    · simp [z]
    simpa using (ValuationSubring.valuation_le_one_iff _ _).1 (hGen.2.2 (MvPolynomial.C (n : ℚ)⁻¹) (by simpa using z) (by simp)).le)
    a1 a2 a3 (fun P => (hMemIff22 P).2) hRel28 hCond14 a7 hProd13 (by simp only [eval₂_mul, eval₂_finsetProd, map_mul, map_prod, hEval59, c1]; simp) fg
  have hRhoMem : ∀ P, ρ P ∈ O := d1 O.toSubring a3
  have xInO := mem_of_monic_root4 hRhoMem hCond14 d2
  have hEvalUnit : ∀ y, y ∣ χ.derivative * ∏ j, b j → y.eval₂ ρ x ≠ 0 ∧ (y.eval₂ ρ x)⁻¹ ∈ O := fun y ⟨y', e⟩ => by
    rw [e, eval₂_mul] at d3 hDerivSpec
    have := mul_mem hDerivSpec (pm hRhoMem xInO y')
    rw [mul_inv, inv_mul_cancel_right₀ (right_ne_zero_of_mul d3)] at this
    exact ⟨left_ne_zero_of_mul d3, this⟩
  refine ⟨φ, fun j => ?_⟩
  obtain ⟨n, m⟩ := hEvalUnit (b j) ((Finset.dvd_prod_of_mem b (Finset.mem_univ j)).mul_left _)
  rw [show (φ (s j) : Ω) = _ from (eq_mul_inv_iff_mul_eq₀ n).2 (hEvalSpec (s j) (a j) (b j) (hk j ▸ c2 j))]
  refine ⟨mul_mem (pm hRhoMem xInO _) m, fun D hDTest => ?_⟩
  let S : Subring Ω :=
    { carrier := {y | y ∈ O ∧ D y ∈ O}
      mul_mem' := fun {y z} p q => ⟨mul_mem p.1 q.1, D.leibniz y z ▸ add_mem (mul_mem p.1 q.2) (mul_mem q.1 p.2)⟩
      one_mem' := ⟨one_mem _, by simp⟩
      add_mem' := fun {y z} p q => ⟨add_mem p.1 q.1, map_add D y z ▸ add_mem p.2 q.2⟩
      zero_mem' := ⟨zero_mem _, by simp⟩
      neg_mem' := fun {y} p => ⟨neg_mem p.1, map_neg D y ▸ neg_mem p.2⟩ }
  have hRhoMemS := d1 S fun v => ⟨a3 v, hDerivMem16 D hDTest v⟩
  have hXInS : x ∈ S := ⟨xInO, shiftDerivation D (fun P => (hRhoMemS P).2) xInO d2 (hEvalUnit _ (dvd_mul_right _ _)).1 (hEvalUnit _ (dvd_mul_right _ _)).2⟩
  refine (S.mul_mem (pm hRhoMemS hXInS _) ⟨m, ?_⟩).2
  rw [Derivation.leibniz_inv]
  exact mul_mem (neg_mem (pow_mem m 2)) (pm hRhoMemS hXInS _).2

end ProjectiveVarieties2.B
