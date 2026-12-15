/- Reading edition
Proves a conditional statement for a valued field by passing to its valuation subring and
residue field and using an independence hypothesis on residues.
-/

import P.SurfaceInequalities.L.LocalEstimateStatementCatalog

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open scoped NNReal Classical

theorem lift_of_residue_independence : ResidueMinorStep := by
  intro k _ β q r m hm hind
  let O := β.valuationSubring
  let F := IsLocalRing.ResidueField O
  let integralMatrix : Fin r → Fin q → O := fun a j => ⟨m a j, hm a j⟩
  let N : Matrix (Fin r) (Fin q) F := fun a j => IsLocalRing.residue O (integralMatrix a j)
  have hCastLinearCombination : ∀ (c : Fin q → O) (a : Fin r), ((∑ j, c j * integralMatrix a j : O) : k) = ∑ j, (c j : k) * m a j :=
    fun c a => map_sum O.subtype (fun j => c j * integralMatrix a j) Finset.univ
  have hcol : ∀ c : Fin q → F, (∀ a, ∑ j, c j * N a j = 0) → c = 0 := by
    intro c hc
    choose c' hc' using fun j => IsLocalRing.residue_surjective (R := O) (c j)
    have key := hind (fun j => (c' j : k)) (fun j => (c' j).2) fun a => by
      have h1 : IsLocalRing.residue O (∑ j, c' j * integralMatrix a j) = 0 := by
        rw [map_sum]
        simpa only [map_mul, hc'] using hc a
      rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff, hCastLinearCombination] at h1
      exact h1
    funext j
    rw [← hc' j, Pi.zero_apply, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
    exact key j
  have hSpanTop : Submodule.span F (Set.range N) = ⊤ := by
    by_contra hNonzero
    obtain ⟨f, hLeKer, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hNonzero)
    have hfx : ∀ x : Fin q → F, f x = ∑ j, x j * f (Pi.single j 1) := fun x => by
      conv_lhs => rw [← Finset.univ_sum_single x]
      simp only [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← smul_eq_mul, ← map_smul]
      congr 1
      ext i
      by_cases h : i = j <;> simp [h]
    have hz := hcol (fun j => f (Pi.single j 1)) fun a => by
      have : f (N a) = 0 := hf (Submodule.subset_span ⟨a, rfl⟩)
      rw [hfx] at this
      simpa only [mul_comm] using this
    exact hLeKer (LinearMap.ext fun x => by rw [hfx x]; simp [congrFun hz])
  obtain ⟨κ, a, -, hLinIndep, hli⟩ := exists_linearIndependent' F N
  have hTopLe : ⊤ ≤ Submodule.span F (Set.range (N ∘ a)) := by rw [hLinIndep, hSpanTop]
  let e : Fin q ≃ κ := (Pi.basisFun F (Fin q)).indexEquiv (Module.Basis.mk hli hTopLe)
  refine ⟨a ∘ e, ?_⟩
  let T : Matrix (Fin q) (Fin q) O := Matrix.of fun i j => integralMatrix (a (e i)) j
  have hS : IsUnit ((IsLocalRing.residue O).mapMatrix T) :=
    Matrix.linearIndependent_rows_iff_isUnit.1 (hli.comp e e.injective)
  have hT : IsLocalRing.residue O T.det ≠ 0 := by
    rw [RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hS).ne_zero
  have hk : ((T.det : O) : k) = (Matrix.of fun i j => m ((a ∘ e) i) j).det := by
    rw [show ((T.det : O) : k) = O.subtype T.det from rfl, RingHom.map_det]
    rfl
  rw [← hk]
  refine le_antisymm T.det.2 (not_lt.1 fun hlt => hT ?_)
  rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  exact hlt

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
