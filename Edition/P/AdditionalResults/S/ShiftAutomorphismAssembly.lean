/- Reading edition
Combines the shift automorphism minor construction and algebraicity inputs to establish
the packaged statements about automorphism choices and twisted torsion fibres under height
bounds.
-/

import P.AdditionalResults.H.HeightDescentStepStatements
import P.AdditionalResults.S.ShiftAutomorphismsAndCramerRelations

set_option autoImplicit false
namespace ValuationHeights3.Specialize
open MvPolynomial Matrix SupplementaryConsequences
open Fintype (card)
attribute [local irreducible] SupplementaryConsequences.slotDegree

theorem liftShift : ShiftAutomorphismNonzeroMinor := fun Ω L τ ι ι' _ _ _ _ _ _ _ y v h => by
  classical
  obtain ⟨r, σ, α, c, s, d, X⟩ := exists_shift_automorphisms_minor h v
  refine ⟨r, σ, α, c, s, d, fun i n => ?_⟩
  obtain ⟨x, e⟩ := X i n
  exact ⟨U c i x, (unitCombo_apply_off_range n).trans (by simp), fun i' p q => (unitCombo_apply_off_range p).trans (by simp [q]), fun a => (sum_unitCombo_smul _).trans (e a)⟩

theorem nsmul_eq_zero_of_mem_kernel (al : AlgebraicDependenceBound4) (coeff12 : AdjoinElementBoundedFraction) : SmallDegreeKernelVector := by
  intro k Ω L β τ τ' ι ι' V _ _ _ _ _ _ _ _ _ _ _ _ _ _ g b S y v φ t fb hRel ⟨u, u0, hTraceCongr⟩
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  obtain e | ⟨⟨a₀⟩⟩ := isEmpty_or_nonempty ι'
  · obtain ⟨l, n⟩ : ∃ l, φ (Pi.single l 1) ≠ 0 := by
      by_contra! n
      exact u0 (by rw [(Pi.basisFun Ω ι).ext (f₁ := φ) (f₂ := 0) fun l => by rw [Pi.basisFun_apply]; exact n l]; rfl)
    refine ⟨_, n, e.elim, fun l' => ⟨if l' = l then 1 else 0, ?_⟩⟩
    rw [Pi.single_apply]
    split_ifs <;> simp
  have I := indicator2 t (fun l => (fb.2.2 l).imp fun _ h => ⟨h.1, h.2.2⟩) (hRel a₀).1
  obtain ⟨r, ψ, α, c, i, x, hRelX, sh, n, hAdjointPairs, d, cr⟩ := exists_embeddings_cramer_relation I v φ u0 hTraceCongr
  have c1 := (hRel a₀).2.1
  have r1 : r ≤ card ι := by simpa using Fintype.card_le_of_embedding c
  have c2 : card (Fin r × ι) ≤ g * g := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul (by omega) (by omega)
  have F : ModPReduction k (g + g * g + 1) (Sum.elim (algebraMap Ω (AlgebraicClosure L) ∘ b ∘ S) (algebraMap L _ ∘ y))
      fun p : Fin r × ι => ψ p.1 (v (α p.1) p.2) := by
    refine ⟨?_, by omega, fun p => ?_⟩
    · convert (hRel a₀).1.map' (f := IsScalarTower.toAlgHom k L (AlgebraicClosure L)) (algebraMap L _).injective using 1
      exact funext (Sum.rec (fun _ => IsScalarTower.algebraMap_apply Ω L _ _) fun _ => rfl)
    obtain ⟨P, p0, dg, e⟩ := (hRel (α p.1)).2.2 p.2
    obtain ⟨Q, q0, dq, e'⟩ := shift (y' := Sum.elim (algebraMap Ω (AlgebraicClosure L) ∘ b ∘ S) (algebraMap L _ ∘ y))
      ((ψ p.1).restrictScalars k) (Sum.rec (fun _ => ⟨0, ((ψ p.1).commutes _).trans (by simp)⟩) (sh p.1)) p0 e
    exact ⟨Q, q0, dq.trans (dg.trans (by omega)), e'⟩
  have D : ∀ f : Fin r → ι, aeval (fun p : Fin r × ι => ψ p.1 (v (α p.1) p.2)) (of fun j j' => (X (j, f j') : MvPolynomial _ k)).det =
      (of fun j j' => ψ j (v (α j) (f j'))).det := fun f => (AlgHom.map_det _ _).trans (congrArg det (Matrix.ext fun _ _ => aeval_X _ _))
  have g1 : g ≤ T 8 (g + g * g + 1) := le_tower3 8
  have Q : ∀ l, BoundedDegreeRational k (T 20 (T 8 (g + g * g + 1))) b (x l) := fun l => by
    obtain ⟨P, p, dg, e⟩ := (al k _ _ _ _ _ _ F).1 (.C (of fun j j' => X (j, c j')).det * .X +
      .C (of fun j j' => X (j, Function.update c l i j')).det) (algebraMap Ω _ (x l)) (Polynomial.natDegree_linear_le.trans (by omega))
      (fun m => by
        have := fun f => (linearSubstitution (Ω := k) (ι := Fin r × ι) f).trans (show r ≤ g + g * g + 1 by omega)
        rcases m with _ | _ | m <;> simp [this, Polynomial.coeff_X])
      (fun z => d (by simpa [D] using congrArg (·.coeff 1) z)) (by simpa [Polynomial.eval₂_add, Polynomial.eval₂_mul, D] using cr l)
    exact coeff12 k Ω τ β _ _ b ⟨fb.1, fb.2.1.trans g1, fun l => (fb.2.2 l).imp fun _ h => ⟨h.1, h.2.1.trans g1, h.2.2⟩⟩
      (Set.range_comp_subset_range S b) _ (t ▸ trivial) ((spec (I.map' (f := IsScalarTower.toAlgHom Ω L (AlgebraicClosure L))
        (algebraMap L _).injective) p e).imp fun _ h => ⟨h.1, h.2.1.trans dg, h.2.2⟩)
  obtain ⟨s, s0, P⟩ := exists_common_denominator36 (k := k) (b := b) (u := U c i x) (G := T 20 (T 8 (g + g * g + 1))) fun l => by
    obtain ⟨l, rfl⟩ | m := em (l ∈ Set.range c)
    · rw [unitCombo_apply_range hRelX]; exact Q l
    · refine ⟨if l = i then 1 else 0, 1, ?_⟩
      rw [unitCombo_apply_off_range m]
      split_ifs <;> simp
  have a : ∀ j, Le j (T 0 g) g := fun _ => .pairSub (self_le_T 0 g)
  have g2 : T 20 (T 8 (g + g * g + 1)) ≤ T 33 g := T_comp_le (k := 12) (T_comp_le (k := 3) (boostedConfig 3 0 (((a 1).add ((a 0).mul (a 0))).add .discriminant_estimates_le_bound)))
  refine ⟨s • U c i x, by rw [map_smul]; exact smul_ne_zero s0 n, fun a => ?_, fun l => (P l).imp fun _ h => ⟨h.1.trans
    (boostedConfig 2 33 ((Le.pairSub g2).add ((Le.pairSub (le_tower3 33)).mul (.pairSub g2)))), h.2⟩⟩
  simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, hAdjointPairs, smul_zero]

end ValuationHeights3.Specialize
