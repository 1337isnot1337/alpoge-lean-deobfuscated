/- Reading edition
Gives the base field version of the construction of nonexceptional point sequences, using
monotonicity of exceptionality under reindexing and invariance of point sets under nonzero
scaling.
-/

import P.AdditionalResults.D.DynamicalHeightDescentFramework
import P.AdditionalResults.A.ArithmeticReductionPropositions
import P.AdditionalResults.H.HomogeneousEliminationOfNonExceptionalPoints
import P.AdditionalResults.C.CountingBoundedIntegerPolynomialsPart2
set_option autoImplicit false

namespace ValuationHeights3.P
end ValuationHeights3.P
namespace DynamicalHeightDescent.P
open ValuationHeights3 ValuationHeights3.P
variable [HeightEliminationData]
open MvPolynomial BoundContext ArithmeticBackground DerivationHeights SupplementaryConsequences ArithmeticCore.V.Vojta Sum
open Fintype (card)

theorem SymbolSet.exceptional_of_surjective_reindex {σ τ K : Type} [CommRing K] {e e' : ℕ} {t : σ → K} {t' : τ → K} (g : τ → σ) (s : g.Surjective) (l : e ≤ e')
    (h : ∀ a, t' a = t (g a)) : Exceptional2 e t → Exceptional2 e' t' := fun ⟨H, a, b, c⟩ =>
  ⟨rename (Function.surjInv s) H, (map_ne_zero_iff _ (rename_injective _ (Function.injective_surjInv s))).2 a,
    (shiftedVertexProduct τ τ e e' _ 0).1 l ((shiftedVertexProduct σ τ e 0 H 0).2.2.2.2.2.2.2.2.2.1 b _), by
      rw [aeval_rename, ← c]
      exact congrArg (aeval · H) (_root_.funext fun i => (h _).trans (congrArg t (Function.surjInv_eq s i)))⟩
theorem SymbolSet.scaleChain {M κ δ l : ℕ} {D : depth4 M κ δ} {z : ProjCoords M} (h : z ∈ D.P l) {c : BaseField} (n : (c : Qbar) ≠ 0) : (c : Qbar) • z ∈ D.P l :=
  ⟨smul_ne_zero n h.1, DerivationHeights.Homogeneous3.ideal_le_smul_of_homogeneous D.hom h.2.1 _, fun j => (h.2.2.1 j).elim fun q e => ⟨c * q, by rw [Pi.smul_apply, e]; rfl⟩, D.heightGrowth_smul n h.2.2.2⟩
attribute [local irreducible] T in
theorem adapted_point_extension : AdaptedPointExtension := fun M κ δ k j G U D R _ _ e le => by
  refine ⟨⟨Fin.elim0, Fin.elim0, (·.elim0), mt (SymbolSet.exceptional_of_surjective_reindex inl (by rintro (a | p); exacts [⟨a, rfl⟩, p.1.elim0]) le fun _ => rfl) R.gen⟩,
    fun l x ⟨c, y, hy, ne⟩ => ?_⟩
  have hCardS := Fintype.card_le_of_embedding R.S
  have hCardE := Fintype.card_le_of_embedding R.e
  have hRLe := R.le
  simp only [Fintype.card_fin, add_le_add_iff_right] at hCardS hCardE
  have hMulLeft := Nat.mul_le_mul_left l hCardE
  obtain ⟨Γ, d, hGammaDeg, g1, g2, hComp⟩ := not_not.1 (mt (B.Counting5.one2 (ν := κ) (Y := {x | ¬ _}) B.Counting5.boundedPolyCount_bound ne (k := e + k + (l + 1) * M) (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, add_mul]; omega)) fun ⟨x, m, h⟩ => m h)
  obtain ⟨hOneLeI, d', hThreeLePow, hOffSpec⟩ := R.off
  refine ⟨R.Δ * rename R.e (map (algebraMap BaseField Qbar) Γ), ⟨fun m => (D.prime.mem_or_mem m).elim hOneLeI fun m =>
    hGammaDeg ((map_eq_zero_iff _ (map_injective _ (RingHom.injective _))).1 (R.ind _ m)), d' + d,
      boostedConfig 1 12 ((Le.pairSub (le_tower3 12)).add (.pairSub g2)), hOffSpec.mul (g1.map _).rename_isHomogeneous⟩, fun z m n => ?_⟩
  choose r hr using m.2.2.1
  obtain rfl : z = algebraMap BaseField Qbar ∘ r := _root_.funext hr
  rw [map_mul, mul_ne_zero_iff, eval_rename, Function.comp_assoc, ← map_eval, map_ne_zero (algebraMap BaseField Qbar)] at n
  obtain ⟨hNot, ex⟩ := not_not.1 fun m => hComp (r ∘ R.e) m n.2
  replace hNot : r (R.e 0) ≠ 0 := hNot
  have i0 : (((r (R.e 0))⁻¹ : BaseField) : Qbar) ≠ 0 := (map_ne_zero (algebraMap BaseField Qbar)).2 (inv_ne_zero hNot)
  have e1 : (fun l => ((r l / r (R.e 0) : BaseField) : Qbar)) = (((r (R.e 0))⁻¹ : BaseField) : Qbar) • (algebraMap BaseField Qbar ∘ r) :=
    _root_.funext fun l => congrArg Subtype.val (div_eq_inv_mul _ _)
  refine ⟨Fin.snoc c (r (R.e 0)), Fin.snoc y fun l => r l / r (R.e 0), fun i => ?_, mt (SymbolSet.exceptional_of_surjective_reindex
    (Sum.elim (fun a => inr (.last l, a)) (Sum.map id fun p => (p.1.castSucc, p.2))) ?_ le_rfl ?_) ex⟩
  · induction i using Fin.lastCases with
    | cast i => simpa only [Fin.snoc_castSucc] using hy i
    | last =>
      simp only [Fin.snoc_last, e1]
      exact ⟨(map_ne_zero (algebraMap BaseField Qbar)).2 hNot, (smul_inv_smul₀ ((map_ne_zero (algebraMap BaseField Qbar)).2 hNot) _).symm, SymbolSet.scaleChain m i0,
        div_self hNot, (B.Counting5.ev_smul hOffSpec _ _).trans_ne (mul_ne_zero (pow_ne_zero _ i0) n.1)⟩
  · rintro (a | ⟨i, a⟩)
    · exact ⟨inr (inl a), rfl⟩
    exact i.lastCases ⟨inl a, rfl⟩ fun i => ⟨inr (inr (i, a)), rfl⟩
  rintro (a | a | ⟨i, a⟩) <;> simp [finiteIndex]

end DynamicalHeightDescent.P
