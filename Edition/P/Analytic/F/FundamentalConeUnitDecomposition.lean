/- Reading edition
Shows that nonzero elements of a fractional ideal decompose as units times
fundamental-cone elements uniquely up to torsion, giving a torsion-weighted identity
between sums over nonzero elements and cone–unit pairs.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.H.HeckeThetaAndTraceDualDefinitions
import P.Analytic.H.HeckeThetaLogCoordinates
import P.Analytic.H.HeckeThetaTermDefinitions

namespace Deduction2

namespace HeckeAnalysis

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private abbrev ConeIdealElements (S : FractionalIdeal (𝓞 K)⁰ K) :=
  {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}

private abbrev NonzeroIdealElements (S : FractionalIdeal (𝓞 K)⁰ K) := {b : K // b ∈ S ∧ b ≠ 0}

omit [NumberField K] in
private theorem unit_mul_mem_ideal (S : FractionalIdeal (𝓞 K)⁰ K) (ε : (𝓞 K)ˣ) {a : K} (ha : a ∈ S) :
    (ε : K) * a ∈ S := by
  have h := (S : Submodule (𝓞 K) K).smul_mem (ε : 𝓞 K) ha
  rwa [Algebra.smul_def] at h

omit [NumberField K] in
private theorem unit_smul_mixedEmbedding_eq (u : (𝓞 K)ˣ) (x : K) :
    u • mixedEmbedding K x = mixedEmbedding K ((u : K) * x) := by
  rw [mixedEmbedding.unitSMul_smul, map_mul]

private theorem ne_zero_of_mem_fundamentalCone2 {a : K}
    (h : mixedEmbedding K a ∈ mixedEmbedding.fundamentalCone K) : a ≠ 0 := by
  intro h0
  subst h0
  exact (mixedEmbedding.fundamentalCone.norm_pos_of_mem h).ne' (by simp)

omit [NumberField K] in
private theorem unit_quotient_mul_eq {a0 a : K} {ε ε0 : (𝓞 K)ˣ} (h : (ε0 : K) * a0 = ε * a) :
    ((ε⁻¹ * ε0 : (𝓞 K)ˣ) : K) * a0 = a := by
  rw [NumberField.Units.coe_mul, mul_assoc, h, ← mul_assoc, ← NumberField.Units.coe_mul,
    inv_mul_cancel, NumberField.Units.coe_one, one_mul]

omit [NumberField K] in
private theorem unit_cancel_mul_eq (a0 : K) (ε0 ζ : (𝓞 K)ˣ) :
    ((ε0 * ζ⁻¹ : (𝓞 K)ˣ) : K) * ((ζ : K) * a0) = ε0 * a0 := by
  rw [NumberField.Units.coe_mul, mul_assoc, ← mul_assoc (((ζ⁻¹ : (𝓞 K)ˣ)) : K),
    ← NumberField.Units.coe_mul, inv_mul_cancel, NumberField.Units.coe_one, one_mul]

private theorem unit_quotient_mem_torsion {a0 a : K}
    (ha0 : mixedEmbedding K a0 ∈ mixedEmbedding.fundamentalCone K)
    (ha : mixedEmbedding K a ∈ mixedEmbedding.fundamentalCone K) {ε ε0 : (𝓞 K)ˣ}
    (h : (ε0 : K) * a0 = ε * a) : ε⁻¹ * ε0 ∈ torsion K := by
  rw [← mixedEmbedding.fundamentalCone.unit_smul_mem_iff_mem_torsion ha0, unit_smul_mixedEmbedding_eq,
    unit_quotient_mul_eq h]
  exact ha

private theorem exists_cone_unit_decomposition (S : FractionalIdeal (𝓞 K)⁰ K) (b : NonzeroIdealElements S) :
    ∃ p : ConeIdealElements S × (𝓞 K)ˣ, ((p.2 : K) * p.1) = b := by
  obtain ⟨hbMem, hbProp⟩ := b.2
  have hn : mixedEmbedding.norm (mixedEmbedding K (b : K)) ≠ 0 := by
    rw [Ne, mixedEmbedding.norm_eq_zero_iff' ⟨(b : K), rfl⟩, map_eq_zero]
    exact hbProp
  obtain ⟨u, hu⟩ := mixedEmbedding.fundamentalCone.exists_unit_smul_mem hn
  rw [unit_smul_mixedEmbedding_eq] at hu
  refine ⟨(⟨(u : K) * b, unit_mul_mem_ideal S u hbMem, hu⟩, u⁻¹), ?_⟩
  change ((u⁻¹ : (𝓞 K)ˣ) : K) * ((u : K) * b) = b
  rw [← mul_assoc, ← NumberField.Units.coe_mul, inv_mul_cancel, NumberField.Units.coe_one,
    one_mul]

private def coneUnitProduct (S : FractionalIdeal (𝓞 K)⁰ K) (p : ConeIdealElements S × (𝓞 K)ˣ) : NonzeroIdealElements S :=
  ⟨(p.2 : K) * p.1, unit_mul_mem_ideal S p.2 p.1.2.1,
    mul_ne_zero (NumberField.Units.coe_ne_zero _) (ne_zero_of_mem_fundamentalCone2 p.1.2.2)⟩

private def toQuotientTorsion (S : FractionalIdeal (𝓞 K)⁰ K) (g : NonzeroIdealElements S → ConeIdealElements S × (𝓞 K)ˣ)
    (hg : ∀ b, ((g b).2 : K) * (g b).1 = b) (p : ConeIdealElements S × (𝓞 K)ˣ) :
    NonzeroIdealElements S × torsion K :=
  (coneUnitProduct S p, ⟨p.2⁻¹ * (g (coneUnitProduct S p)).2,
    unit_quotient_mem_torsion (g (coneUnitProduct S p)).1.2.2 p.1.2.2 (hg (coneUnitProduct S p))⟩)

private def ofPair (S : FractionalIdeal (𝓞 K)⁰ K) (g : NonzeroIdealElements S → ConeIdealElements S × (𝓞 K)ˣ)
    (q : NonzeroIdealElements S × torsion K) : ConeIdealElements S × (𝓞 K)ˣ :=
  (⟨((q.2 : (𝓞 K)ˣ) : K) * (g q.1).1, unit_mul_mem_ideal S _ (g q.1).1.2.1, by
      rw [← unit_smul_mixedEmbedding_eq]
      exact mixedEmbedding.fundamentalCone.torsion_smul_mem_of_mem (g q.1).1.2.2 q.2.2⟩,
    (g q.1).2 * (q.2 : (𝓞 K)ˣ)⁻¹)

omit [NumberField K] in
private theorem unit_mul_inv_quotient_eq (ε ε0 : (𝓞 K)ˣ) : ε0 * (ε⁻¹ * ε0)⁻¹ = ε := by group

omit [NumberField K] in
private theorem unit_inv_mul_eq_right (ζ ε0 : (𝓞 K)ˣ) : (ε0 * ζ⁻¹)⁻¹ * ε0 = ζ := by group

private def unitOrbitTorsionEquiv (S : FractionalIdeal (𝓞 K)⁰ K) (g : NonzeroIdealElements S → ConeIdealElements S × (𝓞 K)ˣ)
    (hg : ∀ b, ((g b).2 : K) * (g b).1 = b) : ConeIdealElements S × (𝓞 K)ˣ ≃ NonzeroIdealElements S × torsion K where
  toFun := toQuotientTorsion S g hg
  invFun := ofPair S g
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · exact unit_quotient_mul_eq (hg (coneUnitProduct S p))
    · exact unit_mul_inv_quotient_eq p.2 (g (coneUnitProduct S p)).2
  right_inv q := by
    have h1 : coneUnitProduct S (ofPair S g q) = q.1 := by
      apply Subtype.ext
      change (((g q.1).2 * (q.2 : (𝓞 K)ˣ)⁻¹ : (𝓞 K)ˣ) : K) * (((q.2 : (𝓞 K)ˣ) : K) * (g q.1).1) = q.1
      rw [unit_cancel_mul_eq, hg]
    refine Prod.ext h1 (Subtype.ext ?_)
    change (ofPair S g q).2⁻¹ * (g (coneUnitProduct S (ofPair S g q))).2 = (q.2 : (𝓞 K)ˣ)
    rw [h1]
    exact unit_inv_mul_eq_right _ _

theorem torsion_mul_tsum_eq_cone_tsum (S : FractionalIdeal (𝓞 K)⁰ K) (F : K → ENNReal) :
    ((torsionOrder K : ℕ) : ENNReal) * ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, F b =
      ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, ∑' ε : (𝓞 K)ˣ, F ((ε : K) * a) := by
  classical
  choose g hg using exists_cone_unit_decomposition S
  have : Fintype (torsion K) := Fintype.ofFinite _
  have hTorsionSum : ∀ b : NonzeroIdealElements S, ∑' _ : torsion K, F (b : K) = ((torsionOrder K : ℕ) : ENNReal) * F b := by
    intro b
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, torsionOrder,
      Nat.card_eq_fintype_card]
  calc ((torsionOrder K : ℕ) : ENNReal) * ∑' b : NonzeroIdealElements S, F b
      = ∑' b : NonzeroIdealElements S, ∑' _ : torsion K, F (b : K) := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun b => (hTorsionSum b).symm
    _ = ∑' q : NonzeroIdealElements S × torsion K, F (q.1 : K) :=
        (ENNReal.tsum_prod' (f := fun q : NonzeroIdealElements S × torsion K => F (q.1 : K))).symm
    _ = ∑' p : ConeIdealElements S × (𝓞 K)ˣ, F ((p.2 : K) * p.1) :=
        ((unitOrbitTorsionEquiv S g hg).tsum_eq (fun q : NonzeroIdealElements S × torsion K => F (q.1 : K))).symm
    _ = _ := ENNReal.tsum_prod' (f := fun p : ConeIdealElements S × (𝓞 K)ˣ => F ((p.2 : K) * p.1))

end HeckeAnalysis

end Deduction2
