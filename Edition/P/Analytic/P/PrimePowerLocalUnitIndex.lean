/- Reading edition
Constructs reduction of local units modulo prime powers, identifies its kernel, and proves
finite index for simultaneous congruence conditions above a fixed prime.
-/

import Mathlib
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.L.LocalCongruenceAndPositivity

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace CyclicFiltration

namespace PrimesAbove

open NumberField

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma isUnit_quotient_mk_pow_of_notMem (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (y : 𝓞 M) (hy : y ∉ Q) :
    IsUnit (Ideal.Quotient.mk (Q ^ k) y) := by
  have hlt : Q < Q ⊔ Ideal.span {y} :=
    lt_of_le_of_ne le_sup_left (fun h => hy (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self y)))
  have h1 : Q ⊔ Ideal.span {y} = ⊤ := hQ.out.2 _ hlt
  have h2 : IsCoprime Q (Ideal.span {y}) := Ideal.isCoprime_iff_sup_eq.mpr h1
  have h3 : Q ^ k ⊔ Ideal.span {y} = ⊤ := Ideal.isCoprime_iff_sup_eq.mp (h2.pow_left)
  have h4 : (1 : 𝓞 M) ∈ Q ^ k ⊔ Ideal.span {y} := h3 ▸ Submodule.mem_top
  obtain ⟨a, ha, z, hz, hAddEq⟩ := Submodule.mem_sup.mp h4
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have h0 : Ideal.Quotient.mk (Q ^ k) a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
  have h5 : Ideal.Quotient.mk (Q ^ k) (a + c * y) = 1 := by rw [hAddEq, map_one]
  rw [map_add, h0, zero_add, map_mul, mul_comm] at h5
  exact isUnit_iff_exists_inv.mpr ⟨_, h5⟩

private noncomputable def unitModPrimePow (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (y : 𝓞 M) (hy : y ∉ Q) :
    (𝓞 M ⧸ Q ^ k)ˣ :=
  (isUnit_quotient_mk_pow_of_notMem Q hQ k y hy).unit

private lemma coe_primePowerResidueUnit (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (y : 𝓞 M) (hy : y ∉ Q) :
    ((unitModPrimePow Q hQ k y hy : (𝓞 M ⧸ Q ^ k)ˣ) : 𝓞 M ⧸ Q ^ k) = Ideal.Quotient.mk (Q ^ k) y :=
  IsUnit.unit_spec _

private lemma exists_fraction_of_local_unit (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (a : Mˣ) (ha : a ∈ localCongruenceSubgroup M Q 0) :
    ∃ numDen : 𝓞 M × 𝓞 M, numDen.1 ∉ Q ∧ numDen.2 ∉ Q ∧ (a : M) * (numDen.2 : M) = (numDen.1 : M) := by
  have := hQ.isPrime
  obtain ⟨x, y, hx, hy, h, -⟩ := (mem_localCongruence_iff (K := M) Q 0 a).mp ha
  exact ⟨(x, y), hx, hy, h⟩

private noncomputable def localUnitModPrimePow (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (a : Mˣ)
    (ha : a ∈ localCongruenceSubgroup M Q 0) : (𝓞 M ⧸ Q ^ k)ˣ :=
  unitModPrimePow Q hQ k (Classical.choose (exists_fraction_of_local_unit Q hQ a ha)).1
      (Classical.choose_spec (exists_fraction_of_local_unit Q hQ a ha)).1 /
    unitModPrimePow Q hQ k (Classical.choose (exists_fraction_of_local_unit Q hQ a ha)).2
      (Classical.choose_spec (exists_fraction_of_local_unit Q hQ a ha)).2.1

private lemma local_reduction_eq_div (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (a : Mˣ)
    (ha : a ∈ localCongruenceSubgroup M Q 0) (x y : 𝓞 M) (hx : x ∉ Q) (hy : y ∉ Q) (h : (a : M) * (y : M) = x) :
    localUnitModPrimePow Q hQ k a ha = unitModPrimePow Q hQ k x hx / unitModPrimePow Q hQ k y hy := by
  unfold localUnitModPrimePow
  obtain ⟨hx0, hy0, h0⟩ := Classical.choose_spec (exists_fraction_of_local_unit Q hQ a ha)
  set x0 := (Classical.choose (exists_fraction_of_local_unit Q hQ a ha)).1
  set chosenSnd := (Classical.choose (exists_fraction_of_local_unit Q hQ a ha)).2
  rw [div_eq_div_iff_mul_eq_mul]
  apply Units.ext
  simp only [Units.val_mul, coe_primePowerResidueUnit, ← map_mul]
  congr 1
  apply RingOfIntegers.coe_injective
  simp only [map_mul]
  change (x0 : M) * (y : M) = (x : M) * (chosenSnd : M)
  rw [← h0, ← h]
  ring

private noncomputable def localUnitReduction (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) :
    localCongruenceSubgroup M Q 0 →* (𝓞 M ⧸ Q ^ k)ˣ where
  toFun a := localUnitModPrimePow Q hQ k a.1 a.2
  map_one' := by
    have h1 : (1 : 𝓞 M) ∉ Q := fun h => hQ.ne_top ((Ideal.eq_top_iff_one Q).mpr h)
    rw [local_reduction_eq_div Q hQ k _ _ 1 1 h1 h1 (by simp), div_self']
  map_mul' a b := by
    obtain ⟨⟨x, y⟩, hx, hy, h⟩ := exists_fraction_of_local_unit Q hQ a.1 a.2
    obtain ⟨⟨x', y'⟩, hx', hy', h'⟩ := exists_fraction_of_local_unit Q hQ b.1 b.2
    have := hQ.isPrime
    have hxx : x * x' ∉ Q := fun hm => (Ideal.IsPrime.mem_or_mem ‹_› hm).elim hx hx'
    have hProductNotMemQ : y * y' ∉ Q := fun hm => (Ideal.IsPrime.mem_or_mem ‹_› hm).elim hy hy'
    have hab : ((a * b : localCongruenceSubgroup M Q 0) : Mˣ).1 * ((y * y' : 𝓞 M) : M) = ((x * x' : 𝓞 M) : M) := by
      simp only [Subgroup.coe_mul, Units.val_mul, map_mul]
      change (a : Mˣ).1 * (b : Mˣ).1 * ((y : M) * (y' : M)) = (x : M) * (x' : M)
      rw [← h, ← h']
      ring
    show localUnitModPrimePow Q hQ k (a * b).1 (a * b).2 = localUnitModPrimePow Q hQ k a.1 a.2 * localUnitModPrimePow Q hQ k b.1 b.2
    rw [local_reduction_eq_div Q hQ k _ _ (x * x') (y * y') hxx hProductNotMemQ hab, local_reduction_eq_div Q hQ k _ _ x y hx hy h,
      local_reduction_eq_div Q hQ k _ _ x' y' hx' hy' h', div_mul_div_comm]
    congr 1 <;> apply Units.ext <;> simp [coe_primePowerResidueUnit]

private lemma ker_localUnitReduction (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) :
    (localUnitReduction Q hQ k).ker = (localCongruenceSubgroup M Q k).subgroupOf (localCongruenceSubgroup M Q 0) := by
  have := hQ.isPrime
  ext a
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  change localUnitModPrimePow Q hQ k a.1 a.2 = 1 ↔ _
  constructor
  · intro h1
    obtain ⟨⟨x, y⟩, hx, hy, h⟩ := exists_fraction_of_local_unit Q hQ a.1 a.2
    rw [local_reduction_eq_div Q hQ k _ _ x y hx hy h, div_eq_one] at h1
    have h2 := congrArg Units.val h1
    rw [coe_primePowerResidueUnit, coe_primePowerResidueUnit, Ideal.Quotient.eq] at h2
    exact (mem_localCongruence_iff (K := M) Q k a.1).mpr ⟨x, y, hx, hy, h, h2⟩
  · intro h1
    obtain ⟨x, y, hx, hy, h, hxy⟩ := (mem_localCongruence_iff (K := M) Q k a.1).mp h1
    rw [local_reduction_eq_div Q hQ k _ _ x y hx hy h, div_eq_one]
    apply Units.ext
    rw [coe_primePowerResidueUnit, coe_primePowerResidueUnit, Ideal.Quotient.eq]
    exact hxy

private lemma local_unit_relIndex_ne_zero (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) :
    (localCongruenceSubgroup M Q k).relIndex (localCongruenceSubgroup M Q 0) ≠ 0 := by
  have hbot : Q ≠ ⊥ := (Ideal.bot_lt_of_maximal Q (RingOfIntegers.not_isField M)).ne'
  have : Finite (𝓞 M ⧸ Q ^ k) := Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero k hbot)
  rw [Subgroup.relIndex, ← ker_localUnitReduction Q hQ k]
  exact Subgroup.FiniteIndex.index_ne_zero

theorem finiteIndex_primes_above_congruence (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ) :
    ((⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), localCongruenceSubgroup M Q k).subgroupOf
      (⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), localCongruenceSubgroup M Q 0)).FiniteIndex := by
  have := hp.isPrime
  have hfin : Finite {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} := by
    have hf := IsDedekindDomain.primesOver_finite p (𝓞 M)
    refine Finite.of_injective (β := p.primesOver (𝓞 M))
      (fun Q => ⟨Q.1, Q.2.1.isPrime, ⟨Q.2.2.symm⟩⟩) ?_
    · intro a b hab
      apply Subtype.ext
      have h := congrArg Subtype.val hab
      exact h
  constructor
  rw [← Subgroup.relIndex, iInf_subtype', iInf_subtype']
  refine Subgroup.relIndex_iInf_ne_zero (fun Q => ?_)
  exact mt (Subgroup.relIndex_eq_zero_of_le_right (iInf_le _ Q)) (local_unit_relIndex_ne_zero Q.1 Q.2.1 k)

end PrimesAbove

end CyclicFiltration

end NormIndex

end RayNormReciprocity

end Deduction2
