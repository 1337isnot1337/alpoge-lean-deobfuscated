/- Reading edition
Shows that elements outside a maximal ideal are units modulo p^k and builds a homomorphism
from p-units to (𝓞 K ⧸ p^k)ˣ whose kernel lies in the level-k congruence subgroup.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.L.LocalCongruenceAndPositivity

namespace Deduction2.ZetaDivisibility.CoverStatement.LocalUnitReduction

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private lemma isUnit_quotient_mk_of_not_mem (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ) (x : 𝓞 K)
    (hx : x ∉ p) : IsUnit (Ideal.Quotient.mk (p ^ k) x) := by
  have := hp
  obtain ⟨y, i, hi, h⟩ := Ideal.IsMaximal.exists_inv_pow p hx k
  refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk (p ^ k) y) ?_
  have hMkZero : Ideal.Quotient.mk (p ^ k) i = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hi
  have h1 : Ideal.Quotient.mk (p ^ k) (y * x + i) = 1 := by rw [h, map_one]
  rw [map_add, hMkZero, add_zero, map_mul] at h1
  rw [mul_comm]
  exact h1

theorem exists_units_quotient_hom_ker_le (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ) :
    ∃ f : RayNormReciprocity.NormIndex.localCongruenceSubgroup K p 0 →* (𝓞 K ⧸ p ^ k)ˣ,
      f.ker ≤ (RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k).subgroupOf (RayNormReciprocity.NormIndex.localCongruenceSubgroup K p 0) := by
  have : p.IsPrime := hp.isPrime
  have hrep : ∀ u : RayNormReciprocity.NormIndex.localCongruenceSubgroup K p 0, ∃ x y : 𝓞 K, x ∉ p ∧ y ∉ p ∧
      ((u : Kˣ) : K) * (y : K) = (x : K) := fun u => by
    obtain ⟨x, y, hx, hy, he, -⟩ := (RayNormReciprocity.NormIndex.mem_localCongruence_iff p 0 (u : Kˣ)).1 u.2
    exact ⟨x, y, hx, hy, he⟩
  choose X Y hX hY hE using hrep
  set g : ∀ x : 𝓞 K, x ∉ p → (𝓞 K ⧸ p ^ k)ˣ := fun x hx => (isUnit_quotient_mk_of_not_mem p hp k x hx).unit
    with hgDef
  have hg : ∀ x (hx : x ∉ p), ((g x hx : (𝓞 K ⧸ p ^ k)ˣ) : 𝓞 K ⧸ p ^ k) =
      Ideal.Quotient.mk (p ^ k) x := fun x hx => IsUnit.unit_spec _
  have hMulNotMem : ∀ x y (hx : x ∉ p) (hy : y ∉ p) (hxy : x * y ∉ p),
      g (x * y) hxy = g x hx * g y hy := by
    intro x y hx hy hxy
    ext
    rw [Units.val_mul, hg x hx, hg y hy, hg _ hxy, map_mul]
  have key : ∀ (u : RayNormReciprocity.NormIndex.localCongruenceSubgroup K p 0) (x y : 𝓞 K) (hx : x ∉ p) (hy : y ∉ p),
      ((u : Kˣ) : K) * (y : K) = (x : K) → g (X u) (hX u) / g (Y u) (hY u) = g x hx / g y hy := by
    intro u x y hx hy he
    rw [div_eq_div_iff_mul_eq_mul]
    ext
    rw [Units.val_mul, Units.val_mul, hg _ (hX u), hg _ hy, hg _ hx, hg _ (hY u), ← map_mul,
      ← map_mul]
    congr 1
    apply RingOfIntegers.ext
    push_cast
    linear_combination (-(y : K)) * hE u + ((Y u : 𝓞 K) : K) * he
  refine ⟨MonoidHom.mk' (fun u => g (X u) (hX u) / g (Y u) (hY u)) ?_, ?_⟩
  · intro u v
    show g (X (u * v)) (hX (u * v)) / g (Y (u * v)) (hY (u * v)) =
      g (X u) (hX u) / g (Y u) (hY u) * (g (X v) (hX v) / g (Y v) (hY v))
    have hxm : X u * X v ∉ p := fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim (hX u) (hX v)
    have hProdNotMem : Y u * Y v ∉ p := fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim (hY u) (hY v)
    rw [key (u * v) (X u * X v) (Y u * Y v) hxm hProdNotMem, hMulNotMem _ _ (hX u) (hX v) hxm,
      hMulNotMem _ _ (hY u) (hY v) hProdNotMem, div_mul_div_comm]
    push_cast
    linear_combination ((X v : 𝓞 K) : K) * hE u + (((u : Kˣ) : K) * ((Y u : 𝓞 K) : K)) * hE v
  · intro u hu
    rw [MonoidHom.mem_ker] at hu
    change g (X u) (hX u) / g (Y u) (hY u) = 1 at hu
    rw [div_eq_one] at hu
    have hm : Ideal.Quotient.mk (p ^ k) (X u) = Ideal.Quotient.mk (p ^ k) (Y u) := by
      rw [← hg _ (hX u), ← hg _ (hY u), hu]
    rw [Subgroup.mem_subgroupOf, RayNormReciprocity.NormIndex.mem_localCongruence_iff]
    exact ⟨X u, Y u, hX u, hY u, hE u, Ideal.Quotient.eq.1 hm⟩

end

end Deduction2.ZetaDivisibility.CoverStatement.LocalUnitReduction
