/- Reading edition
Constructs the normalization of a Laurent series subalgebra, proves integral closedness
and preservation of finite gap count, and characterizes when normalization leaves the
algebra unchanged.
-/

import P.GeometricBounds.L.LaurentPoleOrderToolkit

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

variable {A B : Subalgebra ℂ ℂ⸨X⸩} {γ : ℕ}

private theorem isIntegrallyClosed_iff_subalgebra {R K : Type} [CommRing R] [Field K] [Algebra R K] {S : Subalgebra R K} :
    IsIntegrallyClosed S ↔ ∀ y : K, IsIntegral S y → (∃ a ∈ S, a ≠ 0 ∧ a * y ∈ S) → y ∈ S := by
  let j : FractionRing S →ₐ[S] K := IsFractionRing.liftAlgHom (g := Algebra.ofId S K) Subtype.val_injective
  have hj : Function.Injective j := j.toRingHom.injective
  rw [isIntegrallyClosed_iff (FractionRing S)]
  refine ⟨fun H y hy ⟨a, ha, ha0, hay⟩ => ?_, fun H z hz => ?_⟩
  · have e : j (algebraMap S _ ⟨_, hay⟩ / algebraMap S _ ⟨a, ha⟩) = y := by
      rw [map_div₀, j.commutes, j.commutes]
      exact mul_div_cancel_left₀ y ha0
    obtain ⟨c, hc⟩ := H ((isIntegral_algHom_iff j hj).1 (e ▸ hy))
    rw [← e, ← hc, j.commutes]
    exact c.2
  · obtain ⟨b, a, ha, rfl⟩ := IsFractionRing.div_surjective (A := S) z
    have ha0 : a.1 ≠ 0 := fun e => nonZeroDivisors.ne_zero ha (Subtype.ext e)
    refine ⟨⟨_, H _ (hz.map j) ⟨a, a.2, ha0, ?_⟩⟩, hj (j.commutes _)⟩
    rw [map_div₀, j.commutes, j.commutes]
    exact (mul_div_cancel₀ b.1 ha0).symm ▸ b.2

theorem exists_integralClosure (A : Subalgebra ℂ ℂ⸨X⸩) : ∃ B, IsNormalization A B := by
  refine ⟨{ carrier := {y | IsIntegral A y ∧ ∃ a ∈ A, a ≠ 0 ∧ a * y ∈ A}
            mul_mem' := ?_, add_mem' := ?_, algebraMap_mem' := fun c => ?_ }, fun _ => Iff.rfl⟩
  · rintro y z ⟨hy, a, ha, ha0, hay⟩ ⟨hz, b, hb, hBNe13, hbz⟩
    exact ⟨hy.mul hz, a * b, A.mul_mem ha hb, mul_ne_zero ha0 hBNe13, mul_mul_mul_comm a y b z ▸ A.mul_mem hay hbz⟩
  · rintro y z ⟨hy, a, ha, ha0, hay⟩ ⟨hz, b, hb, hBNe13, hbz⟩
    refine ⟨hy.add hz, a * b, A.mul_mem ha hb, mul_ne_zero ha0 hBNe13, ?_⟩
    rw [show a * b * (y + z) = b * (a * y) + a * (b * z) by ring]
    exact A.add_mem (A.mul_mem hb hay) (A.mul_mem ha hbz)
  · exact ⟨isIntegral_algebraMap (R := A) (x := ⟨_, A.algebraMap_mem c⟩), 1, A.one_mem, one_ne_zero,
      A.mul_mem A.one_mem (A.algebraMap_mem c)⟩

theorem IsNormalization.le (h : IsNormalization A B) : A ≤ B := by
  intro y hy
  exact (h y).2 ⟨isIntegral_algebraMap (R := A) (x := ⟨y, hy⟩), 1, A.one_mem, one_ne_zero, A.mul_mem A.one_mem hy⟩

theorem IsNormalization.exists_genus_gap_algebra (h : IsNormalization A B) (hA : HasGapCount A γ) : ∃ γ', HasGapCount B γ' := by
  have hfin : {j : ℕ | ∀ y ∈ B, y.order ≠ -j}.Finite :=
    (finite_of_encard_eq_coe hA.2).subset fun j hj y hy => hj y (h.le hy)
  obtain ⟨γ', hγ'⟩ := hfin.exists_encard_eq_coe
  refine ⟨γ', fun y hy => ?_, hγ'⟩
  obtain ⟨hi, a, ha, ha0, hay⟩ := (h y).1 hy
  obtain ⟨r, hr, hn⟩ := hi.isAlmostIntegral_of_exists_smul_mem_range
    ⟨⟨a, ha⟩, mem_nonZeroDivisors_of_ne_zero fun e => ha0 (congrArg Subtype.val e), ⟨_, hay⟩, rfl⟩
  have hr0 : r.1 ≠ 0 := fun e => nonZeroDivisors.ne_zero hr (Subtype.ext e)
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  by_contra hpos
  obtain ⟨z, hz⟩ := hn (r.1.order.natAbs + 1)
  have hle := hA.1 z.1 z.2
  rw [show z.1 = r.1 * y ^ (r.1.order.natAbs + 1) from hz, HahnSeries.order_mul hr0 (pow_ne_zero _ hy0),
    HahnSeries.order_pow, nsmul_eq_mul] at hle
  have : ((r.1.order.natAbs + 1 : ℕ) : ℤ) * 1 ≤ ((r.1.order.natAbs + 1 : ℕ) : ℤ) * y.order :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  omega

theorem IsNormalization.isIntegrallyClosed2 (h : IsNormalization A B) : IsIntegrallyClosed B := by
  refine isIntegrallyClosed_iff_subalgebra.2 fun y hy ⟨b, hb, hBNe13, hby⟩ => (h y).2 ⟨?_, ?_⟩
  · let _ := (Subalgebra.inclusion h.le).toAlgebra
    have : IsScalarTower A B ℂ⸨X⸩ := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Algebra.IsIntegral A B := ⟨fun z =>
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom A B ℂ⸨X⸩) Subtype.val_injective).1 ((h z).1 z.2).1⟩
    exact isIntegral_trans y hy
  · obtain ⟨-, a, ha, ha0, hab⟩ := (h _).1 hb
    obtain ⟨-, a', ha', haNeZero, hab'⟩ := (h _).1 hby
    refine ⟨a' * (a * b), A.mul_mem ha' hab, mul_ne_zero haNeZero (mul_ne_zero ha0 hBNe13), ?_⟩
    rw [show a' * (a * b) * y = a * (a' * (b * y)) by ring]
    exact A.mul_mem ha hab'

theorem IsNormalization.integrally_closed_iff_eq_self (h : IsNormalization A B) : IsIntegrallyClosed A ↔ B = A := by
  refine ⟨fun hA => le_antisymm (fun y hy => ?_) h.le, fun e => e ▸ h.isIntegrallyClosed2⟩
  exact isIntegrallyClosed_iff_subalgebra.1 hA y ((h y).1 hy).1 ((h y).1 hy).2

end ArithmeticCore.MilnorWood2.LaurentBasics
