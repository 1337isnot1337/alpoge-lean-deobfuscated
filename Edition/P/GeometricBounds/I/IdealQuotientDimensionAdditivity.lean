/- Reading edition
Proves that quotient dimensions add under multiplication of nonzero ideals and
consequently scale linearly with the exponent of an ideal power.
-/

import P.GeometricBounds.F.FunctionFieldReconstructionCriteria

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Field.PoleBoundedDimension

variable {k R : Type} [Field k] [CommRing R] [IsDedekindDomain R] [Algebra k R]

theorem finrank_quotient_mul_eq_add {I J : Ideal R} (hI : I ≠ ⊥) (hIndexJ : J ≠ ⊥) [FiniteDimensional k (R ⧸ J * I)] :
    finrank k (R ⧸ J * I) = finrank k (R ⧸ J) + finrank k (R ⧸ I) := by
  have hle : J * I ≤ J := Ideal.le_of_dvd ⟨I, rfl⟩
  obtain ⟨x, hx⟩ := IsDedekindDomain.exists_sup_span_eq hle (mul_ne_zero hIndexJ hI)
  have hxJ : Ideal.span {x} ≤ J := le_sup_right.trans hx.le
  obtain ⟨L, hL⟩ := Ideal.dvd_iff_le.2 hxJ
  have hc : IsCoprime I L := Ideal.isCoprime_iff_sup_eq.2 <| mul_left_cancel₀ hIndexJ <| by
    rw [Ideal.mul_sup, ← hL, hx, Ideal.mul_top]
  have key (r : R) : x * r ∈ J * I ↔ r ∈ I := by
    rw [← Ideal.dvd_span_singleton, ← Ideal.span_singleton_mul_span_singleton, hL, mul_assoc,
      mul_dvd_mul_iff_left hIndexJ, ← Ideal.dvd_span_singleton]
    exact ⟨hc.dvd_of_dvd_mul_left, fun h => h.mul_left _⟩
  let f := (Submodule.mapQ I (J * I) (LinearMap.mulLeft R x) fun r hr => (key r).2 hr).restrictScalars k
  let p := (Submodule.mapQ (J * I) J LinearMap.id hle).restrictScalars k
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 <| by
    rintro ⟨r⟩ hr
    exact (Submodule.Quotient.mk_eq_zero _).2 ((key r).1 ((Submodule.Quotient.mk_eq_zero _).1 hr))
  have hp : LinearMap.range p = ⊤ := LinearMap.range_eq_top.2 <| by
    rintro ⟨r⟩
    exact ⟨Submodule.Quotient.mk r, rfl⟩
  have hk : LinearMap.ker p = LinearMap.range f := by
    refine le_antisymm ?_ ?_
    · rintro ⟨r⟩ hr
      obtain ⟨a, ha, _, hb, rfl⟩ := Submodule.mem_sup.1 (hx.ge ((Submodule.Quotient.mk_eq_zero _).1 hr))
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hb
      exact ⟨Submodule.Quotient.mk c, (Submodule.Quotient.eq _).2 (by simpa using ha)⟩
    · rintro _ ⟨⟨c⟩, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).2 (J.mul_mem_right c (hxJ (Ideal.mem_span_singleton_self x)))
  rw [← p.finrank_range_add_finrank_ker, hp, hk, finrank_top, LinearMap.finrank_range_of_inj hf]

theorem finrank_quotient_pow_eq_mul (h : ∀ I : Ideal R, I ≠ ⊥ → FiniteDimensional k (R ⧸ I)) {I : Ideal R} (hI : I ≠ ⊥)
    (m : ℕ) : finrank k (R ⧸ I ^ m) = m * finrank k (R ⧸ I) := by
  induction m with
  | zero =>
    have : Subsingleton (R ⧸ I ^ 0) := Ideal.Quotient.subsingleton_iff.2 (by simp)
    rw [finrank_zero_of_subsingleton, zero_mul]
  | succ m ih =>
    have := h _ (mul_ne_zero (pow_ne_zero m hI) hI)
    rw [pow_succ, finrank_quotient_mul_eq_add hI (pow_ne_zero m hI), ih, add_mul, one_mul]

end ArithmeticCore.MilnorWood2.Field.PoleBoundedDimension
