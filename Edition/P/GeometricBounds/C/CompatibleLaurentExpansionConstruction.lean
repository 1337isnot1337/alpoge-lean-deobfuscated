/- Reading edition
Combines local parameter data with Laurent monomial cancellation and coefficient mapping
identities to establish the compatible expansion statement for Frobenius reduction.
-/

import P.GeometricBounds.L.LaurentExpansionOverSubrings
import P.GeometricBounds.A.AbsoluteValueExtensionFromDedekind
import P.GeometricBounds.R.RegularityAwayFromPlaceUnderReduction

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Field
open Genus2 Genus2.LaurentFiltrations
open HahnSeries (single)

theorem single_neg_one_pow_mul_cancel {R : Type} [CommRing R] (d : ℕ) (y : R⸨X⸩) :
    single (-1 : ℤ) (1 : R) ^ d * (single (1 : ℤ) (1 : R) ^ d * y) = y := by
  rw [← mul_assoc, ← mul_pow, HahnSeries.single_mul_single, neg_add_cancel, one_mul, HahnSeries.single_zero_one,
    one_pow, one_mul]

theorem mapLaurent_single {R S : Type} [CommRing R] [CommRing S] (τ : R →+* S) (n : ℤ) (a : R) :
    seriesMapHom2 τ (single n a) = single n (τ a) := HahnSeries.map_single τ.toAddMonoidHom.toZeroHom

theorem compatible_expansions_of_parameters : ParameterGivesExpansion := by
  intro c cl pl hHelper on pa F K _ _ _ _ g D j hj
  obtain ⟨s, u, hsMem, huMem, hs1, -, hu1, hR⟩ := pa F K g D j hj
  have hJsCoeffZero : ∀ n < 1, (j s).coeff n = 0 := fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (hs1 ▸ hn)
  have hμ : (j s).coeff 1 ≠ 0 := hs1 ▸ HahnSeries.coeff_order_eq_zero.not.2 fun h => by simp [h] at hs1
  obtain ⟨Ψ, ⟨hΨ, hPsiSpec⟩, -⟩ := c.order_zero_constant_coeff.hBaseInput8 F (Units.mk0 _ hμ) (j s) rfl hJsCoeffZero
  have hΦ := (((c.order_zero_constant_coeff.base2 F).2 _).2 Ψ hΨ).1
  have hΦs : Ψ.symm (j s) = single 1 1 := by rw [← hPsiSpec, Ψ.symm_apply_apply]
  generalize Ψ.symm = Φ at hΦ hΦs
  have hconst : ∀ a : F, Φ (j (algebraMap F K a)) = single 0 a := fun a => by
    rw [j.commutes, Φ.commutes, algebraMap_eq_single_zero]
  have hPhiCoeffZero : ∀ f ∈ D.ring D.φ.1, (Φ (j f)).coeff 0 = (j f).coeff 0 := fun f hf => coeff_zero_eq_of_leading_scaled hΦ (hR f hf).1
  have hunit : IsUnit (⟨_, (hR u huMem).2.1⟩ : D.O) := (D.is_unit_iff_valuation_eq_one5 _).2 hu1
  obtain ⟨e, he⟩ := hunit.exists_left_inv
  obtain ⟨E, hE⟩ := exists_series_lift_of_division ((Φ : F⸨X⸩ →+* F⸨X⸩).comp (j : K →+* F⸨X⸩)) D.O (D.ring D.φ.1) hΦs huMem
    ⟨e, e.2, (congrArg (e.1 * ·) (hPhiCoeffZero u huMem)).trans (congrArg Subtype.val he)⟩
    (fun f hf => ⟨(order_eq_of_leading_scaled hΦ _).symm ▸ (hR f hf).1, (hPhiCoeffZero f hf).symm ▸ (hR f hf).2.1⟩)
    (fun a ha => ⟨_, (D.mem_ring_generator_and_constants _).2 ⟨a, ha⟩, hconst a⟩)
    (fun f hf h => (hR f hf).2.2 ((hPhiCoeffZero f hf).symm.trans h))
  replace hE : ∀ f, seriesMapHom2 D.O.subtype (E f) = Φ (j f) := hE
  have hECoeffEq : ∀ f n, ((E f).coeff n : F) = (Φ (j f)).coeff n := fun f n => congrArg (·.coeff n) (hE f)
  have hinj : Function.Injective (seriesMapHom2 D.O.subtype) := fun y z h =>
    HahnSeries.ext (funext fun n => Subtype.ext (congrArg (·.coeff n) h))
  have hESEqSingle : E ⟨s, hsMem⟩ = single 1 1 := hinj (by rw [hE, mapLaurent_single]; exact hΦs)
  have hEOnOEqSingle : ∀ a : D.O, E ⟨_, (D.mem_ring_generator_and_constants _).2 a⟩ = single 0 a := fun a =>
    hinj (by rw [hE, mapLaurent_single]; exact hconst a)
  have hOrderNonneg : ∀ f, 0 ≤ (seriesMapHom2 D.τ (E f)).order := fun f => by
    by_contra h
    have h0 : (E f).coeff (seriesMapHom2 D.τ (E f)).order = 0 := Subtype.ext <| (hECoeffEq f _).trans <|
      HahnSeries.coeff_eq_zero_of_lt_order ((not_le.1 h).trans_le ((order_eq_of_leading_scaled hΦ _).symm ▸ (hR f f.2).1))
    have h1 : (seriesMapHom2 D.τ (E f)).coeff (seriesMapHom2 D.τ (E f)).order = 0 := (congrArg D.τ h0).trans (map_zero _)
    simp [HahnSeries.coeff_order_eq_zero.1 h1] at h
  have hs' : seriesMapHom2 D.τ (E ⟨s, hsMem⟩) = single 1 1 := by rw [hESEqSingle, mapLaurent_single, map_one]
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible D.O
  obtain ⟨hD, hDSpec⟩ := D.reduction_range_dedekind cl hHelper on
  obtain ⟨j₀, hjZero⟩ := exists_ring_hom_extending_of_dedekind D.reduce2 hDSpec ((seriesMapHom2 D.τ).comp E) (fun f hf => by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 (D.ker_reduction_eq_span_uniformizer hHelper hπ ▸ RingHom.mem_ker.2 hf)
      have hτ : D.τ π = 0 := not_not.1 fun h => hπ.not_isUnit ((map_ne_zero_iff_isUnit D.tau_surjective π).1 h)
      rw [RingHom.comp_apply, map_mul, map_mul, hEOnOEqSingle, mapLaurent_single, hτ, map_zero, zero_mul])
    ⟨s, hsMem⟩ (by rw [RingHom.comp_apply, hs']; simp) fun r h => by
      rw [RingHom.comp_apply, RingHom.comp_apply, hs'] at h
      have h1 := congrArg HahnSeries.order h
      rw [HahnSeries.order_mul (left_ne_zero_of_mul_eq_one h) (right_ne_zero_of_mul_eq_one h),
        HahnSeries.order_single one_ne_zero, HahnSeries.order_one] at h1
      linarith [hOrderNonneg r]
  replace hjZero : ∀ f, j₀ (D.reduce2 f) = seriesMapHom2 D.τ (E f) := hjZero
  let j' : D.L →ₐ[D.κ] D.κ⸨X⸩ := ⟨j₀, fun a => by
    obtain ⟨a, rfl⟩ := D.tau_surjective a
    rw [algebraMap_eq_single_zero, ← mapLaurent_single, ← hEOnOEqSingle, ← hjZero, D.algebraMap_tau_eq_reduce_const]
    rfl⟩
  have hj' : ∀ f, j' (D.reduce2 f) = seriesMapHom2 D.τ (E f) := hjZero
  have hs'' : (j' (D.reduce2 ⟨s, hsMem⟩)).order = 1 := by rw [hj', hs', HahnSeries.order_single one_ne_zero]
  refine ⟨_, Φ, D.τ, j', hΦ, D.tau_surjective, ⟨_, hs''⟩, fun f hf => ⟨?_, ?_⟩⟩
  · refine D.regularOff_reduce_of_local_parameters cl pl hHelper on j hj j' ⟨s, hsMem⟩ ⟨u, huMem⟩
      (fun f => hj' f ▸ ⟨hOrderNonneg f, (E f).coeff 0, ((hECoeffEq f 0).trans (hPhiCoeffZero f f.2)).symm, rfl⟩) (hs'' ▸ one_pos) ?_
      (fun f hf => (hR f hf).2.2) f hf
    have h0 : (E ⟨u, huMem⟩).coeff 0 = ⟨_, (hR u huMem).2.1⟩ := Subtype.ext ((hECoeffEq _ 0).trans (hPhiCoeffZero u huMem))
    rw [hj']
    exact (map_ne_zero_iff_isUnit D.tau_surjective _).2 (h0 ▸ hunit)
  · obtain ⟨d, hd⟩ := D.exists_pow_mul_mem_ring pl hHelper j hj.1 (Or.inl rfl) hsMem (fun _ => hJsCoeffZero 0 one_pos) f.2 hf
    have hPowMulRhoEq : D.reduce2 ⟨_, hd⟩ = D.reduce2 ⟨s, hsMem⟩ ^ d * D.ρ f := by
      rw [FrobeniusPointReduction.reduce2, RingHom.comp_apply, RingHom.comp_apply, ← map_pow, ← map_mul]
      rfl
    refine ⟨single (-1) 1 ^ d * E ⟨_, hd⟩, ?_, ?_⟩
    · rw [← series_map_hom_apply, map_mul, map_pow, mapLaurent_single, map_one, hE, map_mul, map_mul, map_pow, map_pow, hΦs,
        single_neg_one_pow_mul_cancel]
    · rw [← series_map_hom_apply, map_mul, map_pow, mapLaurent_single, map_one, ← hj', hPowMulRhoEq, map_mul, map_pow, hj', hs',
        single_neg_one_pow_mul_cancel]

end ArithmeticCore.MilnorWood2.Field
