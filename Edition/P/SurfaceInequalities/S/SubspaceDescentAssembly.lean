/- Reading edition
Derives a downstream statement from a single prior input by restricting to a constructed
subspace and transporting the given lattice and divisor data.
-/

import P.SurfaceInequalities.F.FlagFiltrationReductionChain
import P.SurfaceInequalities.V.VolumeAndDivisorBasicLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem approx_closure_exists : ApproxClosureReduction := by
  intro hIndep L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch hch A A' hAPrime
  have := hx.closed
  let Q' : Submodule K (W ⧸ A) := A'.map A.mkQ
  let b := Module.finBasis K Q'
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (b.equivFun.toLinearMap)
  let π : W →ₗ[K] (Fin (finrank K Q') → K) := g ∘ₗ A.mkQ
  have hπ : ∀ v (hWitness : v ∈ A'), π v = b.equivFun ⟨A.mkQ v, Submodule.mem_map_of_mem hWitness⟩ := fun v hWitness => by
    have := LinearMap.congr_fun hg ⟨A.mkQ v, Submodule.mem_map_of_mem hWitness⟩
    simpa [π] using this
  have hInfKerEq : A' ⊓ LinearMap.ker π = A := by
    apply le_antisymm
    · intro v hWitness
      have h0 := LinearMap.mem_ker.mp hWitness.2
      rw [hπ v hWitness.1] at h0
      have h1 : (⟨A.mkQ v, Submodule.mem_map_of_mem hWitness.1⟩ : Q') = 0 :=
        b.equivFun.injective (by rw [h0, map_zero])
      have h2 := congrArg Subtype.val h1
      simpa [Submodule.Quotient.mk_eq_zero] using h2
    · intro v hWitness
      refine ⟨hAPrime hWitness, LinearMap.mem_ker.mpr ?_⟩
      simp [π, (Submodule.Quotient.mk_eq_zero A).mpr hWitness]
  have hsurj : ∀ y, ∃ v ∈ A', π v = y := fun y => by
    obtain ⟨v, hWitness, hv'⟩ := Submodule.mem_map.mp (b.equivFun.symm y).2
    refine ⟨v, hWitness, ?_⟩
    rw [hπ v hWitness]
    have : (⟨A.mkQ v, Submodule.mem_map_of_mem hWitness⟩ : Q') = b.equivFun.symm y := Subtype.ext hv'
    rw [this, LinearEquiv.apply_symm_apply]
  have htop : A'.map π = ⊤ := eq_top_iff.mpr fun y _ => by
    obtain ⟨v, hWitness, rfl⟩ := hsurj y
    exact Submodule.mem_map_of_mem hWitness
  let j : Submodule K (Fin (finrank K Q') → K) → Submodule K W := fun C => A' ⊓ C.comap π
  have hMapJ : ∀ C, (j C).map π = C := fun C => by
    apply le_antisymm
    · rintro _ ⟨v, hWitness, rfl⟩
      exact hWitness.2
    · intro y hy
      obtain ⟨v, hWitness, rfl⟩ := hsurj y
      exact Submodule.mem_map_of_mem ⟨hWitness, hy⟩
  have hInfKerLeJ : ∀ C, A' ⊓ LinearMap.ker π ≤ j C := fun C v hWitness =>
    ⟨hWitness.1, show π v ∈ C by rw [LinearMap.mem_ker.mp hWitness.2]; exact C.zero_mem⟩
  have hALeJ : ∀ C, A ≤ j C := fun C v hWitness => hInfKerLeJ C (hInfKerEq.symm ▸ hWitness)
  have hJSupSpan : ∀ C, ∀ w ∈ A', j (C ⊔ K ∙ π w) = j C ⊔ K ∙ w := fun C w hw => by
    apply le_antisymm
    · intro v hWitness
      have hv' : π v ∈ C ⊔ K ∙ π w := hWitness.2
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hv'
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
      refine Submodule.mem_sup.mpr ⟨v - a • w, ⟨A'.sub_mem hWitness.1 (A'.smul_mem a hw), ?_⟩, a • w,
        Submodule.mem_span_singleton.mpr ⟨a, rfl⟩, by abel⟩
      show π (v - a • w) ∈ C
      rw [map_sub, map_smul, ← hyz]
      simpa using hy
    · refine sup_le (inf_le_inf_left _ (Submodule.comap_mono le_sup_left)) ?_
      rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨hw, (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _) : π w ∈ C ⊔ K ∙ π w)⟩
  have hFinrankJ : ∀ C, finrank K (j C) = finrank K A + finrank K C := fun C => by
    have h1 := LinearMap.finrank_range_add_finrank_ker (π.domRestrict (j C))
    rw [LinearMap.range_domRestrict, hMapJ] at h1
    have h3 : j C ⊓ LinearMap.ker π = A := by
      apply le_antisymm
      · intro v hWitness
        rw [← hInfKerEq]
        exact ⟨hWitness.1.1, hWitness.2⟩
      · intro v hWitness
        exact ⟨hALeJ C hWitness, (hInfKerEq.symm ▸ hWitness : v ∈ A' ⊓ LinearMap.ker π).2⟩
    have h2 : finrank K (LinearMap.ker (π.domRestrict (j C))) = finrank K A := by
      rw [LinearMap.ker_domRestrict]
      have e := (Submodule.equivMapOfInjective (j C).subtype Subtype.val_injective
        ((LinearMap.ker π).comap (j C).subtype)).finrank_eq
      rw [Submodule.map_comap_subtype, h3] at e
      exact e
    omega
  have hj0 : j ⊥ = A := by
    simp only [j, Submodule.comap_bot]
    exact hInfKerEq
  obtain ⟨G', E, hG', hESpec⟩ := hIndep L Ω K t x ht hx W (Fin (finrank K Q') → K) G A' π
  refine ⟨finrank K Q', G', D + E, j, ⟨by rw [hG' hch.span, htop], ⟨by rw [hj0, sub_self], by rw [hj0, sub_self]⟩,
    fun C w' M' hst => ?_⟩, by simp [j], fun C => ⟨hALeJ C, inf_le_left, hFinrankJ C⟩⟩
  obtain ⟨w, hw, rfl⟩ := hsurj w'
  have h := (hESpec (j C) w hw (M' - E) (hInfKerLeJ C) inf_le_left).mpr (by rw [hMapJ, sub_add_cancel]; exact hst)
  have h' := hch.step _ _ _ h
  rw [hJSupSpan C w hw]
  have e1 : c (j C ⊔ K ∙ w) - c A - (c (j C) - c A) = c (j C ⊔ K ∙ w) - c (j C) := by abel
  have e2 : M' - (D + E) = M' - E - D := by abel
  rw [e1, e2]
  exact ⟨h'.1, by linarith [h'.2]⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
