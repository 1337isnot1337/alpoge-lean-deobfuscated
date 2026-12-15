/- Reading edition
Combines integer parameter choices giving separable discriminants with a ring element
detecting separability under every specialization, concluding that generic plane
presentations of smooth models have the growth property.
-/

import P.GeometricBounds.S.ShiftedPlanePresentationsAndSeparability
import P.GeometricBounds.C.ComplexSpecializationAndSeparability

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

theorem exists_int_params_separable (cl : StandardFiltrationSpan) (genusGap : GenusGapProperties) (pf : FamilyPresentationRegular) (nm : MatchedIffNormal) (sf : MildFiberParameterExists)
    {g k d : ℕ} {C : SaturatedFiltration ℂ g} (hC : C.IsStandard) (hn : IsIntegrallyClosed C.ring) (hg : 2 * g + 6 ≤ k)
    (hd : d + 1 = 2 * g + k) : ∃ a : Fin k → ℤ, ∀ (a' : Fin (k + 1) → ℂ) (u : WeightedPlaneAndMonicCoefficients k d),
      IsShiftedPlanePresentation C (fun j => (a j : ℂ)) a' u → (monicPolyOfCoeffs u.2).Separable := by
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  obtain ⟨φ, hφ, hβ⟩ := sf g k C hC hn hg
  obtain ⟨a, ha⟩ := ((cl g ℂ C hC).2.2.2.1 k hg' φ.1).1 ⟨φ.2, hφ⟩
  obtain ⟨f, hf, -⟩ := cl.exists_shift_weighted_dist_le hC (hg'.trans k.le_succ) 0
  obtain ⟨w, -, -, -, hw⟩ := pf g k d Unit ⊤ C.order_nonpos_and_gap_encard_eq (fun _ => C) (fun _ => a) (fun _ => 0) hk hg' hd
    (fun _ => ⟨hC, rfl⟩) (fun _ _ => Algebra.mem_top) (fun _ => Algebra.mem_top) fun _ => Algebra.mem_top
  have hNmBound := (nm C.ring g k d φ f (w ()) (genusGap.1 g C hC) hk ((hw () φ f ha hf _).2 rfl)).2.2 hn hβ
  obtain ⟨Q, hQ⟩ := exists_separable_iff_eval_ne_zero cl pf hC hk hg' hd
  have hQa := (hQ a 0 (w ()) fun φ f hφ hf => (hw () φ f hφ hf _).2 rfl).1 hNmBound.2
  obtain ⟨b, hb⟩ := exists_integer_eval_ne_zero (Q := Q) fun h => hQa (by rw [h, map_zero])
  exact ⟨b, fun a' u hu => (hQ _ a' u hu).2 hb⟩

theorem exists_separability_witness (cl : StandardFiltrationSpan) (hExistsBound7 : UniformPlanePresentation) {g k d : ℕ} {R : Type} [CommRing R]
    {C : SaturatedFiltration R g} (hC : C.IsStandard) (hk : 0 < k) (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k)
    (a : Fin k → ℤ) : ∃ h : R, ∀ (ρ : R →+* ℂ) (φ f : (C.map ρ).ring), φ.1 = shift (C.map ρ) k (fun j => a j) →
      f.1 = shift (C.map ρ) (k + 1) 0 → ∃ u : WeightedPlaneAndMonicCoefficients k d, IsPlaneModel2 φ f u ∧ ((monicPolyOfCoeffs u.2).Separable ↔ ρ h ≠ 0) := by
  obtain ⟨c, hc, H⟩ := hExistsBound7 g k d hk hd
  obtain ⟨φ, hφ, hφ'⟩ := cl.exists_shift_weighted_dist_le hC hg fun j => (a j : R)
  obtain ⟨f, hf, hf'⟩ := cl.exists_shift_weighted_dist_le hC (hg.trans k.le_succ) 0
  obtain ⟨e, D, hD⟩ := H R C φ.1 f.1 hC φ.2 f.2 hφ' hf'
  obtain ⟨h, hh⟩ := exists_separability_detector D d
  refine ⟨h, fun ρ φ' f' h₁ h₂ => ?_⟩
  obtain ⟨u, hu, -, hu'⟩ := hD ρ φ' f' (by simp only [h₁, hφ, ← shift_mul, map_intCast])
    (by rw [h₂, hf, shift_zero2, shift_zero2]; rfl)
  exact ⟨u, hu, hh ρ c _ (Int.cast_ne_zero.2 hc) (monicPolynomial_monic _) (natDegree_monicPolynomial _) hu'⟩

theorem integral_shift_step_holds : IntegralShiftStep := by
  intro cl genusGap dl hExistsBound7 pf nm sf g k d R _ _ _ _ C hC hS hg hd
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  have hV : ∀ ρ : R →+* ℂ, (C.map ρ).IsStandard := fun ρ => ((cl g R C hC).2.2.2.2 ℂ ρ).1
  obtain ⟨ι, hι⟩ := exists_embedding_into_complex R
  obtain ⟨a, ha⟩ := exists_int_params_separable cl genusGap pf nm sf (hV ι) (hS ℂ ι hι) hg hd
  obtain ⟨h, hh⟩ := exists_separability_witness cl hExistsBound7 hC hk hg' hd a
  refine ⟨a, h, ?_, fun ρ φ f u hρ hφ hu => ?_⟩
  · obtain ⟨φ, hφ, -⟩ := cl.exists_shift_weighted_dist_le (hV ι) hg' fun j => (a j : ℂ)
    obtain ⟨f, hf, -⟩ := cl.exists_shift_weighted_dist_le (hV ι) (hg'.trans k.le_succ) 0
    obtain ⟨u, hu, hs⟩ := hh ι φ f hφ hf
    have hSValue := hs.1 (ha 0 u fun φ' f' h₁ h₂ => by
      rwa [Subtype.ext (h₁.trans hφ.symm), Subtype.ext (h₂.trans hf.symm)])
    exact fun h0 => hSValue (by rw [h0, map_zero])
  · obtain ⟨f', hf', -⟩ := cl.exists_shift_weighted_dist_le (hV ρ) (hg'.trans k.le_succ) 0
    obtain ⟨v, hVMem, hs⟩ := hh ρ φ f' hφ hf'
    have hA := genusGap.1 g _ (hV ρ)
    have huv : monicPolyOfCoeffs u.2 = monicPolyOfCoeffs v.2 := (dl _ g k φ f hA hk hu.1 hu.2.1).1.unique
      ⟨monicPolynomial_monic _, hu.2.2.2⟩ ⟨monicPolynomial_monic _, hVMem.2.2.2⟩
    exact (nm _ g k d φ f u hA hk hu).2.1 (huv ▸ hs.2 hρ)

end ArithmeticCore.MilnorWood2.LaurentBasics
