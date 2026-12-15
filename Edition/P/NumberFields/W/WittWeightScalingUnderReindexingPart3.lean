/- Reading edition
Shows that reindexing Witt coordinates scales both upper and lower weight bounds when the
new variable weights are a common nonnegative multiple of the originals.
-/

import P.NumberFields.W.WittFactorExtensionVanishingCriteriaPart3

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

private lemma index_weight_map_domain_eq_mul (p : ℕ) {ι ι' : Type} (n : ℕ) (f : ι → ι') (ω : ι → ℝ) (ω' : ι' → ℝ) (c : ℝ)
    (hω : ∀ l, ω' (f l) = c * ω l) (e : CoordIndex (fun _ : ι => n) → CoordIndex (fun _ : ι' => n))
    (he : ∀ v, (e v).1 = (f v.1.1, v.1.2)) (a : WittMultiIndex fun _ : ι => n) :
    indexWeight p ω' (a.mapDomain e) = c * indexWeight p ω a := by
  unfold indexWeight
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun _ => by simp)
    (fun _ _ _ => by simp [add_smul]), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun v _ => ?_
  simp only [coordWeight, he, hω, nsmul_eq_mul]
  ring

private lemma exists_support_map_domain_of_mem_rename {σ τ K : Type} [CommRing K] (e : σ → τ) (G : MvPolynomial σ K)
    {d : τ →₀ ℕ} (hd : d ∈ (rename e G).support) : ∃ a ∈ G.support, a.mapDomain e = d := by
  obtain ⟨a, ha, hG⟩ := coeff_rename_ne_zero e G d (mem_support_iff.1 hd)
  exact ⟨a, mem_support_iff.2 hG, ha⟩

theorem reindex_weight_bounds : WeightReindexingBounds := by
  intro p _ K _ ι ι' n f ω ω' c γ hc hω
  constructor
  · rintro _ ⟨G, hG, rfl⟩
    refine (mem_restrictSupport_iff K).2 fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := exists_support_map_domain_of_mem_rename _ G hd
    have h : indexWeight p ω a ≤ γ := (mem_restrictSupport_iff K).1 hG ha
    refine (index_weight_map_domain_eq_mul p n f ω ω' c hω _ ?_ a).trans_le (mul_le_mul_of_nonneg_left h hc)
    exact fun _ => rfl
  · rintro _ ⟨G, hG, rfl⟩
    refine (mem_restrictSupport_iff K).2 fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := exists_support_map_domain_of_mem_rename _ G hd
    have h : γ ≤ indexWeight p ω a := (mem_restrictSupport_iff K).1 hG ha
    refine (mul_le_mul_of_nonneg_left h hc).trans_eq (index_weight_map_domain_eq_mul p n f ω ω' c hω _ ?_ a).symm
    exact fun _ => rfl

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
