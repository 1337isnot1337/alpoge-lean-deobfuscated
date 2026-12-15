/- Reading edition
Computes coset probabilities and subgroup index products to prove conditional independence
of two homomorphic images when the conditioning kernel equals the join of their kernels.
-/

module
public import P.AdditionalResults.S.SevenModuleAggregateImport

@[expose] public section
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.ModularIndependence
open PrimeCoordinates
variable {A Γ Δ Θ : Type} [AddCommGroup A] [Fintype A] [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ]
  {T : SampleDomain → A}

theorem coset_probability_eq_inv_index (hT : Uniform2 T) (K : AddSubgroup A) (x : A) : prob (fun ω => T ω - x ∈ K) = 1 / K.index := by
  classical
  have : Fintype (A ⧸ K) := Fintype.ofFinite _
  have hQuotientComp := hT.comp (uniform_fibers_surjective_add_hom (QuotientAddGroup.mk' K) (QuotientAddGroup.mk'_surjective K))
  rw [AddSubgroup.index, Nat.card_eq_fintype_card, ← hQuotientComp.2 (QuotientAddGroup.mk' K x)]
  exact Locality.prob_congr fun ω => QuotientAddGroup.eq_iff_sub_mem.symm

omit [Fintype A] in
theorem index_inf_mul_index_sup (K K' : AddSubgroup A) : (K ⊓ K').index * (K ⊔ K').index = K.index * K'.index := by
  rw [← AddSubgroup.relIndex_mul_index (inf_le_right : K ⊓ K' ≤ K'),
    ← AddSubgroup.relIndex_mul_index (le_sup_left : K ≤ K ⊔ K'), AddSubgroup.inf_relIndex_right,
    AddSubgroup.relIndex_sup_left, mul_right_comm]

theorem condIndep_of_ker_eq_sup (hT : Uniform2 T) (f : A →+ Γ) (f' : A →+ Δ) (e : A →+ Θ) (hKernelEq : e.ker = f.ker ⊔ f'.ker) :
    condIndep (f ∘ T) (f' ∘ T) (e ∘ T) := by
  refine ⟨hT.1.comp f, hT.1.comp f', hT.1.comp e, fun c z t => ?_⟩
  have hEEqOfFEq : ∀ {x y}, f x = f y → e x = e y := fun h =>
    e.sub_mem_ker_iff.1 (hKernelEq ▸ AddSubgroup.mem_sup_left (f.sub_mem_ker_iff.2 h))
  have hEEqOfFPrimeEq : ∀ {x y}, f' x = f' y → e x = e y := fun h =>
    e.sub_mem_ker_iff.1 (hKernelEq ▸ AddSubgroup.mem_sup_right (f'.sub_mem_ker_iff.2 h))
  simp only [Function.comp_apply]
  by_cases hx : ∃ x, f x = c ∧ f' x = z ∧ e x = t
  ·
    obtain ⟨x, rfl, rfl, rfl⟩ := hx
    have h₁ : prob (fun ω => f (T ω) = f x ∧ f' (T ω) = f' x ∧ e (T ω) = e x) = 1 / (f.ker ⊓ f'.ker).index := by
      rw [← coset_probability_eq_inv_index hT _ x]
      refine Locality.prob_congr fun ω => ?_
      rw [AddSubgroup.mem_inf, f.sub_mem_ker_iff, f'.sub_mem_ker_iff]
      exact and_congr_right fun h => and_iff_left (hEEqOfFEq h)
    have h₂ : prob (fun ω => e (T ω) = e x) = 1 / (f.ker ⊔ f'.ker).index := by
      rw [← coset_probability_eq_inv_index hT _ x, ← hKernelEq]
      exact Locality.prob_congr fun ω => e.sub_mem_ker_iff.symm
    have h₃ : prob (fun ω => f (T ω) = f x ∧ e (T ω) = e x) = 1 / f.ker.index := by
      rw [← coset_probability_eq_inv_index hT _ x]
      exact Locality.prob_congr fun ω => (and_iff_left_of_imp hEEqOfFEq).trans f.sub_mem_ker_iff.symm
    have h₄ : prob (fun ω => f' (T ω) = f' x ∧ e (T ω) = e x) = 1 / f'.ker.index := by
      rw [← coset_probability_eq_inv_index hT _ x]
      exact Locality.prob_congr fun ω => (and_iff_left_of_imp hEEqOfFPrimeEq).trans f'.sub_mem_ker_iff.symm
    rw [h₁, h₂, h₃, h₄, one_div_mul_one_div, one_div_mul_one_div, ← Nat.cast_mul, ← Nat.cast_mul,
      index_inf_mul_index_sup]
  ·
    rw [Locality.prob_eq_zero fun ω h => hx ⟨T ω, h⟩, zero_mul, eq_comm, mul_eq_zero]
    by_contra! both
    obtain ⟨ω, hc, ht⟩ := not_forall_not.1 fun h => both.1 (Locality.prob_eq_zero h)
    obtain ⟨ω', hz, ht'⟩ := not_forall_not.1 fun h => both.2 (Locality.prob_eq_zero h)
    obtain ⟨k, hk, k', hk', sum⟩ := AddSubgroup.mem_sup.1 (hKernelEq ▸ e.sub_mem_ker_iff.2 (ht.trans ht'.symm))
    have hf : f (T ω - k) = f (T ω) := by rw [map_sub, hk, sub_zero]
    have hf' : f' (T ω - k) = f' (T ω') := by
      rw [sub_eq_iff_eq_add.1 sum.symm, add_assoc, add_sub_cancel_left, map_add, hk', zero_add]
    exact hx ⟨T ω - k, hf.trans hc, hf'.trans hz, (hEEqOfFEq hf).trans ht⟩

end AuxiliaryTheory.CoordinateModels.ModularIndependence
