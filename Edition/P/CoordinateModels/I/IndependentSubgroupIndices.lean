/- Reading edition
Computes the probability that a uniform random element lies in a coset as the reciprocal
index, proves the index identity for meet and join, and derives a joint independence
statement.
-/

module
public import P.Analytic.S.SevenModuleAggregateImport

@[expose] public section
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.Lifting3
open PrimeCoordinates Locality
variable {A Γ Δ Θ : Type} [AddCommGroup A] [Fintype A] [AddCommGroup Γ] [AddCommGroup Δ]
  [AddCommGroup Θ] {T : SampleDomain → A}

theorem coset_probability_eq_inv_index (hT : Uniform2 T) (K : AddSubgroup A) (x : A) :
    prob (fun ω => T ω - x ∈ K) = 1 / K.index := by
  classical
  have hc : (Finset.univ.filter (· - x ∈ K)).card = Nat.card K := by
    rw [← Fintype.card_eq_nat_card, Fintype.card_subtype]
    exact Finset.card_nbij' (· - x) (· + x) (fun a ha => by simpa using ha)
      (fun a ha => by simpa using ha) (fun a _ => by simp) (fun a _ => by simp)
  have hK : (Nat.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [Locality.prob_uniform_pred hT (· - x ∈ K), FiniteEntropy.prob, hc, Fintype.card_eq_nat_card,
    ← K.card_mul_index, Nat.cast_mul, ← div_div, div_self hK]

omit [Fintype A] in
theorem index_inf_mul_index_sup (K K' : AddSubgroup A) :
    (K ⊓ K').index * (K ⊔ K').index = K.index * K'.index := by
  rw [← AddSubgroup.relIndex_mul_index (inf_le_left : K ⊓ K' ≤ K), AddSubgroup.inf_relIndex_left,
    ← AddSubgroup.relIndex_mul_index (le_sup_right : K' ≤ K ⊔ K'),
    AddSubgroup.relIndex_sup_right]
  ring

theorem condIndep_of_ker_eq_sup (hT : Uniform2 T) (f : A →+ Γ) (f' : A →+ Δ) (e : A →+ Θ)
    (hKernelEq : e.ker = f.ker ⊔ f'.ker) : condIndep (f ∘ T) (f' ∘ T) (e ∘ T) := by
  have hle : f.ker ≤ e.ker := hKernelEq ▸ le_sup_left
  have hle' : f'.ker ≤ e.ker := hKernelEq ▸ le_sup_right
  refine ⟨hT.1.comp _, hT.1.comp _, hT.1.comp _, fun c z t => ?_⟩
  simp only [Function.comp_apply]
  by_cases h : ∃ x, f x = c ∧ f' x = z ∧ e x = t
  ·
    obtain ⟨x, rfl, rfl, rfl⟩ := h
    simp only [← AddMonoidHom.sub_mem_ker_iff, ← AddSubgroup.mem_inf, inf_eq_left.2 hle,
      inf_eq_left.2 hle', coset_probability_eq_inv_index hT, one_div_mul_one_div, ← Nat.cast_mul]
    rw [hKernelEq, index_inf_mul_index_sup]
  · rw [prob_eq_zero fun ω hω => h ⟨T ω, hω⟩, zero_mul, eq_comm, mul_eq_zero]
    by_contra! hNonzero
    obtain ⟨ω, rfl, rfl⟩ : ∃ ω, f (T ω) = c ∧ e (T ω) = t :=
      not_forall_not.1 fun h0 => hNonzero.1 (prob_eq_zero h0)
    obtain ⟨ω', rfl, he⟩ : ∃ ω', f' (T ω') = z ∧ e (T ω') = e (T ω) :=
      not_forall_not.1 fun h0 => hNonzero.2 (prob_eq_zero h0)
    obtain ⟨k, hk, k', hk', hSumEqDifference⟩ :=
      AddSubgroup.mem_sup.1 (hKernelEq ▸ e.sub_mem_ker_iff.2 he : T ω' - T ω ∈ _)
    refine h ⟨T ω' - k', ?_, ?_, by rw [map_sub, hle' hk', sub_zero, he]⟩ <;>
      rw [← AddMonoidHom.sub_mem_ker_iff]
    · rwa [sub_right_comm, ← hSumEqDifference, add_sub_cancel_right]
    · simpa using hk'

end AuxiliaryTheory.CoordinateModels.Lifting3
