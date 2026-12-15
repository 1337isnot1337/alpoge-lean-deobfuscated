/- Reading edition
Proves regularity of the combined polynomial system using directional derivatives under
variable renaming and partial derivatives after parameter specialization.
-/

module
public import P.Arithmetic.C.CombinedSystemsAndFieldModelCriteria

@[expose] public section

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field.DerivationFrame
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta

private theorem sum_mul_aeval_pderiv_rename5 {α ι F : Type} [Fintype α] [Fintype ι] [Field F] {f : α → ι}
    (hf : Function.Injective f) (v w : ι → F) (p : MvPolynomial α ℤ) :
    ∑ l, v l * aeval w (pderiv l (rename f p)) = ∑ a, v (f a) * aeval (w ∘ f) (pderiv a p) := by
  classical
  symm
  refine Fintype.sum_of_injective f hf _ _ (fun l hl => ?_) (fun a => ?_)
  · rw [pderiv_eq_zero_of_notMem_vars, map_zero, mul_zero]
    intro h
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (vars_rename f p h)
    exact hl ⟨a, rfl⟩
  · rw [pderiv_rename hf, aeval_rename]

private theorem aeval_aeval_sum_elim2 {γ σ F : Type} [Field F] (c : γ → F) (t : σ → F)
    (p : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval t (aeval (Sum.elim (fun j => C (c j)) X) p : MvPolynomial σ F) = aeval (Sum.elim c t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, hp, aeval_X]
    rcases n with j | i <;> simp

private theorem pderiv_specialize_params2 {γ σ F : Type} [Field F] (c : γ → F) (s : σ)
    (p : MvPolynomial (γ ⊕ σ) ℤ) :
    pderiv s (aeval (Sum.elim (fun j => C (c j)) X) p : MvPolynomial σ F) =
      aeval (Sum.elim (fun j => C (c j)) X) (pderiv (Sum.inr s) p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    rcases n with j | i
    · simp [hp]
    · by_cases h : i = s <;> simp [hp, h]

theorem combined_system_regular : CombinedSystemRegularity := by
  intro σ ν F _ _ _ _ _ ρ S x c hρ hDetAux4 hApprox
  classical
  have memU : ∀ j, (Sum.inl j : S.γ ⊕ (σ ⊕ ν)) ∈ combinedFreeIndices3 ν S ↔ j ∈ S.U := by simp [combinedFreeIndices3]
  have hMemT3 : ∀ i, (Sum.inr (Sum.inl i) : S.γ ⊕ (σ ⊕ ν)) ∈ combinedFreeIndices3 ν S ↔ i ∈ S.T := by simp [combinedFreeIndices3]
  have hMemCriterion : ∀ k, (Sum.inr (Sum.inr k) : S.γ ⊕ (σ ⊕ ν)) ∉ combinedFreeIndices3 ν S := by simp [combinedFreeIndices3]
  have hinj : Function.Injective (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) : S.γ ⊕ σ → S.γ ⊕ (σ ⊕ ν)) := by
    rintro (a | a) (b | b) h <;> simp_all
  have hcomp : (Sum.elim c x ∘ Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) : S.γ ⊕ σ → F) =
      Sum.elim c (x ∘ Sum.inl) := by
    ext (a | a) <;> rfl
  refine ⟨fun l hl => ?_, fun v hWitness hsum => ?_⟩
  · rcases l with j | i | k
    · simp only [combinedEquations, Sum.elim_inl, aeval_rename, Sum.elim_comp_inl]
      exact hApprox.1.1 j fun h => hl ((memU j).2 h)
    · simp only [combinedEquations, Sum.elim_inr, Sum.elim_inl, aeval_rename, hcomp, ← aeval_aeval_sum_elim2]
      exact hApprox.2.1 i fun h => hl ((hMemT3 i).2 h)
    · simp only [combinedEquations, Sum.elim_inr, aeval_rename, Sum.elim_comp_inr]
      exact hρ k
  have hc : (fun j => v (.inl j)) = 0 := by
    refine hApprox.1.2 _ (fun j hj => hWitness _ ((memU j).2 hj)) fun j hj => ?_
    have := hsum (.inl j) fun h => hj ((memU j).1 h)
    simp only [combinedEquations, Sum.elim_inl] at this
    rwa [sum_mul_aeval_pderiv_rename5 Sum.inl_injective, Sum.elim_comp_inl] at this
  have hc' : ∀ j, v (.inl j) = 0 := fun j => congrFun hc j
  have hs : (fun i => v (.inr (.inl i))) = 0 := by
    refine hApprox.2.2 _ (fun i hi => hWitness _ ((hMemT3 i).2 hi)) fun i hi => ?_
    have := hsum (.inr (.inl i)) fun h => hi ((hMemT3 i).1 h)
    simp only [combinedEquations, Sum.elim_inr, Sum.elim_inl] at this
    rw [sum_mul_aeval_pderiv_rename5 hinj, hcomp, Fintype.sum_sum_type] at this
    simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, hc', zero_mul, Finset.sum_const_zero,
      zero_add] at this
    simpa only [pderiv_specialize_params2, aeval_aeval_sum_elim2] using this
  have hs' : ∀ i, v (.inr (.inl i)) = 0 := fun i => congrFun hs i
  have hν : (fun k => v (.inr (.inr k))) = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero hDetAux4 (funext fun k => ?_)
    have := hsum (.inr (.inr k)) (hMemCriterion k)
    simp only [combinedEquations, Sum.elim_inr] at this
    rw [sum_mul_aeval_pderiv_rename5 Sum.inr_injective, Sum.elim_comp_inr, Fintype.sum_sum_type] at this
    simp only [hs', zero_mul, Finset.sum_const_zero, zero_add] at this
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  funext l
  rcases l with j | i | k
  · exact hc' j
  · exact hs' i
  · exact congrFun hν k

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field.DerivationFrame
