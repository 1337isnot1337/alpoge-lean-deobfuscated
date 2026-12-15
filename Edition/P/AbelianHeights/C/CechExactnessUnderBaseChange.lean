/- Reading edition
Proves that a Čech-type exactness property for graded quotients of polynomial rings
survives base change, by transporting it along an additive equivalence that matches
variable multiplication and homogeneous pieces.
-/

module
public import P.AbelianHeights.G.GoodBaseChangeReductionSteps
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.TensorProduct.Quotient

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open MvPolynomial TensorProduct AlgebraicTools

section Transport

variable {C R R' M M' F : Type*} [LinearOrder C] [CommRing R] [CommRing R'] [AddCommGroup M]
  [Module R M] [AddCommGroup M'] [Module R' M'] [FunLike F M M'] [AddMonoidHomClass F M M']

omit [AddMonoidHomClass F M M'] in
private lemma map_end_pow_apply (g : F) {f : Module.End R M} {f' : Module.End R' M'}
    (h : ∀ z, g (f z) = f' (g z)) (n : ℕ) (z : M) : g ((f ^ n) z) = (f' ^ n) (g z) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, h]

omit [AddMonoidHomClass F M M'] in
private lemma map_finset_end_product (g : F) {y : C → Module.End R M} {y' : C → Module.End R' M'}
    (h : ∀ c z, g (y c z) = y' c (g z)) (I : Finset C) (z : M) :
    g (opProduct y I z) = opProduct y' I (g z) := by
  unfold opProduct
  induction I.sort (· ≤ ·) generalizing z with
  | nil => simp
  | cons c l ih => simp [Module.End.mul_apply, h, ih]

private lemma map_cech_differential (g : F) {y : C → Module.End R M} {y' : C → Module.End R' M'}
    (h : ∀ c z, g (y c z) = y' c (g z)) (N : ℕ) (c : Finset C → M) (J : Finset C) :
    g (twistedCechDiff y N c J) = twistedCechDiff y' N (fun I => g (c I)) J := by
  simp [twistedCechDiff, map_end_pow_apply g (h _)]

private theorem transfer_of_intertwining_add_equiv (y : C → Module.End R M) (ℳ : ℕ → Submodule R M)
    (y' : C → Module.End R' M') (ℳ' : ℕ → Submodule R' M') (e : M ≃+ M')
    (hy : ∀ c z, e (y c z) = y' c (e z)) (hGradedIff : ∀ d z, z ∈ ℳ d ↔ e z ∈ ℳ' d) (q m : ℕ)
    (h : CechCocycleIsCoboundary y ℳ q m) : CechCocycleIsCoboundary y' ℳ' q m := by
  intro N c hc hcyc
  obtain ⟨N', b, hb, hcb⟩ := h N (fun I => e.symm (c I))
    (fun I hI => (hGradedIff _ _).2 (by simpa using hc I hI)) fun J hJMem => by
      obtain ⟨N', hN'⟩ := hcyc J hJMem
      refine ⟨N', e.injective ?_⟩
      rw [map_end_pow_apply e (map_finset_end_product e hy J), map_cech_differential e hy, map_zero]
      simpa using hN'
  refine ⟨N', fun I => e (b I), fun I hI => (hGradedIff _ _).1 (hb I hI), fun I hI => ?_⟩
  have := congrArg e (hcb I hI)
  rw [map_end_pow_apply e (map_finset_end_product e hy I), map_cech_differential e hy] at this
  simpa using this

end Transport

section BaseChange

variable {ι B T : Type} [CommRing B] [CommRing T] [Algebra B T] (𝔞 : Ideal (MvPolynomial ι B))

private def quotientTensorEquiv2 :
    (MvPolynomial ι B ⧸ 𝔞) ⊗[B] T ≃+*
      MvPolynomial ι T ⧸ 𝔞.map (MvPolynomial.map (algebraMap B T)) :=
  (Algebra.TensorProduct.quotientTensorEquiv (R := B) B T _ 𝔞).toRingEquiv.trans <|
    Ideal.quotientEquiv _ _
      ((Algebra.TensorProduct.comm B _ T).toRingEquiv.trans
        (algebraTensorAlgEquiv B T).toRingEquiv) <| by
      rw [Ideal.map_map]
      congr 1
      ext p <;> simp

private lemma quotient_tensor_equiv_tmul (p : MvPolynomial ι B) (b : T) :
    quotientTensorEquiv2 𝔞 (Ideal.Quotient.mk 𝔞 p ⊗ₜ b) =
      Ideal.Quotient.mk _ (b • MvPolynomial.map (algebraMap B T) p) := by
  simp [quotientTensorEquiv2]

private def baseChangeQuotientFinsuppEquiv :
    (MvPolynomial ι B ⧸ 𝔞) ⊗[B] (Unit →₀ T) ≃+
      MvPolynomial ι T ⧸ 𝔞.map (MvPolynomial.map (algebraMap B T)) :=
  (LinearEquiv.lTensor _ (Finsupp.uniqueLinearEquiv B T ())).toAddEquiv.trans
    (quotientTensorEquiv2 𝔞).toAddEquiv

private lemma baseChangeQuotientFinsuppEquiv_tmul (p : MvPolynomial ι B) (f : Unit →₀ T) :
    baseChangeQuotientFinsuppEquiv 𝔞 (Ideal.Quotient.mk 𝔞 p ⊗ₜ f) =
      Ideal.Quotient.mk _ (f () • MvPolynomial.map (algebraMap B T) p) := by
  simp [baseChangeQuotientFinsuppEquiv, quotient_tensor_equiv_tmul]

private lemma finsuppEquiv_mulVarTensor (c : ι) (z) :
    baseChangeQuotientFinsuppEquiv 𝔞 (mulVarTensor 𝔞 (Unit →₀ T) c z) =
      Ideal.Quotient.mk _ (X c) * baseChangeQuotientFinsuppEquiv 𝔞 z := by
  induction z using TensorProduct.inductionOn with
  | tmul u f =>
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
    simp only [mulVarTensor, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply]
    rw [← map_mul, baseChangeQuotientFinsuppEquiv_tmul, baseChangeQuotientFinsuppEquiv_tmul,
      map_mul (MvPolynomial.map _), map_X, ← mul_smul_comm, map_mul (Ideal.Quotient.mk _)]
  | add z w hz hw => simp_all [mul_add]

private lemma mem_iff_mem_homogeneous_quotient_range (d : ℕ) (z) :
    z ∈ gradedImageTensor 𝔞 (Unit →₀ T) d ↔ baseChangeQuotientFinsuppEquiv 𝔞 z ∈ LinearMap.range
      ((Ideal.Quotient.mkₐ T (𝔞.map (MvPolynomial.map (algebraMap B T)))).toLinearMap ∘ₗ
        (homogeneousSubmodule ι T d).subtype) := by
  constructor
  · rintro ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | tmul s f =>
      have hs := ((mem_homogeneousSubmodule _ _).1 s.2).map (algebraMap B T)
      refine ⟨⟨f () • MvPolynomial.map (algebraMap B T) s,
        Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).2 hs)⟩, ?_⟩
      simp [baseChangeQuotientFinsuppEquiv_tmul]
    | add t t' ht ht' => simpa using add_mem ht ht'
  · rintro ⟨⟨s, hs⟩, hzSpec⟩
    have hz : z = (baseChangeQuotientFinsuppEquiv 𝔞).symm (Ideal.Quotient.mk _ s) := by
      rw [AddEquiv.eq_symm_apply, ← hzSpec]
      rfl
    have hmono : ∀ (μ : ι →₀ ℕ) (b : T), μ.degree = d →
        (baseChangeQuotientFinsuppEquiv 𝔞).symm (Ideal.Quotient.mk _ (monomial μ b)) ∈
          gradedImageTensor 𝔞 (Unit →₀ T) d := by
      intro μ b hμ
      have : (baseChangeQuotientFinsuppEquiv 𝔞).symm (Ideal.Quotient.mk _ (monomial μ b)) =
          Ideal.Quotient.mk 𝔞 (monomial μ 1) ⊗ₜ Finsupp.single () b := by
        rw [AddEquiv.symm_apply_eq, baseChangeQuotientFinsuppEquiv_tmul]
        simp [smul_monomial]
      rw [this]
      exact ⟨⟨monomial μ 1, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_monomial _ hμ)⟩ ⊗ₜ
        Finsupp.single () b, by simp⟩
    rw [hz, s.as_sum, map_sum, map_sum]
    refine Submodule.sum_mem _ fun μ hμ => hmono μ _ ?_
    rw [Finsupp.degree_eq_weight_one]
    exact (mem_homogeneousSubmodule _ _).1 hs (mem_support_iff.mp hμ)

end BaseChange

theorem cechExactnessBaseChanges_holds : cechExactnessBaseChanges := by
  intro B T ι _ _ _ _ 𝔞 q m h
  exact transfer_of_intertwining_add_equiv _ _ _ _ (baseChangeQuotientFinsuppEquiv 𝔞)
    (finsuppEquiv_mulVarTensor 𝔞) (mem_iff_mem_homogeneous_quotient_range 𝔞) q m h

end ArithmeticCore.AbelianHeights2.LogChartPatching
