/- Reading edition
Proves a vanishing statement for homogeneous pieces at a place where the canonical
invariant is zero, using that homogeneous components are spanned by powers of a variable.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

theorem homogeneous_part_vanishing : TwistedSpanStep := by
  intro hc hSK hInput hStandard k F _ _ _ _ X hg Q Δ hΔ a b i hb hbProp f hf
  have hK0 : Q.Y.K Δ = 0 := ((hSK k F X hg Q).2 Δ hΔ.1).1
  have hfi : Δ.OrderAtLeast3 i f := by
    have := (hc.spaceMono _ _ _ f).1 hf Δ
    rwa [Finsupp.add_apply, Finsupp.smul_apply, hK0, Finsupp.neg_apply, Finsupp.single_eq_same, smul_zero,
      zero_add, neg_neg] at this
  have hfMem : f ∈ Q.Y.R b 0 := by
    refine riemann_roch_space_mono hc.spaceMono ?_ hf
    rw [Finsupp.le_def]
    intro P
    have h0 : (0 : ℤ) ≤ Finsupp.single Δ (i : ℤ) P := by
      rw [Finsupp.single_apply]; split_ifs <;> simp
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.neg_apply, Finsupp.coe_zero, Pi.zero_apply]
    linarith
  rw [(hInput k F X hg Q).2.2 b hb, Submodule.mem_span_set'] at hfMem
  obtain ⟨r, cf, g, hfg⟩ := hfMem
  have hg' : ∀ l, ∃ q, q ∈ X.R b 0 ∧ Q.j q = (g l : Q.G) := fun l => (g l).2
  choose q hqMem39 hgEq10 using hg'
  have hfq : f = ∑ l, cf l • Q.j (q l) := by rw [← hfg]; simp only [hgEq10]
  have hQCoeff := ((hStandard k F X hg Q Δ hΔ i).2 r cf q).1 (hfq ▸ hfi)
  let alg : Algebra F Q.Φ := Q.i.toRingHom.toAlgebra
  have hSmulEqMul : ∀ (x : F) (y : Q.Φ), x • y = Q.i x * y := fun x y => by
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra]; rfl
  obtain ⟨W, hW⟩ : ∃ W : Submodule F Q.Φ, W = Submodule.span F (Set.range cf) := ⟨_, rfl⟩
  have hFinDimW : FiniteDimensional F W := hW ▸ FiniteDimensional.span_of_finite F (Set.finite_range cf)
  have hCfMem : ∀ l, cf l ∈ W := fun l => hW ▸ Submodule.subset_span ⟨l, rfl⟩
  obtain ⟨s, β⟩ : Σ s, Basis (Fin s) F W := ⟨_, Module.finBasis F W⟩
  obtain ⟨α, hα⟩ : ∃ α : Fin r → Fin s → F, ∀ l t, α l t = β.repr ⟨cf l, hCfMem l⟩ t := ⟨_, fun _ _ => rfl⟩
  have hcf : ∀ l, cf l = ∑ t, Q.i (α l t) * (β t : Q.Φ) := by
    intro l
    have := congrArg Subtype.val (β.sum_repr ⟨cf l, hCfMem l⟩)
    rw [Submodule.coe_sum] at this
    refine this.symm.trans (Finset.sum_congr rfl fun t _ => ?_)
    rw [Submodule.coe_smul, hSmulEqMul, hα]
  have hind : LinearIndependent F fun t => (β t : Q.Φ) :=
    β.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hSumMem : ∀ t, (∑ l, α l t ⊗ₜ[k] q l) ∈ box ⊤ (X.R b 0) ⊓ jetFiltration X.D i := by
    intro t
    refine Submodule.mem_inf.2 ⟨Submodule.sum_mem _ fun l _ => tmul_mem_box trivial (hqMem39 l), ?_⟩
    rw [mem_jet_filtration_iff]
    intro m hm
    rw [map_sum]
    simp only [castIntegralMatrix_tmul]
    have h := hQCoeff m hm
    have hz : ∑ t', (∑ l, α l t' * X.D^[m] (q l)) • (β t' : Q.Φ) = 0 := by
      rw [← h]
      simp only [hSmulEqMul, map_sum, map_mul, Finset.sum_mul, hcf]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun t' _ => ?_
      ring
    exact Fintype.linearIndependent_iff.1 hind _ hz t
  have hι : ∀ e ∈ Submodule.span F (jetTensorSpace X a b i : Set (F ⊗[k] F)),
      Q.ι e ∈ Submodule.span Q.Φ (Q.ι '' jetTensorSpace X a b i) := by
    intro e he
    induction he using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [BaseChangeData.inclusion_smul]; exact Submodule.smul_mem _ _ hx
  have hfe : f = ∑ t, (β t : Q.Φ) • Q.ι (∑ l, α l t ⊗ₜ[k] q l) := by
    rw [hfq]
    simp only [map_sum, BaseChangeData.iota_tmul, hcf, Finset.sum_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [Algebra.smul_def, map_mul]
    ring
  rw [hfe]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hι _ (hbProp _ (hSumMem t)))

end ArithmeticCore.ValuedFunctionFields.riemannRoch
