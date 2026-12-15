/- Reading edition
Identifies evaluation of a stack indexed by a disjoint sum with a box of two stacks and
transfers modular translation comparisons through this identification.
-/

module

public import P.Zeta.G.GradedFamilyChartAveraging
public import P.ZeroEstimates.F.FlatSubconeFiniteBoxSums
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFamilyTransfer

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem box_stacks_eval_eq_sum_stack {Q : σ ⊕ σ → ℕ} [∀ s, NeZero (Q s)] (F : ∀ s, StructuralData w (ZMod (Q s)))
    (X : SampleDomain → ∀ s, ZMod (Q s)) (hX : Uniform2 X) :
    (StructuralData.box (StructuralData.stack fun i => F (Sum.inl i)) (StructuralData.stack fun i => F (Sum.inr i))).Y
        (fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (X o)) = (StructuralData.stack F).Y X := by
  have hZ' := (nondegenerate_family_iff (E := fun s o => X o s)).1 hX
  obtain ⟨K, hK, hmem, -⟩ := exists_flatSubcone_of_indep (W := w.A.toEquivariantModel) hZ'.2
    (x := fun s => (F s).Y fun o => X o s)
    (fun s => ⟨polar_of_mean_zero_of_dimensionProduct w.A.prod ((F s).mean _ (hZ'.1 s)), (F s).fix _ (hZ'.1 s)⟩)
  have hsplit := boxSum_univ_sum_split hK hmem
  have hL : (StructuralData.box (StructuralData.stack fun i => F (Sum.inl i)) (StructuralData.stack fun i => F (Sum.inr i))).Y
        (fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (X o)) =
      coneSum Finset.univ (fun i => (F (Sum.inl i)).Y fun o => X o (Sum.inl i)) ⊞₂
        coneSum Finset.univ (fun i => (F (Sum.inr i)).Y fun o => X o (Sum.inr i)) := rfl
  have hR : (StructuralData.stack F).Y X = coneSum Finset.univ (fun s => (F s).Y fun o => X o s) := rfl
  rw [hL, hR, hsplit]

theorem balanced_sum_modular_shift {Q q : σ ⊕ σ → ℕ} [∀ s, NeZero (Q s)] [∀ s, NeZero (q s)] :
    isBalancedMap (fun z : (∀ s, ZMod (Q s)) × (∀ s, ZMod (q s)) => liftAdd z.1 z.2) := by
  intro c
  have e : {z : (∀ s, ZMod (Q s)) × (∀ s, ZMod (q s)) // liftAdd z.1 z.2 = c} ≃ (∀ s, ZMod (q s)) :=
    { toFun := fun z => z.1.2
      invFun := fun b => ⟨(fun s => c s - ((b s).val : ZMod (Q s)), b), by
        funext s; simp [liftAdd]⟩
      left_inv := by
        rintro ⟨⟨W, b⟩, h⟩
        subst h
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        funext s; simp [liftAdd]
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

instance instNeZeroSumElim {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (s : σ ⊕ σ) :
    NeZero (Sum.elim q q' s) := by
  cases s <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance

theorem le_sum_stack_of_box_le {w : ZeroEstimates.Setup2} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {Q : σ ⊕ σ → ℕ} [∀ s, NeZero (Q s)]
    (F : ∀ s, StructuralData w (ZMod (Q s))) (y : StructuralData w ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))) {δ : ℝ}
    (h : Le (fun (b : (∀ α, ZMod (Q (Sum.inl α))) × (∀ α, ZMod (Q (Sum.inr α))))
        (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) => (liftAdd b.1 d.1, liftAdd b.2 d.2))
      (StructuralData.box (StructuralData.stack fun α => F (Sum.inl α)) (StructuralData.stack fun α => F (Sum.inr α))) y δ) :
    Le liftAdd (StructuralData.stack F)
      (comap2 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (PrimeCoordinates.uniform_fibers_equiv _) y) δ := by
  obtain ⟨-, hle⟩ := h
  refine ⟨fun d => ?_, fun A X hAX => ?_⟩
  · have e : (fun a : (∀ s, ZMod (Q s)) => liftAdd a d) =
        ⇑(Equiv.addRight (fun s => ((d s).val : ZMod (Q s)))) := by
      funext a; rfl
    exact e ▸ Equiv.bijective _
  · have hU : Uniform2 (fun o => ((Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (A o),
        (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (X o))) :=
      nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv (Equiv.prodCongr (Equiv.sumPiEquivProdPi fun s => ZMod (Q s))
        (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)))) _ hAX
    have key := hle (fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (A o))
      (fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (X o)) hU
    have hA : Uniform2 A := nondegenerate_comp_balanced TransferCertificate.fst_isBalanced _ hAX
    have hA' : Uniform2 (fun o => liftAdd (A o) (X o)) :=
      nondegenerate_comp_balanced (balanced_sum_modular_shift (Q := Q) (q := Sum.elim q q')) _ hAX
    rw [← box_stacks_eval_eq_sum_stack F A hA, ← box_stacks_eval_eq_sum_stack F (fun o => liftAdd (A o) (X o)) hA']
    exact key

end ZetaTheory.GradedFamilyTransfer
