/- Reading edition
Defines the constant field of a derivation as an intermediate field and shows every curve
function field admits a frame, which is then used to produce frames along ultraproduct
limits.
-/

import P.SurfaceInequalities.U.UltraproductTransferInterface

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers

open ValuedFunctionFields IntermediateField Filter

namespace FrameExistenceProof

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def constantField2 (D : Derivation k K K) : IntermediateField k K where
  carrier := {a | D a = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, ha, hb, add_zero]
  algebraMap_mem' c := D.map_algebraMap c
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Derivation.leibniz_inv, ha, smul_zero]

def frameOfNonconstant (hL : FunctionFieldInputs) [IsCurveFunctionField k K] (x : K) (hx : ∀ c : k, x ≠ algebraMap k K c) : Frame k K :=
  ⟨x, Classical.choose (hL.valMul2 k K x hx), Classical.choose_spec (hL.valMul2 k K x hx)⟩

theorem nonempty_frame_of_curve (hL : FunctionFieldInputs) [IsCurveFunctionField k K] : Nonempty (Frame k K) := by
  obtain ⟨x, hx, -⟩ := (inferInstance : IsCurveFunctionField k K).exists_transcendental5
  refine ⟨frameOfNonconstant hL x fun c hc => hx ?_⟩
  rw [hc]
  exact isAlgebraic_algebraMap c

end FrameExistenceProof

open FrameExistenceProof in
theorem frame_transfer_of_chain_rule : FrameLiftingOfChainRule := by
  intro hL hD I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hPhi X₀
  have hfr : ∀ i, Nonempty (Frame k (F i)) := fun i => nonempty_frame_of_curve hL
  have key : ∀ᶠ i in U, ∀ c : k, Φ i X₀.x ≠ algebraMap k (F i) c := by
    by_contra hNonzero
    rw [← Ultrafilter.eventually_not] at hNonzero
    let Y : ∀ i, Frame k (F i) := fun i => (hfr i).some
    obtain ⟨z, hz⟩ := hPhi.gen
    have hDerivCompat : ∀ᶠ i in U, ∀ f ∈ z, (Y i).D (Φ i f) = Φ i (X₀.D f) * (Y i).D (Φ i X₀.x) :=
      (eventually_all_finset z).2 fun f _ => hD I U k₀ F₀ k F φ Φ hPhi X₀ (fun i => (Y i).D) f
    obtain ⟨i, hi1, hzAt, hEvAt⟩ := (hNonzero.and (hz.and hDerivCompat)).exists
    push Not at hi1
    obtain ⟨c, hc⟩ := hi1
    have hAdjoinLe : adjoin k (Φ i '' (z : Set F₀)) ≤ constantField2 (Y i).D := by
      rw [adjoin_le_iff]
      rintro _ ⟨f, hf, rfl⟩
      show (Y i).D (Φ i f) = 0
      rw [hEvAt f hf, hc, Derivation.map_algebraMap, mul_zero]
    rw [hzAt] at hAdjoinLe
    have h0 : (Y i).D (Y i).x = 0 := hAdjoinLe (mem_top (x := (Y i).x))
    rw [(Y i).hD] at h0
    exact one_ne_zero h0
  classical
  refine ⟨fun i => if h : ∀ c : k, Φ i X₀.x ≠ algebraMap k (F i) c then frameOfNonconstant hL (Φ i X₀.x) h
    else (hfr i).some, ?_⟩
  filter_upwards [key] with i hi
  simp only [hi, ne_eq, not_false_eq_true, implies_true, ↓reduceDIte, frameOfNonconstant]

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers
