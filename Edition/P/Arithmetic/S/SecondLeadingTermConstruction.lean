/- Reading edition
Proves the second leading term statement using local data and bounded slope inputs,
together with nonvanishing of the evaluated parameter at the point.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

theorem second_lead_holds : UnitDerivedProductStep := by
  intro cl hK hD hL k F _ _ _ _ X E i P hi
  obtain ⟨hloc, hKAux⟩ := hK k F X
  have hz := P.order_uniformizer cl.valNeZero
  have hPointSpec := P.uniformizer_ne_zero4 cl.valNeZero
  set z := P.uniformizer5
  obtain ⟨h0, hKP⟩ := X.canonical_order_eq_neg_order_deriv cl.valZero cl.valMul2 cl.valInv cl.valSub2 P hz
  have hDerivSpec := (hD k F X P z hz).2
  set δ := (X.D z)⁻¹ • X.D with hδ
  let V : Submodule k F := (riemannRochSpace2 k E).comap (LinearMap.mulLeft k (z ^ (-E P))) ⊓ orderFiltration P 0
  have reg : ∀ j, ∀ s ∈ box (orderFiltration P 0) V, P.OrderAtLeast3 0 (jetMap δ j s) := fun j s hs =>
    box_induction_on (p := fun s => P.OrderAtLeast3 0 (jetMap δ j s))
      (fun u hu q hq => by
        simpa [castIntegralMatrix_tmul] using P.bounded_mul67 cl.existence3 ((hloc _ _ _).1 hu) ((hDerivSpec q ((hloc _ _ _).1 hq.2)).1 j))
      (fun s s' h h' => by rw [map_add]; exact cl.dualSpan k F P 0 _ _ h h') hs
  have hSmulBox : ∀ f, P.OrderAtLeast3 0 f → ∀ s ∈ box (orderFiltration P 0) V, f • s ∈ box (orderFiltration P 0) V := fun f hf s hs =>
    smul_mem_box_of_mul_mem (fun u hu => (hloc _ _ _).2 (by simpa using P.bounded_mul67 cl.existence3 hf ((hloc _ _ _).1 hu))) hs
  have main : ∀ m ≤ i, ∃ t ∈ box (orderFiltration P 0) V ⊓ jetFiltration δ m, jetMap δ m t = 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro hm
    obtain ⟨q, hq, hQNeZero, ho⟩ : ∃ q ∈ V, q ≠ 0 ∧ P.order3 q = m := by
      obtain ⟨f, hf, hFNeZero, ho⟩ := (hKAux (E - .single P (m : ℤ))).2.2.2.2.1 (by rw [degree_sub, degree_single7]; omega) P
      have h1 : P.order3 (z ^ E P * f) = m := by
        rw [cl.existence3 k F P _ _ (zpow_ne_zero _ hPointSpec) hFNeZero, P.order_zpow2 cl.existence3 hPointSpec, hz]
        simp only [Finsupp.sub_apply, Finsupp.single_eq_same] at ho
        omega
      refine ⟨_, ⟨?_, (hloc _ _ _).2 (Or.inr (by omega))⟩, mul_ne_zero (zpow_ne_zero _ hPointSpec) hFNeZero, h1⟩
      have := riemann_roch_space_mono cl.spaceMono (sub_le_self E (Finsupp.single_nonneg.2 (by positivity))) hf
      simpa [zpow_ne_zero _ hPointSpec] using this
    obtain ⟨hQAux, hIterateIff⟩ := hDerivSpec q (Or.inr (by omega))
    have hLowerIterates := (hIterateIff m).1 (Or.inr ho.ge)
    have hIterateNotUpperTail : ¬P.OrderAtLeast3 1 (δ^[m] q) := fun h => by
      have := (hIterateIff (m + 1)).2 fun j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (hLowerIterates j) fun e =>
        e ▸ (P.val_eq_zero_iff cl (hQAux m)).2 h
      rw [P.upperTail_iff_of_ne_zero hQNeZero] at this
      omega
    have elim : ∀ j ≤ m, ∃ r ∈ box (orderFiltration P 0) V ⊓ jetFiltration δ j, ∀ l, P.OrderAtLeast3 1 (jetMap δ l r - δ^[l] q) := by
      intro j
      induction j with
      | zero => exact fun _ => ⟨1 ⊗ₜ q, ⟨tmul_mem_box ((hloc _ _ _).2 (Or.inr (P.order_one13 cl.existence3).ge)) hq,
          by simp [jet_filtration_zero]⟩, fun l => Or.inl (by simp [castIntegralMatrix_tmul])⟩
      | succ j ihStep2 =>
        intro hj
        obtain ⟨r, hr, h⟩ := ihStep2 (by omega)
        obtain ⟨t, ht, htSpec8⟩ := ih j (by omega) (by omega)
        have h1 : P.OrderAtLeast3 1 (jetMap δ j r) := by
          simpa using cl.dualSpan k F P 1 _ _ (h j) ((P.val_eq_zero_iff cl (hQAux j)).1 (hLowerIterates j (by omega)))
        refine ⟨r - jetMap δ j r • t, ⟨sub_mem hr.1 (hSmulBox _ (reg j r hr.1) t ht.1), ?_⟩, fun l => ?_⟩
        · rw [vanishing_set_succ]
          exact ⟨sub_mem hr.2 (smul_mem_vanishing_set _ ht.2), by simp [castIntegralMatrix_smul, htSpec8]⟩
        · rw [map_sub, castIntegralMatrix_smul, sub_right_comm]
          exact P.bounded_sub8 cl.existence3 cl.dualSpan (h l) (by simpa using P.bounded_mul67 cl.existence3 h1 (reg l t ht.1))
    obtain ⟨r, hr, h⟩ := elim m le_rfl
    have h1 : ¬P.OrderAtLeast3 1 (jetMap δ m r) := fun h' => hIterateNotUpperTail (by simpa using P.bounded_sub8 cl.existence3 cl.dualSpan h' (h m))
    have h2 : jetMap δ m r ≠ 0 := fun h' => h1 (Or.inl h')
    have h3 := reg m r hr.1
    rw [P.upperTail_iff_of_ne_zero h2] at h1 h3
    exact ⟨(jetMap δ m r)⁻¹ • r, ⟨hSmulBox _ (P.inv_upperTail_zero cl h2 (by omega)) r hr.1, smul_mem_vanishing_set _ hr.2⟩,
      by rw [castIntegralMatrix_smul, inv_mul_cancel₀ h2]⟩
  obtain ⟨t, ht, htSpec8⟩ := main i le_rfl
  obtain ⟨h1, h2⟩ := hL k F δ (X.D z) (z ^ E P * (X.D z)⁻¹ ^ i) (z ^ (-E P)) i t ht.2
  rw [hδ, smul_inv_smul₀ h0] at h1 h2
  refine ⟨_, ⟨tmul_mul_mem_box (U' := V) (fun u hu => (hloc _ _ _).2 ?_) (fun q hq => hq.1) ht.1, h1⟩, ?_⟩
  · have : P.order3 (z ^ E P * (X.D z)⁻¹ ^ i) = E P + i * X.K P := by
      rw [cl.existence3 k F P _ _ (zpow_ne_zero _ hPointSpec) (pow_ne_zero _ (inv_ne_zero h0)), P.order_zpow2 cl.existence3 hPointSpec, hz,
        P.order_pow18 cl.existence3 (inv_ne_zero h0), P.valuation_order_inv cl.existence3 h0, hKP, mul_one]
    simpa using P.bounded_mul67 cl.existence3 (Or.inr this.ge) ((hloc _ _ _).1 hu)
  · rw [h2, ← hδ, htSpec8, zpow_neg, inv_pow]
    have := zpow_ne_zero (E P) hPointSpec
    field_simp

end ArithmeticCore.ValuedFunctionFields.riemannRoch
