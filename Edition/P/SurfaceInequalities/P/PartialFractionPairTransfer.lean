/- Reading edition
Shows coefficients vanish when partial-fraction sums ∑ d_j/(c_m − b_j) vanish at distinct
points, then uses this to transfer pairing values over residue sums along limits.
-/

import P.SurfaceInequalities.U.UltraproductTransferInterface

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers

namespace PairTransferProof

open Polynomial

theorem partial_fraction_coeffs_eq_zero {k : Type} [Field k] {s : ℕ} (b c d : Fin s → k) (hb : Function.Injective b)
    (hc : Function.Injective c) (hcb : ∀ m j, c m ≠ b j) (h : ∀ m, ∑ j, d j / (c m - b j) = 0) : d = 0 := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact funext fun i => i.elim0
  set p : k[X] := ∑ l, C (d l) * ∏ j ∈ Finset.univ.erase l, (X - C (b j)) with hp
  have heval : ∀ m, p.eval (c m) = 0 := by
    intro m
    have hSubNe : ∀ j, c m - b j ≠ 0 := fun j => sub_ne_zero.mpr (hcb m j)
    have key : p.eval (c m) = (∏ j, (c m - b j)) * ∑ j, d j / (c m - b j) := by
      rw [hp, eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [eval_mul, eval_C, eval_prod,
        ← Finset.mul_prod_erase Finset.univ (fun j => c m - b j) (Finset.mem_univ l)]
      simp only [eval_sub, eval_X, eval_C]
      field_simp [hSubNe l]
    rw [key, h m, mul_zero]
  have hDegLt : p.natDegree < Fintype.card (Fin s) := by
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := s - 1) fun l _ => ?_) ?_
    · refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_erase_of_mem (Finset.mem_univ l),
        Finset.card_univ, Fintype.card_fin]
    · rw [Fintype.card_fin]
      omega
  have hp0 : p = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hc heval hDegLt
  funext i
  have hi : p.eval (b i) = d i * ∏ j ∈ Finset.univ.erase i, (b i - b j) := by
    rw [hp, eval_finsetSum, Finset.sum_eq_single i]
    · simp [eval_prod]
    · intro l _ hl
      rw [eval_mul, eval_prod, Finset.prod_eq_zero (i := i)
        (Finset.mem_erase.mpr ⟨Ne.symm hl, Finset.mem_univ _⟩) (by simp), mul_zero]
    · simp
  rw [hp0, eval_zero] at hi
  have hProdNe : ∏ j ∈ Finset.univ.erase i, (b i - b j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (hb.ne (Finset.ne_of_mem_erase hj).symm)
  simpa [hProdNe] using hi.symm

end PairTransferProof

open Filter PairTransferProof Val

theorem pairing_transfer_of_inputs : PairingTransferReduction := by
  intro hFirstStep hTRpow hRatCase hBAux hFiniteFibre I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hL X₀ X sp hx hSpanPow s b u hb η hη
  have hφ := hL.const
  have : CharZero k₀ := ValuedFunctionFields.IsCurveFunctionField.charZero3 (F := F₀)
  have : Infinite k₀ := Infinite.of_injective _ (Nat.cast_injective (R := k₀))
  have hinf : (Set.range b)ᶜ.Infinite := (Set.finite_range b).infinite_compl
  let c : Fin s → k₀ := fun m => (hinf.natEmbedding _ m.1 : k₀)
  have hc : Function.Injective c := fun m m' h =>
    Fin.ext ((hinf.natEmbedding _).injective (Subtype.ext h))
  have hcb : ∀ m j, c m ≠ b j := fun m j h => (hinf.natEmbedding _ m.1).2 ⟨j, h.symm⟩
  have hEventuallyProp : ∀ᶠ i in U, GoodReductionData (X i) fun j => φ i (b j) := by
    filter_upwards [(hBAux I U k₀ F₀ k F φ Φ hL X₀ X sp hx hSpanPow s b).1] with i hi using hi.mpr hb
  have hPhiMem : ∀ᶠ i in U, Φ i η ∈ (X i).R 2 0 := (hRatCase I U k₀ F₀ k F φ Φ hL X₀ X sp hx hSpanPow 2).1 η hη
  have hInjB : ∀ᶠ i in U, ∀ j j', φ i (b j) = φ i (b j') ↔ b j = b j' :=
    eventually_all.mpr fun j => eventually_all.mpr fun j' => hφ.eventually_eq_iff _ _
  have hInjC : ∀ᶠ i in U, ∀ m m', φ i (c m) = φ i (c m') ↔ c m = c m' :=
    eventually_all.mpr fun m => eventually_all.mpr fun m' => hφ.eventually_eq_iff _ _
  have hDisjBC : ∀ᶠ i in U, ∀ m j, φ i (c m) ≠ φ i (b j) :=
    eventually_all.mpr fun m => eventually_all.mpr fun j => hφ.eventually_ne2 (hcb m j)
  have hEvalEq : ∀ m, ∀ᶠ i in U, fiberSum (X i) (φ i (c m)) (fun Q => Q.val (Φ i η)) =
      φ i (fiberSum X₀ (c m) fun P => P.val η) := fun m =>
    (hFiniteFibre I U k₀ F₀ k F φ Φ hL X₀ X sp hx hSpanPow).1 (c m) _ _ fun P => hSpanPow.val P η
  have hres : ∀ m, fiberSum X₀ (c m) (fun P => P.val η) = ∑ j, fiberResidueSum X₀ (b j) η / (c m - b j) := fun m =>
    (hFirstStep k₀ F₀ X₀ s b hb η hη).2 (c m) fun ⟨j, hj⟩ => hcb m j hj.symm
  have hSumEq : ∀ m, ∀ᶠ i in U, φ i (∑ j, fiberResidueSum X₀ (b j) η / (c m - b j)) =
      ∑ j, φ i (fiberResidueSum X₀ (b j) η) / (φ i (c m) - φ i (b j)) := fun m => by
    filter_upwards [hφ.sum2 Finset.univ fun j => fiberResidueSum X₀ (b j) η / (c m - b j),
      eventually_all.mpr fun j => hφ.isBetweenAt_of_affine (fiberResidueSum X₀ (b j) η) (c m - b j),
      eventually_all.mpr fun j => hφ.sub2 (c m) (b j)] with i h1 h2 h3
    rw [h1]
    exact Finset.sum_congr rfl fun j _ => by rw [h2 j, h3 j]
  have key : ∀ᶠ i in U, ∀ j, fiberResidueSum (X i) (φ i (b j)) (Φ i η) = φ i (fiberResidueSum X₀ (b j) η) := by
    filter_upwards [hEventuallyProp, hPhiMem, hInjB, hInjC, hDisjBC, eventually_all.mpr hEvalEq, eventually_all.mpr hSumEq]
      with i h1 h2 h3 h4 h5 hResidue19 h7
    have hb' : Function.Injective fun j => φ i (b j) := fun j j' h => hb.inj ((h3 j j').mp h)
    have hc' : Function.Injective fun m => φ i (c m) := fun m m' h => hc ((h4 m m').mp h)
    have hsum : ∀ m, ∑ j, (fiberResidueSum (X i) (φ i (b j)) (Φ i η) - φ i (fiberResidueSum X₀ (b j) η)) /
        (φ i (c m) - φ i (b j)) = 0 := by
      intro m
      have e1 : fiberSum (X i) (φ i (c m)) (fun Q => Q.val (Φ i η)) =
          ∑ j, fiberResidueSum (X i) (φ i (b j)) (Φ i η) / (φ i (c m) - φ i (b j)) :=
        (hFirstStep k (F i) (X i) s _ h1 (Φ i η) h2).2 (φ i (c m)) fun ⟨j, hj⟩ => h5 m j hj.symm
      simp only [sub_div, Finset.sum_sub_distrib]
      rw [← e1, ← h7 m, ← hres m, hResidue19 m, sub_self]
    intro j
    exact sub_eq_zero.mp (congrFun (partial_fraction_coeffs_eq_zero _ _ _ hb' hc' (fun m j => h5 m j) hsum) j)
  filter_upwards [key, hEventuallyProp, hPhiMem, hφ.eventually_map_sum_mul Finset.univ u fun j => fiberResidueSum X₀ (b j) η] with i h1 h2 h3 h4
  have e1 : pair2 (X i) (fun j => φ i (b j)) (fun j => φ i (u j)) (Φ i η) =
      ∑ j, φ i (u j) * fiberResidueSum (X i) (φ i (b j)) (Φ i η) := (hTRpow k (F i) (X i) s _ h2 (Φ i η) h3).2.2.2 _
  have e0 : pair2 X₀ b u η = ∑ j, u j * fiberResidueSum X₀ (b j) η := (hTRpow k₀ F₀ X₀ s b hb η hη).2.2.2 u
  rw [e1, e0, h4]
  exact Finset.sum_congr rfl fun j _ => by rw [h1 j]

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers
