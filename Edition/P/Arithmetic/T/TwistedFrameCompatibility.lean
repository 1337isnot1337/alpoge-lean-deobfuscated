/- Reading edition
Derives a compatibility property for a frame twisted by an automorphism σ, assembling
standard, local and derivation inputs after establishing characteristic zero of the field.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

theorem sigma_twist_compatibility : FixedPlaceOrderStep := by
  intro cl hK hD hL k F _ _ _ hc X σ R e e' i hσ s hs
  have := hc.charZero3
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have hloc := (hK k F X).1
  have hz := R.order_uniformizer cl.valNeZero
  have hR := R.uniformizer_ne_zero4 cl.valNeZero
  set z := R.uniformizer5
  have h0 := (X.canonical_order_eq_neg_order_deriv cl.valZero cl.valMul2 cl.valInv cl.valSub2 R hz).1
  obtain ⟨hL2, -⟩ := hL k F X.D (X.D z)⁻¹ (z ^ (-e)) (z ^ (-e')) i s hs.2
  have hδ : ((X.D z)⁻¹ • X.D) z = 1 := by simp [h0]
  generalize (X.D z)⁻¹ • X.D = δ at hL2 hδ
  have up : ∀ n f, R.OrderAtLeast3 n f → R.OrderAtLeast3 n (σ f) := fun n f h => h.imp (fun h => by simp [h]) fun h => by rwa [hσ]
  have down : ∀ (j : ℕ) n f, R.OrderAtLeast3 n f → R.OrderAtLeast3 (n - j) (δ^[j] f) := fun j n f h => by
    induction j with
    | zero => simpa using h
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have := ((hD k F X R z hz).1 0 _ (goodApprox_zero_restrictScalars δ)).1 0 (by norm_num)
        (Or.inr (by simp [hδ, R.order_one13 cl.existence3])) _ _ ih
      exact R.bounded_mono232 (by push_cast; omega) this
  have hε : ∀ j : ℕ, R.OrderAtLeast3 j ((σ z - z) ^ j) := fun j => by
    induction j with
    | zero => exact Or.inr (by simp [R.order_one13 cl.existence3])
    | succ j ih =>
      rw [pow_succ]
      exact R.bounded_mul67 cl.existence3 ih (R.bounded_sub8 cl.existence3 cl.dualSpan (up _ _ (Or.inr hz.ge)) (Or.inr hz.ge))
  let π := Algebra.TensorProduct.productMap (AlgHom.id k F) σ
  let T : F ⊗[k] F →ₗ[k] F := π.toLinearMap -
    ∑ j ∈ Finset.range i, ((j.factorial : k)⁻¹) • LinearMap.mulRight k ((σ z - z) ^ j) ∘ₗ jetMap δ j
  have hT : ∀ s, T s = π s - ∑ j ∈ Finset.range i, algebraMap k F (j.factorial : k)⁻¹ * (jetMap δ j s * (σ z - z) ^ j) :=
    fun s => by simp [T, LinearMap.sum_apply, Algebra.smul_def]
  have hTLinear : ∀ u f, T (u ⊗ₜ f) = u * T (1 ⊗ₜ f) := fun u f => by
    simp only [hT, castIntegralMatrix_tmul, π, Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, mul_sub, Finset.mul_sum,
      one_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hIterDeriv : ∀ m j : ℕ, δ^[j] (z ^ m) = m.descFactorial j * z ^ (m - j) := fun m j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, Nat.descFactorial_succ, Derivation.leibniz, Derivation.leibniz_pow, hδ]
      simp [Nat.sub_sub]
      ring
  have mono : ∀ m < i, T (1 ⊗ₜ (z ^ m)) = 0 := fun m hm => by
    have e1 : π (1 ⊗ₜ (z ^ m)) = (σ z - z + z) ^ m := by simp [π]
    rw [hT, e1, add_pow, sub_eq_zero, Finset.sum_subset (Finset.range_subset_range.2 (by omega : m + 1 ≤ i))
      fun j _ hj => by simp [Nat.choose_eq_zero_of_lt (by simpa using hj : m < j)]]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (j.factorial : F) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    rw [castIntegralMatrix_tmul, hIterDeriv, Nat.descFactorial_eq_factorial_mul_choose, map_inv₀, map_natCast]
    push_cast
    field_simp
  have taylor : ∀ d m : ℕ, m + d = i → ∀ f, R.OrderAtLeast3 m f → R.OrderAtLeast3 i (T (1 ⊗ₜ f)) := by
    intro d
    induction d with
    | zero =>
      rintro m rfl f hf
      rw [hT]
      refine R.bounded_sub8 cl.existence3 cl.dualSpan (by simpa [π] using up _ _ hf) (R.bounded_sum27 cl.dualSpan _ _ _ fun j _ => ?_)
      have := R.bounded_mul67 cl.existence3 (R.ordGe_zero_algebraMap cl.valZero (j.factorial : k)⁻¹)
        (R.bounded_mul67 cl.existence3 (down j _ _ hf) (hε j))
      rw [castIntegralMatrix_tmul, one_mul]
      exact R.bounded_mono232 (by simp) this
    | succ d ih =>
      intro m hm f hf
      have hp : R.order3 (z ^ m) = m := by rw [R.order_pow18 cl.existence3 hR, hz, mul_one]
      have h1 : R.OrderAtLeast3 0 (f * (z ^ m)⁻¹) := by
        simpa using R.bounded_mul67 cl.existence3 hf (Or.inr (by rw [R.valuation_order_inv cl.existence3 (pow_ne_zero _ hR), hp]) :
          R.OrderAtLeast3 (-m) (z ^ m)⁻¹)
      have h2 := R.bounded_mul67 cl.existence3 (R.sub_val_upperTail_one cl h1) (Or.inr hp.ge)
      rw [sub_mul, inv_mul_cancel_right₀ (pow_ne_zero _ hR), ← Algebra.smul_def] at h2
      have := ih (m + 1) (by omega) _ (R.bounded_mono232 (by push_cast; omega) h2)
      rwa [tmul_sub, tmul_smul, map_sub, map_smul, mono m (by omega), smul_zero, sub_zero] at this
  have hValPow : ∀ n : ℤ, R.OrderAtLeast3 n (z ^ n) := fun n => Or.inr (by rw [R.order_zpow2 cl.existence3 hR, hz, mul_one])
  have h1 := box_induction_on (p := fun s => R.OrderAtLeast3 i (T s))
    (fun u hu q hq => by
      rw [hTLinear]
      simpa using R.bounded_mul67 cl.existence3 ((hloc _ _ _).1 hu) (taylor i 0 (by simp) q ((hloc _ _ _).1 hq)))
    (fun s s' h h' => by rw [map_add]; exact cl.dualSpan k F R _ _ _ h h')
    (tmul_mul_mem_box (W := orderFiltration R 0) (W' := orderFiltration R 0)
      (fun f hf => (hloc _ _ _).2 (by simpa using R.bounded_mul67 cl.existence3 (hValPow (-e)) ((hloc _ _ _).1 hf)))
      (fun f hf => (hloc _ _ _).2 (by simpa using R.bounded_mul67 cl.existence3 (hValPow (-e')) ((hloc _ _ _).1 hf))) hs.1 :
        (z ^ (-e)) ⊗ₜ[k] (z ^ (-e')) * s ∈ _)
  rw [hT, Finset.sum_eq_zero fun j hj => by rw [mem_jet_filtration_iff.1 hL2 j (Finset.mem_range.1 hj), zero_mul, mul_zero],
    sub_zero] at h1
  have h2 := R.bounded_mul67 cl.existence3 (R.bounded_mul67 cl.existence3 (hValPow e) (up _ _ (hValPow e'))) h1
  have e2 : z ^ e * σ (z ^ e') = π ((z ^ e) ⊗ₜ (z ^ e')) := rfl
  rwa [e2, ← map_mul, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, ← zpow_add₀ hR, ← zpow_add₀ hR,
    add_neg_cancel, add_neg_cancel, zpow_zero, ← Algebra.TensorProduct.one_def, one_mul] at h2

end ArithmeticCore.ValuedFunctionFields.riemannRoch
