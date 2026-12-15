/- Reading edition
Develops basic tools for tensor products of subspaces and spanned sets, orthonormal frames
for a valuation-valued norm, the negative-log dimension, vanishing filtrations from
iterated derivations, and the additive index weight of divisors.
-/

import P.Arithmetic.T.TensorNormsAndSquareModels
import P.Arithmetic.R.ReductionMapsAndBranchLocalOrders

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal

section Linear
variable {k V V' : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

theorem tmul_mem_box {U : Submodule k V} {U' : Submodule k V'} {u : V} {q : V'} (hu : u ∈ U) (hq : q ∈ U') :
    u ⊗ₜ[k] q ∈ box U U' := Submodule.apply_mem_map₂ (TensorProduct.mk k V V') hu hq

theorem box_induction_on {U : Submodule k V} {U' : Submodule k V'} {p : V ⊗[k] V' → Prop}
    (tmul : ∀ u ∈ U, ∀ q ∈ U', p (u ⊗ₜ[k] q)) (add : ∀ s t, p s → p t → p (s + t)) {s : V ⊗[k] V'}
    (hs : s ∈ box U U') : p s := by
  refine Submodule.iSup_induction _ (motive := p) hs ?_ ?_ add
  · rintro u _ ⟨q, hq, rfl⟩
    exact tmul u u.2 q hq
  · simpa using tmul 0 U.zero_mem 0 U'.zero_mem

theorem box_mono {U W : Submodule k V} {U' W' : Submodule k V'} (h : U ≤ W) (h' : U' ≤ W') : box U U' ≤ box W W' :=
  Submodule.map₂_le_map₂ h h'

theorem mem_box_top (s : V ⊗[k] V') : s ∈ box (⊤ : Submodule k V) (⊤ : Submodule k V') := by
  induction s using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul u q => exact tmul_mem_box trivial trivial
  | add s t hs ht => exact Submodule.add_mem _ hs ht

theorem tmul_mem_sums {A : Set V} {A' : Set V'} {u : V} {q : V'} (hu : u ∈ A) (hq : q ∈ A') :
    u ⊗ₜ[k] q ∈ tensorClosure k A A' := AddSubgroup.subset_closure ⟨u, hu, q, hq, rfl⟩

theorem sums_induction_on {A : Set V} {A' : Set V'} {p : V ⊗[k] V' → Prop}
    (tmul : ∀ u ∈ A, ∀ q ∈ A', p (u ⊗ₜ[k] q)) (zero : p 0) (add : ∀ s t, p s → p t → p (s + t))
    (neg : ∀ s, p s → p (-s)) {s : V ⊗[k] V'} (hs : s ∈ tensorClosure k A A') : p s := by
  induction hs using AddSubgroup.closure_induction with
  | mem _ h => obtain ⟨u, hu, q, hq, rfl⟩ := h; exact tmul u hu q hq
  | zero => exact zero
  | add s t _ _ hs ht => exact add s t hs ht
  | neg s _ hs => exact neg s hs

theorem tensor_closure_mono {A B : Set V} {A' B' : Set V'} (h : A ⊆ B) (h' : A' ⊆ B') : tensorClosure k A A' ≤ tensorClosure k B B' :=
  AddSubgroup.closure_mono (Set.image2_subset h h')

variable {b : Valuation k ℝ≥0} {ν : V → ℝ≥0} {r : ℕ} {e : Fin r → V}

theorem norm_zero_of_isOrthonormal (h : IsOrthonormal2 b ν e) : ν 0 = 0 := by
  have := h 0
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, map_zero] at this
  rw [this]
  exact le_antisymm (Finset.sup_le fun _ _ => le_rfl) zero_le

theorem norm_smul_frame_eq (h : IsOrthonormal2 b ν e) (c : k) (l : Fin r) : ν (c • e l) = b c := by
  classical
  have := h (Pi.single l c)
  rw [Finset.sum_eq_single l (fun m _ hm => by simp [hm]) (by simp), Pi.single_eq_same] at this
  rw [this]
  refine le_antisymm (Finset.sup_le fun m _ => ?_) ?_
  · by_cases hm : m = l
    · subst hm; simp
    · simp [hm]
  · simpa using Finset.le_sup (f := fun m => b ((Pi.single l c : Fin r → k) m)) (Finset.mem_univ l)

theorem norm_frame_eq_one (h : IsOrthonormal2 b ν e) (l : Fin r) : ν (e l) = 1 := by simpa using norm_smul_frame_eq h 1 l

theorem valuation_coeff_le_norm_sum2 (h : IsOrthonormal2 b ν e) (a : Fin r → k) (l : Fin r) : b (a l) ≤ ν (∑ m, a m • e m) := by
  rw [h a]
  exact Finset.le_sup (f := fun m => b (a m)) (Finset.mem_univ l)

theorem linearIndependent_of_isOrthonormal (h : IsOrthonormal2 b ν e) : LinearIndependent k e := by
  rw [Fintype.linearIndependent_iff]
  intro a ha l
  have := valuation_coeff_le_norm_sum2 h a l
  rw [ha, norm_zero_of_isOrthonormal h] at this
  simpa using this

end Linear

theorem neg_log_mul {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) : size2 (x * y) = size2 x + size2 y := by
  unfold size2
  rw [NNReal.coe_mul, Real.log_mul (by simpa using hx) (by simpa using hy)]
  ring

theorem neg_log_pow (x : ℝ≥0) (n : ℕ) : size2 (x ^ n) = n * size2 x := by
  unfold size2
  rw [NNReal.coe_pow, Real.log_pow]
  ring

theorem neg_log_antitone_of_ne_zero {x y : ℝ≥0} (hx : x ≠ 0) (h : x ≤ y) : size2 y ≤ size2 x :=
  neg_le_neg (Real.log_le_log (by simpa using pos_iff_ne_zero.2 hx) (by exact_mod_cast h))

theorem neg_log_one : size2 1 = 0 := by simp [size2]

theorem neg_log_nonneg_of_le_one {x : ℝ≥0} (h : x ≤ 1) : 0 ≤ size2 x :=
  neg_nonneg.2 (Real.log_nonpos x.2 (by exact_mod_cast h))

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem castIntegralMatrix_tmul (D : Derivation k F F) (i : ℕ) (u q : F) : jetMap D i (u ⊗ₜ[k] q) = u * D^[i] q := by
  simp [jetMap, Module.End.pow_apply]

theorem castIntegralMatrix_smul (D : Derivation k F F) (i : ℕ) (f : F) (s : F ⊗[k] F) : jetMap D i (f • s) = f * jetMap D i s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul u q => rw [smul_tmul', castIntegralMatrix_tmul, castIntegralMatrix_tmul, smul_eq_mul, mul_assoc]
  | add s t hs ht => rw [smul_add, map_add, map_add, hs, ht, mul_add]

theorem mem_jet_filtration_iff {D : Derivation k F F} {i : ℕ} {s : F ⊗[k] F} : s ∈ jetFiltration D i ↔ ∀ j < i, jetMap D j s = 0 := by
  simp [jetFiltration, Submodule.mem_iInf]

theorem jet_filtration_zero (D : Derivation k F F) : jetFiltration D 0 = ⊤ := by
  ext s
  simp [mem_jet_filtration_iff]

theorem vanishing_set_succ (D : Derivation k F F) (i : ℕ) : jetFiltration D (i + 1) = jetFiltration D i ⊓ LinearMap.ker (jetMap D i) := by
  ext s
  simp only [mem_jet_filtration_iff, Submodule.mem_inf, LinearMap.mem_ker, Nat.lt_succ_iff_lt_or_eq]
  exact ⟨fun h => ⟨fun j hj => h j (Or.inl hj), h i (Or.inr rfl)⟩,
    fun h j hj => hj.elim (h.1 j) fun e => e ▸ h.2⟩

theorem vanishing_set_antitone (D : Derivation k F F) {i j : ℕ} (h : i ≤ j) : jetFiltration D j ≤ jetFiltration D i :=
  fun _ hs => mem_jet_filtration_iff.2 fun m hm => mem_jet_filtration_iff.1 hs m (hm.trans_le h)

theorem smul_mem_vanishing_set {D : Derivation k F F} {i : ℕ} (f : F) {s : F ⊗[k] F} (hs : s ∈ jetFiltration D i) : f • s ∈ jetFiltration D i :=
  mem_jet_filtration_iff.2 fun j hj => by rw [castIntegralMatrix_smul, mem_jet_filtration_iff.1 hs j hj, mul_zero]

theorem smul_eq_tmul_one_mul (f : F) (s : F ⊗[k] F) : f • s = f ⊗ₜ[k] (1 : F) * s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul u q => simp [smul_tmul']
  | add s t hs ht => rw [smul_add, mul_add, hs, ht]

theorem tmul_mul_mem_box {U U' W W' : Submodule k F} {u u' : F} (h : ∀ f ∈ U, u * f ∈ W) (h' : ∀ f ∈ U', u' * f ∈ W')
    {s : F ⊗[k] F} (hs : s ∈ box U U') : u ⊗ₜ[k] u' * s ∈ box W W' := by
  refine box_induction_on (p := fun s => u ⊗ₜ[k] u' * s ∈ box W W') (fun f hf q hq => ?_) (fun s t hs ht => ?_) hs
  · rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact tmul_mem_box (h f hf) (h' q hq)
  · rw [mul_add]
    exact Submodule.add_mem _ hs ht

theorem smul_mem_box_of_mul_mem {U U' W : Submodule k F} {u : F} (h : ∀ f ∈ U, u * f ∈ W) {s : F ⊗[k] F} (hs : s ∈ box U U') :
    u • s ∈ box W U' := by
  rw [smul_eq_tmul_one_mul]
  exact tmul_mul_mem_box h (fun f hf => by simpa using hf) hs

theorem tmul_mul_mem_sums {A A' B B' : Set F} {u u' : F} (h : ∀ f ∈ A, u * f ∈ B) (h' : ∀ f ∈ A', u' * f ∈ B')
    {s : F ⊗[k] F} (hs : s ∈ tensorClosure k A A') : u ⊗ₜ[k] u' * s ∈ tensorClosure k B B' := by
  refine sums_induction_on (p := fun s => u ⊗ₜ[k] u' * s ∈ tensorClosure k B B') (fun f hf q hq => ?_) ?_ (fun s t hs ht => ?_)
    (fun s hs => ?_) hs
  · rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact tmul_mem_sums (h f hf) (h' q hq)
  · simp
  · rw [mul_add]
    exact AddSubgroup.add_mem _ hs ht
  · rw [mul_neg]
    exact AddSubgroup.neg_mem _ hs

theorem degree_add3 (E E' : Divisor2 k F) : (E + E').indexWeight = E.indexWeight + E'.indexWeight :=
  Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl

theorem degree_single7 (P : Place5 k F) (n : ℤ) : Divisor2.indexWeight (Finsupp.single P n) = n := Finsupp.sum_single_index rfl

noncomputable def indexWeightHom : Divisor2 k F →+ ℤ := AddMonoidHom.mk' Divisor2.indexWeight degree_add3

theorem degree_zero2 : Divisor2.indexWeight (0 : Divisor2 k F) = 0 := map_zero (indexWeightHom (k := k) (F := F))

theorem degree_neg2 (E : Divisor2 k F) : (-E).indexWeight = -E.indexWeight := map_neg indexWeightHom E

theorem degree_sub (E E' : Divisor2 k F) : (E - E').indexWeight = E.indexWeight - E'.indexWeight := map_sub indexWeightHom E E'

theorem degree_zsmul2 (n : ℤ) (E : Divisor2 k F) : (n • E).indexWeight = n * E.indexWeight := map_zsmul indexWeightHom n E

theorem place_ext {P P' : Place5 k F} (h : P.R = P'.R) : P = P' := by
  cases P
  cases P'
  congr

theorem goodApprox_zero_restrictScalars (D : Derivation k F F) : ExtendsDerivation (0 : Derivation ℤ k k) (D.restrictScalars ℤ) := fun c => by
  simp

namespace BaseChangeData
variable {X : Frame k F} (Q : BaseChangeData X)

theorem iota_tmul (u q : F) : Q.ι (u ⊗ₜ[k] q) = algebraMap Q.Φ Q.G (Q.i u) * Q.j q := rfl

theorem inclusion_smul (f : F) (s : F ⊗[k] F) : Q.ι (f • s) = Q.i f • Q.ι s := by
  rw [smul_eq_tmul_one_mul, map_mul, iota_tmul, map_one, mul_one, Algebra.smul_def]

end BaseChangeData

end ArithmeticCore.ValuedFunctionFields.riemannRoch
