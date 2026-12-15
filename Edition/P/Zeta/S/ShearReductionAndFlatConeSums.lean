/- Reading edition
Controls coordinate nondegeneracy and modular wraparound under shears, then regroups
finite sums in a flat subcone into marked pairs and remaining coordinates.
-/

module

public import P.Zeta.S.ShearedBoxFamilies
public import P.ZeroEstimates.P.PlainLimitApproximationDefinitions
public import P.Zeta.S.SinglePlaneExpansionDistribution
public import P.ZeroEstimates.L.LayerDecompositionAndFlatSubconeAlgebra
public import P.ZeroEstimates.R.RationalApproximantToleranceEnlargement

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.ShearReductionBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.TransferCertificate

private theorem measure_mono4 {A B : SampleDomain → Prop} (h : ∀ ω, A ω → B ω) : prob A ≤ prob B := by
  unfold prob
  exact measureReal_mono (fun ω hω => h ω hω)

private theorem measure_or_le_add2 (A B : SampleDomain → Prop) : prob (fun ω => A ω ∨ B ω) ≤ prob A + prob B := by
  unfold prob
  exact measureReal_union_le _ _

private theorem nondegenerate_eval4 {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ} [∀ α, NeZero (q α)]
    {Z : SampleDomain → ∀ α, ZMod (q α)} (hDataZ : Uniform2 Z) (α : τ) : Uniform2 fun o => Z o α := by
  have hb : isBalancedMap (Pi.evalAddMonoidHom (fun β => ZMod (q β)) α) :=
    uniform_fibers_surjective_add_hom _ (fun y => ⟨Function.update 0 α y, by simp⟩)
  exact hDataZ.comp hb

private theorem zmod_measure_le_card_div {n : ℕ} [NeZero n] {P : ZMod n → Prop} (s : Finset ℕ)
    (h : ∀ y, P y → y.val ∈ s) : FiniteEntropy.prob P ≤ (s.card : ℝ) / n := by
  classical
  unfold FiniteEntropy.prob
  rw [ZMod.card]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply div_le_div_of_nonneg_right _ hn.le
  exact_mod_cast Finset.card_le_card_of_injOn (fun y : ZMod n => y.val)
    (fun y hy => h y (Finset.mem_filter.mp hy).2)
    (fun y _ z _ hyz => ZMod.val_injective n hyz)

theorem error_bound_le_half_inv {T M : ℝ} (hT : 100 ≤ T) (hM : T ≤ M) :
    hKBound6 (2 * (3 * (M ^ 4)⁻¹)) T ≤ M⁻¹ / 2 := by
  have hMPos : 0 < M := by linarith
  unfold hKBound6
  have r : (2 * (3 * (M ^ 4)⁻¹)) ^ ((3 : ℝ) / 4) ≤ 6 * (M ^ 3)⁻¹ := by
    rw [show 2 * (3 * (M ^ 4)⁻¹) = 6 * (M ^ 4)⁻¹ by ring, Real.mul_rpow (by norm_num) (by positivity)]
    have e1 : (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 := by
      calc (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 6 := Real.rpow_one 6
    have e2 : ((M ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (M ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast M 4, ← Real.rpow_mul hMPos.le]
      norm_num
    rw [e2]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hInvMFourthMulTBound : 2 * (3 * (M ^ 4)⁻¹) * T ≤ 6 * (M ^ 3)⁻¹ := by
    have h1 : 2 * (3 * (M ^ 4)⁻¹) * T = 6 * (M ^ 3)⁻¹ * (T / M) := by field_simp; ring
    have h2 : T / M ≤ 1 := by rw [div_le_one hMPos]; exact hM
    rw [h1]
    have h3 : 0 ≤ 6 * (M ^ 3)⁻¹ := by positivity
    nlinarith
  have hHalfInvMSqEq : (M⁻¹ / 2) ^ 2 = (M ^ 3)⁻¹ * (M / 4) := by field_simp; ring
  rw [hHalfInvMSqEq]
  have h3 : 0 < (M ^ 3)⁻¹ := by positivity
  have h4 := mul_le_mul_of_nonneg_left (show (24 : ℝ) ≤ M / 4 by linarith) h3.le
  nlinarith

private theorem measure_shear_wrap_le_inv2 {σ : Type} [Fintype σ] [DecidableEq σ] {Pl Rest : Type} (e : PairDecomposition Pl Rest σ) (π : Pl) {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {u : ℤ} {H K : ℝ} (hK : 0 < K) (hu : (|u| : ℝ) ≤ H)
    (hQ : H * K * Q (e.lo π) ≤ Q (e.up π)) {B : SampleDomain → Box Q} (hB : Uniform2 B) :
    prob (fun o => ((e.shearMatrix u (B o) (e.up π)).val : ℤ) ≠
      ((B o (e.up π)).val : ℤ) + u * ((B o (e.lo π)).val : ℤ)) ≤ K⁻¹ := by
  classical
  have hUpperBNondeg : Uniform2 fun o => B o (e.up π) := nondegenerate_eval4 hB _
  have hUpperQPos : (0 : ℝ) < Q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hm : ((u.natAbs : ℕ) : ℝ) ≤ H := by rw [Nat.cast_natAbs]; exact_mod_cast hu
  have hfin : ((u.natAbs * Q (e.lo π) : ℕ) : ℝ) / (Q (e.up π) : ℕ) ≤ K⁻¹ := by
    push_cast
    have hScaledLowerQLeUpper : (u.natAbs : ℝ) * Q (e.lo π) * K ≤ Q (e.up π) := by
      calc (u.natAbs : ℝ) * Q (e.lo π) * K ≤ H * Q (e.lo π) * K := by gcongr
        _ = H * K * Q (e.lo π) := by ring
        _ ≤ Q (e.up π) := hQ
    rw [div_le_iff₀ hUpperQPos]
    have := mul_le_mul_of_nonneg_right hScaledLowerQLeUpper (inv_nonneg.mpr hK.le)
    rw [mul_assoc, mul_inv_cancel₀ hK.ne', mul_one] at this
    nlinarith
  rcases le_or_gt 0 u with h0 | h0
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have key : ∀ Z : Box Q, ¬ (Q (e.up π) ≤ (Z (e.up π)).val + m * Q (e.lo π)) →
        ((e.shearMatrix (m : ℤ) Z (e.up π)).val : ℤ) = ((Z (e.up π)).val : ℤ) + (m : ℤ) * ((Z (e.lo π)).val : ℤ) := by
      intro Z hDataZ
      rw [not_le] at hDataZ
      have hxl : (Z (e.lo π)).val < Q (e.lo π) := ZMod.val_lt _
      have hMulValLeMulQ2 : m * (Z (e.lo π)).val ≤ m * Q (e.lo π) := Nat.mul_le_mul_left _ hxl.le
      have hlt : (Z (e.up π)).val + m * (Z (e.lo π)).val < Q (e.up π) := by linarith
      rw [e.shear_matrix_up]
      have hc : Z (e.up π) + ((((m : ℤ) * ((Z (e.lo π)).val : ℤ) : ℤ)) : ZMod (Q (e.up π))) =
          (((((Z (e.up π)).val + m * (Z (e.lo π)).val : ℕ) : ℤ)) : ZMod (Q (e.up π))) := by
        push_cast; simp
      rw [hc, ZMod.val_intCast, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)]
      push_cast; ring
    calc _ ≤ prob (fun o => Q (e.up π) ≤ (B o (e.up π)).val + m * Q (e.lo π)) :=
          measure_mono4 (fun o h => by by_contra h'; exact h (key _ h'))
      _ = FiniteEntropy.prob (fun y : ZMod (Q (e.up π)) => Q (e.up π) ≤ y.val + m * Q (e.lo π)) :=
          Locality.prob_uniform_pred hUpperBNondeg (fun y => Q (e.up π) ≤ y.val + m * Q (e.lo π))
      _ ≤ ((Finset.Ico (Q (e.up π) - m * Q (e.lo π)) (Q (e.up π))).card : ℝ) / (Q (e.up π) : ℕ) :=
          zmod_measure_le_card_div _ (fun y hy => Finset.mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr hy, ZMod.val_lt y⟩)
      _ ≤ ((Int.natAbs (m : ℤ) * Q (e.lo π) : ℕ) : ℝ) / (Q (e.up π) : ℕ) := by
          rw [Nat.card_Ico, Int.natAbs_natCast]
          gcongr
          exact tsub_tsub_le
      _ ≤ K⁻¹ := hfin
  · obtain ⟨m, hm'⟩ : ∃ m : ℕ, u = -(m : ℤ) := ⟨u.natAbs, by omega⟩
    have key : ∀ Z : Box Q, ¬ ((Z (e.up π)).val < m * Q (e.lo π)) →
        ((e.shearMatrix u Z (e.up π)).val : ℤ) = ((Z (e.up π)).val : ℤ) + u * ((Z (e.lo π)).val : ℤ) := by
      intro Z hDataZ
      rw [not_lt] at hDataZ
      have hxl : (Z (e.lo π)).val < Q (e.lo π) := ZMod.val_lt _
      have hMulValLeMulQ2 : m * (Z (e.lo π)).val ≤ m * Q (e.lo π) := Nat.mul_le_mul_left _ hxl.le
      have hUpperValLtQ : (Z (e.up π)).val < Q (e.up π) := ZMod.val_lt _
      rw [e.shear_matrix_up]
      have hc : Z (e.up π) + (((u * ((Z (e.lo π)).val : ℤ) : ℤ)) : ZMod (Q (e.up π))) =
          (((((Z (e.up π)).val : ℤ) + u * ((Z (e.lo π)).val : ℤ) : ℤ)) : ZMod (Q (e.up π))) := by
        push_cast; simp
      have hlo : (0 : ℤ) ≤ ((Z (e.up π)).val : ℤ) + u * ((Z (e.lo π)).val : ℤ) := by
        rw [hm']
        have : ((m * (Z (e.lo π)).val : ℕ) : ℤ) ≤ ((Z (e.up π)).val : ℤ) := by exact_mod_cast hMulValLeMulQ2.trans hDataZ
        push_cast at this
        linarith
      have hhi : ((Z (e.up π)).val : ℤ) + u * ((Z (e.lo π)).val : ℤ) < (Q (e.up π) : ℤ) := by
        rw [hm']
        have : (0 : ℤ) ≤ (m : ℤ) * ((Z (e.lo π)).val : ℤ) := by positivity
        have h2 : ((Z (e.up π)).val : ℤ) < (Q (e.up π) : ℤ) := by exact_mod_cast hUpperValLtQ
        linarith
      rw [hc, ZMod.val_intCast, Int.emod_eq_of_lt hlo hhi]
    have hNatAbsUEqM : Int.natAbs u = m := by rw [hm']; simp
    calc _ ≤ prob (fun o => (B o (e.up π)).val < m * Q (e.lo π)) :=
          measure_mono4 (fun o h => by by_contra h'; exact h (key _ h'))
      _ = FiniteEntropy.prob (fun y : ZMod (Q (e.up π)) => y.val < m * Q (e.lo π)) :=
          Locality.prob_uniform_pred hUpperBNondeg (fun y => y.val < m * Q (e.lo π))
      _ ≤ ((Finset.range (m * Q (e.lo π))).card : ℝ) / (Q (e.up π) : ℕ) :=
          zmod_measure_le_card_div _ (fun y hy => Finset.mem_range.mpr hy)
      _ ≤ ((Int.natAbs u * Q (e.lo π) : ℕ) : ℝ) / (Q (e.up π) : ℕ) := by
          rw [Finset.card_range, hNatAbsUEqM]
      _ ≤ K⁻¹ := hfin

theorem box_coord_nondegenerate {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ} [∀ α, NeZero (q α)]
    {Z : SampleDomain → ∀ α, ZMod (q α)} (hDataZ : Uniform2 Z) (α : τ) : Uniform2 fun o => Z o α :=
  nondegenerate_eval4 hDataZ α

variable {Pl Rest σ : Type}

theorem sheared_coord_nondegenerate [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (u : ℤ) {B : SampleDomain → Box Q} (hB : Uniform2 B) (α : σ) : Uniform2 fun o => e.shearMatrix u (B o) α :=
  nondegenerate_eval4 (TransferCertificate.nondegenerate_comp_balanced (e.shear_matrix_balanced u) B hB) α

theorem lo_not_upper (e : PairDecomposition Pl Rest σ) (π : Pl) : ¬ e.IsUpperIndex (e.lo π) := by
  rintro ⟨π', h⟩
  have := e.injective h
  simp at this

theorem rest_not_upper (e : PairDecomposition Pl Rest σ) (j : Rest) : ¬ e.IsUpperIndex (e (.inr j)) := by
  rintro ⟨π', h⟩
  have := e.injective h
  simp at this

theorem shear_uniform_modulus_pair {m : ℕ} [NeZero m] (e : PairDecomposition Pl Rest σ) (u : ℤ) (X : σ → ZMod m) (π : Pl) :
    e.shearMatrix (q := fun _ => m) u X (e.up π) = X (e.up π) + (u : ZMod m) * X (e.lo π) := by
  rw [e.shear_matrix_up]
  push_cast
  simp

theorem exists_approximation_with_bounds [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] (e : PairDecomposition Pl Rest σ) {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {u : ℤ} {H K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ) (hu : (|u| : ℝ) ≤ H)
    (hQ : ∀ π, H * K * Q (e.lo π) ≤ Q (e.up π)) {B : SampleDomain → Box Q} (hB : Uniform2 B) {E : σ → SampleDomain → ZMod m}
    (hE : Bounds5 τ E (fun α => lift2 fun o => B o α)) :
    Uniform2 (fun o α => e.shearMatrix (q := fun _ => m) u (fun β => E β o) α) ∧
      ∀ α, prob (fun o => e.shearMatrix (q := fun _ => m) u (fun β => E β o) α ≠
        project2 m (lift2 fun o => e.shearMatrix u (B o) α) o) ≤ 2 * τ + K⁻¹ := by
  classical
  refine ⟨TransferCertificate.nondegenerate_comp_balanced (e.shear_matrix_balanced (q := fun _ => m) u) (fun o β => E β o) hE.1,
    fun α => ?_⟩
  have hK' : 0 ≤ K⁻¹ := inv_nonneg.2 hK.le
  by_cases affine_height_linear_forms_le_add_const : e.IsUpperIndex α
  · obtain ⟨π, rfl⟩ := affine_height_linear_forms_le_add_const
    calc _ ≤ prob (fun o => (E (e.up π) o ≠ project2 m (lift2 fun o => B o (e.up π)) o ∨
              E (e.lo π) o ≠ project2 m (lift2 fun o => B o (e.lo π)) o) ∨
              ((e.shearMatrix u (B o) (e.up π)).val : ℤ) ≠
                ((B o (e.up π)).val : ℤ) + u * ((B o (e.lo π)).val : ℤ)) := by
          refine measure_mono4 fun o h => ?_
          by_contra hn
          simp only [not_or, not_not] at hn
          obtain ⟨⟨h1, h2⟩, h3⟩ := hn
          apply h
          rw [shear_uniform_modulus_pair]
          simp only [project2, lift2] at h1 h2 ⊢
          rw [h1, h2, h3]
          push_cast
          ring
      _ ≤ (τ + τ) + K⁻¹ :=
          (measure_or_le_add2 _ _).trans (add_le_add ((measure_or_le_add2 _ _).trans (add_le_add (hE.2 _) (hE.2 _)))
            (measure_shear_wrap_le_inv2 e π hK hu (hQ π) hB))
      _ = 2 * τ + K⁻¹ := by ring
  · have h1 : ∀ o, e.shearMatrix (q := fun _ => m) u (fun β => E β o) α = E α o := fun o =>
      e.shear_matrix_of_not_upper u _ α affine_height_linear_forms_le_add_const
    have h2 : (fun o => e.shearMatrix u (B o) α) = fun o => B o α :=
      funext fun o => e.shear_matrix_of_not_upper u _ α affine_height_linear_forms_le_add_const
    simp only [h1, h2]
    linarith [hE.2 α]

theorem dist_finset_box_sum_le_sum_dist7 {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {ι : Type} (s : Finset ι)
    (u v : ι → X) : dist (coneSum s u) (coneSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold coneSum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add le_rfl ih)

section Flat

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {𝒦 : Set W.M.F}

theorem finset_box_sum_sum_type (h : FlatSubcone 𝒦) {A C : Type} [Fintype A] [Fintype C] (g : A ⊕ C → W.M.F)
    (hg : ∀ x, g x ∈ 𝒦) :
    coneSum Finset.univ g = coneSum Finset.univ (fun a => g (Sum.inl a)) ⊞₂ coneSum Finset.univ (fun c => g (Sum.inr c)) := by
  classical
  have hU : (Finset.univ : Finset (A ⊕ C)) =
      Finset.univ.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr := by
    ext x
    cases x <;> simp
  have hd : Disjoint (Finset.univ.map (Function.Embedding.inl : A ↪ A ⊕ C))
      (Finset.univ.map (Function.Embedding.inr : C ↪ A ⊕ C)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.inl_apply,
      Function.Embedding.inr_apply] at hx hx'
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨c, hc⟩ := hx'
    exact Sum.inr_ne_inl hc
  rw [hU, ZeroEstimates.Cone.ProfileLayerDecomposition.finset_box_sum_union h hd (fun x _ => hg x),
    DigitPartitionGeometry.cone_sum_map h _ (fun x _ => hg _), DigitPartitionGeometry.cone_sum_map h _ (fun x _ => hg _)]
  rfl

theorem finset_box_sum_fin_two (h : FlatSubcone 𝒦) (u : Fin 2 → W.M.F) (hu : ∀ i, u i ∈ 𝒦) :
    coneSum Finset.univ u = u 0 ⊞₂ u 1 := by
  have hU : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := by decide
  rw [hU, ZeroEstimates.Cone.ProfileLayerDecomposition.finset_box_sum_insert h (by decide) (fun i _ => hu i)]
  congr 1
  unfold coneSum
  simp

theorem finset_box_sum_marked_pairs (h : FlatSubcone 𝒦) {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ]
    (e : PairDecomposition Pl Rest σ) (f : σ → W.M.F) (hf : ∀ α, f α ∈ 𝒦) :
    coneSum Finset.univ f =
      coneSum Finset.univ (Sum.elim (fun π => f (e.up π) ⊞₂ f (e.lo π)) (fun i => f (e (Sum.inr i)))) := by
  classical
  have h1 : coneSum Finset.univ f = coneSum Finset.univ (fun x => f (e x)) := by
    rw [← Finset.map_univ_equiv e, DigitPartitionGeometry.cone_sum_map h e.toEmbedding (fun i _ => hf _)]
    rfl
  have hmem : ∀ x, Sum.elim (fun π => f (e.up π) ⊞₂ f (e.lo π)) (fun i => f (e (Sum.inr i))) x ∈ 𝒦 := by
    intro x
    cases x with
    | inl π => exact h.box _ (hf _) _ (hf _)
    | inr i => exact hf _
  rw [h1, finset_box_sum_sum_type h _ (fun x => hf _), finset_box_sum_sum_type h _ hmem]
  congr 1
  rw [← Finset.univ_product_univ, ZeroEstimates.Cone.ProfileLayerDecomposition.finset_box_sum_product h _ _ (fun q => hf _)]
  refine DigitPartitionGeometry.finsetBoxSum_congr fun π _ => ?_
  rw [finset_box_sum_fin_two h _ (fun i => hf _)]
  rfl

end Flat

end ZetaTheory.IsAdmissibleZeta.ShearReductionBounds
