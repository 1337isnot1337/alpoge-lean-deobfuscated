/- Reading edition
Shows that complex affine similarities preserve lines and circles under inverse images and
uses a growth lift to transfer a distance configuration bound.
-/

module
public import P.Consequences.R.RationalDistanceHeightReductions

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open Complex ArithmeticCore.V.Vojta AuxiliaryLemmas

private theorem dist_affine_eq_norm_mul (c b z w : ℂ) : dist (c * z + b) (c * w + b) = ‖c‖ * dist z w := by
  rw [dist_eq, dist_eq, ← norm_mul]
  congr 1
  ring

private theorem preimage_affine_line {a : ℂ} (ha : a ≠ 0) (b : ℂ) {p q e : ℝ}
    (hpq : p ≠ 0 ∨ q ≠ 0) : ∃ a' b' c' : ℝ, (a' ≠ 0 ∨ b' ≠ 0) ∧
      (fun z ↦ a * z + b) ⁻¹' complexLine p q e = complexLine a' b' c' := by
  refine ⟨p * a.re + q * a.im, q * a.re - p * a.im, e - p * b.re - q * b.im, ?_, ?_⟩
  · by_contra! h0
    have hn : normSq a ≠ 0 := (normSq_pos.2 ha).ne'
    rcases hpq with hp | hq
    · refine hp ((mul_eq_zero.1 (?_ : p * normSq a = 0)).resolve_right hn)
      rw [normSq_apply]
      linear_combination a.re * h0.1 - a.im * h0.2
    · refine hq ((mul_eq_zero.1 (?_ : q * normSq a = 0)).resolve_right hn)
      rw [normSq_apply]
      linear_combination a.im * h0.1 + a.re * h0.2
  · ext z
    simp only [Set.mem_preimage, complexLine, Set.mem_ofPred_eq, add_re, mul_re, add_im, mul_im]
    constructor <;> intro h <;> linear_combination h

private theorem preimage_affine_sphere {a : ℂ} (ha : a ≠ 0) (b u₀ : ℂ) (r : ℝ) :
    (fun z ↦ a * z + b) ⁻¹' Metric.sphere u₀ r = Metric.sphere ((u₀ - b) / a) (r / ‖a‖) := by
  ext z
  have hn : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hz : a * z + b - u₀ = a * (z - (u₀ - b) / a) := by
    field_simp
    ring
  simp only [Set.mem_preimage, Metric.mem_sphere, dist_eq, hz, norm_mul]
  rw [eq_div_iff hn.ne', mul_comm]

private theorem IsComplexLineOrCircle.preimage_affine {Γ : Set ℂ} (hΓ : IsComplexLineOrCircle Γ)
    {a : ℂ} (ha : a ≠ 0) (b : ℂ) : IsComplexLineOrCircle ((fun z ↦ a * z + b) ⁻¹' Γ) := by
  rcases hΓ with ⟨p, q, e, hpq, rfl⟩ | ⟨u₀, r, hr, rfl⟩
  · obtain ⟨a', b', c', hab, hpre⟩ := preimage_affine_line ha b (e := e) hpq
    exact Or.inl ⟨a', b', c', hab, hpre⟩
  · rw [preimage_affine_sphere ha]
    exact Or.inr ⟨_, _, div_pos hr (norm_pos_iff.2 ha), rfl⟩

private theorem mul_growth_sq_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    g * G (g * g) ≤ G' g := by
  have hG := hL.1
  have hsq : g * g ≤ G^[1] g := hG.val_prod_le_add (i := 0) le_rfl le_rfl
  exact hL.le (hG.val_prod_le_add (hG.le_growth_iterate 2 g) (hG.growth_le_step hsq)) (by norm_num)

theorem derive_affine_distance_bound : ComplexDistanceNormalization := by
  intro G G' hL hN g S p hS hB hcol
  obtain ⟨hinj, hpS, hpd⟩ := hB
  obtain ⟨t, ht, hdt⟩ := hpd 0 1
  have hd : p 1 - p 0 ≠ 0 := sub_ne_zero.2 (hinj.ne (by decide))
  set c := (p 1 - p 0)⁻¹ with hcDef
  have hc : c ≠ 0 := inv_ne_zero hd
  have hct : ‖c‖ * t = 1 := by
    rw [← hdt, dist_comm, dist_eq, hcDef, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.2 hd)]
  have hComparison5 : ‖c‖ = (t : ℝ)⁻¹ := eq_inv_of_mul_eq_one_left hct
  set σ : ℂ → ℂ := fun z ↦ c * z + -(c * p 0) with hσ
  have hSigmaEq (z w : ℂ) : dist (σ z) (σ w) = ‖c‖ * dist z w := dist_affine_eq_norm_mul c _ z w
  have hInjective20 : σ.Injective := fun z w h ↦ mul_left_cancel₀ hc (add_right_cancel h)
  have down {k : ℕ} {z w : ℂ} (h : BoundedRationalDistance k z w) : BoundedRationalDistance (k * g) (σ z) (σ w) := by
    obtain ⟨s, hs, hs2⟩ := h
    refine ⟨s / t, hs.div3 ht, ?_⟩
    rw [hSigmaEq, hs2, hComparison5]
    push_cast
    ring
  have up {k : ℕ} {z w : ℂ} (h : BoundedRationalDistance k (σ z) (σ w)) : BoundedRationalDistance (g * k) z w := by
    obtain ⟨s, hs, hs2⟩ := h
    refine ⟨t * s, ht.mul hs, ?_⟩
    rw [hSigmaEq] at hs2
    push_cast
    rw [← hs2, ← mul_assoc, mul_comm (t : ℝ), hct, one_mul]
  have hS' : HasRationalComplexDistances (σ '' S) := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    obtain ⟨q, hq⟩ := hS z hz w hw
    refine ⟨q / t, ?_⟩
    rw [← dist_eq, hSigmaEq, dist_eq, hq, hComparison5]
    push_cast
    ring
  have hB' : BoundedPointConfiguration (g * g) (σ '' S) (σ ∘ p) :=
    ⟨hInjective20.comp hinj, fun i ↦ ⟨p i, hpS i, rfl⟩, fun i j ↦ down (hpd i j)⟩
  have h₀ : (σ ∘ p) 0 = 0 := add_neg_cancel _
  have h₁ : (σ ∘ p) 1 = 1 := by
    change c * p 1 + -(c * p 0) = 1
    rw [← mul_neg, ← mul_add, ← sub_eq_add_neg, hcDef, inv_mul_cancel₀ hd]
  have h₂ : ((σ ∘ p) 2).im ≠ 0 := by
    intro hMapAux4
    refine hcol ((collinear_iff_of_mem (Set.mem_insert _ _)).2 ⟨p 1 - p 0, ?_⟩)
    have hVal2 : (σ ∘ p) 2 = c * (p 2 - p 0) := by
      change c * p 2 + -(c * p 0) = _
      ring
    have hTailBound : (((σ ∘ p) 2).re : ℂ) = c * (p 2 - p 0) := by
      rw [← hVal2]
      exact Complex.ext (by simp) (by simpa using hMapAux4.symm)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    refine ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ⟨((σ ∘ p) 2).re, ?_⟩⟩
    rw [vadd_eq_add, Complex.real_smul, hTailBound, hcDef]
    field_simp
    ring
  have back {T U : Set ℂ} (hU : BoundedDistancesTo (G (g * g)) U (σ ∘ p)) (hTU : ∀ z ∈ T, σ z ∈ U) :
      BoundedDistancesTo (G' g) T p :=
    fun z hz i ↦ (up (hU _ (hTU z hz) i)).mono (mul_growth_sq_le_lift hL g)
  obtain hApproxDist | ⟨Γ, hΓ, ⟨e, he⟩, hApproxDist⟩ := hN (g * g) (σ '' S) (σ ∘ p) hS' hB' h₀ h₁ h₂
  · exact Or.inl (back hApproxDist fun z hz ↦ ⟨z, hz, rfl⟩)
  · exact Or.inr ⟨σ ⁻¹' Γ, hΓ.preimage_affine hc _, ⟨e, he⟩,
      back hApproxDist fun z hz ↦ ⟨⟨z, hz.1, rfl⟩, hz.2⟩⟩

end ArithmeticResults.HomogeneousMap
