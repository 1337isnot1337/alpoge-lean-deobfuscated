/- Reading edition
Translates and rescales a valuation near a point of an isometric convex region, showing
monotone limits as the scale shrinks to zero produce a positively homogeneous flat
valuation bounded above.
-/

module

public import P.Auxiliary.H.HomogeneousEuclideanFlatFrameworkPart2
public import P.Auxiliary.V.ValuationRestrictionAndConvexityPart2

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory.TangentValuation

variable {P : Type} (G : TensorValuation P) (ι : EuclideanPlane → P) (c : EuclideanPlane)

noncomputable def translatedValuation : TensorValuation EuclideanPlane := G.comap2 fun p => ι (c + p)

noncomputable def rescaledValuation (s : ℝ) : TensorValuation EuclideanPlane :=
  ((translatedValuation G ι c).comap2 fun p => s • p).scale_transfer_props |s|⁻¹ (inv_nonneg.2 (abs_nonneg s))

theorem rescaled_val_of_pos {s : ℝ} (hs : 0 < s) (x : LabeledTensor EuclideanPlane) :
    (rescaledValuation G ι c s).val x = s⁻¹ * (translatedValuation G ι c).val (mkLabeled x.T fun v => s • x.y v) := by
  rw [rescaledValuation, TensorValuation.scale_val, abs_of_pos hs]; rfl

theorem rescaled_val_smul {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : LabeledTensor EuclideanPlane) :
    (rescaledValuation G ι c s).val (mkLabeled x.T fun v => t • x.y v) = t * (rescaledValuation G ι c (s * t)).val x := by
  simp only [rescaled_val_of_pos G ι c hs, rescaled_val_of_pos G ι c (mul_pos hs ht), mul_smul]
  field_simp

variable {ι c} {H : Set EuclideanPlane}

theorem eventually_translate_smul_mem (hc : H ∈ 𝓝 c) (p : EuclideanPlane) : ∀ᶠ s : ℝ in 𝓝[>] 0, c + s • p ∈ H :=
  nhdsWithin_le_nhds <| (by fun_prop : Continuous fun s : ℝ => c + s • p).tendsto' 0 c (by simp) hc

theorem rescaled_val_le_translated (hH : Convex ℝ H) (hc : c ∈ H) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : LabeledTensor EuclideanPlane) (hx : ∀ v, c + x.y v ∈ H) {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    (rescaledValuation G ι c r).val x ≤ (translatedValuation G ι c).val x := by
  have hd : ∀ v, ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      G.d (ι (c + a • x.y v)) (ι (c + b • x.y v)) = |a - b| * ‖x.y v‖ := fun v a ha b hb => by
    rw [hι _ (hH.add_smul_mem hc (hx v) ha) _ (hH.add_smul_mem hc (hx v) hb), dist_add_left,
      dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
  have hr' := Set.Ioc_subset_Icc_self hr
  have h := G.isBetweenAt_of_affine x.T (fun v => ι (c + (0 : ℝ) • x.y v)) (fun v => ι (c + (1 : ℝ) • x.y v))
    (fun v => ι (c + r • x.y v)) hr' fun v => by
      rw [hd v 0 (by norm_num) r hr', hd v r hr' 1 (by norm_num),
        hd v 0 (by norm_num) 1 (by norm_num), abs_sub_comm r, abs_of_nonneg (sub_nonneg.2 hr.2)]
      exact ⟨by simp [abs_of_pos hr.1], by simp⟩
  rw [G.preservesRelation2 x.T (fun v => ι (c + (0 : ℝ) • x.y v)) fun _ _ => by simp, mul_zero,
    zero_add] at h
  simp only [one_smul] at h
  rw [rescaled_val_of_pos G ι c hr.1, inv_mul_le_iff₀ hr.1]
  exact h

theorem exists_rescaled_val_limit (hH : Convex ℝ H) (hc : H ∈ 𝓝 c)
    (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : LabeledTensor EuclideanPlane) : ∃ a, Tendsto (fun s => (rescaledValuation G ι c s).val x) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_all.2 fun v => eventually_translate_smul_mem hc (x.y v))
  have mono : MonotoneOn (fun s => (rescaledValuation G ι c s).val x) (Set.Ioo 0 u) := fun s hs t ht hst => by
    have := rescaled_val_le_translated G hH (mem_of_mem_nhds hc) hι (mkLabeled x.T fun v => t • x.y v) (hsub ht)
      (r := s / t) ⟨div_pos hs.1 ht.1, (div_le_one ht.1).2 hst⟩
    rw [rescaled_val_smul G ι c (div_pos hs.1 ht.1) ht.1, div_mul_cancel₀ _ ht.1.ne'] at this
    simp only [rescaled_val_of_pos G ι c ht.1, le_inv_mul_iff₀ ht.1]
    exact this
  exact ⟨_, mono.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.2 hu)
    ⟨0, by rintro _ ⟨s, -, rfl⟩; exact (rescaledValuation G ι c s).nonneg2 x⟩⟩

theorem eventually_rescaled_dist_eq (hc : H ∈ 𝓝 c) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (p q : EuclideanPlane) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, (rescaledValuation G ι c s).d p q = dist p q := by
  filter_upwards [eventually_translate_smul_mem hc p, eventually_translate_smul_mem hc q, self_mem_nhdsWithin]
    with s hp hq (hs : 0 < s)
  simp only [rescaledValuation, TensorValuation.scale_d, translatedValuation, TensorValuation.comap_d, hι _ hp _ hq, dist_add_left, dist_smul₀,
    Real.norm_eq_abs, abs_of_pos hs, inv_mul_cancel_left₀ hs.ne']

theorem homogeneous_of_rescaled_limit (F : Flat)
    (h : ∀ x, Tendsto (fun s => (rescaledValuation G ι c s).val x) (𝓝[>] 0) (𝓝 (F.val x))) :
    F.PositivelyHomogeneous := by
  intro x t ht
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_mul]; exact F.preservesRelation2 x.T _ fun _ _ => by simp
  have hst : Tendsto (· * t) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨((by fun_prop : Continuous fun s : ℝ => s * t).tendsto' 0 0 (zero_mul t)).mono_left
      nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun s hs => mul_pos hs ht⟩
  refine tendsto_nhds_unique (h (mkLabeled x.T fun v => t • x.y v))
    ((((h x).comp hst).const_mul t).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (rescaled_val_smul G ι c hs ht x).symm

theorem exists_homogeneous_flat_le (hH : Convex ℝ H) (hc : H ∈ 𝓝 c)
    (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) :
    ∃ F : Flat, F.PositivelyHomogeneous ∧ (∀ O, G.AsympMonotone O → F.AsympMonotone O) ∧
      ∀ x : LabeledTensor EuclideanPlane, (∀ v, c + x.y v ∈ H) → F.val x ≤ (translatedValuation G ι c).val x := by
  choose f hf using exists_rescaled_val_limit G hH hc hι
  obtain ⟨F, rfl, hF⟩ := TensorValuation.exists_limit_of_tendsto (rescaledValuation G ι c) f hf
  have hDistEq : ∀ p q, F.d p q = dist p q := fun p q => tendsto_nhds_unique (TensorValuation.tendsto_d hf p q)
    (tendsto_const_nhds.congr' ((eventually_rescaled_dist_eq G hc hι p q).mono fun _ h => h.symm))
  refine ⟨⟨F, hDistEq⟩, homogeneous_of_rescaled_limit G ⟨F, hDistEq⟩ hf,
    fun O hO => hF O (.of_forall fun s =>
      TensorValuation.AsympMonotone.scale_transfer_props (TensorValuation.AsympMonotone.comap2 (TensorValuation.AsympMonotone.comap2 hO _) _) _ _),
    fun x hx => le_of_tendsto (hf x) ?_⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos] with r hr
  exact rescaled_val_le_translated G hH (mem_of_mem_nhds hc) hι x hx hr

end AuxiliaryTheory.TangentValuation
