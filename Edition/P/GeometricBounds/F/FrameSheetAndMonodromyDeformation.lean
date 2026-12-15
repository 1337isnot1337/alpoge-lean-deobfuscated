/- Reading edition
Establishes bijectivity and continuity of frame root sheets along regular vertical lines
and proves horizontal monodromy invariance when shrinking intervals and shifting height
above or below an isolated critical point.
-/

import P.GeometricBounds.M.MonodromyStepInterface

noncomputable section

open Set Filter Topology Metric Polynomial

namespace ArithmeticCore.MilnorWood2.RootMonodromy.FrameMonodromyDeformation

variable {k d : ℕ}

theorem is_root_of_mem_root_set {p : ℂ[X]} {y : ℂ} (hy : y ∈ p.rootSet ℂ) : p.IsRoot y := by
  have := (Polynomial.mem_rootSet.mp hy).2
  simpa [Polynomial.aeval_def, Polynomial.IsRoot] using this

theorem mem_rootSet_of_isRoot {p : ℂ[X]} {y : ℂ} (hp : p.Separable) (hy : p.IsRoot y) :
    y ∈ p.rootSet ℂ :=
  Polynomial.mem_rootSet.mpr ⟨hp.ne_zero, by simpa [Polynomial.aeval_def] using hy⟩

theorem is_root_frame_y_of_regular_line (S : Frame k d) (u : WeightedPlaneAndMonicCoefficients k d) {x t : ℝ} (hl : ∀ t, IsSeparableAt u x t) (j : Fin k) :
    (u.F ⟨x, t⟩).IsRoot (S.Y j (u, x, t)) :=
  is_root_of_mem_root_set ((S.line u x t hl).1.mapsTo (mem_univ j))

theorem exists_frame_sheet_eq_root (S : Frame k d) (u : WeightedPlaneAndMonicCoefficients k d) {x t : ℝ} (hl : ∀ t, IsSeparableAt u x t) {y : ℂ}
    (hy : (u.F ⟨x, t⟩).IsRoot y) : ∃ j, S.Y j (u, x, t) = y := by
  obtain ⟨j, -, hj⟩ := (S.line u x t hl).1.surjOn (mem_rootSet_of_isRoot (hl t) hy)
  exact ⟨j, hj⟩

theorem frame_sheet_injective (S : Frame k d) (u : WeightedPlaneAndMonicCoefficients k d) {x t : ℝ} (hl : ∀ t, IsSeparableAt u x t) {j j' : Fin k}
    (h : S.Y j (u, x, t) = S.Y j' (u, x, t)) : j = j' :=
  (S.line u x t hl).1.injOn (mem_univ j) (mem_univ j') h

theorem frame_sheet_continuousAt (S : Frame k d) (u : WeightedPlaneAndMonicCoefficients k d) {T : ℂ} (hl : ∀ t, IsSeparableAt u T.re t) (j : Fin k) :
    ContinuousAt (fun T' : ℂ => S.Y j (u, T'.re, T'.im)) T :=
  ContinuousAt.comp (g := S.Y j) (f := fun T' : ℂ => (u, T'.re, T'.im))
    ((S.line u T.re T.im hl).2.1 j) (by fun_prop)

theorem graph_mem_connectedComponentIn {E : Set (ℂ × ℂ)} {P : Set ℂ} (hP : IsPreconnected P)
    {f : ℂ → ℂ} (hf : ContinuousOn f P) (hE : ∀ T ∈ P, (T, f T) ∈ E) {T₁ T₂ : ℂ} (h₁ : T₁ ∈ P)
    (h₂ : T₂ ∈ P) : (T₂, f T₂) ∈ connectedComponentIn E (T₁, f T₁) := by
  have hc : IsPreconnected ((fun T => (T, f T)) '' P) :=
    hP.image _ (continuousOn_id.prodMk hf)
  exact hc.subset_connectedComponentIn (mem_image_of_mem _ h₁)
    (by rintro _ ⟨T, hT, rfl⟩; exact hE T hT) (mem_image_of_mem _ h₂)

theorem mem_ball_of_re_im_sq_lt {β T : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : (T.re - β.re) ^ 2 + (T.im - β.im) ^ 2 < r ^ 2) : T ∈ ball β r := by
  rw [mem_ball, Complex.dist_eq]
  have h2 : ‖T - β‖ ^ 2 < r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    nlinarith [h]
  exact lt_of_pow_lt_pow_left₀ 2 hr h2

theorem re_im_sq_lt_of_mem_ball {β T : ℂ} {r : ℝ} (h : T ∈ ball β r) :
    (T.re - β.re) ^ 2 + (T.im - β.im) ^ 2 < r ^ 2 := by
  rw [mem_ball, Complex.dist_eq] at h
  have h2 : ‖T - β‖ ^ 2 < r ^ 2 := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
  rw [Complex.sq_norm, Complex.normSq_apply] at h2
  simp only [Complex.sub_re, Complex.sub_im] at h2
  nlinarith [h2]

section Rectangle

variable {a b h h' : ℝ} {β : ℂ} {u : WeightedPlaneAndMonicCoefficients k d}

private theorem admissible_subsegment_avoiding_pt
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → IsSeparableAt u x t)
    {x₁ x₂ τ : ℝ} (ha : a ≤ x₁) (h12 : x₁ ≤ x₂) (hb : x₂ ≤ b) (hn₁ : x₁ ≠ β.re)
    (hn₂ : x₂ ≠ β.re) (hτ : τ ∈ Icc h h' \ {β.im} ∨ x₂ < β.re ∨ β.re < x₁) :
    IsSeparableRectangle u x₁ x₂ τ := by
  refine ⟨h12, fun t => ⟨hreg x₁ ⟨ha, h12.trans hb⟩ t (Or.inl hn₁),
    hreg x₂ ⟨ha.trans h12, hb⟩ t (Or.inl hn₂)⟩, fun x hx => ?_⟩
  refine hreg x ⟨ha.trans hx.1, hx.2.trans hb⟩ τ ?_
  rcases hτ with hτ | hτ | hτ
  · exact Or.inr hτ
  · exact Or.inl (ne_of_lt (lt_of_le_of_lt hx.2 hτ))
  · exact Or.inl (ne_of_gt (lt_of_lt_of_le hτ hx.1))

private theorem monodromy_left_of_pt_eq_one (hC : FrameMonodromyProps) (S : Frame k d) (hk : 0 < k)
    (hReMem2 : β.re ∈ Ioo a b)
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → IsSeparableAt u x t)
    {x₁ : ℝ} (h₁ : a ≤ x₁) (h₁' : x₁ < β.re) (τ : ℝ) : S.M u a x₁ τ = 1 := by
  obtain ⟨h₀, hh₀, hle⟩ := ((S.low u).and (eventually_le_atBot τ)).exists
  have hA : ∀ s, IsSeparableRectangle u a x₁ s := fun s =>
    admissible_subsegment_avoiding_pt hreg le_rfl h₁ (h₁'.le.trans hReMem2.2.le) (ne_of_lt (lt_of_le_of_lt h₁ h₁')) (ne_of_lt h₁')
      (Or.inr (Or.inl h₁'))
  have hom := (hC k d S u a x₁ h₀ hk (hA h₀)).2.1 τ hle (fun x hx s _ =>
    hreg x ⟨hx.1, hx.2.trans (h₁'.le.trans hReMem2.2.le)⟩ s (Or.inl (ne_of_lt (lt_of_le_of_lt hx.2 h₁'))))
  rw [hom, hh₀ a x₁ (hA h₀)]

private theorem monodromy_right_of_pt_eq_one (hC : FrameMonodromyProps) (S : Frame k d) (hk : 0 < k)
    (hReMem2 : β.re ∈ Ioo a b)
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → IsSeparableAt u x t)
    {x₂ : ℝ} (h₂ : β.re < x₂) (h₂' : x₂ ≤ b) (τ : ℝ) : S.M u x₂ b τ = 1 := by
  obtain ⟨h₀, hh₀, hle⟩ := ((S.low u).and (eventually_le_atBot τ)).exists
  have hA : ∀ s, IsSeparableRectangle u x₂ b s := fun s =>
    admissible_subsegment_avoiding_pt hreg (hReMem2.1.le.trans h₂.le) h₂' le_rfl (ne_of_gt h₂) (ne_of_gt (lt_of_lt_of_le h₂ h₂'))
      (Or.inr (Or.inr h₂))
  have hom := (hC k d S u x₂ b h₀ hk (hA h₀)).2.1 τ hle (fun x hx s _ =>
    hreg x ⟨(hReMem2.1.le.trans h₂.le).trans hx.1, hx.2⟩ s (Or.inl (ne_of_gt (lt_of_lt_of_le h₂ hx.1))))
  rw [hom, hh₀ x₂ b (hA h₀)]

private theorem monodromy_eq_shrink_interval (hC : FrameMonodromyProps) (S : Frame k d) (hk : 0 < k)
    (hReMem2 : β.re ∈ Ioo a b)
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → IsSeparableAt u x t)
    {x₁ x₂ τ : ℝ} (h₁ : a ≤ x₁) (h₁' : x₁ < β.re) (h₂ : β.re < x₂) (h₂' : x₂ ≤ b)
    (hτ : τ ∈ Icc h h' \ {β.im}) : IsSeparableRectangle u x₁ x₂ τ ∧ S.M u a b τ = S.M u x₁ x₂ τ := by
  have ha : a ≠ β.re := ne_of_lt hReMem2.1
  have hb : b ≠ β.re := ne_of_gt hReMem2.2
  have hA₁ : IsSeparableRectangle u a x₁ τ := admissible_subsegment_avoiding_pt hreg le_rfl h₁ (h₁'.le.trans hReMem2.2.le) ha (ne_of_lt h₁') (Or.inl hτ)
  have hIntervalProperty : IsSeparableRectangle u x₁ x₂ τ := admissible_subsegment_avoiding_pt hreg h₁ (h₁'.trans h₂).le h₂' (ne_of_lt h₁') (ne_of_gt h₂)
    (Or.inl hτ)
  have hA₂ : IsSeparableRectangle u a x₂ τ := admissible_subsegment_avoiding_pt hreg le_rfl (h₁.trans (h₁'.trans h₂).le) h₂' ha (ne_of_gt h₂)
    (Or.inl hτ)
  have hAdm2b : IsSeparableRectangle u x₂ b τ := admissible_subsegment_avoiding_pt hreg (h₁.trans (h₁'.trans h₂).le) h₂' le_rfl (ne_of_gt h₂) hb
    (Or.inl hτ)
  have c₁ := (hC k d S u a x₁ τ hk hA₁).1 x₂ hIntervalProperty
  have c₂ := (hC k d S u a x₂ τ hk hA₂).1 b hAdm2b
  refine ⟨hIntervalProperty, ?_⟩
  rw [c₂, c₁, monodromy_left_of_pt_eq_one hC S hk hReMem2 hreg h₁ h₁' τ,
    monodromy_right_of_pt_eq_one hC S hk hReMem2 hreg h₂ h₂' τ, one_mul, mul_one]

theorem monodromy_eq_lower_of_lt_im (hC : FrameMonodromyProps) (S : Frame k d) (u : WeightedPlaneAndMonicCoefficients k d) {a b h h' : ℝ} {β : ℂ}
    (hk : 0 < k) (hReMem2 : β.re ∈ Ioo a b) (hImMem : β.im ∈ Ioo h h')
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → IsSeparableAt u x t)
    {x₁ x₂ t : ℝ} (h₁ : a ≤ x₁) (h₁' : x₁ < β.re) (h₂ : β.re < x₂) (h₂' : x₂ ≤ b) (ht : h ≤ t)
    (ht' : t < β.im) : IsSeparableRectangle u x₁ x₂ t ∧ S.M u x₁ x₂ t = S.M u a b h := by
  have hmem : ∀ s, h ≤ s → s ≤ t → s ∈ Icc h h' \ {β.im} := fun s hs hs' =>
    ⟨⟨hs, hs'.trans (ht'.trans hImMem.2).le⟩, fun hh => (ne_of_lt (lt_of_le_of_lt hs' ht')) hh⟩
  obtain ⟨hMono30, hShrink⟩ := monodromy_eq_shrink_interval hC S hk hReMem2 hreg h₁ h₁' h₂ h₂' (hmem h le_rfl ht)
  obtain ⟨hMonoEq2, -⟩ := monodromy_eq_shrink_interval hC S hk hReMem2 hreg h₁ h₁' h₂ h₂' (hmem t ht le_rfl)
  have hom := (hC k d S u x₁ x₂ h hk hMono30).2.1 t ht (fun x hx s hs =>
    hreg x ⟨h₁.trans hx.1, hx.2.trans h₂'⟩ s (Or.inr (hmem s hs.1 hs.2)))
  exact ⟨hMonoEq2, hom.trans hShrink.symm⟩

theorem monodromy_eq_upper_of_gt_im (hC : FrameMonodromyProps) (S : Frame k d) (u : WeightedPlaneAndMonicCoefficients k d) {a b h h' : ℝ} {β : ℂ}
    (hk : 0 < k) (hReMem2 : β.re ∈ Ioo a b) (hImMem : β.im ∈ Ioo h h')
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → IsSeparableAt u x t)
    {x₁ x₂ t : ℝ} (h₁ : a ≤ x₁) (h₁' : x₁ < β.re) (h₂ : β.re < x₂) (h₂' : x₂ ≤ b) (ht : β.im < t)
    (ht' : t ≤ h') : IsSeparableRectangle u x₁ x₂ t ∧ S.M u x₁ x₂ t = S.M u a b h' := by
  have hmem : ∀ s, t ≤ s → s ≤ h' → s ∈ Icc h h' \ {β.im} := fun s hs hs' =>
    ⟨⟨(hImMem.1.trans ht).le.trans hs, hs'⟩, fun hh => (ne_of_gt (lt_of_lt_of_le ht hs)) hh⟩
  obtain ⟨hMono30, hShrink⟩ := monodromy_eq_shrink_interval hC S hk hReMem2 hreg h₁ h₁' h₂ h₂' (hmem h' ht' le_rfl)
  obtain ⟨hMonoEq2, -⟩ := monodromy_eq_shrink_interval hC S hk hReMem2 hreg h₁ h₁' h₂ h₂' (hmem t le_rfl ht')
  have hom := (hC k d S u x₁ x₂ t hk hMonoEq2).2.1 h' ht' (fun x hx s hs =>
    hreg x ⟨h₁.trans hx.1, hx.2.trans h₂'⟩ s (Or.inr (hmem s hs.1 hs.2)))
  exact ⟨hMonoEq2, hom.symm.trans hShrink.symm⟩

end Rectangle

end ArithmeticCore.MilnorWood2.RootMonodromy.FrameMonodromyDeformation
