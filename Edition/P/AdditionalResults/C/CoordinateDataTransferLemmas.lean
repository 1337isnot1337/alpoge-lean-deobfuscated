/- Reading edition
Derives image and pullback cardinality facts, entry and coordinate formulas, and
localization membership for coordinate data, then proves transfer of largeness, new
localization directions and pulled-back polynomial relations.
-/

import Mathlib
import P.AdditionalResults.H.HeckeIncidenceCountingFramework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.GL.CoordinateTransfer

noncomputable section

open Filter Topology ModularFiniteness.F ModularFiniteness.GL

theorem im_rat_linear_comb2 {ι : Type} [Fintype ι] (q : ι → ℚ) (w : ι → ℂ) :
    (∑ j, ((q j : ℚ) : ℂ) * w j).im = ∑ j, ((q j : ℚ) : ℝ) * (w j).im := by
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_im]

theorem log_sq_le_rpow {t η : ℝ} (ht : 1 ≤ t) (hη : 0 < η) : Real.log t ^ 2 ≤ 4 / η ^ 2 * t ^ η := by
  have htNonneg5 : 0 ≤ t := by linarith
  have h0 : 0 ≤ Real.log t := Real.log_nonneg ht
  have h1 := Real.log_le_rpow_div htNonneg5 (half_pos hη)
  calc Real.log t ^ 2 ≤ (t ^ (η / 2) / (η / 2)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 4 / η ^ 2 * (t ^ (η / 2)) ^ 2 := by field_simp; ring
    _ = 4 / η ^ 2 * t ^ η := by
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul htNonneg5]
        congr 1
        push_cast
        ring

theorem eval_bind3 {σ τ : Type} (a : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (φ : MvPolynomial σ ℂ) :
    MvPolynomial.eval a (MvPolynomial.bind₁ f φ) =
      MvPolynomial.eval (fun i => MvPolynomial.eval a (f i)) φ :=
  MvPolynomial.eval₂Hom_bind₁ _ _ _ _

theorem totalDegree_bind_le {σ τ : Type} (f : σ → MvPolynomial τ ℂ)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (φ : MvPolynomial σ ℂ) :
    (MvPolynomial.bind₁ f φ).totalDegree ≤ φ.totalDegree := by
  conv_lhs => rw [φ.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun d hd => ?_
  rw [MvPolynomial.bind₁_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hd)
  rw [Finsupp.sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  calc d i * (f i).totalDegree ≤ d i * 1 := Nat.mul_le_mul_left _ (hf i)
    _ = d i := mul_one _

theorem vars_linear_factor_subset {E : Type} [DecidableEq E] (e : E) (c r : ℂ) :
    ((MvPolynomial.X e - MvPolynomial.C c) * MvPolynomial.C r : MvPolynomial E ℂ).vars ⊆ {e} := by
  intro v hWitness
  have h1 := MvPolynomial.vars_mul _ _ hWitness
  rw [Finset.mem_union, MvPolynomial.vars_C] at h1
  rcases h1 with h1 | h1
  · have h2 := MvPolynomial.vars_sub_subset _ h1
    rw [MvPolynomial.vars_X, MvPolynomial.vars_C, Finset.union_empty] at h2
    exact h2
  · simp at h1

theorem totalDegree_linear_factor_le {E : Type} (e : E) (c r : ℂ) :
    ((MvPolynomial.X e - MvPolynomial.C c) * MvPolynomial.C r : MvPolynomial E ℂ).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, add_zero]
  exact (MvPolynomial.totalDegree_sub _ _).trans
    (by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C])

section frame

variable {D : GaussianFiltrationData} {T : ℕ → ℝ} {N : ℕ → Fin D.n → ℕ} {S : SetSequence D.n 0} {g : IntegerMatrixFamily D.n}
  {Λ : Submodule ℚ (Fin D.n → ℚ)} {Pm : IsSeparatelyHolomorphic D.n → ℕ → MvPolynomial (IsSeparatelyHolomorphic D.n) ℂ} {Frame2 : ReductionData2 D}

theorem mem_pull_iff2 {S' : SetSequence Frame2.bigN Frame2.ℓ} {m : ℕ} {x : X D.n 0} :
    x ∈ Frame2.pull S S' m ↔ x ∈ S m ∧ Frame2.emb m x ∈ S' m := by
  unfold ReductionData2.pull
  exact Finset.mem_filter

theorem mem_coordImage_iff {m : ℕ} {y : X Frame2.bigN Frame2.ℓ} : y ∈ Frame2.xLeft S m ↔ ∃ x ∈ S m, Frame2.emb m x = y := by
  unfold ReductionData2.xLeft
  exact Finset.mem_image

theorem card_coordImage (hF : Frame2.Spec T N S g Λ Pm) (m : ℕ) : (Frame2.xLeft S m).card = (S m).card := by
  classical
  unfold ReductionData2.xLeft
  convert Finset.card_image_of_injOn (hF.inj m)

theorem card_le_card_pull2 {S' : SetSequence Frame2.bigN Frame2.ℓ} (hS' : boundedSubdatumEmbedding S' (Frame2.xLeft S)) (m : ℕ) :
    (S' m).card ≤ (Frame2.pull S S' m).card := by
  classical
  calc (S' m).card ≤ ((Frame2.pull S S' m).image (Frame2.emb m)).card := by
        apply Finset.card_le_card
        intro y hy
        obtain ⟨x, hx, rfl⟩ := mem_coordImage_iff.mp (hS' m hy)
        exact Finset.mem_image_of_mem _ (mem_pull_iff2.mpr ⟨hx, hy⟩)
    _ ≤ _ := Finset.card_image_le

theorem entry_eq_shift_add_scaled_coord (hF : Frame2.Spec T N S g Λ Pm) {m : ℕ} {x : X D.n 0} (hx : x ∈ S m) (e : IsSeparatelyHolomorphic D.n) :
    intEntryCoords (g m x) e = (Frame2.hStepAux5 m e : ℂ) + ((T m : ℝ) : ℂ) * (Frame2.emb m x).1 (Frame2.eg e) := by
  unfold intEntryCoords
  rw [← hF.firstMem m x hx]
  exact hF.applyEq m _ e

theorem emb_snd_eq_rat_comb (hF : Frame2.Spec T N S g Λ Pm) {m : ℕ} {x : X D.n 0} (hx : x ∈ S m) (i : Fin Frame2.ℓ) :
    (Frame2.emb m x).2 i = ∑ j, ((Frame2.SymplecticGrowth i j : ℚ) : ℂ) * x.1 j := by
  rw [hF.coeff_operator_eigen_eq m (Frame2.emb m x), hF.decompMem m x hx]

theorem mem_loc_iff2 {n : ℕ} {T : ℕ → ℝ} {S : SetSequence n 0} {μ : Fin n → ℚ} :
    μ ∈ Loc T S ↔ ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in PointCountHypotheses, ∃ c : ℝ, ∀ x ∈ S m,
      |∑ j, (μ j : ℝ) * (x.1 j).im - c| ≤ C * T m ^ η := Iff.rfl

end frame

theorem coordinatesTransferProperties_holds : ModularFiniteness.GL.coordinatesTransferProperties := by
  intro D T N S g Λ Pm Frame2 hT hF
  refine ⟨fun hB => ?_, fun k indices => ?_, fun S' hS' hB' =>
    ⟨fun m x hx => (mem_pull_iff2.mp hx).1, ?_⟩⟩
  · obtain ⟨η, hη, h⟩ := hB
    refine ⟨η, hη, h.mono fun m hm => ?_⟩
    rw [card_coordImage hF m]
    exact hm
  · refine Filter.Eventually.of_forall fun m y hy => ?_
    obtain ⟨x, hx, rfl⟩ := mem_coordImage_iff.mp hy
    intro i
    refine ⟨g m x (indices i).1 (indices i).2.1 (indices i).2.2 - Frame2.hStepAux5 m (indices i), ?_⟩
    have h1 := entry_eq_shift_add_scaled_coord hF hx (indices i)
    have h2 : intEntryCoords (g m x) (indices i) = ((g m x (indices i).1 (indices i).2.1 (indices i).2.2 : ℤ) : ℂ) := rfl
    rw [h2] at h1
    simp only [Function.comp_apply]
    push_cast
    linear_combination -h1
  · obtain ⟨η, hη, h⟩ := hB'
    refine ⟨η, hη, h.mono fun m hm => hm.trans ?_⟩
    exact_mod_cast card_le_card_pull2 hS' m

theorem characterGivesNewLocDirection_holds : ModularFiniteness.GL.characterGivesNewLocDirection := by
  intro D T N S g Λ Pm Frame2 hT hF S' hS' hW
  obtain ⟨κ, hκ, hw⟩ := hW
  refine ⟨∑ i, κ i • Frame2.SymplecticGrowth i, hF.linearComboNotMem κ hκ, ?_⟩
  rw [mem_loc_iff2]
  intro η hη
  refine ⟨4 / η ^ 2, ?_⟩
  filter_upwards [hw] with m hm
  obtain ⟨c, hc⟩ := hm
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨hxS, hxVanish2⟩ := mem_pull_iff2.mp hx
  have e1 : (∑ i, ((κ i : ℚ) : ℂ) * (Frame2.emb m x).2 i) =
      ∑ j, (((∑ i, κ i • Frame2.SymplecticGrowth i) j : ℚ) : ℂ) * x.1 j := by
    simp only [emb_snd_eq_rat_comb hF hxS, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 := hc _ hxVanish2
  rw [e1, im_rat_linear_comb2] at h3
  exact h3.trans (log_sq_le_rpow (hT.2 m) hη)

theorem concentrationGivesNewLocDirection_holds : ModularFiniteness.GL.concentrationGivesNewLocDirection := by
  intro D T N S g Λ Pm Frame2 hT hF hBoundPremise hl S' hS' hRel
  set i0 : Fin Frame2.ℓ := ⟨0, hl⟩ with hEmbed6
  have hSingleNeZero : (Pi.single i0 (1 : ℚ) : Fin Frame2.ℓ → ℚ) ≠ 0 := fun h => by
    simpa using congrFun h i0
  have hs : (∑ i, (Pi.single i0 (1 : ℚ) : Fin Frame2.ℓ → ℚ) i • Frame2.SymplecticGrowth i) = Frame2.SymplecticGrowth i0 := by
    simp [Pi.single_apply]
  have hWitness := hF.linearComboNotMem _ hSingleNeZero
  rw [hs] at hWitness
  refine ⟨Frame2.SymplecticGrowth i0, hWitness, ?_⟩
  obtain ⟨C0, hHeightBound⟩ := hF.h_bound hBoundPremise
  rw [mem_loc_iff2]
  intro η hη
  refine ⟨2, ?_⟩
  filter_upwards [hHeightBound, hF.separated2, hRel C0] with m hb hc hConcentrated
  obtain ⟨t0, htNonneg5⟩ := hConcentrated
  rcases (S' m).eq_empty_or_nonempty with he | ⟨basePoint16, hBaseMem11⟩
  · refine ⟨0, fun x hx => ?_⟩
    simp [mem_pull_iff2, he] at hx
  refine ⟨(basePoint16.2 i0).im, fun x hx => ?_⟩
  obtain ⟨hxS, hy⟩ := mem_pull_iff2.mp hx
  have e0 : ∑ j, ((Frame2.SymplecticGrowth i0 j : ℚ) : ℝ) * (x.1 j).im = ((Frame2.emb m x).2 i0).im := by
    rw [emb_snd_eq_rat_comb hF hxS, im_rat_linear_comb2]
  rw [e0]
  have hh : Frame2.h m (Frame2.emb m x) = Frame2.h m basePoint16 := hc _ (hS' m hy) _ (hS' m hBaseMem11)
  have hb' := hb (Frame2.emb m x) basePoint16
  rw [hh, sub_self, norm_zero, add_zero] at hb'
  have hLogHeightYNonneg := htNonneg5 _ hy
  have hLogHeightAuxNonneg := htNonneg5 _ hBaseMem11
  have hOneLeTm : 1 ≤ T m := hT.2 m
  have hTmPos : 0 < T m := by linarith
  have hd : ‖(Frame2.emb m x).1 - basePoint16.1‖ ≤ 2 * T m ^ (-C0) := by
    calc ‖(Frame2.emb m x).1 - basePoint16.1‖ = ‖((Frame2.emb m x).1 - t0) - (basePoint16.1 - t0)‖ := by
          rw [sub_sub_sub_cancel_right]
      _ ≤ ‖(Frame2.emb m x).1 - t0‖ + ‖basePoint16.1 - t0‖ := norm_sub_le _ _
      _ ≤ 2 * T m ^ (-C0) := by linarith
  have hPowMulTwiceInvPow : T m ^ C0 * (2 * T m ^ (-C0)) = 2 := by
    rw [mul_left_comm, ← Real.rpow_add hTmPos, add_neg_cancel, Real.rpow_zero, mul_one]
  have hE : ‖(Frame2.emb m x).2 - basePoint16.2‖ ≤ 2 :=
    hb'.trans ((mul_le_mul_of_nonneg_left hd (Real.rpow_pos_of_pos hTmPos C0).le).trans hPowMulTwiceInvPow.le)
  have hi : |((Frame2.emb m x).2 i0).im - (basePoint16.2 i0).im| ≤ 2 := by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm ((Frame2.emb m x).2 - basePoint16.2) i0).trans hE)
  have h1 := Real.one_le_rpow hOneLeTm hη.le
  linarith

theorem coordRelationPullsBack_holds : ModularFiniteness.GL.coordRelationPullsBack := by
  intro D T N S g Λ Pm Frame2 hT hF k indices hLengthPos S' hS' hrel
  obtain ⟨Dg, hG⟩ := hrel
  refine ⟨Dg, ?_⟩
  filter_upwards [hG] with m hm
  obtain ⟨G, hGCondition, hGSpec, hGBound⟩ := hm
  have hTm : ((T m : ℝ) : ℂ) ≠ 0 := by
    have h1 := hT.2 m
    exact_mod_cast (by linarith : T m ≠ 0)
  let σ : Fin k → MvPolynomial (IsSeparatelyHolomorphic D.n) ℂ := fun i =>
    (MvPolynomial.X (indices i) - MvPolynomial.C ((Frame2.hStepAux5 m (indices i) : ℤ) : ℂ)) *
      MvPolynomial.C (((T m : ℝ) : ℂ)⁻¹)
  have hσ : ∀ (a : IsSeparatelyHolomorphic D.n → ℂ) (i : Fin k),
      MvPolynomial.eval a (σ i) = (a (indices i) - ((Frame2.hStepAux5 m (indices i) : ℤ) : ℂ)) * ((T m : ℝ) : ℂ)⁻¹ := by
    intro a i
    simp only [σ, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  have hcan : ∀ (u y : ℂ), (u + ((T m : ℝ) : ℂ) * y - u) * ((T m : ℝ) : ℂ)⁻¹ = y := by
    intro u y
    rw [add_sub_cancel_left, mul_comm, ← mul_assoc, inv_mul_cancel₀ hTm, one_mul]
  refine ⟨MvPolynomial.bind₁ σ G, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply hGCondition
    apply MvPolynomial.funext
    intro b
    have h1 := congrArg (MvPolynomial.eval (Function.extend indices
      (fun i => ((Frame2.hStepAux5 m (indices i) : ℤ) : ℂ) + ((T m : ℝ) : ℂ) * b i) 0)) h0
    rw [eval_bind3, map_zero] at h1
    rw [map_zero, ← h1]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, hLengthPos.extend_apply, hcan]
  · intro v hWitness
    have h1 := MvPolynomial.vars_bind₁ σ G hWitness
    rw [Finset.mem_biUnion] at h1
    obtain ⟨i, -, hi⟩ := h1
    have h2 := vars_linear_factor_subset (indices i) _ _ hi
    rw [Finset.mem_singleton] at h2
    rw [h2]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · exact (totalDegree_bind_le σ (fun i => totalDegree_linear_factor_le _ _ _) G).trans hGSpec
  · intro x hx
    obtain ⟨hxS, hxVanish2⟩ := mem_pull_iff2.mp hx
    rw [eval_bind3, ← hGBound _ hxVanish2]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, entry_eq_shift_add_scaled_coord hF hxS, hcan]

end

end ModularFiniteness.GL.CoordinateTransfer
