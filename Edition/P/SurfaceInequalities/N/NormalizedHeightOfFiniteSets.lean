/- Reading edition
Shows the sum over places of the log sup size equals the field degree times the normalized
height, that this height is nonnegative, and derives degree budget inequalities proving
the height statement.
-/

import P.SurfaceInequalities.H.HeightTheoryStatementsBundle

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph

open Module NumberField Coordinates4 Filter
open scoped Classical Pointwise

namespace HeightsProof

theorem place_sum_add {E : Type} [Field E] [NumberField E] [Algebra E Qbar] (T : Ext E)
    {f g : AbsoluteValue Qbar ℝ → ℝ} (hf : (Function.support fun v => f (T.fin v)).Finite)
    (hg : (Function.support fun v => g (T.fin v)).Finite) :
    T.total_layout_size_le (fun v => f v + g v) = T.total_layout_size_le f + T.total_layout_size_le g := by
  unfold Ext.total_layout_size_le
  rw [finsum_add_distrib hf hg]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

theorem exists_standard_ext_supporting_finset (hP : TangentFrame.PlaceProperties) (Z : Finset Qbar) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra E Qbar) (T : Ext E),
      TangentFrame.Std T ∧ ∀ a ∈ Z, IsInBaseField E a := by
  obtain ⟨-, h2, -⟩ := hP.plain ℚ
  obtain ⟨E, _, _, _, -, hE⟩ := h2 Z
  obtain ⟨T, hT⟩ := hP.ext E
  exact ⟨E, _, _, _, T, hT, hE⟩

theorem coe_finrank_pos (E : Type) [Field E] [NumberField E] : (0 : ℝ) < finrank ℚ E :=
  Nat.cast_pos.mpr Module.finrank_pos

theorem total_log_sup_eq_height (hP : TangentFrame.PlaceProperties) {K E : Type} [Field K] [Field E] [NumberField E] [Algebra E Qbar]
    (T : Ext E) (φ : K → Qbar) (S : Finset K) (hE : ∀ s ∈ S, IsInBaseField E (φ s)) (hS : ∃ s ∈ S, φ s ≠ 0) :
    (Function.support fun v => Real.log (ValuedPoint.max3 ⟨Qbar, φ, T.fin v⟩ S)).Finite ∧
      T.total_layout_size_le (fun v => Real.log (ValuedPoint.max3 ⟨Qbar, φ, v⟩ S)) = finrank ℚ E * finsetHeight φ S := by
  obtain ⟨s, hs, h0⟩ := hS
  have hRestrictNeZero : (fun a : S => φ a) ≠ 0 := fun h => h0 (congrFun h ⟨s, hs⟩)
  exact (hP.sum E T S (fun a : S => φ a) (fun a => hE a a.2)).1 hRestrictNeZero

theorem weightedProductSum_nonneg {K : Type} (φ : K → Qbar) (S : Finset K) : 0 ≤ finsetHeight φ S := by
  unfold finsetHeight absoluteLogHeight2
  exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)

theorem i_sup_image_univ_eq {K ι : Type} [Fintype ι] [DecidableEq K] (g : K → ℝ) (c : ι → K) :
    (⨆ a : (Finset.univ.image c : Finset K), g a) = ⨆ j, g (c j) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : IsEmpty (Finset.univ.image c : Finset K) :=
      ⟨fun ⟨a, ha⟩ => by obtain ⟨j, -, -⟩ := Finset.mem_image.mp ha; exact hι.false j⟩
    simp
  · have : Nonempty (Finset.univ.image c : Finset K) :=
      ⟨⟨c hι.some, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
    apply le_antisymm
    · refine ciSup_le fun ⟨a, ha⟩ => ?_
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ha
      exact le_ciSup (Finite.bddAbove_range fun j => g (c j)) j
    · exact ciSup_le fun j => le_ciSup (f := fun a : (Finset.univ.image c : Finset K) => g a)
        (Finite.bddAbove_range _) ⟨c j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩

theorem place_sum_le_of_local_bounds (hP : TangentFrame.PlaceProperties) {E : Type} [Field E] [NumberField E] [Algebra E Qbar] (T : Ext E)
    (hT : TangentFrame.Std T) {A B : AbsoluteValue Qbar ℝ → ℝ} {M L : ℕ} (hM : M ≠ 0)
    (hA : (Function.support fun v => A (T.fin v)).Finite) (hB : (Function.support fun v => B (T.fin v)).Finite)
    (h : ∀ v : AbsoluteValue Qbar ℝ, Real.log (v (M : Qbar)) + A v ≤ Real.log L + B v ∧
      (IsNonarchimedean v → Real.log (v (M : Qbar)) + A v ≤ B v)) :
    T.total_layout_size_le A ≤ T.total_layout_size_le B + finrank ℚ E * Real.log L := by
  obtain ⟨-, -, -, -, hn⟩ := hP.plain E
  obtain ⟨hMSpec, hns⟩ := hn M hM
  have hMq : (M : Qbar) = up (M : E) := (map_natCast (algebraMap E Qbar) M).symm
  have hinf : ∀ u, A (T.inf u) ≤ B (T.inf u) + (Real.log L - Real.log M) := fun u => by
    obtain ⟨σ, hσ⟩ := hT.inf u
    have h1 := (h (T.inf u)).1
    rw [hσ, map_natCast, Complex.norm_natCast] at h1
    linarith
  have hfin : ∀ u : FinitePlace E, A (T.fin u) ≤ B (T.fin u) - Real.log (u (M : E)) := fun u => by
    have h1 := (h (T.fin u)).2 (hT.fin u)
    rw [hMq, T.finPow] at h1
    linarith
  have hm : (∑ u : InfinitePlace E, (u.mult : ℝ)) = finrank ℚ E := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have sInf : ∑ u : InfinitePlace E, (u.mult : ℝ) * A (T.inf u) ≤
      ∑ u : InfinitePlace E, (u.mult : ℝ) * B (T.inf u) + finrank ℚ E * (Real.log L - Real.log M) := by
    calc _ ≤ ∑ u : InfinitePlace E, (u.mult : ℝ) * (B (T.inf u) + (Real.log L - Real.log M)) :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hinf u) (Nat.cast_nonneg _)
      _ = _ := by rw [← hm, Finset.sum_mul, ← Finset.sum_add_distrib]; simp only [mul_add]
  have hSumLe26 : ∑ᶠ u, A (T.fin u) ≤ ∑ᶠ u, B (T.fin u) + finrank ℚ E * Real.log M := by
    have hg : (Function.support fun u : FinitePlace E => B (T.fin u) - Real.log (u (M : E))).Finite :=
      (hB.union hMSpec).subset (Function.support_sub _ _)
    calc _ ≤ ∑ᶠ u : FinitePlace E, (B (T.fin u) - Real.log (u (M : E))) := finsum_le_finsum hA hg hfin
      _ = _ := by rw [finsum_sub_distrib hB hMSpec, hns]; ring
  unfold Ext.total_layout_size_le
  linarith

end HeightsProof

open HeightsProof in
theorem heights_reduction_holds : heightsReduction := by
  unfold heightsReduction EffectiveMixedShimuraModelForm forallAlgebraicFamily
  intro hP hSup hSep I U K _ _ _ φ κ _ a hφ _
  refine ⟨fun S T hS hT => ⟨?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨s, hsS, hs0⟩ := hS
    obtain ⟨t, htT, htNeZero6⟩ := hT
    filter_upwards [eventually_of_eventuallyRingHom hφ (hSup K S T).2, eventually_of_eventuallyRingHom hφ (hSup K T S).2, hφ.eventually_ne_zero2 hs0, hφ.eventually_ne_zero2 htNeZero6,
      hφ.mul s t] with i h1 h2 h3 h4 h5
    refine ⟨weightedProductSum_nonneg _ _, ?_⟩
    obtain ⟨E, _, _, _, hHeightData2, -, hE⟩ := exists_standard_ext_supporting_finset hP ((S ∪ T ∪ S * T).image (φ i))
    have hSupported18 : ∀ x ∈ S ∪ T ∪ S * T, IsInBaseField E (φ i x) := fun x hx => hE _ (Finset.mem_image_of_mem _ hx)
    obtain ⟨hLogSupS, hHeightEqS⟩ := total_log_sup_eq_height hP hHeightData2 (φ i) S (fun x hx => hSupported18 x (by simp [hx])) ⟨s, hsS, h3⟩
    obtain ⟨hLogSupT, eT⟩ := total_log_sup_eq_height hP hHeightData2 (φ i) T (fun x hx => hSupported18 x (by simp [hx])) ⟨t, htT, h4⟩
    obtain ⟨-, hPhiSpec17⟩ := total_log_sup_eq_height hP hHeightData2 (φ i) (S * T) (fun x hx => hSupported18 x (by simp [hx]))
      ⟨s * t, Finset.mul_mem_mul hsS htT, by rw [h5]; exact mul_ne_zero h3 h4⟩
    have hLogFunEq : (fun v => Real.log (ValuedPoint.max3 ⟨Qbar, φ i, v⟩ (S * T))) =
        fun v => Real.log (ValuedPoint.max3 ⟨Qbar, φ i, v⟩ S) + Real.log (ValuedPoint.max3 ⟨Qbar, φ i, v⟩ T) := by
      funext v
      have pS : 0 < ValuedPoint.max3 ⟨Qbar, φ i, v⟩ S := (h1 v).2.mpr ⟨s, hsS, hs0⟩
      have hSupPos5 : 0 < ValuedPoint.max3 ⟨Qbar, φ i, v⟩ T := (h2 v).2.mpr ⟨t, htT, htNeZero6⟩
      rw [← Real.log_mul pS.ne' hSupPos5.ne']
      exact congrArg Real.log (h1 v).1
    exact mul_left_cancel₀ (coe_finrank_pos E).ne' (by rw [← hPhiSpec17, hLogFunEq, place_sum_add hHeightData2 hLogSupS hLogSupT, hHeightEqS, eT, mul_add])
  · intro hD
    obtain ⟨s, hsS, hs0⟩ := hS
    obtain ⟨t, htT, htNeZero6⟩ := hT
    obtain ⟨M, L, hM, hL, hC⟩ := hSep K S T hD
    refine ⟨Real.log L, ?_⟩
    filter_upwards [eventually_of_eventuallyRingHom hφ hC, eventually_of_eventuallyRingHom hφ (hSup K S T).2, eventually_of_eventuallyRingHom hφ (hSup K T S).2, hφ.eventually_ne_zero2 hs0,
      hφ.eventually_ne_zero2 htNeZero6] with i h1 h2 h3 h4 h5
    obtain ⟨E, _, _, _, hHeightData2, hESpec, hE⟩ := exists_standard_ext_supporting_finset hP ((S ∪ T).image (φ i))
    have hSupported18 : ∀ x ∈ S ∪ T, IsInBaseField E (φ i x) := fun x hx => hE _ (Finset.mem_image_of_mem _ hx)
    obtain ⟨hLogSupS, hHeightEqS⟩ := total_log_sup_eq_height hP hHeightData2 (φ i) S (fun x hx => hSupported18 x (by simp [hx])) ⟨s, hsS, h4⟩
    obtain ⟨hLogSupT, eT⟩ := total_log_sup_eq_height hP hHeightData2 (φ i) T (fun x hx => hSupported18 x (by simp [hx])) ⟨t, htT, h5⟩
    have hMq : (M : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr hM
    have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
    have hle : ∀ v : AbsoluteValue Qbar ℝ,
        Real.log (v (M : Qbar)) + Real.log (ValuedPoint.max3 ⟨Qbar, φ i, v⟩ S) ≤
          Real.log L + Real.log (ValuedPoint.max3 ⟨Qbar, φ i, v⟩ T) ∧
        (IsNonarchimedean v → Real.log (v (M : Qbar)) + Real.log (ValuedPoint.max3 ⟨Qbar, φ i, v⟩ S) ≤
          Real.log (ValuedPoint.max3 ⟨Qbar, φ i, v⟩ T)) := by
      intro v
      have hVPos : 0 < v (M : Qbar) := v.pos hMq
      have pS : 0 < ValuedPoint.max3 ⟨Qbar, φ i, v⟩ S := (h2 v).2.mpr ⟨s, hsS, hs0⟩
      have hSupPos5 : 0 < ValuedPoint.max3 ⟨Qbar, φ i, v⟩ T := (h3 v).2.mpr ⟨t, htT, htNeZero6⟩
      refine ⟨?_, fun hna => ?_⟩
      · rw [← Real.log_mul hVPos.ne' pS.ne', ← Real.log_mul hL'.ne' hSupPos5.ne']
        exact Real.log_le_log (mul_pos hVPos pS) (h1 v).1
      · rw [← Real.log_mul hVPos.ne' pS.ne']
        exact Real.log_le_log (mul_pos hVPos pS) ((h1 v).2 hna)
    have key := place_sum_le_of_local_bounds hP hHeightData2 hESpec hM hLogSupS hLogSupT hle
    rw [hHeightEqS, eT] at key
    have hd := coe_finrank_pos E
    nlinarith
  · intro f i
    have : Subsingleton (({f} : Finset K) : Type) :=
      ⟨fun x y => Subtype.ext ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm)⟩
    unfold finsetHeight absoluteLogHeight2
    rw [Height.logHeight_eq_zero_of_subsingleton, zero_div]
  · intro ι _ c
    filter_upwards [hφ.one] with i h1
    obtain ⟨E, _, _, _, hHeightData2, -, hE⟩ := exists_standard_ext_supporting_finset hP ((insert 1 (Finset.univ.image c)).image (φ i))
    have hSupported18 : ∀ x ∈ insert 1 (Finset.univ.image c), IsInBaseField E (φ i x) :=
      fun x hx => hE _ (Finset.mem_image_of_mem _ hx)
    obtain ⟨-, e1⟩ := total_log_sup_eq_height hP hHeightData2 (φ i) _ hSupported18 ⟨1, Finset.mem_insert_self _ _, by rw [h1]; exact one_ne_zero⟩
    have e2 := (hP.sum E hHeightData2 ι (fun j => φ i (c j))
      (fun j => hSupported18 _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))))).2.2
    have hsup : ∀ v : AbsoluteValue Qbar ℝ, ValuedPoint.max3 ⟨Qbar, φ i, v⟩ (insert 1 (Finset.univ.image c)) =
        max 1 (⨆ j, v (φ i (c j))) := by
      intro v
      obtain ⟨-, hU, -, hUnit, -⟩ := (hSup K {1} (Finset.univ.image c)).1 ⟨Qbar, φ i, v⟩
      rw [Finset.insert_eq, hU, hUnit]
      show max (v (φ i 1)) (⨆ a : (Finset.univ.image c : Finset K), v (φ i a)) = _
      rw [h1, map_one, i_sup_image_univ_eq (fun x => v (φ i x)) c]
    have hLogFunEq : (fun v => Real.log (ValuedPoint.max3 ⟨Qbar, φ i, v⟩ (insert 1 (Finset.univ.image c)))) =
        fun v => Real.log (max 1 (⨆ j, v (φ i (c j)))) := by
      funext v
      rw [hsup v]
    exact mul_left_cancel₀ (coe_finrank_pos E).ne' (by rw [← e1, hLogFunEq]; exact e2)

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph
