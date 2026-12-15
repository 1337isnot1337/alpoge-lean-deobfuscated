/- Reading edition
Combines isolated exceptional points, frame cycle counts and polynomial root
multiplicities to establish the column decomposition for split polynomial systems.
-/

import P.GeometricBounds.M.MonodromyStepInterface

noncomputable section

open Set Filter Topology Metric Polynomial

namespace ArithmeticCore.MilnorWood2.RootMonodromy
open ArithmeticCore.MilnorWood2.Order ArithmeticCore.MilnorWood2.Monodromy

variable {k d L : ℕ} {u₀ : WeightedPlaneAndMonicCoefficients k d} {a : ℕ → ℝ} {β : ℕ → ℂ}

private lemma interval_index_eq_of_mem_open_closed (ha : StrictMono a) {x : ℝ} {s t : ℕ} (hs : x ∈ Ioo (a s) (a (s + 1)))
    (ht : x ∈ Icc (a t) (a (t + 1))) : s = t := by
  rcases lt_trichotomy s t with h | h | h
  · have : a (s + 1) ≤ a t := ha.monotone h
    linarith [hs.2, ht.1]
  · exact h
  · have : a (t + 1) ≤ a s := ha.monotone h
    linarith [hs.1, ht.2]

private lemma exceptional_point_eq_column_center (h : IsExceptionalStripPartition u₀ L a β) {x y : ℝ} {t : ℕ} (hx : x ∈ Icc (a t) (a (t + 1)))
    (hreg : ¬IsSeparableAt u₀ x y) : t < L ∧ (⟨x, y⟩ : ℂ) = β t := by
  obtain ⟨s, hs, he⟩ := h.2.2 ⟨x, y⟩ (Or.inl hreg)
  have hStep69 := h.2.1 s hs
  rw [← he] at hStep69
  obtain rfl := interval_index_eq_of_mem_open_closed h.1 hStep69 hx
  exact ⟨hs, he⟩

private lemma normalized_outside_split_points (hP : RootCoveringProps) (hk : 0 < k) (h : IsExceptionalStripPartition u₀ L a β) {T : ℂ}
    (hT : ∀ t < L, T ≠ β t) : u₀.HasTotalMultiplicity T := by
  obtain ⟨-, -, hu⟩ := hP k d hk
  obtain ⟨-, -, -, hColumnProp, -⟩ := hu u₀
  have hsep : (u₀.F T).Separable := by
    by_contra hs
    obtain ⟨t, ht, rfl⟩ := h.2.2 T (Or.inl hs)
    exact hT t ht rfl
  have hNotRoot : ¬(monicPolyOfCoeffs u₀.2).IsRoot T := by
    intro hr
    obtain ⟨t, ht, rfl⟩ := h.2.2 T (Or.inr hr)
    exact hT t ht rfl
  exact ⟨k, hColumnProp T hsep, by rw [rootMultiplicity_eq_zero hNotRoot, zero_add]⟩

private lemma column_admissible_and_branch_count (hO : frameLocalCycleStructure) (hk : 0 < k) (S : Frame k d) (h : IsExceptionalStripPartition u₀ L a β) {t : ℕ}
    (ht : t < L) : IsSeparableRectangle u₀ (a t) (a (t + 1)) ((β t).im + 1) ∧
      u₀.HasLocalBranchCount (β t) (Nat.card (Quot fun v w => S.M u₀ (a t) (a (t + 1)) ((β t).im + 1) v = w)) := by
  have hStep69 := h.2.1 t ht
  have hab : a t ≤ a (t + 1) := (h.1 (Nat.lt_succ_self t)).le
  have hBoth : ∀ y, IsSeparableAt u₀ (a t) y ∧ IsSeparableAt u₀ (a (t + 1)) y := by
    intro y
    constructor
    · by_contra hr
      have he : a t = (β t).re := by simpa using congrArg Complex.re (exceptional_point_eq_column_center h ⟨le_rfl, hab⟩ hr).2
      linarith [hStep69.1]
    · by_contra hr
      have he : a (t + 1) = (β t).re := by
        simpa using congrArg Complex.re (exceptional_point_eq_column_center h ⟨hab, le_rfl⟩ hr).2
      linarith [hStep69.2]
  have hadm : ∀ c, c ≠ (β t).im → IsSeparableRectangle u₀ (a t) (a (t + 1)) c := by
    intro c hc
    refine ⟨hab, hBoth, fun x hx => ?_⟩
    by_contra hr
    exact hc (by simpa using congrArg Complex.im (exceptional_point_eq_column_center h hx hr).2)
  obtain ⟨c, hcLow, hc⟩ := ((S.low u₀).and (eventually_lt_atBot (β t).im)).exists
  have hCount := hO k d S u₀ (a t) (a (t + 1)) c ((β t).im + 1) (β t) hk hStep69 ⟨hc, by linarith⟩ (by
    intro x hx y hxy
    by_contra hr
    have he := (exceptional_point_eq_column_center h hx hr).2
    have h1 : x = (β t).re := by simpa using congrArg Complex.re he
    have h2 : y = (β t).im := by simpa using congrArg Complex.im he
    rcases hxy with hxy | ⟨-, hy⟩
    · exact hxy h1
    · exact hy h2)
  rw [hcLow _ _ (hadm c hc.ne), inv_one, mul_one] at hCount
  exact ⟨hadm _ (by linarith), hCount.1⟩

private lemma monic_eq_prod_linear_factors {n : ℕ} {p : ℂ[X]} (hm : p.Monic) (hn : p.natDegree = n) :
    ∃ y : Fin n → ℂ, p = ∏ i, (X - C (y i)) := by
  obtain ⟨l, hl⟩ : ∃ l : List ℂ, (l : Multiset ℂ) = p.roots := ⟨_, Multiset.coe_toList _⟩
  have hlen : l.length = n := by
    rw [← Multiset.coe_card, hl, IsAlgClosed.card_roots_eq_natDegree, hn]
  subst hlen
  refine ⟨fun i => l[i.1], ?_⟩
  have hOfFn := List.ofFn_getElem_eq_map l (fun a => X - C a)
  rw [← List.prod_ofFn, hOfFn]
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm IsAlgClosed.card_roots_eq_natDegree, ← hl]
  rw [Multiset.map_coe, Multiset.prod_coe]

private lemma filtered_root_card_eq_multiplicity {n : ℕ} {y y' z : Fin n → ℂ} {p q : ℂ[X]} {P : ℂ → Prop}
    [DecidablePred P] {c : ℂ} (hp : p = ∏ i, (X - C (y i))) (hq : q = ∏ i, (X - C (y' i)))
    (hz : q = ∏ i, (X - C (z i))) (hP : ∀ j, P (y' j) ↔ y j = c) :
    (Finset.univ.filter fun i => P (z i)).card = p.rootMultiplicity c := by
  classical
  have hroots : ∀ f : Fin n → ℂ, (∏ i, (X - C (f i))).roots = Finset.univ.val.map f := by
    intro f
    have : (∏ i, (X - C (f i))) = ((Finset.univ.val.map f).map fun a => X - C a).prod := by
      rw [Multiset.map_map]
      rfl
    rw [this, roots_multiset_prod_X_sub_C]
  have h1 : (Finset.univ.filter fun i => P (z i)).card = Multiset.countP P (Finset.univ.val.map z) := by
    rw [Multiset.countP_map]
    rfl
  have h2 : Multiset.countP P (Finset.univ.val.map y') = Multiset.count c (Finset.univ.val.map y) := by
    rw [Multiset.countP_map, Multiset.count_map]
    congr 1
    exact Multiset.filter_congr fun j _ => (hP j).trans eq_comm
  rw [h1, ← hroots z, ← hz, hq, hroots y', h2, ← hroots y, ← hp, count_roots]

private lemma eq_of_both2 {u : WeightedPlaneAndMonicCoefficients k d} {T : ℂ} {m n : ℕ} (hm : u.HasLocalBranchCount T m)
    (hn : u.HasLocalBranchCount T n) : m = n := by
  obtain ⟨r, hr⟩ := (hm.and hn).exists
  exact hr.1.symm.trans hr.2

private lemma exists_margin (h : IsExceptionalStripPartition u₀ L a β) : ∃ δ > 0,
    (∀ t < L, a t + δ < (β t).re ∧ (β t).re + δ < a (t + 1)) ∧ δ < 1 := by
  have hEventually : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∀ t ∈ Finset.range L, a t + δ < (β t).re ∧ (β t).re + δ < a (t + 1)) ∧ δ < 1 := by
    refine ((eventually_all_finset _).2 fun t ht => ?_).and ?_
    · have hb := h.2.1 t (Finset.mem_range.1 ht)
      filter_upwards [nhdsWithin_le_nhds
        ((eventually_lt_nhds (sub_pos.2 hb.1)).and (eventually_lt_nhds (sub_pos.2 hb.2)))] with δ hδ
      exact ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
    · exact nhdsWithin_le_nhds (eventually_lt_nhds one_pos)
  obtain ⟨δ, hδ, hDeltaLt⟩ := (hEventually.and self_mem_nhdsWithin).exists
  exact ⟨δ, hDeltaLt, fun t ht => hδ.1 t (Finset.mem_range.2 ht), hδ.2⟩

theorem column_decomposition_of_split_data : ColumnDecompositionStep := by
  intro hBase hPolyData hGrowthPrime hLift hAux k d Q u₀ L a β hEstimate
  refine ⟨fun T hT => normalized_outside_split_points hGrowthPrime Q.pos hEstimate hT, ?_⟩
  obtain ⟨δ, hδ, hDeltaSep, hδ1⟩ := exists_margin hEstimate
  have hball : ∀ s < L, ∀ w ∈ ball (β s) δ, w.re ∈ Ioo (a s) (a (s + 1)) ∧ w.im < (β s).im + 1 := by
    intro s hs w hw
    rw [mem_ball, dist_eq_norm] at hw
    have h1 := (abs_le.1 (Complex.abs_re_le_norm (w - β s)))
    have h2 := (abs_le.1 (Complex.abs_im_le_norm (w - β s)))
    simp only [Complex.sub_re, Complex.sub_im] at h1 h2
    obtain ⟨hLeft, hRight⟩ := hDeltaSep s hs
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  obtain ⟨hmonic, hRoots, -, -, hPolyProp⟩ := hPolyData (d + 2) u₀.2
  obtain ⟨y, hy⟩ := monic_eq_prod_linear_factors hmonic hRoots
  have hcol := fun t (ht : t < L) => column_admissible_and_branch_count hAux Q.pos Q.S hEstimate ht
  have hloc : ∀ᶠ u in 𝓝 u₀, ∀ t ∈ Finset.range L, IsSeparableRectangle u (a t) (a (t + 1)) ((β t).im + 1) ∧
      Q.S.M u (a t) (a (t + 1)) ((β t).im + 1) = Q.S.M u₀ (a t) (a (t + 1)) ((β t).im + 1) :=
    (eventually_all_finset _).2 fun t ht =>
      (hLift k (d + 2) Q.S u₀ _ _ _ Q.pos (hcol t (Finset.mem_range.1 ht)).1).2.2
  refine ⟨_, ((continuous_snd.tendsto u₀).eventually (hPolyProp y hy δ hδ)).and hloc, fun u hu => ?_⟩
  obtain ⟨⟨y', hy', hyy'⟩, hM⟩ := hu
  classical
  set z := Q.R.y u.degreeSteps
  have hFactor : monicPolyOfCoeffs u.1.2 = ∏ i, (X - C (z i)) := Q.R.prod u.degreeSteps
  have hYInBeta : ∀ j, ∃ s < L, y j = β s := fun j => hEstimate.2.2 _ (Or.inr (by
    rw [hy, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)))
  have hZInY : ∀ i, ∃ j, z i = y' j := by
    intro i
    have hr : (∏ j, (X - C (y' j))).IsRoot (z i) := by
      rw [← hy', hFactor, IsRoot, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hr
    obtain ⟨j, -, hj⟩ := hr
    exact ⟨j, by simpa [sub_eq_zero] using hj⟩
  have hYNear : ∀ j, ∃ s < L, y j = β s ∧ y' j ∈ ball (β s) δ := by
    intro j
    obtain ⟨s, hs, hsSpec7⟩ := hYInBeta j
    refine ⟨s, hs, hsSpec7, ?_⟩
    rw [mem_ball, dist_eq_norm, ← hsSpec7]
    exact (norm_le_pi_norm (y' - y) j).trans_lt hyy'
  have huniq : ∀ s < L, ∀ t, ∀ w ∈ ball (β s) δ, w.re ∈ Ioo (a t) (a (t + 1)) → s = t := by
    intro s hs t w hw hwt
    exact (interval_index_eq_of_mem_open_closed hEstimate.1 hwt (Ioo_subset_Icc_self (hball s hs w hw).1)).symm
  have hZInBall : ∀ i, ∃ s, s < L ∧ z i ∈ ball (β s) δ := by
    intro i
    obtain ⟨j, hj⟩ := hZInY i
    obtain ⟨s, hs, -, hb⟩ := hYNear j
    exact ⟨s, hs, hj ▸ hb⟩
  choose col hLocalWitness hEqualizerComap using hZInBall
  have hColIff : ∀ t < L, ∀ i, col i = t ↔ z i ∈ ball (β t) δ := by
    intro t ht i
    constructor
    · rintro rfl
      exact hEqualizerComap i
    · intro hb
      exact huniq _ (hLocalWitness i) t _ (hEqualizerComap i) (hball t ht _ hb).1
  have hS : ∀ t < L, (Finset.univ.filter fun i => col i = t) =
      Q.R.at u {T | T.re ∈ Ioo (a t) (a (t + 1)) ∧ T.im < (β t).im + 1} := by
    intro t ht
    ext i
    simp only [RootTrackingData.at, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      exact hball _ (hLocalWitness i) _ (hEqualizerComap i)
    · rintro ⟨h1, -⟩
      exact huniq _ (hLocalWitness i) t _ (hEqualizerComap i) h1
  refine ⟨col, ⟨fun i j hij => ?_, fun i => ⟨hLocalWitness i, (hball _ (hLocalWitness i) _ (hEqualizerComap i)).1⟩⟩, fun t ht => ?_⟩
  · by_contra hlt'
    have hlt := not_le.1 hlt'
    have hle := (Q.R.sorted u.degreeSteps).monotone hij
    rw [Prod.Lex.toLex_le_toLex] at hle
    have hStep69 : (z i).re ≤ (z j).re := by
      rcases hle with hle | ⟨hle, -⟩
      · exact hle.le
      · exact hle.le
    have hi := (hball _ (hLocalWitness i) _ (hEqualizerComap i)).1
    have hj := (hball _ (hLocalWitness j) _ (hEqualizerComap j)).1
    have : a (col j + 1) ≤ a (col i) := hEstimate.1.monotone hlt
    linarith [hi.1, hj.2]
  have hcard : (Finset.univ.filter fun i => col i = t).card = (monicPolyOfCoeffs u₀.2).rootMultiplicity (β t) := by
    rw [Finset.filter_congr fun i _ => hColIff t ht i]
    refine filtered_root_card_eq_multiplicity (P := (· ∈ ball (β t) δ)) hy hy' hFactor fun j => ?_
    obtain ⟨s, hs, hsSpec7, hb⟩ := hYNear j
    constructor
    · intro hyMem40
      obtain rfl := huniq s hs t _ hb (hball t ht _ hyMem40).1
      exact hsSpec7
    · intro hyMem40
      rw [← hyMem40, hsSpec7]
      exact hb
  have hrel : (fun v w => Q.S.M u₀ (a t) (a (t + 1)) ((β t).im + 1) v = w) =
      fun v w => walkEndpoint (Q.ε u) v (subsetWord (Finset.univ.filter fun i => col i = t)) = w := by
    funext v w
    obtain ⟨hA, hEdge⟩ := hM t (Finset.mem_range.2 ht)
    rw [← hEdge, (Q.edges u).2.2 _ _ _ v hA, hS t ht]
  have hColumnProp : u₀.HasLocalBranchCount (β t) (coxeterCycleCount (Q.ε u) (Finset.univ.filter fun i => col i = t)) := by
    unfold coxeterCycleCount
    rw [← hrel]
    exact (hcol t ht).2
  refine ⟨hcard, hColumnProp, ?_⟩
  rw [← hBase.boundaryData d (Fin k) (Q.ε u) _ (Q.edges u).1.1, Fintype.card_fin, hcard]
  constructor
  · rintro ⟨n, hn, hnk⟩
    rwa [eq_of_both2 hColumnProp hn]
  · intro hk
    exact ⟨_, hColumnProp, hk⟩

end ArithmeticCore.MilnorWood2.RootMonodromy
