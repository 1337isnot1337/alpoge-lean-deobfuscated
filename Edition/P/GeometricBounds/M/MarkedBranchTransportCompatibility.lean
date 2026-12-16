/- Reading edition
Uses stability of right limit sheets and transported generator actions to prove
compatibility of marked edge labelings locally and along continuous paths.

The marked argument takes Z to be the union of the finite nonseparable locus
from hRootCovering and the range of y. This includes every tracked point,
even if its fibre is separable. Gaps in the real and imaginary coordinates of Z
let us isolate the column of y i and place cuts just below and above y i.
The strip sides and cuts avoid both sets, and raising the cut appends only
gen i to the ordered product.
-/

import P.GeometricBounds.M.MarkedMonodromyProofDependencies

open Set Filter Topology Metric Equiv ArithmeticCore.MilnorWood2.Order ArithmeticCore.MilnorWood2.Monodromy ArithmeticCore.MilnorWood2.RootMonodromy

namespace ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding

variable {k d n : ℕ}

private theorem finite_set_positive_separation {S : Set ℝ} (hS : S.Finite) (c : ℝ) :
    ∃ δ > 0, ∀ s ∈ S, s ≠ c → δ ≤ |s - c| := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hS.subset (sdiff_subset (t := {c}))).isClosed.isOpen_compl c
    (fun hc => hc.2 rfl)
  refine ⟨δ, hδ, fun s hs hSetMem => ?_⟩
  by_contra hlt
  exact hball (show s ∈ ball c δ by rw [mem_ball, Real.dist_eq]; exact lt_of_not_ge hlt) ⟨hs, hSetMem⟩

private theorem ordered_prod_insert_max {D : ℕ} {P : Finset (Fin D)} {i : Fin D} (hP : ∀ j ∈ P, j < i) :
    subsetWord (insert i P) = subsetWord P * gen i := by
  have key : ∀ l : List (Fin D), l.Pairwise (· < ·) → i ∈ l →
      l.filter (· ∈ insert i P) = l.filter (· ∈ P) ++ [i] := by
    intro l hl hi
    induction l with
    | nil => simp at hi
    | cons a l ih =>
      rw [List.pairwise_cons] at hl
      rcases List.mem_cons.1 hi with rfl | hi'
      · have h1 : l.filter (· ∈ insert i P) = [] := List.filter_eq_nil_iff.2 fun x hx => by
          have := hl.1 x hx
          simp only [Finset.mem_insert, decide_eq_true_eq, not_or]
          exact ⟨this.ne', fun h => absurd (hP x h) (not_lt.2 this.le)⟩
        have h2 : l.filter (· ∈ P) = [] := List.filter_eq_nil_iff.2 fun x hx => by
          have := hl.1 x hx
          simp only [decide_eq_true_eq]
          exact fun h => absurd (hP x h) (not_lt.2 this.le)
        have h3 : i ∉ P := fun h => lt_irrefl _ (hP i h)
        rw [List.filter_cons, List.filter_cons, h1, h2]
        simp [h3]
      · have hai : a ≠ i := (hl.1 i hi').ne
        rw [List.filter_cons, List.filter_cons, ih hl.2 hi']
        by_cases ha : a ∈ P <;> simp [ha, hai]
  simp only [subsetWord, wordProduct2]
  rw [key _ (List.pairwise_lt_finRange D) (List.mem_finRange i)]
  simp

private theorem act_inv_mul_eq_of_act_eq (walkTrace : wordActionLaws) {D : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    {ε ε' : Fin (D + 2) → Sym2 V} {g g' h h' : Order.InvolutionGroup (D + 2)} (hg : ∀ v, walkEndpoint ε' v g' = walkEndpoint ε v g)
    (hh : ∀ v, walkEndpoint ε' v h' = walkEndpoint ε v h) (v : V) : walkEndpoint ε' v (g'⁻¹ * h') = walkEndpoint ε v (g⁻¹ * h) := by
  have mul : ∀ (e : Fin (D + 2) → Sym2 V) w g h, walkEndpoint e w (g * h) = walkEndpoint e (walkEndpoint e w g) h :=
    fun e w g h => (((walkTrace D V e w).2.2.2.2 g).1 h).1
  have one : ∀ (e : Fin (D + 2) → Sym2 V) w, walkEndpoint e w 1 = w := fun e w => (walkTrace D V e w).2.1
  have inj : ∀ x y, walkEndpoint ε x g = walkEndpoint ε y g → x = y := by
    intro x y hxy
    have hx : walkEndpoint ε (walkEndpoint ε x g) g⁻¹ = x := by rw [← mul, mul_inv_cancel, one]
    have hy : walkEndpoint ε (walkEndpoint ε y g) g⁻¹ = y := by rw [← mul, mul_inv_cancel, one]
    rw [← hx, ← hy, hxy]
  have key : walkEndpoint ε' v g'⁻¹ = walkEndpoint ε v g⁻¹ := by
    apply inj
    have e1 : walkEndpoint ε (walkEndpoint ε' v g'⁻¹) g = v := by rw [← hg, ← mul, inv_mul_cancel, one]
    have e2 : walkEndpoint ε (walkEndpoint ε v g⁻¹) g = v := by rw [← mul, inv_mul_cancel, one]
    rw [e1, e2]
  rw [mul, mul, hh, key]

open Classical in
private theorem eventually_cut_product_action_eq (cross : FrameMonodromyProps) (edges : MarkedBranchTransportProperties) (Q : MarkedBranchData k d n)
    (u : AdmissibleParameters2 k (d + 2) n) {a b h : ℝ} (hadm : IsSeparableRectangle u.1.1 a b h)
    (hAvoid11 : ∀ p, (Q.R'.y (Q.all u) p).re ≠ a ∧ (Q.R'.y (Q.all u) p).re ≠ b ∧ (Q.R'.y (Q.all u) p).im ≠ h) :
    ∀ᶠ u' in 𝓝 u, ∀ v, walkEndpoint (Q.ε' u') v (Q.R'.K (Q.all u) (Q.all u')
      (subsetWord {p | (Q.R'.y (Q.all u) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all u) p).im < h})) =
      walkEndpoint (Q.ε' u) v (subsetWord {p | (Q.R'.y (Q.all u) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all u) p).im < h}) := by
  have hContAll2 : Continuous Q.all := (edges k d n Q).1
  have hEdges := fun w => ((edges k d n Q).2 w).2.2
  set out : Set ℂ := {T | T.re < a} ∪ {T | b < T.re} ∪ {T | h < T.im} with hout
  set P : Finset (Fin (d + n + 2)) := {p | (Q.R'.y (Q.all u) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all u) p).im < h}
    with hP
  have hoff : ∀ j, j ∉ P → Q.R'.y (Q.all u) j ∈ out := by
    intro j hj
    obtain ⟨ha, hb, hh⟩ := hAvoid11 j
    simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and, mem_Ioo, not_and, not_lt] at hj
    simp only [hout, mem_union, mem_ofPred_eq]
    by_cases h1 : (Q.R'.y (Q.all u) j).re < a
    · exact Or.inl (Or.inl h1)
    by_cases h2 : b < (Q.R'.y (Q.all u) j).re
    · exact Or.inl (Or.inr h2)
    have hReInIoo : a < (Q.R'.y (Q.all u) j).re ∧ (Q.R'.y (Q.all u) j).re < b :=
      ⟨lt_of_le_of_ne (not_lt.1 h1) (Ne.symm ha), lt_of_le_of_ne (not_lt.1 h2) hb⟩
    exact Or.inr (lt_of_le_of_ne (hj hReInIoo) (Ne.symm hh))
  have hbo : IsOpen {T : ℂ | T.re ∈ Ioo a b ∧ T.im < h} :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_lt Complex.continuous_im continuous_const)
  have hOutOpen : IsOpen out :=
    ((isOpen_lt Complex.continuous_re continuous_const).union
      (isOpen_lt continuous_const Complex.continuous_re)).union
      (isOpen_lt continuous_const Complex.continuous_im)
  have hdisj : ∀ T ∈ out, ¬(T.re ∈ Ioo a b ∧ T.im < h) := by
    intro T hT hT'
    simp only [hout, mem_ofPred_eq, mem_union, mem_Ioo] at hT hT'
    rcases hT with (hT | hT) | hT <;> linarith [hT'.1.1, hT'.1.2, hT'.2]
  have ht : ∀ p, Tendsto (fun w : AdmissibleParameters2 k (d + 2) n => Q.R'.y (Q.all w) (Q.R'.π (Q.all u) (Q.all w) p)) (𝓝 u)
      (𝓝 (Q.R'.y (Q.all u) p)) := fun p => (Q.R'.hLocalCompat2 (Q.all u) p).comp (hContAll2.tendsto u)
  have hEventuallyMaps : ∀ᶠ w in 𝓝 u, ∀ p, (p ∈ P → Q.R'.y (Q.all w) (Q.R'.π (Q.all u) (Q.all w) p) ∈
      {T : ℂ | T.re ∈ Ioo a b ∧ T.im < h}) ∧
      (p ∉ P → Q.R'.y (Q.all w) (Q.R'.π (Q.all u) (Q.all w) p) ∈ out) := by
    refine eventually_all.2 fun p => Eventually.and ?_ ?_
    · by_cases hp : p ∈ P
      · have hp' : Q.R'.y (Q.all u) p ∈ {T : ℂ | T.re ∈ Ioo a b ∧ T.im < h} := by
          simpa [hP] using hp
        exact ((ht p).eventually_mem (hbo.mem_nhds hp')).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' hp
    · by_cases hp : p ∈ P
      · exact Eventually.of_forall fun _ h' => absurd hp h'
      · exact ((ht p).eventually_mem (hOutOpen.mem_nhds (hoff p hp))).mono fun _ h' _ => h'
  have E2 : ∀ᶠ w in 𝓝 u, ∀ p q, (Q.R'.y (Q.all u) q).re < (Q.R'.y (Q.all u) p).re →
      (Q.R'.y (Q.all w) (Q.R'.π (Q.all u) (Q.all w) q)).re <
        (Q.R'.y (Q.all w) (Q.R'.π (Q.all u) (Q.all w) p)).re := by
    refine eventually_all.2 fun p => eventually_all.2 fun q => ?_
    by_cases hpq : (Q.R'.y (Q.all u) q).re < (Q.R'.y (Q.all u) p).re
    · exact (((Complex.continuous_re.tendsto _).comp (ht q)).eventually_lt
        ((Complex.continuous_re.tendsto _).comp (ht p)) hpq).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => absurd h' hpq
  have hcont : Continuous fun w : AdmissibleParameters2 k (d + 2) n => w.1.1 := continuous_fst.comp continuous_subtype_val
  have hEventually69 := (hcont.tendsto u).eventually ((cross k (d + 2) Q.S u.1.1 a b h Q.pos hadm).2.2)
  filter_upwards [hEventuallyMaps, E2, hEventually69] with w h1 h2 h3 v
  have hat : ({p | (Q.R'.y (Q.all w) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all w) p).im < h} : Finset _) =
      P.map (Q.R'.π (Q.all u) (Q.all w)).toEmbedding := by
    ext j
    rw [Finset.mem_map_equiv]
    have hj : j = Q.R'.π (Q.all u) (Q.all w) ((Q.R'.π (Q.all u) (Q.all w)).symm j) :=
      (Equiv.apply_symm_apply _ j).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hw
      by_contra hp
      have hFromH1 := (h1 _).2 hp
      rw [← hj] at hFromH1
      exact hdisj _ hFromH1 hw
    · intro hp
      have := (h1 _).1 hp
      rwa [← hj] at this
  have hKMapEq : Q.R'.K (Q.all u) (Q.all w) (subsetWord P) =
      subsetWord (P.map (Q.R'.π (Q.all u) (Q.all w)).toEmbedding) := by
    refine Q.R'.low _ _ P fun p hp q hq hqp => (Q.R'.sorted (Q.all w)).lt_iff_lt.1 ?_
    refine Prod.Lex.toLex_lt_toLex.2 (Or.inl (h2 p q ?_))
    have hLexLt := (Q.R'.sorted (Q.all u)).lt_iff_lt.2 hqp
    rcases Prod.Lex.toLex_lt_toLex.1 hLexLt with hReTendsto | ⟨hReTendsto, hImTendsto⟩
    · exact hReTendsto
    · exfalso
      apply hq
      simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simp only at hReTendsto hImTendsto
      exact ⟨hReTendsto ▸ hp.1, lt_trans hImTendsto hp.2⟩
  calc walkEndpoint (Q.ε' w) v (Q.R'.K (Q.all u) (Q.all w) (subsetWord P))
      = walkEndpoint (Q.ε' w) v (subsetWord {p | (Q.R'.y (Q.all w) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all w) p).im < h}) := by
        rw [hKMapEq, hat]
    _ = Q.S.M w.1.1 a b h v := (hEdges w a b h v h3.1).symm
    _ = Q.S.M u.1.1 a b h v := by rw [h3.2]
    _ = walkEndpoint (Q.ε' u) v (subsetWord P) := hEdges u a b h v hadm

private theorem eventually_transport_gen_action_eq (walkTrace : wordActionLaws) (hRootCovering : RootCoveringProps) (cross : FrameMonodromyProps) (edges : MarkedBranchTransportProperties)
    (Q : MarkedBranchData k d n) (u : AdmissibleParameters2 k (d + 2) n) (i : Fin (d + n + 2)) :
    ∀ᶠ u' in 𝓝 u, ∀ v, walkEndpoint (Q.ε' u') v (Q.R'.K (Q.all u) (Q.all u') (gen i)) = walkEndpoint (Q.ε' u) v (gen i) := by
  classical
  set y := Q.R'.y (Q.all u) with hy
  set Z : Set ℂ := {T | ¬(u.1.1.F T).Separable} ∪ range y with hZDef
  have hZFinite : Z.Finite := (((hRootCovering k (d + 2) Q.pos).2.2 u.1.1).2.1).union (finite_range y)
  have hYMemZ : ∀ j, y j ∈ Z := fun j => Or.inr ⟨j, rfl⟩
  have hinj : Function.Injective y := fun j j' e =>
    (Q.R'.sorted (Q.all u)).injective (by simp only [hy] at e; simp only [e])
  set c := (y i).re with hc
  set e := (y i).im with he
  obtain ⟨δ, hδ, hReSep⟩ := finite_set_positive_separation (hZFinite.image Complex.re) c
  obtain ⟨η, hη, hImSep⟩ := finite_set_positive_separation (hZFinite.image Complex.im) e
  have hcol : ∀ T ∈ Z, T.re ∈ Icc (c - δ / 2) (c + δ / 2) → T.re = c := by
    intro T hT hab
    by_contra hNonzero
    have h1 := hReSep T.re ⟨T, hT, rfl⟩ hNonzero
    have h2 : |T.re - c| ≤ δ / 2 := abs_sub_le_iff.2 ⟨by linarith [hab.2], by linarith [hab.1]⟩
    linarith
  have hImIsolated : ∀ T ∈ Z, |T.im - e| < η → T.im = e := by
    intro T hT hlt
    by_contra hNonzero
    have := hImSep T.im ⟨T, hT, rfl⟩ hNonzero
    linarith
  have hadm : ∀ h, |h - e| < η → h ≠ e → IsSeparableRectangle u.1.1 (c - δ / 2) (c + δ / 2) h := by
    intro h hh hNonzero
    refine ⟨by linarith, fun t => ⟨?_, ?_⟩, fun x _ => ?_⟩
    · by_contra hT
      have := hcol ⟨c - δ / 2, t⟩ (Or.inl hT) ⟨le_rfl, by linarith⟩
      simp only at this
      linarith
    · by_contra hT
      have := hcol ⟨c + δ / 2, t⟩ (Or.inl hT) ⟨by linarith, le_rfl⟩
      simp only at this
      linarith
    · by_contra hT
      exact hNonzero (hImIsolated ⟨x, h⟩ (Or.inl hT) hh)
  have hAvoid11 : ∀ h, |h - e| < η → h ≠ e → ∀ p, (y p).re ≠ c - δ / 2 ∧ (y p).re ≠ c + δ / 2 ∧ (y p).im ≠ h := by
    intro h hh hNonzero p
    refine ⟨fun hp => ?_, fun hp => ?_, fun hp => hNonzero ?_⟩
    · have := hcol _ (hYMemZ p) (by rw [hp]; exact ⟨le_rfl, by linarith⟩)
      linarith
    · have := hcol _ (hYMemZ p) (by rw [hp]; exact ⟨by linarith, le_rfl⟩)
      linarith
    · rw [← hp]
      exact hImIsolated _ (hYMemZ p) (by rw [hp]; exact hh)
  have h0 : |e - η / 2 - e| < η := by
    rw [show e - η / 2 - e = -(η / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith
  have h1 : |e + η / 2 - e| < η := by
    rw [show e + η / 2 - e = η / 2 by ring, abs_of_pos (by linarith)]; linarith
  have hReTendsto : ∀ j, (y j).re ∈ Ioo (c - δ / 2) (c + δ / 2) → (y j).re = c :=
    fun j hj => hcol _ (hYMemZ j) (Ioo_subset_Icc_self hj)
  have hlt : ∀ j ∈ ({p | (y p).re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ (y p).im < e - η / 2} : Finset (Fin (d + n + 2))), j < i := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    apply (Q.R'.sorted (Q.all u)).lt_iff_lt.1
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨hReTendsto j hj.1, by simp only; linarith [hj.2]⟩)
  have hFilterEq : ({p | (y p).re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ (y p).im < e + η / 2} : Finset (Fin (d + n + 2))) =
      insert i ({p | (y p).re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ (y p).im < e - η / 2} : Finset (Fin (d + n + 2))) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hj, hj1⟩
      by_cases hji : (y j).im = e
      · exact Or.inl (hinj (Complex.ext (hReTendsto j hj) hji))
      · refine Or.inr ⟨hj, ?_⟩
        by_contra hControl4
        exact hji (hImIsolated _ (hYMemZ j) (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩))
    · rintro (rfl | ⟨hj, hj0⟩)
      · exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
      · exact ⟨hj, by linarith⟩
  have hgen : gen i = (subsetWord ({p | (y p).re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ (y p).im < e - η / 2} : Finset (Fin (d + n + 2))))⁻¹ *
      subsetWord ({p | (y p).re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ (y p).im < e + η / 2} : Finset (Fin (d + n + 2))) := by
    rw [hFilterEq, ordered_prod_insert_max hlt, inv_mul_cancel_left]
  have hCrossEdges := eventually_cut_product_action_eq cross edges Q u (hadm _ h0 (by linarith)) (hAvoid11 _ h0 (by linarith))
  have A1 := eventually_cut_product_action_eq cross edges Q u (hadm _ h1 (by linarith)) (hAvoid11 _ h1 (by linarith))
  filter_upwards [hCrossEdges, A1] with w hNear13 g1 v
  rw [hgen, map_mul, map_inv]
  convert act_inv_mul_eq_of_act_eq walkTrace hNear13 g1 v using 4

private theorem gen_ne_one (walkTrace : wordActionLaws) {D : ℕ} (i : Fin (D + 2)) : gen i ≠ (1 : Order.InvolutionGroup (D + 2)) := by
  intro h
  have L := walkTrace D (Fin 2) (fun _ => s(0, 1)) 0
  have h1 := (L.2.2.2.1 i).1
  rw [h, L.2.1] at h1
  simp [Monodromy.edgeSwap] at h1

private theorem retract_conj_diag_gen_ne_one (walkTrace : wordActionLaws) {D : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    {ε : Fin (D + 2) → Sym2 V} {q : Fin (D + 2)} {v w : V} (c : Order.InvolutionGroup (D + 2)) (hq : ε q = s(w, w))
    (hc : walkEndpoint ε v c⁻¹ = w) : exists_conjugating ε v (c⁻¹ * gen q * c) ≠ 1 := by
  have hCocycle : ∀ x g h, walkEndpoint ε x (g * h) = walkEndpoint ε (walkEndpoint ε x g) h ∧ exists_conjugating ε x (g * h) = exists_conjugating ε x g * exists_conjugating ε (walkEndpoint ε x g) h :=
    fun x g h => ((walkTrace D V ε x).2.2.2.2 g).1 h
  have hw := (walkTrace D V ε w).2.2.2.1 q
  have hSquareGenEq : walkEndpoint ε w (gen q) = w := by rw [hw.1, hq]; simp [Monodromy.edgeSwap]
  have hlq : exists_conjugating ε w (gen q) = gen q := by rw [hw.2, hq]; simp
  have hDzInvMul : exists_conjugating ε v c⁻¹ * exists_conjugating ε w c = 1 := by
    have := (hCocycle v c⁻¹ c).2
    rw [inv_mul_cancel, (walkTrace D V ε v).2.2.1, hc] at this
    exact this.symm
  have hinv : exists_conjugating ε w c = (exists_conjugating ε v c⁻¹)⁻¹ := eq_inv_of_mul_eq_one_right hDzInvMul
  intro h
  rw [(hCocycle v _ c).2, (hCocycle v c⁻¹ (gen q)).2, (hCocycle v c⁻¹ (gen q)).1, hc, hSquareGenEq, hlq, hinv] at h
  apply gen_ne_one walkTrace q
  have h' := congrArg (fun t => (exists_conjugating ε v c⁻¹)⁻¹ * t * exists_conjugating ε v c⁻¹) h
  simpa [mul_assoc] using h'

private theorem eventually_transport_marked_index (edges : MarkedBranchTransportProperties) (Q : MarkedBranchData k d n) (u : AdmissibleParameters2 k (d + 2) n)
    (i : Fin n) : ∀ᶠ u' in 𝓝 u, Q.R'.π (Q.all u) (Q.all u') (Q.m u i) = Q.m u' i := by
  have hContAll2 : Continuous Q.all := (edges k d n Q).1
  have hContCoord : Continuous fun u' : AdmissibleParameters2 k (d + 2) n => (u'.1.2 i).1 :=
    ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)).fst
  have hinj : Function.Injective (Q.R'.y (Q.all u)) := fun j j' e =>
    (Q.R'.sorted (Q.all u)).injective (by simp only [e])
  have hEventuallyNe : ∀ q, q ≠ Q.m u i → ∀ᶠ u' in 𝓝 u,
      Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q) ≠ (u'.1.2 i).1 := by
    intro q hq
    have t1 := (Q.R'.hLocalCompat2 (Q.all u) q).comp (hContAll2.tendsto u)
    have t2 := hContCoord.tendsto u
    have hNonzero : Q.R'.y (Q.all u) q ≠ (u.1.2 i).1 := by
      rw [← (Q.point u i).1]
      exact fun e => hq (hinj e)
    exact (t1.prodMk_nhds t2).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (show (_, _) ∈ {x : ℂ × ℂ | x.1 ≠ x.2} from hNonzero))
  have hEvAllNe : ∀ᶠ u' in 𝓝 u, ∀ q, q ≠ Q.m u i →
      Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q) ≠ (u'.1.2 i).1 := by
    refine eventually_all.2 fun q => ?_
    by_cases hq : q = Q.m u i
    · exact Eventually.of_forall fun _ h => absurd hq h
    · exact (hEventuallyNe q hq).mono fun _ h _ => h
  filter_upwards [hEvAllNe] with u' hu'
  by_contra hNonzero
  have hq : (Q.R'.π (Q.all u) (Q.all u')).symm (Q.m u' i) ≠ Q.m u i := by
    intro e
    apply hNonzero
    rw [← e, Equiv.apply_symm_apply]
  apply hu' _ hq
  rw [Equiv.apply_symm_apply]
  exact (Q.point u' i).1

private theorem eventually_inversion_product_sheet (vertex : RightLimitSheetStability) (edges : MarkedBranchTransportProperties) (Q : MarkedBranchData k d n)
    (u : AdmissibleParameters2 k (d + 2) n) (i : Fin n) (v : Fin k) (hWitness : IsRightLimitSheet Q.S u.1.1 (u.1.2 i) v) :
    ∀ᶠ u' in 𝓝 u, ∀ v', IsRightLimitSheet Q.S u'.1.1 (u'.1.2 i) v' →
      walkEndpoint (Q.ε' u') v' (subsetWord {q | Q.R'.π (Q.all u) (Q.all u') (Q.m u i) < q ∧
        (Q.R'.π (Q.all u) (Q.all u'))⁻¹ q < Q.m u i}) = v := by
  have hContAll2 : Continuous Q.all := (edges k d n Q).1
  set p := Q.m u i with hp
  set y := Q.R'.y (Q.all u) with hy
  set T := (u.1.2 i).1 with hT
  have hyp : y p = T := (Q.point u i).1
  have hinj : Function.Injective y := fun q q' e =>
    (Q.R'.sorted (Q.all u)).injective (by simp only [hy] at e; simp only [e])
  have hV := (vertex k (d + 2) Q.S u.1.1 Q.pos (u.1.2 i) (u.2.2.1 i)).2 v hWitness
  have hright : ∀ᶠ b in 𝓝[>] T.re, ∀ q, T.re < (y q).re → b < (y q).re := by
    refine eventually_all.2 fun q => ?_
    by_cases hq : T.re < (y q).re
    · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hq)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hq
  obtain ⟨b, ⟨hMemV, hbRight⟩, hReLt5⟩ := ((hV.and hright).and self_mem_nhdsWithin).exists
  have hReLt5 : T.re < b := hReLt5
  have hf : Continuous fun u' : AdmissibleParameters2 k (d + 2) n => (u'.1.1, u'.1.2 i) :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))
  have hEvMemV := (hf.tendsto u).eventually hMemV
  have ht : ∀ q, Tendsto (fun u' : AdmissibleParameters2 k (d + 2) n => Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)) (𝓝 u)
      (𝓝 (y q)) := fun q => (Q.R'.hLocalCompat2 (Q.all u) q).comp (hContAll2.tendsto u)
  have hReTendsto : ∀ q, Tendsto (fun u' : AdmissibleParameters2 k (d + 2) n => (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).re)
      (𝓝 u) (𝓝 (y q).re) := fun q => (Complex.continuous_re.tendsto _).comp (ht q)
  have hImTendsto : ∀ q, Tendsto (fun u' : AdmissibleParameters2 k (d + 2) n => (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).im)
      (𝓝 u) (𝓝 (y q).im) := fun q => (Complex.continuous_im.tendsto _).comp (ht q)
  have hEventuallyMaps : ∀ᶠ u' in 𝓝 u, ∀ q q', (y q).re < (y q').re →
      (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).re <
        (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q')).re := by
    refine eventually_all.2 fun q => eventually_all.2 fun q' => ?_
    by_cases h : (y q).re < (y q').re
    · exact ((hReTendsto q).eventually_lt (hReTendsto q') h).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => absurd h' h
  have E2 : ∀ᶠ u' in 𝓝 u, ∀ q q', (y q).im < (y q').im →
      (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).im <
        (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q')).im := by
    refine eventually_all.2 fun q => eventually_all.2 fun q' => ?_
    by_cases h : (y q).im < (y q').im
    · exact ((hImTendsto q).eventually_lt (hImTendsto q') h).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => absurd h' h
  have hEventually69 : ∀ᶠ u' in 𝓝 u, ∀ q, ((y q).re < b → (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).re < b) ∧
      (b < (y q).re → b < (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).re) := by
    refine eventually_all.2 fun q => Eventually.and ?_ ?_
    · by_cases h : (y q).re < b
      · exact ((hReTendsto q).eventually (eventually_lt_nhds h)).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' h
    · by_cases h : b < (y q).re
      · exact ((hReTendsto q).eventually (eventually_gt_nhds h)).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' h
  filter_upwards [eventually_transport_marked_index edges Q u i, hEventuallyMaps, E2, hEventually69, hEvMemV] with u' h0 h1 h2 h3 hw v' hv'
  set π := Q.R'.π (Q.all u) (Q.all u') with hπ
  set y' := Q.R'.y (Q.all u') with hy'
  set T' := (u'.1.2 i).1 with hT'
  have hyp' : y' (π p) = T' := by rw [h0]; exact (Q.point u' i).1
  have hB := hw (u'.2.2.1 i) v' hv'
  have hEvLtRe : ∀ᶠ b' in 𝓝[>] T'.re, ∀ q, T'.re < (y' q).re → b' < (y' q).re := by
    refine eventually_all.2 fun q => ?_
    by_cases hq : T'.re < (y' q).re
    · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hq)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hq
  obtain ⟨b', ⟨⟨hadm, hM⟩, hbLtRe⟩, hReLt2⟩ := ((hB.and hEvLtRe).and self_mem_nhdsWithin).exists
  have hReLt2 : T'.re < b' := hReLt2
  have key := ((edges k d n Q).2 u').2.2 b' b T'.im v' hadm
  refine Eq.trans ?_ (key.symm.trans hM)
  congr 2
  ext q
  obtain ⟨q0, rfl⟩ := π.surjective q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_Ioo]
  rw [show π⁻¹ (π q0) = q0 from by simp, ← hy']
  have hLexY : ∀ a c, a < c ↔ toLex ((y a).re, (y a).im) < toLex ((y c).re, (y c).im) :=
    fun a c => ((Q.R'.sorted (Q.all u)).lt_iff_lt).symm
  have hLexYPrime : ∀ a c, a < c ↔ toLex ((y' a).re, (y' a).im) < toLex ((y' c).re, (y' c).im) :=
    fun a c => ((Q.R'.sorted (Q.all u')).lt_iff_lt).symm
  rw [hLexYPrime (π p), hLexY q0 p, Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex, hyp', hyp]
  simp only
  have a1 := h1 q0 p
  have a2 := h1 p q0
  have a3 := h2 q0 p
  have hPairQ0 := h2 p q0
  have hQ0Spec := h3 q0
  rw [hyp', hyp] at a1 a2 a3 hPairQ0
  rcases lt_trichotomy (y q0).re T.re with hr | hr | hr
  · have := a1 hr
    constructor
    · rintro ⟨h | h, _⟩ <;> [linarith; linarith [h.1]]
    · rintro ⟨⟨hb1, _⟩, _⟩
      linarith
  · rcases lt_trichotomy (y q0).im T.im with hi | hi | hi
    · have hA := a3 hi
      have hApplied := hQ0Spec.1 (by linarith)
      constructor
      · rintro ⟨h | h, _⟩
        · exact ⟨⟨hbLtRe _ h, hApplied⟩, hA⟩
        · linarith [h.2]
      · rintro ⟨⟨hb1, _⟩, _⟩
        exact ⟨Or.inl (by linarith), Or.inr ⟨hr, hi⟩⟩
    · have e : q0 = p := hinj (by rw [hyp]; exact Complex.ext hr hi)
      subst e
      constructor
      · rintro ⟨_, h | h⟩
        · simp [hyp] at h
        · simp [hyp] at h
      · rintro ⟨⟨hb1, _⟩, _⟩
        rw [hyp'] at hb1
        linarith
    · have hA := hPairQ0 hi
      constructor
      · rintro ⟨_, h | h⟩
        · linarith
        · linarith [h.2]
      · rintro ⟨_, h⟩
        linarith
  · have hA := hQ0Spec.2 (hbRight q0 hr)
    constructor
    · rintro ⟨_, h | h⟩
      · linarith
      · linarith [h.1]
    · rintro ⟨⟨_, hb2⟩, _⟩
      linarith

private theorem eventually_marked_retract_ne_one (walkTrace : wordActionLaws) (vertex : RightLimitSheetStability) (edges : MarkedBranchTransportProperties)
    (Q : MarkedBranchData k d n) (u : AdmissibleParameters2 k (d + 2) n) (i : Fin n) (v : Fin k) (hWitness : IsRightLimitSheet Q.S u.1.1 (u.1.2 i) v) :
    ∀ᶠ u' in 𝓝 u, exists_conjugating (Q.ε' u') v (Q.R'.K (Q.all u) (Q.all u') (gen (Q.m u i))) ≠ 1 := by
  filter_upwards [eventually_transport_marked_index edges Q u i, eventually_inversion_product_sheet vertex edges Q u i v hWitness]
    with u' hπ hab
  obtain ⟨v', hv', he⟩ := (Q.point u' i).2
  rw [Q.R'.lift (Q.all u) (Q.all u') (Q.m u i)]
  refine retract_conj_diag_gen_ne_one walkTrace _ (w := v') (by rw [hπ]; exact he) ?_
  have L := walkTrace (d + n) (Fin k) (Q.ε' u') v'
  rw [← hab v' hv', ← ((L.2.2.2.2 _).1 _).1, mul_inv_cancel, L.2.1]

private theorem eventually_affine_compatible_transport (cell_decomposition_inputs_assembled : CellDecompositionInputs) (word_monodromy_properties : WordMonodromy.StepConclusions) (vertex : RightLimitSheetStability)
    (edges : MarkedBranchTransportProperties) (Q : MarkedBranchData k d n) (u : AdmissibleParameters2 k (d + 2) n) :
    ∀ᶠ u' in 𝓝 u, IsLabelingIsomorphism (Q.R'.K (Q.all u) (Q.all u')) (Q.ε' u) (Q.ε' u') := by
  have walkTrace := cell_decomposition_inputs_assembled.monodromy_package_assembled.walkTrace
  have hEvSquareEq : ∀ᶠ u' in 𝓝 u, ∀ i v, walkEndpoint (Q.ε' u') v (Q.R'.K (Q.all u) (Q.all u') (gen i)) =
      walkEndpoint (Q.ε' u) v (gen i) :=
    eventually_all.2 fun i => eventually_transport_gen_action_eq walkTrace cell_decomposition_inputs_assembled.hCellsAtInfinity cell_decomposition_inputs_assembled.hInfinityStep edges Q u i
  have hEvDiag : ∀ᶠ u' in 𝓝 u, ∀ p, (Q.ε' u p).IsDiag → ∀ v ∈ Q.ε' u p,
      exists_conjugating (Q.ε' u') v (Q.R'.K (Q.all u) (Q.all u') (gen p)) ≠ 1 := by
    refine eventually_all.2 fun p => ?_
    by_cases hp : p ∈ range (Q.m u)
    · obtain ⟨i, rfl⟩ := hp
      obtain ⟨v0, hv0Mem, he⟩ := (Q.point u i).2
      filter_upwards [eventually_marked_retract_ne_one walkTrace vertex edges Q u i v0 hv0Mem] with u' hu' _ v hWitness
      rw [he, Sym2.mem_iff, or_self] at hWitness
      rw [hWitness]
      exact hu'
    · refine Eventually.of_forall fun _ hd => absurd ((Q.cover u p).1 fun hj => ?_) hp
      obtain ⟨i, rfl⟩ := hj
      rw [((Q.extend u).1 i).1] at hd
      exact ((Q.extend u).1 i).2 hd
  filter_upwards [hEvSquareEq, hEvDiag] with u' h1 h2
  refine word_monodromy_properties.cm_regulator (d + n) (Fin k) (Q.ε' u) _ _ (Q.ε' u') (Q.R'.lift _ _) (fun v i => ?_) h2
  rw [h1 i v, ((walkTrace (d + n) (Fin k) (Q.ε' u) v).2.2.2.1 i).1]

private theorem path_compatible_of_locally_compatible (carry : ConjugacyGroupoidLaws) (Q : MarkedBranchData k d n)
    (hLocalCompat2 : ∀ u, ∀ᶠ u' in 𝓝 u, IsLabelingIsomorphism (Q.R'.K (Q.all u) (Q.all u')) (Q.ε' u) (Q.ε' u'))
    (x : ℝ → AdmissibleParameters2 k (d + 2) n) (φ : MulAut (Order.InvolutionGroup (d + n + 2))) (hx : Continuous x)
    (hφ : IsRegularAlong Q.R'.K (Q.all ∘ x) φ) : IsLabelingIsomorphism φ (Q.ε' (x 0)) (Q.ε' (x (2 * Real.pi))) := by
  obtain ⟨f, hf, hfFirst, hf2⟩ := hφ
  have L := carry (d + n) (Fin k)
  have hLocalTransform : ∀ θ, ∀ᶠ θ' in 𝓝 θ, f θ' = Q.R'.K (Q.all (x θ)) (Q.all (x θ')) * f θ ∧
      IsLabelingIsomorphism (Q.R'.K (Q.all (x θ)) (Q.all (x θ'))) (Q.ε' (x θ)) (Q.ε' (x θ')) := fun θ =>
    (hf θ).and ((hx.tendsto θ).eventually (hLocalCompat2 (x θ)))
  set A := {θ : ℝ | IsLabelingIsomorphism (f θ) (Q.ε' (x 0)) (Q.ε' (x θ))} with hA
  have hopen : IsOpen A := isOpen_iff_mem_nhds.2 fun θ hθ => by
    filter_upwards [hLocalTransform θ] with θ' ⟨h1, h2⟩
    show IsLabelingIsomorphism _ _ _
    rw [h1]
    exact ((L _).2.1 _ _ hθ).2.1 _ _ h2
  have hclosed : IsClosed A := isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun θ hθ => by
    filter_upwards [hLocalTransform θ] with θ' ⟨h1, h2⟩ hTail32
    apply hθ
    have h3 := ((L _).2.1 _ _ h2).1
    have h4 := ((L _).2.1 _ _ hTail32).2.1 _ _ h3
    show IsLabelingIsomorphism _ _ _
    rwa [h1, inv_mul_cancel_left] at h4)
  have h0 : (0 : ℝ) ∈ A := by
    show IsLabelingIsomorphism _ _ _
    rw [hfFirst]
    exact (L _).1
  have h2π : 2 * Real.pi ∈ A := (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0⟩).symm ▸ mem_univ _
  rw [← hf2]
  exact h2π

theorem marked_branch_compatibility : MarkedBranchCompatibilityStep := by
  intro cell_decomposition_inputs_assembled word_monodromy_properties vertex edges k d n Q
  have hLocalCompat2 := fun u => eventually_affine_compatible_transport cell_decomposition_inputs_assembled word_monodromy_properties vertex edges Q u
  exact ⟨hLocalCompat2, path_compatible_of_locally_compatible cell_decomposition_inputs_assembled.monodromy_package_assembled.carry Q hLocalCompat2⟩

end ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding
