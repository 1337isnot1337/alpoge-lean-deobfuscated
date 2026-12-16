/- Reading edition
Uses stability of ordered products across cuts to establish local compatibility of edge
labels and propagate it along continuous paths.

By hRootCovering, only finitely many parameters T give a nonseparable polynomial
u.1.F T. Every tracked point belongs to this set. Gaps in its real coordinates
isolate the column of point i in a narrow strip. Gaps in its imaginary coordinates
allow cuts just below and above i. Raising the cut adds only i, last in the
ordered product, so cancelling the lower product isolates gen i.
-/

import P.GeometricBounds.M.MonodromyStepInterface

noncomputable section

open Set Filter Topology Metric Equiv

namespace ArithmeticCore.MilnorWood2.RootMonodromy
open ArithmeticCore.MilnorWood2.Order ArithmeticCore.MilnorWood2.Monodromy

private theorem exists_pos_le_abs_sub_of_finite2 {S : Set ℝ} (hS : S.Finite) (c : ℝ) :
    ∃ δ > 0, ∀ s ∈ S, s ≠ c → δ ≤ |s - c| := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hS.subset (sdiff_subset (t := {c}))).isClosed.isOpen_compl c
    (fun hc => hc.2 rfl)
  refine ⟨δ, hδ, fun s hs hSetMem => ?_⟩
  by_contra hlt
  exact hball (show s ∈ ball c δ by rw [mem_ball, Real.dist_eq]; exact lt_of_not_ge hlt) ⟨hs, hSetMem⟩

private theorem ordered_prod_insert_max2 {d : ℕ} {P : Finset (Fin d)} {i : Fin d} (hP : ∀ j ∈ P, j < i) :
    subsetWord (insert i P) = subsetWord P * gen i := by
  have key : ∀ l : List (Fin d), l.Pairwise (· < ·) → i ∈ l →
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
  rw [key _ (List.pairwise_lt_finRange d) (List.mem_finRange i)]
  simp

private theorem square_point_inv_mul_eq (walkTrace : wordActionLaws) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    {ε ε' : Fin (d + 2) → Sym2 V} {g g' h h' : Order.InvolutionGroup (d + 2)} (hg : ∀ v, walkEndpoint ε' v g' = walkEndpoint ε v g)
    (hh : ∀ v, walkEndpoint ε' v h' = walkEndpoint ε v h) (v : V) : walkEndpoint ε' v (g'⁻¹ * h') = walkEndpoint ε v (g⁻¹ * h) := by
  have mul : ∀ (e : Fin (d + 2) → Sym2 V) w g h, walkEndpoint e w (g * h) = walkEndpoint e (walkEndpoint e w g) h :=
    fun e w g h => (((walkTrace d V e w).2.2.2.2 g).1 h).1
  have one : ∀ (e : Fin (d + 2) → Sym2 V) w, walkEndpoint e w 1 = w := fun e w => (walkTrace d V e w).2.1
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

private theorem eventually_square_point_map_strip_prod_eq (cross : FrameMonodromyProps) {k d : ℕ} (Q : GaloisBasis k (d + 2))
    (u : Good k (d + 2)) {a b h : ℝ} (hadm : IsSeparableRectangle u.1 a b h) :
    ∀ᶠ u' in 𝓝 u, ∀ v, walkEndpoint (Q.ε u') v (Q.R.K u.degreeSteps u'.degreeSteps
      (subsetWord (Q.R.at u {T | T.re ∈ Ioo a b ∧ T.im < h}))) =
      walkEndpoint (Q.ε u) v (subsetWord (Q.R.at u {T | T.re ∈ Ioo a b ∧ T.im < h})) := by
  set box : Set ℂ := {T | T.re ∈ Ioo a b ∧ T.im < h} with hProduct3
  set out : Set ℂ := {T | T.re < a} ∪ {T | b < T.re} ∪ {T | h < T.im} with hout
  set P := Q.R.at u box with hP
  have hMemAt : ∀ (w : Good k (d + 2)) j, j ∈ Q.R.at w box ↔ Q.R.y w.degreeSteps j ∈ box := by
    intro w j
    simp [RootTrackingData.at]
  have hNotSeparable : ∀ j, ¬(u.1.F (Q.R.y u.degreeSteps j)).Separable := (Q.edges u).2.1
  have hoff : ∀ j, Q.R.y u.degreeSteps j ∉ box → Q.R.y u.degreeSteps j ∈ out := by
    intro j hj
    set T := Q.R.y u.degreeSteps j with hT
    have hReNeA : T.re ≠ a := by
      intro he
      apply hNotSeparable j
      have hr : (u.1.F ⟨a, T.im⟩).Separable := (hadm.2.1 T.im).1
      rwa [show (⟨a, T.im⟩ : ℂ) = T from Complex.ext he.symm rfl] at hr
    have hReNeB : T.re ≠ b := by
      intro he
      apply hNotSeparable j
      have hr : (u.1.F ⟨b, T.im⟩).Separable := (hadm.2.1 T.im).2
      rwa [show (⟨b, T.im⟩ : ℂ) = T from Complex.ext he.symm rfl] at hr
    simp only [hProduct3, hout, mem_ofPred_eq, mem_union, mem_Ioo, not_and, not_lt] at hj ⊢
    by_cases h1 : T.re < a
    · exact Or.inl (Or.inl h1)
    by_cases h2 : b < T.re
    · exact Or.inl (Or.inr h2)
    have hReStrictBetween : a < T.re ∧ T.re < b := ⟨lt_of_le_of_ne (not_lt.1 h1) (Ne.symm hReNeA),
      lt_of_le_of_ne (not_lt.1 h2) hReNeB⟩
    have hImNeH : T.im ≠ h := by
      intro he
      apply hNotSeparable j
      have hr : (u.1.F ⟨T.re, h⟩).Separable := hadm.2.2 T.re ⟨hReStrictBetween.1.le, hReStrictBetween.2.le⟩
      rwa [show (⟨T.re, h⟩ : ℂ) = T from Complex.ext rfl he.symm] at hr
    exact Or.inr (lt_of_le_of_ne (hj hReStrictBetween) (Ne.symm hImNeH))
  have hdisj : ∀ T ∈ out, T ∉ box := by
    intro T hT hT'
    simp only [hProduct3, hout, mem_ofPred_eq, mem_union, mem_Ioo] at hT hT'
    rcases hT with (hT | hT) | hT <;> linarith [hT'.1.1, hT'.1.2, hT'.2]
  have hbo : IsOpen box :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_lt Complex.continuous_im continuous_const)
  have hOutOpen : IsOpen out :=
    ((isOpen_lt Complex.continuous_re continuous_const).union
      (isOpen_lt continuous_const Complex.continuous_re)).union
      (isOpen_lt continuous_const Complex.continuous_im)
  have hContGadget : Continuous fun w : Good k (d + 2) => w.degreeSteps :=
    (continuous_snd.comp continuous_subtype_val).subtype_mk _
  have ht : ∀ p, Tendsto (fun w : Good k (d + 2) => Q.R.y w.degreeSteps (Q.R.π u.degreeSteps w.degreeSteps p)) (𝓝 u)
      (𝓝 (Q.R.y u.degreeSteps p)) := fun p => (Q.R.hLocalCompat2 u.degreeSteps p).comp (hContGadget.tendsto u)
  have hBoxEventually : ∀ᶠ w in 𝓝 u, ∀ p, (Q.R.y u.degreeSteps p ∈ box → Q.R.y w.degreeSteps (Q.R.π u.degreeSteps w.degreeSteps p) ∈ box) ∧
      (Q.R.y u.degreeSteps p ∈ out → Q.R.y w.degreeSteps (Q.R.π u.degreeSteps w.degreeSteps p) ∈ out) := by
    refine eventually_all.2 fun p => Eventually.and ?_ ?_
    · by_cases hp : Q.R.y u.degreeSteps p ∈ box
      · exact ((ht p).eventually_mem (hbo.mem_nhds hp)).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' hp
    · by_cases hp : Q.R.y u.degreeSteps p ∈ out
      · exact ((ht p).eventually_mem (hOutOpen.mem_nhds hp)).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' hp
  have E2 : ∀ᶠ w in 𝓝 u, ∀ p q, (Q.R.y u.degreeSteps q).re < (Q.R.y u.degreeSteps p).re →
      (Q.R.y w.degreeSteps (Q.R.π u.degreeSteps w.degreeSteps q)).re < (Q.R.y w.degreeSteps (Q.R.π u.degreeSteps w.degreeSteps p)).re := by
    refine eventually_all.2 fun p => eventually_all.2 fun q => ?_
    by_cases hpq : (Q.R.y u.degreeSteps q).re < (Q.R.y u.degreeSteps p).re
    · exact (((Complex.continuous_re.tendsto _).comp (ht q)).eventually_lt
        ((Complex.continuous_re.tendsto _).comp (ht p)) hpq).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => absurd h' hpq
  have hCrossEventual := (continuous_subtype_val.tendsto u).eventually
    ((cross k (d + 2) Q.S u.1 a b h Q.pos hadm).2.2)
  filter_upwards [hBoxEventually, E2, hCrossEventual] with w h1 h2 h3 v
  have hat : Q.R.at w box = P.map (Q.R.π u.degreeSteps w.degreeSteps).toEmbedding := by
    ext j
    rw [hMemAt, Finset.mem_map_equiv, hP, hMemAt]
    have hj : j = Q.R.π u.degreeSteps w.degreeSteps ((Q.R.π u.degreeSteps w.degreeSteps).symm j) := (Equiv.apply_symm_apply _ j).symm
    constructor
    · intro hw
      by_contra hp
      have hOffApply := (h1 _).2 (hoff _ hp)
      rw [← hj] at hOffApply
      exact hdisj _ hOffApply hw
    · intro hp
      have := (h1 _).1 hp
      rwa [← hj] at this
  have hMapCard : Q.R.K u.degreeSteps w.degreeSteps (subsetWord P) =
      subsetWord (P.map (Q.R.π u.degreeSteps w.degreeSteps).toEmbedding) := by
    refine Q.R.low _ _ P fun p hp q hq hqp => (Q.R.sorted w.degreeSteps).lt_iff_lt.1 ?_
    refine Prod.Lex.toLex_lt_toLex.2 (Or.inl (h2 p q ?_))
    have hLexLt := (Q.R.sorted u.degreeSteps).lt_iff_lt.2 hqp
    rcases Prod.Lex.toLex_lt_toLex.1 hLexLt with hEq96 | ⟨hEq96, hLt24⟩
    · exact hEq96
    · exfalso
      apply hq
      rw [hP, hMemAt] at hp ⊢
      simp only [hProduct3, mem_ofPred_eq] at hp ⊢
      simp only at hEq96 hLt24
      exact ⟨hEq96 ▸ hp.1, lt_trans hLt24 hp.2⟩
  calc walkEndpoint (Q.ε w) v (Q.R.K u.degreeSteps w.degreeSteps (subsetWord P))
      = walkEndpoint (Q.ε w) v (subsetWord (Q.R.at w box)) := by rw [hMapCard, hat]
    _ = Q.S.M w.1 a b h v := ((Q.edges w).2.2 a b h v h3.1).symm
    _ = Q.S.M u.1 a b h v := by rw [h3.2]
    _ = walkEndpoint (Q.ε u) v (subsetWord P) := (Q.edges u).2.2 a b h v hadm

private theorem eventually_square_point_map_gen_eq (path : MonodromyConclusions) (hRootCovering : RootCoveringProps) (cross : FrameMonodromyProps)
    {k d : ℕ} (Q : GaloisBasis k (d + 2)) (u : Good k (d + 2)) (i : Fin (d + 2)) :
    ∀ᶠ u' in 𝓝 u, ∀ v, walkEndpoint (Q.ε u') v (Q.R.K u.degreeSteps u'.degreeSteps (gen i)) = walkEndpoint (Q.ε u) v (gen i) := by
  have hNonSepFinite : {T : ℂ | ¬(u.1.F T).Separable}.Finite := ((hRootCovering k (d + 2) Q.pos).2.2 u.1).2.1
  have hNotSeparable2 : ∀ j, ¬(u.1.F (Q.R.y u.degreeSteps j)).Separable := (Q.edges u).2.1
  have hinj : Function.Injective (Q.R.y u.degreeSteps) := fun j j' e =>
    (Q.R.sorted u.degreeSteps).injective (by simp only [e])
  have mem : ∀ (O : Set ℂ) j, j ∈ Q.R.at u O ↔ Q.R.y u.degreeSteps j ∈ O := by
    intro O j
    simp [RootTrackingData.at]
  set c := (Q.R.y u.degreeSteps i).re with hc
  set e := (Q.R.y u.degreeSteps i).im with he
  obtain ⟨δ, hδ, hReSep⟩ := exists_pos_le_abs_sub_of_finite2 (hNonSepFinite.image Complex.re) c
  obtain ⟨η, hη, hImSep⟩ := exists_pos_le_abs_sub_of_finite2 (hNonSepFinite.image Complex.im) e
  have hcol : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ∈ Icc (c - δ / 2) (c + δ / 2) → T.re = c := by
    intro T hT hab
    by_contra hNonzero
    have h1 := hReSep T.re ⟨T, hT, rfl⟩ hNonzero
    have h2 : |T.re - c| ≤ δ / 2 := abs_sub_le_iff.2 ⟨by linarith [hab.2], by linarith [hab.1]⟩
    linarith
  have hadm : ∀ h, |h - e| < η → h ≠ e → IsSeparableRectangle u.1 (c - δ / 2) (c + δ / 2) h := by
    intro h hh hNonzero
    refine ⟨by linarith, fun t => ⟨?_, ?_⟩, fun x _ => ?_⟩
    · by_contra hT
      have := hcol ⟨c - δ / 2, t⟩ hT ⟨le_rfl, by linarith⟩
      simp only at this
      linarith
    · by_contra hT
      have := hcol ⟨c + δ / 2, t⟩ hT ⟨by linarith, le_rfl⟩
      simp only at this
      linarith
    · by_contra hT
      have := hImSep h ⟨⟨x, h⟩, hT, rfl⟩ hNonzero
      linarith
  have hAdmLower := hadm (e - η / 2) (by rw [show e - η / 2 - e = -(η / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith)
    (by linarith)
  have A1 := hadm (e + η / 2) (by rw [show e + η / 2 - e = η / 2 by ring, abs_of_pos (by linarith)]; linarith)
    (by linarith)
  have hEq96 : ∀ j, (Q.R.y u.degreeSteps j).re ∈ Ioo (c - δ / 2) (c + δ / 2) → (Q.R.y u.degreeSteps j).re = c :=
    fun j hj => hcol _ (hNotSeparable2 j) (Ioo_subset_Icc_self hj)
  have hlt : ∀ j ∈ Q.R.at u {T | T.re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ T.im < e - η / 2}, j < i := by
    intro j hj
    rw [mem] at hj
    apply (Q.R.sorted u.degreeSteps).lt_iff_lt.1
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨hEq96 j hj.1, by simp only; linarith [hj.2]⟩)
  have hRegionEq : Q.R.at u {T | T.re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ T.im < e + η / 2} =
      insert i (Q.R.at u {T | T.re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ T.im < e - η / 2}) := by
    ext j
    rw [Finset.mem_insert, mem, mem]
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨hj, hj1⟩
      by_cases hji : (Q.R.y u.degreeSteps j).im = e
      · exact Or.inl (hinj (Complex.ext (hEq96 j hj) hji))
      · refine Or.inr ⟨hj, ?_⟩
        by_contra hControl4
        have h1 := hImSep _ ⟨_, hNotSeparable2 j, rfl⟩ hji
        have h2 : |(Q.R.y u.degreeSteps j).im - e| < η := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
        linarith
    · rintro (rfl | ⟨hj, hj0⟩)
      · exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
      · exact ⟨hj, by linarith⟩
  have hgen : gen i = (subsetWord (Q.R.at u {T | T.re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ T.im < e - η / 2}))⁻¹ *
      subsetWord (Q.R.at u {T | T.re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ T.im < e + η / 2}) := by
    rw [hRegionEq, ordered_prod_insert_max2 hlt, inv_mul_cancel_left]
  filter_upwards [eventually_square_point_map_strip_prod_eq cross Q u hAdmLower, eventually_square_point_map_strip_prod_eq cross Q u A1] with w h0 h1 v
  rw [hgen, map_mul, map_inv]
  exact square_point_inv_mul_eq path.walkTrace h0 h1 v

private theorem eventually_affine_compatible (path : MonodromyConclusions) (hRootCovering : RootCoveringProps) (cross : FrameMonodromyProps)
    {k d : ℕ} (Q : GaloisBasis k (d + 2)) (u : Good k (d + 2)) :
    ∀ᶠ u' in 𝓝 u, IsLabelingIsomorphism (Q.R.K u.degreeSteps u'.degreeSteps) (Q.ε u) (Q.ε u') := by
  have hGenEventually : ∀ᶠ u' in 𝓝 u, ∀ i v, walkEndpoint (Q.ε u') v (Q.R.K u.degreeSteps u'.degreeSteps (gen i)) =
      walkEndpoint (Q.ε u) v (gen i) := eventually_all.2 fun i => eventually_square_point_map_gen_eq path hRootCovering cross Q u i
  filter_upwards [hGenEventually] with u' hu'
  refine path.lift d (Fin k) (Q.ε u) _ _ _ (Q.R.lift _ _) (Q.edges u).1.1 fun v i => ?_
  rw [hu' i v, ((path.walkTrace d (Fin k) (Q.ε u) v).2.2.2.1 i).1]

private theorem affine_compatible_of_holomorphic_at_identity (carry : ConjugacyGroupoidLaws) {k d : ℕ} (Q : GaloisBasis k (d + 2))
    (hLocalCompat2 : ∀ u, ∀ᶠ u' in 𝓝 u, IsLabelingIsomorphism (Q.R.K u.degreeSteps u'.degreeSteps) (Q.ε u) (Q.ε u'))
    (x : ℝ → Good k (d + 2)) (φ : MulAut (Order.InvolutionGroup (d + 2))) (hx : Continuous x)
    (hφ : IsRegularAlong Q.R.K (fun θ => (x θ).degreeSteps) φ) : IsLabelingIsomorphism φ (Q.ε (x 0)) (Q.ε (x (2 * Real.pi))) := by
  obtain ⟨f, hf, hFEq, hf2⟩ := hφ
  have L := carry d (Fin k)
  have hLocalFactor : ∀ θ, ∀ᶠ θ' in 𝓝 θ, f θ' = Q.R.K (x θ).degreeSteps (x θ').degreeSteps * f θ ∧
      IsLabelingIsomorphism (Q.R.K (x θ).degreeSteps (x θ').degreeSteps) (Q.ε (x θ)) (Q.ε (x θ')) := fun θ =>
    (hf θ).and ((hx.tendsto θ).eventually (hLocalCompat2 (x θ)))
  set A := {θ : ℝ | IsLabelingIsomorphism (f θ) (Q.ε (x 0)) (Q.ε (x θ))} with hA
  have hopen : IsOpen A := isOpen_iff_mem_nhds.2 fun θ hθ => by
    filter_upwards [hLocalFactor θ] with θ' ⟨h1, h2⟩
    show IsLabelingIsomorphism _ _ _
    rw [h1]
    exact ((L _).2.1 _ _ hθ).2.1 _ _ h2
  have hclosed : IsClosed A := isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun θ hθ => by
    filter_upwards [hLocalFactor θ] with θ' ⟨h1, h2⟩ hTail32
    apply hθ
    have h3 := ((L _).2.1 _ _ h2).1
    have h4 := ((L _).2.1 _ _ hTail32).2.1 _ _ h3
    show IsLabelingIsomorphism _ _ _
    rwa [h1, inv_mul_cancel_left] at h4)
  have h0 : (0 : ℝ) ∈ A := by
    show IsLabelingIsomorphism _ _ _
    rw [hFEq]
    exact (L _).1
  have h2π : 2 * Real.pi ∈ A := (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0⟩).symm ▸ mem_univ _
  rw [← hf2]
  exact h2π

theorem edge_compatibility_of_frame_laws : EdgeCompatibilityStep := by
  intro path hRootCovering cross k d Q
  exact ⟨eventually_affine_compatible path hRootCovering cross Q,
    affine_compatible_of_holomorphic_at_identity path.carry Q (eventually_affine_compatible path hRootCovering cross Q)⟩

end ArithmeticCore.MilnorWood2.RootMonodromy
