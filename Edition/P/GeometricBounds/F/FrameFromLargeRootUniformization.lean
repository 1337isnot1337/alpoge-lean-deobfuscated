/- Reading edition
Constructs a frame of root functions on admissible horizontal lines by lifting large-|T|
uniformized roots along vertical paths, then defines transport permutations proving
trivial low and transitive high monodromy.
-/

import P.GeometricBounds.M.MonodromyStepInterface
import P.GeometricBounds.R.RootHomotopyLiftingAndBranches

noncomputable section

open Set Filter Topology Polynomial Equiv Complex Real

namespace ArithmeticCore.MilnorWood2.RootMonodromy

open RootHomotopyLifting

variable {k d : ℕ}

section Frame

variable (hI : largeRootUniformization) (hP : RootCoveringProps) (hk : 0 < k)

private def radiusBound4 : WeightedPlaneAndMonicCoefficients k d → ℝ := (hI k d hk).choose

private def largeRoot : WeightedPlaneAndMonicCoefficients k d × ℂ → ℂ := (hI k d hk).choose_spec.choose

private theorem large_root_spec : Continuous (radiusBound4 hI hk (d := d)) ∧
    ContinuousOn (largeRoot hI hk) {w : WeightedPlaneAndMonicCoefficients k d × ℂ | radiusBound4 hI hk w.1 < ‖w.2‖} ∧
    ∀ (u : WeightedPlaneAndMonicCoefficients k d) t, radiusBound4 hI hk u < ‖t‖ → t ≠ 0 ∧ (u.F (t ^ k)).Separable ∧
      BijOn (fun t' => largeRoot hI hk (u, t')) {t' | t' ^ k = t ^ k} ((u.F (t ^ k)).rootSet ℂ) :=
  (hI k d hk).choose_spec.choose_spec

private def thresholdRadius (u : WeightedPlaneAndMonicCoefficients k d) : ℝ := (|radiusBound4 hI hk u| + 1) ^ k

private theorem one_le_threshold (u : WeightedPlaneAndMonicCoefficients k d) : 1 ≤ thresholdRadius hI hk u :=
  one_le_pow₀ (by linarith [abs_nonneg (radiusBound4 hI hk u)])

private theorem threshold_continuous : Continuous (thresholdRadius hI hk (d := d)) :=
  (((large_root_spec hI hk).1.abs).add continuous_const).pow k

private theorem separable_and_root_of_large {u : WeightedPlaneAndMonicCoefficients k d} {t T : ℂ} (ht : t ^ k = T)
    (hT : thresholdRadius hI hk u ≤ ‖T‖) : (u.F T).Separable ∧ (u.F T).IsRoot (largeRoot hI hk (u, t)) := by
  obtain ⟨-, hsep, hbij⟩ := (large_root_spec hI hk).2.2 u t (lt_norm_of_pow_eq hk ht hT)
  subst ht
  refine ⟨hsep, ?_⟩
  have hmem := hbij.mapsTo (show t ∈ {t' | t' ^ k = t ^ k} from rfl)
  rw [mem_rootSet] at hmem
  simpa [aeval_def] using hmem.2

private theorem large_root_injective {u : WeightedPlaneAndMonicCoefficients k d} {t t' T : ℂ} (ht : t ^ k = T) (ht' : t' ^ k = T)
    (hT : thresholdRadius hI hk u ≤ ‖T‖) (h : largeRoot hI hk (u, t) = largeRoot hI hk (u, t')) : t = t' := by
  obtain ⟨-, -, hbij⟩ := (large_root_spec hI hk).2.2 u t (lt_norm_of_pow_eq hk ht hT)
  exact hbij.injOn (show t ∈ {t'' | t'' ^ k = t ^ k} from rfl)
    (show t' ∈ {t'' | t'' ^ k = t ^ k} by simp [ht, ht']) h

private theorem separable_of_large {u : WeightedPlaneAndMonicCoefficients k d} {T : ℂ} (hT : thresholdRadius hI hk u ≤ ‖T‖) :
    (u.F T).Separable := by
  have hNeZero91 : T ≠ 0 := by
    rintro rfl; have := one_le_threshold hI hk u; simp at hT; linarith
  exact (separable_and_root_of_large hI hk (t := kthRootExp k 0 (log T)) (by rw [kthRootExp_pow hk, exp_log hNeZero91]) hT).1

private theorem large_root_continuous_on {X : Type*} [TopologicalSpace X] {s : Set X}
    {u : X → WeightedPlaneAndMonicCoefficients k d} {t T : X → ℂ} (hu : ContinuousOn u s) (ht : ContinuousOn t s)
    (hRootPow6 : ∀ x ∈ s, t x ^ k = T x) (hT : ∀ x ∈ s, thresholdRadius hI hk (u x) ≤ ‖T x‖) :
    ContinuousOn (fun x => largeRoot hI hk (u x, t x)) s :=
  (large_root_spec hI hk).2.1.comp (hu.prodMk ht) fun x hx => lt_norm_of_pow_eq hk (hRootPow6 x hx) (hT x hx)

private def admissibleLines (k d : ℕ) : Set (WeightedPlaneAndMonicCoefficients k d × ℝ × ℝ) := {q | ∀ t, IsSeparableAt q.1 q.2.1 t}

include hP hk in
private theorem eventually_admissible2 {u : WeightedPlaneAndMonicCoefficients k d} {a : ℝ} (h : ∀ t, IsSeparableAt u a t) :
    ∀ᶠ w in 𝓝 (u, a), ∀ t, IsSeparableAt w.1 w.2 t := by
  obtain ⟨ρ, hρ⟩ := ((hP k d hk).2.2 u).2.2.1
  have hopen : IsOpen {w : WeightedPlaneAndMonicCoefficients k d × ℂ | (w.1.F w.2).Separable} := (hP k d hk).2.1
  let m : (WeightedPlaneAndMonicCoefficients k d × ℝ) × ℝ → WeightedPlaneAndMonicCoefficients k d × ℂ := fun z => (z.1.1, (⟨z.1.2, z.2⟩ : ℂ))
  have hmCont : Continuous m := by
    refine continuous_fst.fst.prodMk ?_
    exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_fst.snd.prodMk continuous_snd)
  have h1 : ∀ᶠ w in 𝓝 (u, a), ∀ t ∈ Icc (-(|ρ| + 1)) (|ρ| + 1), IsSeparableAt w.1 w.2 t := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hm : m ⁻¹' {w : WeightedPlaneAndMonicCoefficients k d × ℂ | (w.1.F w.2).Separable} ∈ 𝓝 ((u, a), t) :=
      hmCont.continuousAt.preimage_mem_nhds (hopen.mem_nhds (h t))
    filter_upwards [hm] with z hz
    exact hz
  have h2 : ∀ᶠ w in 𝓝 (u, a), ∀ T : ℂ, ρ < ‖T‖ → (w.1.F T).Separable :=
    (continuous_fst.continuousAt (x := (u, a))).eventually hρ
  filter_upwards [h1, h2] with w hw1 hBound131 t
  by_cases ht : t ∈ Icc (-(|ρ| + 1)) (|ρ| + 1)
  · exact hw1 t ht
  · have ht' : |ρ| + 1 < |t| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with ht | ht
      · exact lt_abs.mpr (Or.inr (by linarith))
      · exact lt_abs.mpr (Or.inl ht)
    have hImLe8 := Complex.abs_im_le_norm (⟨w.2, t⟩ : ℂ)
    exact hBound131 _ (by simp only at hImLe8; linarith [le_abs_self ρ])

include hP hk in
private theorem admissible_lines_open : IsOpen (admissibleLines k d) := by
  refine isOpen_iff_mem_nhds.2 fun q hq => ?_
  exact (continuous_fst.prodMk continuous_snd.fst).continuousAt.eventually
    (eventually_admissible2 hP hk (u := q.1) (a := q.2.1) hq)

private def depth (u : WeightedPlaneAndMonicCoefficients k d) (h : ℝ) : ℝ := min h (-thresholdRadius hI hk u)

private def verticalInterpolation (z : unitInterval × admissibleLines k d) : WeightedPlaneAndMonicCoefficients k d × ℂ :=
  (z.2.1.1, ⟨z.2.1.2.1, depth hI hk z.2.1.1 z.2.1.2.2 +
    (z.1 : ℝ) * (z.2.1.2.2 - depth hI hk z.2.1.1 z.2.1.2.2)⟩)

private theorem homotopy_path_continuous : Continuous (verticalInterpolation hI hk (d := d)) := by
  have hf := threshold_continuous hI hk (d := d)
  have hWitness : Continuous fun z : unitInterval × admissibleLines k d => z.2.1 :=
    continuous_subtype_val.comp continuous_snd
  have h1 : Continuous fun z : unitInterval × admissibleLines k d => z.2.1.2.2 := hWitness.snd.snd
  have h2 : Continuous fun z : unitInterval × admissibleLines k d => -thresholdRadius hI hk z.2.1.1 :=
    (hf.comp hWitness.fst).neg
  unfold verticalInterpolation depth
  exact hWitness.fst.prodMk (continuous_complex_mk2 hWitness.snd.fst
    ((h1.min h2).add ((continuous_subtype_val.comp continuous_fst).mul (h1.sub (h1.min h2)))))

private theorem homotopy_path_separable (z : unitInterval × admissibleLines k d) :
    ((verticalInterpolation hI hk z).1.F (verticalInterpolation hI hk z).2).Separable :=
  z.2.2 _

private def baseRoot (j : Fin k) (q : admissibleLines k d) : ℂ :=
  largeRoot hI hk (q.1.1, kthRootExp k j (log ⟨q.1.2.1, depth hI hk q.1.1 q.1.2.2⟩))

private theorem depth_le_neg_bound (u : WeightedPlaneAndMonicCoefficients k d) (h : ℝ) : depth hI hk u h ≤ -thresholdRadius hI hk u :=
  min_le_right _ _
private theorem depth_point_in_slit_plane (u : WeightedPlaneAndMonicCoefficients k d) (a h : ℝ) :
    (⟨a, depth hI hk u h⟩ : ℂ) ∈ slitPlane ∧ thresholdRadius hI hk u ≤ ‖(⟨a, depth hI hk u h⟩ : ℂ)‖ := by
  have h1 := depth_le_neg_bound hI hk u h
  have h2 := one_le_threshold hI hk u
  refine ⟨Or.inr (by simp only; linarith), ?_⟩
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  simp only
  rw [abs_of_neg (by linarith)]
  linarith
private theorem base_root_continuous (j : Fin k) : Continuous (baseRoot hI hk (d := d) j) := by
  have hWitness : Continuous fun q : admissibleLines k d => q.1 := continuous_subtype_val
  have hT : Continuous fun q : admissibleLines k d => (⟨q.1.2.1, depth hI hk q.1.1 q.1.2.2⟩ : ℂ) :=
    continuous_complex_mk2 hWitness.snd.fst (hWitness.snd.snd.min ((threshold_continuous hI hk).comp hWitness.fst).neg)
  have hL : Continuous fun q : admissibleLines k d => log ⟨q.1.2.1, depth hI hk q.1.1 q.1.2.2⟩ :=
    continuous_iff_continuousAt.2 fun q =>
      hT.continuousAt.clog (depth_point_in_slit_plane hI hk q.1.1 q.1.2.1 q.1.2.2).1
  rw [← continuousOn_univ]
  refine large_root_continuous_on hI hk (T := fun q : admissibleLines k d => (⟨q.1.2.1, depth hI hk q.1.1 q.1.2.2⟩ : ℂ))
    hWitness.fst.continuousOn ((continuous_kthRootExp _).comp hL).continuousOn
    (fun q _ => ?_) (fun q _ => (depth_point_in_slit_plane hI hk q.1.1 q.1.2.1 q.1.2.2).2)
  rw [kthRootExp_pow hk, exp_log (slitPlane_ne_zero (depth_point_in_slit_plane hI hk q.1.1 q.1.2.1 q.1.2.2).1)]

private theorem base_root_is_root (j : Fin k) (q : admissibleLines k d) :
    ((verticalInterpolation hI hk (0, q)).1.F (verticalInterpolation hI hk (0, q)).2).IsRoot (baseRoot hI hk j q) := by
  have hT : (verticalInterpolation hI hk (0, q)).2 = ⟨q.1.2.1, depth hI hk q.1.1 q.1.2.2⟩ :=
    Complex.ext rfl (by simp [verticalInterpolation])
  have sp := depth_point_in_slit_plane hI hk q.1.1 q.1.2.1 q.1.2.2
  rw [hT]
  exact (separable_and_root_of_large hI hk ((kthRootExp_pow hk _ _).trans (exp_log (slitPlane_ne_zero sp.1))) sp.2).2

include hP in
private theorem exists_root_lift (j : Fin k) :
    ∃ G : unitInterval × admissibleLines k d → ℂ, Continuous G ∧
      (∀ z, ((verticalInterpolation hI hk z).1.F (verticalInterpolation hI hk z).2).IsRoot (G z)) ∧
      ∀ q, G (0, q) = baseRoot hI hk j q :=
  exists_homotopy_root_lift hP hk _ _ (homotopy_path_continuous hI hk) (base_root_continuous hI hk j)
    (homotopy_path_separable hI hk) (base_root_is_root hI hk j)

include hP in
private def rootLift2 (j : Fin k) : unitInterval × admissibleLines k d → ℂ :=
  (exists_root_lift hI hP hk j).choose

open scoped Classical in
private def frameRoot (j : Fin k) (q : WeightedPlaneAndMonicCoefficients k d × ℝ × ℝ) : ℂ :=
  if hq : q ∈ admissibleLines k d then rootLift2 hI hP hk j (1, ⟨q, hq⟩) else 0

private theorem path_endpoint_eq (q : WeightedPlaneAndMonicCoefficients k d × ℝ × ℝ) (hq : q ∈ admissibleLines k d) :
    verticalInterpolation hI hk (1, ⟨q, hq⟩) = (q.1, ⟨q.2.1, q.2.2⟩) :=
  Prod.ext rfl (Complex.ext rfl (by simp [verticalInterpolation]))
private theorem frame_root_is_root (j : Fin k) {q : WeightedPlaneAndMonicCoefficients k d × ℝ × ℝ} (hq : q ∈ admissibleLines k d) :
    (q.1.F ⟨q.2.1, q.2.2⟩).IsRoot (frameRoot hI hP hk j q) := by
  have hs := (exists_root_lift hI hP hk (d := d) j).choose_spec.2.1 (1, ⟨q, hq⟩)
  rw [path_endpoint_eq hI hk q hq] at hs
  simp only [frameRoot, hq, ↓reduceDIte]
  exact hs

private theorem frame_root_eq_path_end (j : Fin k) {q : WeightedPlaneAndMonicCoefficients k d × ℝ × ℝ} (hq : q ∈ admissibleLines k d)
    (g : unitInterval → ℂ) (hg : Continuous g)
    (hr : ∀ s, ((verticalInterpolation hI hk (s, ⟨q, hq⟩)).1.F (verticalInterpolation hI hk (s, ⟨q, hq⟩)).2).IsRoot (g s))
    (h₀ : g 0 = baseRoot hI hk j ⟨q, hq⟩) : frameRoot hI hP hk j q = g 1 := by
  have hs := (exists_root_lift hI hP hk (d := d) j).choose_spec
  have := continuous_root_eq_of_eq_at hP hk (A := unitInterval) (c := fun s => verticalInterpolation hI hk (s, ⟨q, hq⟩))
    (g₁ := fun s => rootLift2 hI hP hk j (s, ⟨q, hq⟩)) (g₂ := g)
    ((homotopy_path_continuous hI hk).comp (Continuous.prodMk_left _)) (hs.1.comp (Continuous.prodMk_left _)) hg
    (fun s => homotopy_path_separable hI hk _) (fun s => hs.2.1 _) hr (x₀ := 0) ((hs.2.2 _).trans h₀.symm)
  simp only [frameRoot, hq, ↓reduceDIte]
  exact congrFun this 1

private theorem frame_root_injective {q : WeightedPlaneAndMonicCoefficients k d × ℝ × ℝ} (hq : q ∈ admissibleLines k d) :
    Function.Injective fun j => frameRoot hI hP hk j q := by
  intro j j' h
  simp only [frameRoot, hq, ↓reduceDIte] at h
  have hs := (exists_root_lift hI hP hk (d := d) j).choose_spec
  have hs' := (exists_root_lift hI hP hk (d := d) j').choose_spec
  have := continuous_root_eq_of_eq_at hP hk (A := unitInterval) (c := fun s => verticalInterpolation hI hk (s, ⟨q, hq⟩))
    (g₁ := fun s => rootLift2 hI hP hk j (s, ⟨q, hq⟩))
    (g₂ := fun s => rootLift2 hI hP hk j' (s, ⟨q, hq⟩))
    ((homotopy_path_continuous hI hk).comp (Continuous.prodMk_left _)) (hs.1.comp (Continuous.prodMk_left _))
    (hs'.1.comp (Continuous.prodMk_left _))
    (fun s => homotopy_path_separable hI hk _) (fun s => hs.2.1 _) (fun s => hs'.2.1 _) (x₀ := 1) h
  have h0 : baseRoot hI hk j ⟨q, hq⟩ = baseRoot hI hk j' ⟨q, hq⟩ :=
    (hs.2.2 ⟨q, hq⟩).symm.trans ((congrFun this 0).trans (hs'.2.2 ⟨q, hq⟩))
  unfold baseRoot at h0
  have sp := depth_point_in_slit_plane hI hk q.1 q.2.1 q.2.2
  have hRootPow6 : ∀ m : ℤ, kthRootExp k m (log ⟨q.2.1, depth hI hk q.1 q.2.2⟩) ^ k =
      ⟨q.2.1, depth hI hk q.1 q.2.2⟩ := fun m =>
    (kthRootExp_pow hk _ _).trans (exp_log (slitPlane_ne_zero sp.1))
  have hm := modEq_of_kthRootExp_eq hk (large_root_injective hI hk (hRootPow6 _) (hRootPow6 _) sp.2 h0)
  have hj := j.2
  have hj' := j'.2
  unfold Int.ModEq at hm
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj')] at hm
  exact Fin.ext (by exact_mod_cast hm)

private theorem frame_roots_bij_on {q : WeightedPlaneAndMonicCoefficients k d × ℝ × ℝ} (hq : q ∈ admissibleLines k d) :
    BijOn (fun j => frameRoot hI hP hk j q) univ ((q.1.F ⟨q.2.1, q.2.2⟩).rootSet ℂ) := by
  have hFNeZero : q.1.F ⟨q.2.1, q.2.2⟩ ≠ 0 := (hq q.2.2).ne_zero
  have hmaps : MapsTo (fun j => frameRoot hI hP hk j q) univ ((q.1.F ⟨q.2.1, q.2.2⟩).rootSet ℂ) :=
    fun j _ => (mem_rootSet_of_ne hFNeZero).2 (by
      rw [coe_aeval_eq_eval]; exact frame_root_is_root hI hP hk j hq)
  have hinj := frame_root_injective hI hP hk hq
  refine ⟨hmaps, hinj.injOn, ?_⟩
  have hFDegree : (q.1.F ⟨q.2.1, q.2.2⟩).natDegree = k := ((hP k d hk).2.2 q.1).1 _ |>.2
  have hcard : ((q.1.F ⟨q.2.1, q.2.2⟩).rootSet ℂ).ncard ≤ k := by
    have : ((q.1.F ⟨q.2.1, q.2.2⟩).rootSet ℂ).ncard = (q.1.F ⟨q.2.1, q.2.2⟩).natDegree := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
        card_rootSet_eq_natDegree (hq q.2.2) (IsAlgClosed.splits _)]
    exact (this.trans hFDegree).le
  have := Set.eq_of_subset_of_ncard_le (image_subset_iff.2 hmaps) (by
    rw [ncard_image_of_injective _ hinj, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact hcard) (rootSet_finite _ _)
  intro y hy
  rw [← this] at hy
  exact hy

private theorem frame_root_continuous_at (j : Fin k) {q : WeightedPlaneAndMonicCoefficients k d × ℝ × ℝ} (hq : q ∈ admissibleLines k d) :
    ContinuousAt (frameRoot hI hP hk j) q := by
  refine ContinuousOn.continuousAt ?_ ((admissible_lines_open (d := d) hP hk).mem_nhds hq)
  rw [continuousOn_iff_continuous_domRestrict]
  have hs := (exists_root_lift hI hP hk (d := d) j).choose_spec
  have : (admissibleLines k d).domRestrict (frameRoot hI hP hk j) = fun q' => rootLift2 hI hP hk j (1, q') := by
    funext q'
    simp [frameRoot, q'.2]
  rw [this]
  exact hs.1.comp (Continuous.prodMk_right 1)

private theorem frame_root_eq_large_root (j : Fin k) {u : WeightedPlaneAndMonicCoefficients k d} {x h : ℝ} (hx : ∀ t, IsSeparableAt u x t)
    (hh : h ≤ -thresholdRadius hI hk u) :
    frameRoot hI hP hk j (u, x, h) = largeRoot hI hk (u, kthRootExp k j (log ⟨x, h⟩)) := by
  have hq : (u, x, h) ∈ admissibleLines k d := hx
  have hd : depth hI hk u h = h := min_eq_left hh
  have hPotentialConst : ∀ s, verticalInterpolation hI hk (s, ⟨(u, x, h), hq⟩) = verticalInterpolation hI hk (0, ⟨(u, x, h), hq⟩) := by
    intro s; simp only [verticalInterpolation, hd, sub_self, mul_zero]
  rw [frame_root_eq_path_end hI hP hk j hq (fun _ => baseRoot hI hk j ⟨(u, x, h), hq⟩) continuous_const
    (fun s => by rw [hPotentialConst s]; exact base_root_is_root hI hk j _) rfl]
  simp only [baseRoot, hd]

private theorem frame_root_eq_right (j : Fin k) {u : WeightedPlaneAndMonicCoefficients k d} {a h : ℝ} (ha : thresholdRadius hI hk u ≤ a) :
    frameRoot hI hP hk j (u, a, h) = largeRoot hI hk (u, kthRootExp k j (log ⟨a, h⟩)) := by
  have hRadiusLe16 : ∀ t : ℝ, thresholdRadius hI hk u ≤ ‖(⟨a, t⟩ : ℂ)‖ := fun t =>
    ha.trans ((le_abs_self a).trans (abs_re_le_norm ⟨a, t⟩))
  have hq : (u, a, h) ∈ admissibleLines k d := fun t => separable_of_large hI hk (hRadiusLe16 t)
  have hpos : 0 < a := zero_lt_one.trans_le ((one_le_threshold hI hk u).trans ha)
  set T : unitInterval → ℂ := fun s => (verticalInterpolation hI hk (s, ⟨(u, a, h), hq⟩)).2 with hT
  have hContinuous20 : Continuous T :=
    continuous_snd.comp ((homotopy_path_continuous hI hk).comp (continuous_id.prodMk continuous_const))
  have hSlitPlane : ∀ s, T s ∈ slitPlane := fun s => Or.inl hpos
  have hNeZero91 : ∀ s, T s ≠ 0 := fun s => slitPlane_ne_zero (hSlitPlane s)
  have hLc : Continuous fun s => kthRootExp k j (log (T s)) :=
    (continuous_kthRootExp _).comp
      (continuous_iff_continuousAt.2 fun s => (continuousAt_clog (hSlitPlane s)).comp hContinuous20.continuousAt)
  have hRootPow6 : ∀ s, kthRootExp k j (log (T s)) ^ k = T s := fun s => by
    rw [kthRootExp_pow hk, exp_log (hNeZero91 s)]
  rw [frame_root_eq_path_end hI hP hk j hq (fun s => largeRoot hI hk (u, kthRootExp k j (log (T s))))
    (continuousOn_univ.1 (large_root_continuous_on hI hk continuousOn_const hLc.continuousOn
      (fun s _ => hRootPow6 s) (fun s _ => hRadiusLe16 _)))
    (fun s => (separable_and_root_of_large hI hk (hRootPow6 s) (hRadiusLe16 _)).2) (by simp [hT, verticalInterpolation, baseRoot])]
  simp [hT, verticalInterpolation]

private theorem frame_root_left_shift (j : Fin k) {u : WeightedPlaneAndMonicCoefficients k d} {a h : ℝ} (ha : thresholdRadius hI hk u ≤ a)
    (hh : 0 < h) :
    frameRoot hI hP hk j (u, -a, h) = largeRoot hI hk (u, kthRootExp k (j - 1) (log ⟨-a, h⟩)) := by
  have hRadiusLe16 : ∀ t : ℝ, thresholdRadius hI hk u ≤ ‖(⟨-a, t⟩ : ℂ)‖ := fun t =>
    ha.trans ((le_abs_self a).trans (by simpa using abs_re_le_norm (⟨-a, t⟩ : ℂ)))
  have hq : (u, -a, h) ∈ admissibleLines k d := fun t => separable_of_large hI hk (hRadiusLe16 t)
  have hpos : 0 < a := zero_lt_one.trans_le ((one_le_threshold hI hk u).trans ha)
  set T : unitInterval → ℂ := fun s => (verticalInterpolation hI hk (s, ⟨(u, -a, h), hq⟩)).2 with hT
  have hContinuous20 : Continuous T :=
    continuous_snd.comp ((homotopy_path_continuous hI hk).comp (continuous_id.prodMk continuous_const))
  have hSlitPlane : ∀ s, -T s ∈ slitPlane := fun s => Or.inl (by simp [hT, verticalInterpolation, hpos])
  have hNeZero91 : ∀ s, T s ≠ 0 := fun s => neg_ne_zero.1 (slitPlane_ne_zero (hSlitPlane s))
  have hLc : Continuous fun s => kthRootExp k j (log (-T s) - π * I) :=
    (continuous_kthRootExp _).comp ((continuous_iff_continuousAt.2 fun s =>
      ContinuousAt.comp (g := log) (f := fun s => -T s) (continuousAt_clog (hSlitPlane s)) hContinuous20.neg.continuousAt).sub continuous_const)
  have hRootPow6 : ∀ s, kthRootExp k j (log (-T s) - π * I) ^ k = T s := fun s => by
    rw [kthRootExp_pow hk, Complex.exp_sub, exp_log (neg_ne_zero.2 (hNeZero91 s)), exp_pi_mul_I]
    ring
  have hDepthNeg : depth hI hk u h < 0 :=
    (min_le_right _ _).trans_lt (by linarith [one_le_threshold hI hk u])
  rw [frame_root_eq_path_end hI hP hk j hq (fun s => largeRoot hI hk (u, kthRootExp k j (log (-T s) - π * I)))
    (continuousOn_univ.1 (large_root_continuous_on hI hk continuousOn_const hLc.continuousOn
      (fun s _ => hRootPow6 s) (fun s _ => hRadiusLe16 _)))
    (fun s => (separable_and_root_of_large hI hk (hRootPow6 s) (hRadiusLe16 _)).2)]
  · have h1 : T 1 = ⟨-a, h⟩ := by simp [hT, verticalInterpolation]
    simp only [h1]
    rw [log_neg_sub_pi_I_of_im_pos (T := ⟨-a,         h⟩) hh, kthRootExp_sub_two_pi_I]
  · have h0 : T 0 = ⟨-a, depth hI hk u h⟩ := by simp [hT, verticalInterpolation]
    simp only [h0]
    rw [log_neg_sub_pi_I_of_im_neg (T := ⟨-a, depth hI hk           u h⟩) hDepthNeg]
    rfl
private def IsTransportPerm (u : WeightedPlaneAndMonicCoefficients k d) (a b h : ℝ) (σ : Perm (Fin k)) : Prop :=
  ∀ j, ∃ η : ℝ → ℂ, ContinuousOn η (Icc a b) ∧ (∀ x ∈ Icc a b, (u.F ⟨x, h⟩).IsRoot (η x)) ∧
    η a = frameRoot hI hP hk j (u, a, h) ∧ η b = frameRoot hI hP hk (σ j) (u, b, h)

private theorem exists_transport_perm {u : WeightedPlaneAndMonicCoefficients k d} {a b h : ℝ} (hA : IsSeparableRectangle u a b h) :
    ∃ σ, IsTransportPerm hI hP hk u a b h σ := by
  classical
  have hla : (u, a, h) ∈ admissibleLines k d := fun t => (hA.2.1 t).1
  have hlb : (u, b, h) ∈ admissibleLines k d := fun t => (hA.2.1 t).2
  have hc : Continuous fun x : ℝ => (u, (⟨x, h⟩ : ℂ)) := continuous_const.prodMk (continuous_complex_mk2 continuous_id continuous_const)
  have key : ∀ j, ∃ η : ℝ → ℂ, ContinuousOn η (Icc a b) ∧
      (∀ x ∈ Icc a b, (u.F ⟨x, h⟩).IsRoot (η x)) ∧ η a = frameRoot hI hP hk j (u, a, h) := by
    intro j
    have hmem : ∀ s : unitInterval, a + (s : ℝ) * (b - a) ∈ Icc a b := fun s =>
      ⟨le_add_of_nonneg_right (mul_nonneg s.2.1 (sub_nonneg.2 hA.1)), by
        nlinarith [s.2.1, s.2.2, sub_nonneg.2 hA.1]⟩
    obtain ⟨G, hG, hGInit, hGRoot⟩ := exists_homotopy_root_lift hP hk (A := Unit)
      (fun z => (u, (⟨a + (z.1 : ℝ) * (b - a), h⟩ : ℂ))) (fun _ => frameRoot hI hP hk j (u, a, h))
      (hc.comp ((continuous_const.add (continuous_subtype_val.mul continuous_const)).comp
        continuous_fst)) continuous_const (fun z => hA.2.2 _ (hmem z.1))
      (fun _ => by simpa using frame_root_is_root hI hP hk j hla)
    refine ⟨fun x => G (projIcc 0 1 zero_le_one ((x - a) / (b - a)), ()), ?_, ?_, ?_⟩
    · exact (hG.comp ((continuous_projIcc.comp ((continuous_id.sub continuous_const).div_const _)).prodMk
        continuous_const)).continuousOn
    · intro x hx
      have := hGInit (projIcc 0 1 zero_le_one ((x - a) / (b - a)), ())
      simpa only [add_projIcc_mul_sub_eq hx] using this
    · simpa using hGRoot ()
  choose η hη hr ha using key
  have hb : ∀ j, ∃ j', η j b = frameRoot hI hP hk j' (u, b, h) := by
    intro j
    obtain ⟨j', -, hj'⟩ := (frame_roots_bij_on hI hP hk hlb).2.2
      ((mem_rootSet_of_ne (hA.2.2 b ⟨hA.1, le_rfl⟩).ne_zero).2
        (by rw [coe_aeval_eq_eval]; exact hr j b ⟨hA.1, le_rfl⟩))
    exact ⟨j', hj'.symm⟩
  choose τ hτ using hb
  have hinj : Function.Injective τ := by
    intro j j' e
    have hReflMaps : MapsTo (fun x => a + b - x) (Icc a b) (Icc a b) := fun x hx =>
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hReflCont : Continuous fun x : ℝ => a + b - x := continuous_const.sub continuous_id
    have := root_lift_eq_of_Icc hP hk hA.1 (c := fun x => (u, (⟨a + b - x, h⟩ : ℂ)))
      (g₁ := fun x => η j (a + b - x)) (g₂ := fun x => η j' (a + b - x))
      (hc.comp hReflCont).continuousOn ((hη j).comp hReflCont.continuousOn hReflMaps)
      ((hη j').comp hReflCont.continuousOn hReflMaps) (fun x hx => hA.2.2 _ (hReflMaps hx))
      (fun x hx => hr j _ (hReflMaps hx)) (fun x hx => hr j' _ (hReflMaps hx))
      (by show η j (a + b - a) = η j' (a + b - a); rw [add_sub_cancel_left, hτ, hτ, e])
    simp only [add_sub_cancel_right] at this
    exact frame_root_injective hI hP hk hla ((ha j).symm.trans (this.trans (ha j')))
  exact ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hinj),
    fun j => ⟨η j, hη j, hr j, ha j, hτ j⟩⟩

open scoped Classical in
private def horizontalTransportPerm (u : WeightedPlaneAndMonicCoefficients k d) (a b h : ℝ) : Perm (Fin k) :=
  if H : ∃ σ, IsTransportPerm hI hP hk u a b h σ then H.choose else 1

private theorem transport_perm_spec {u : WeightedPlaneAndMonicCoefficients k d} {a b h : ℝ} (hA : IsSeparableRectangle u a b h) :
    IsTransportPerm hI hP hk u a b h (horizontalTransportPerm hI hP hk u a b h) := by
  unfold horizontalTransportPerm
  split_ifs with H
  · exact H.choose_spec
  · exact absurd (exists_transport_perm hI hP hk hA) H

private theorem transport_perm_eq {u : WeightedPlaneAndMonicCoefficients k d} {a b h : ℝ} (hA : IsSeparableRectangle u a b h) {j j' : Fin k}
    {η : ℝ → ℂ} (hη : ContinuousOn η (Icc a b)) (hr : ∀ x ∈ Icc a b, (u.F ⟨x, h⟩).IsRoot (η x))
    (ha : η a = frameRoot hI hP hk j (u, a, h)) (hb : η b = frameRoot hI hP hk j' (u, b, h)) :
    horizontalTransportPerm hI hP hk u a b h j = j' := by
  obtain ⟨η', hEtaMem18, hr', ha', hb'⟩ := transport_perm_spec hI hP hk hA j
  have e := root_lift_eq_of_Icc hP hk hA.1 (c := fun x => (u, (⟨x, h⟩ : ℂ)))
    (continuous_const.prodMk (continuous_complex_mk2 continuous_id continuous_const)).continuousOn hEtaMem18 hη
    (fun x hx => hA.2.2 x hx) hr' hr (ha'.trans ha.symm)
  exact frame_root_injective hI hP hk (q := (u, b, h)) (fun t => (hA.2.1 t).2) (hb'.symm.trans (e.trans hb))

private theorem transport_trivial_low (u : WeightedPlaneAndMonicCoefficients k d) :
    ∀ᶠ h in atBot, ∀ a b, IsSeparableRectangle u a b h → horizontalTransportPerm hI hP hk u a b h = 1 := by
  filter_upwards [eventually_le_atBot (-thresholdRadius hI hk u)] with h hh a b hA
  have hneg : h < 0 := hh.trans_lt (by linarith [one_le_threshold hI hk u])
  have hRadiusLe16 : ∀ x : ℝ, thresholdRadius hI hk u ≤ ‖(⟨x, h⟩ : ℂ)‖ := fun x => by
    have := abs_im_le_norm (⟨x, h⟩ : ℂ)
    simp only at this
    linarith [neg_le_abs h]
  have hSlitPlane : ∀ x : ℝ, (⟨x, h⟩ : ℂ) ∈ slitPlane := fun x => Or.inr hneg.ne
  refine Equiv.ext fun j => ?_
  have hRootPow6 : ∀ x : ℝ, kthRootExp k j (log ⟨x, h⟩) ^ k = ⟨x, h⟩ := fun x => by
    rw [kthRootExp_pow hk, exp_log (slitPlane_ne_zero (hSlitPlane x))]
  have hLc : Continuous fun x : ℝ => kthRootExp k j (log ⟨x, h⟩) :=
    (continuous_kthRootExp _).comp (continuous_iff_continuousAt.2 fun x =>
      ContinuousAt.comp (g := Complex.log) (continuousAt_clog (hSlitPlane x)) (continuous_complex_mk2 continuous_id continuous_const).continuousAt)
  rw [Perm.one_apply]
  exact transport_perm_eq hI hP hk hA (η := fun x => largeRoot hI hk (u, kthRootExp k j (log ⟨x, h⟩)))
    (large_root_continuous_on hI hk continuousOn_const hLc.continuousOn (fun x _ => hRootPow6 x)
      (fun x _ => hRadiusLe16 x))
    (fun x _ => (separable_and_root_of_large hI hk (hRootPow6 x) (hRadiusLe16 x)).2)
    (frame_root_eq_large_root hI hP hk j (fun t => (hA.2.1 t).1) hh).symm
    (frame_root_eq_large_root hI hP hk j (fun t => (hA.2.1 t).2) hh).symm

private theorem transport_transitive_top (u : WeightedPlaneAndMonicCoefficients k d) : ∀ᶠ a in atTop, IsSeparableRectangle u (-a) a a ∧
    ∀ j j', (horizontalTransportPerm hI hP hk u (-a) a a).SameCycle j j' := by
  filter_upwards [eventually_ge_atTop (thresholdRadius hI hk u)] with a ha
  have hpos : 0 < a := zero_lt_one.trans_le ((one_le_threshold hI hk u).trans ha)
  have hNormLowerBound : ∀ x t : ℝ, |x| = a → thresholdRadius hI hk u ≤ ‖(⟨x, t⟩ : ℂ)‖ := fun x t hx => by
    have := abs_re_le_norm (⟨x, t⟩ : ℂ)
    simp only at this
    linarith
  have hImLe8 : ∀ x : ℝ, thresholdRadius hI hk u ≤ ‖(⟨x, a⟩ : ℂ)‖ := fun x => by
    have := abs_im_le_norm (⟨x, a⟩ : ℂ)
    simp only at this
    rw [abs_of_pos hpos] at this
    linarith
  have hA : IsSeparableRectangle u (-a) a a := ⟨by linarith, fun t =>
    ⟨separable_of_large hI hk (hNormLowerBound _ t (by simp [abs_of_pos hpos])),
      separable_of_large hI hk (hNormLowerBound _ t (abs_of_pos hpos))⟩,
    fun x _ => separable_of_large hI hk (hImLe8 x)⟩
  refine ⟨hA, ?_⟩
  set σ := horizontalTransportPerm hI hP hk u (-a) a a with hσ
  have hSlitPlane : ∀ x : ℝ, (⟨x, a⟩ : ℂ) ∈ slitPlane := fun x => Or.inr hpos.ne'
  have hRootPow6 : ∀ (m : ℤ) (x : ℝ), kthRootExp k m (log ⟨x, a⟩) ^ k = ⟨x, a⟩ := fun m x => by
    rw [kthRootExp_pow hk, exp_log (slitPlane_ne_zero (hSlitPlane x))]
  have hSigmaShift : ∀ j : Fin k, ((σ j : ℕ) : ℤ) ≡ (j : ℤ) - 1 [ZMOD k] := by
    intro j
    have hLc : Continuous fun x : ℝ => kthRootExp k ((j : ℤ) - 1) (log ⟨x, a⟩) :=
      (continuous_kthRootExp _).comp (continuous_iff_continuousAt.2 fun x =>
        ContinuousAt.comp (g := Complex.log) (continuousAt_clog (hSlitPlane x)) (continuous_complex_mk2 continuous_id continuous_const).continuousAt)
    obtain ⟨η', hEtaMem18, hr', ha', hb'⟩ := transport_perm_spec hI hP hk hA j
    have e := root_lift_eq_of_Icc hP hk hA.1 (c := fun x => (u, (⟨x, a⟩ : ℂ)))
      (g₂ := fun x => largeRoot hI hk (u, kthRootExp k ((j : ℤ) - 1) (log ⟨x, a⟩)))
      (continuous_const.prodMk (continuous_complex_mk2 continuous_id continuous_const)).continuousOn hEtaMem18
      (large_root_continuous_on hI hk continuousOn_const hLc.continuousOn (fun x _ => hRootPow6 _ x)
        (fun x _ => hImLe8 x))
      (fun x hx => hA.2.2 x hx) hr' (fun x _ => (separable_and_root_of_large hI hk (hRootPow6 _ x) (hImLe8 x)).2)
      (ha'.trans (frame_root_left_shift hI hP hk j ha hpos))
    rw [hb', frame_root_eq_right hI hP hk _ ha] at e
    exact modEq_of_kthRootExp_eq hk (large_root_injective hI hk (hRootPow6 _ a) (hRootPow6 _ a) (hImLe8 a) e)
  have hSigmaPowShift : ∀ (n : ℕ) (j : Fin k), (((σ ^ n) j : ℕ) : ℤ) ≡ (j : ℤ) - n [ZMOD k] := by
    intro n
    induction n with
    | zero => intro j; simp [Int.ModEq.refl]
    | succ n ih =>
      intro j
      rw [pow_succ', Perm.mul_apply]
      have := (hSigmaShift ((σ ^ n) j)).trans ((ih j).sub_right 1)
      push_cast
      convert this using 1
      ring
  intro j j'
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = ((j : ℤ) - j') % k :=
    ⟨_, Int.toNat_of_nonneg (Int.emod_nonneg _ hk'.ne')⟩
  refine ⟨n, ?_⟩
  rw [zpow_natCast]
  apply Fin.ext
  have h1 := hSigmaPowShift n j
  rw [hn] at h1
  have h2 : (j : ℤ) - ((j : ℤ) - j') % k ≡ j' [ZMOD k] := by
    have h3 : (j : ℤ) - ((j : ℤ) - j') % k ≡ (j : ℤ) - ((j : ℤ) - j') [ZMOD k] :=
      Int.ModEq.sub_left _ (Int.mod_modEq _ _)
    simpa using h3
  have h4 := h1.trans h2
  have e1 := Int.emod_eq_of_lt (a := (((σ ^ n) j : ℕ) : ℤ)) (b := (k : ℤ))
    (by positivity) (by exact_mod_cast ((σ ^ n) j).2)
  have e2 := Int.emod_eq_of_lt (a := ((j' : ℕ) : ℤ)) (b := (k : ℤ)) (by positivity)
    (by exact_mod_cast j'.2)
  unfold Int.ModEq at h4
  omega

private def verticalFrame : Frame k d where
  Y := frameRoot hI hP hk
  M := horizontalTransportPerm hI hP hk
  line _ _ _ hl := ⟨frame_roots_bij_on hI hP hk hl, fun j => frame_root_continuous_at hI hP hk j hl,
    eventually_admissible2 hP hk hl⟩
  cross _ _ _ _ j hA := transport_perm_spec hI hP hk hA j
  low := transport_trivial_low hI hP hk
  top := transport_transitive_top hI hP hk

end Frame

theorem nonempty_frame2 : FrameExistenceStep2 := fun hI hP _ _ hk => ⟨verticalFrame hI hP hk⟩

end ArithmeticCore.MilnorWood2.RootMonodromy
