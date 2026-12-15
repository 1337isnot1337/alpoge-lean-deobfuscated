/- Reading edition
Combines density extension, polynomial nonvanishing and Hermitian norm identities to show
box estimates imply weighted bounds on squared fiber sums of holomorphic sections over
covers of a punctured coordinate chart.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace ArithmeticCore.MilnorWood2.Order
open Hyperbolic2 (ComplexVec normSq2)

variable {n : ℕ} {X : Type} [TopologicalSpace X]

private lemma holomorphic_mul {U : BranchedDomain X n} {f g : X → ℂ} (hf : U.IsRegularAlong f) (hg : U.IsRegularAlong g) : U.IsRegularAlong (f * g) :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

private lemma holomorphic_of_eq_on {U : BranchedDomain X n} {f g : X → ℂ} (hf : U.IsRegularAlong f) (h : EqOn f g U.Ω) : U.IsRegularAlong g :=
  fun O σ hσ => (hf O σ hσ).congr fun ξ hξ => (h (hσ.2.2 ξ hξ).1).symm

private lemma exists_point_nonvanishing_poly (additionLawsExistIff : BoxEstimates) {U : BranchedDomain X n} (hU : U.IsFiniteCover) {g : X → ℂ}
    (hg : U.IsRegularAlong g) {x₀ : X} (hx₀ : x₀ ∈ U.Ω) (hxZeroNe2 : g x₀ ≠ 0) {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0) :
    ∃ x ∈ U.Ω, g x ≠ 0 ∧ MvPolynomial.eval (U.p x) Q ≠ 0 := by
  obtain ⟨O, σ, hσ, hxZeroMem, hPointEq, hdiff⟩ := ((additionLawsExistIff.hAddition3 n X U hU).2.2.2.2.1 g).1 hg x₀ hx₀
  have hW : IsOpen (O ∩ (g ∘ σ) ⁻¹' {0}ᶜ) := hdiff.continuousOn.isOpen_inter_preimage hσ.1 isOpen_compl_singleton
  obtain ⟨r, hr, hBallSub⟩ := Metric.isOpen_iff.1 hW (U.p x₀) ⟨hxZeroMem, by simpa [hPointEq] using hxZeroNe2⟩
  by_contra hNonzero
  push Not at hNonzero
  apply hQ
  refine MvPolynomial.funext_set (fun i => ball (U.p x₀ i) r)
    (fun i => infinite_of_mem_nhds _ (ball_mem_nhds _ hr)) fun ξ hξ => ?_
  rw [← ball_pi _ hr] at hξ
  obtain ⟨hXiMem, hThetaBound14⟩ := hBallSub hξ
  have hSigmaXi := hσ.2.2 ξ hXiMem
  simpa [hSigmaXi.2] using hNonzero (σ ξ) hSigmaXi.1 hThetaBound14

private lemma fiber_sum_bound_of_dense {X' : Type} [TopologicalSpace X'] {Ω S : Set X} {π : X' → X}
    (hπ : IsCoveringMapOn π Ω) {F : X' → ℝ} {G : X → ℝ} (hF : ContinuousOn F (π ⁻¹' Ω)) (hG : ContinuousOn G Ω)
    (hS : S ⊆ Ω) (hd : Ω ⊆ closure S)
    (h : ∀ x ∈ S, ∀ A : Finset X', (∀ z ∈ A, π z = x) → ∑ z ∈ A, F z ≤ G x) :
    ∀ x ∈ Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) → ∑ z ∈ A, F z ≤ G x := by
  classical
  intro x hx A hA
  obtain ⟨-, W, hxW, hW, -, H, hH⟩ := hπ x hx
  let T : X → X' → X' := fun y z =>
    if hy : y ∈ W then if hz : π z ∈ W then (H.symm (⟨y, hy⟩, (H ⟨z, hz⟩).2)).1 else z else z
  have hProjT : ∀ y ∈ W, ∀ z, π z ∈ W → π (T y z) = y := by
    intro y hy z hz
    simp only [T, hy, hz, ↓reduceDIte]
    rw [← hH]
    simp
  have hTSelf : ∀ z, π z ∈ W → T (π z) z = z := by
    intro z hz
    simp only [T, hz, ↓reduceDIte]
    have : (⟨π z, hz⟩ : W) = (H ⟨z, hz⟩).1 := Subtype.ext (hH ⟨z, hz⟩).symm
    rw [this]
    simp
  have hTInj : ∀ y ∈ W, ∀ z z', π z = x → π z' = x → T y z = T y z' → z = z' := by
    intro y hy z z' hz hz' he
    have hPizMem : π z ∈ W := hz ▸ hxW
    have hzPrimeMem : π z' ∈ W := hz' ▸ hxW
    simp only [T, hy, hPizMem, hzPrimeMem, ↓reduceDIte] at he
    have h2 : (H ⟨z, hPizMem⟩).2 = (H ⟨z', hzPrimeMem⟩).2 := by
      have := congrArg (fun w => (H w).2) (Subtype.ext he :
        (H.symm (⟨y, hy⟩, (H ⟨z, hPizMem⟩).2) : π ⁻¹' W) = H.symm (⟨y, hy⟩, (H ⟨z', hzPrimeMem⟩).2))
      simpa using this
    have h1 : (H ⟨z, hPizMem⟩).1 = (H ⟨z', hzPrimeMem⟩).1 := Subtype.ext (by rw [hH, hH]; simp [hz, hz'])
    exact congrArg Subtype.val (H.injective (Prod.ext h1 h2))
  have hTransportContinuous : ∀ z, π z ∈ W → ContinuousOn (fun y => T y z) W := by
    intro z hz
    rw [continuousOn_iff_continuous_domRestrict]
    have : W.domRestrict (fun y => T y z) = fun y : W => (H.symm (y, (H ⟨z, hz⟩).2)).1 := by
      funext y
      simp [T, hz]
    rw [this]
    fun_prop
  have hψ : ContinuousOn (fun y => ∑ z ∈ A, F (T y z)) (W ∩ Ω) := by
    refine continuousOn_finsetSum A fun z hz => ?_
    have hPizMem : π z ∈ W := (hA z hz) ▸ hxW
    refine hF.comp ((hTransportContinuous z hPizMem).mono inter_subset_left) fun y hy => ?_
    show π (T y z) ∈ Ω
    rw [hProjT y hy.1 z hPizMem]
    exact hy.2
  have hClosure : x ∈ closure (W ∩ S) := hW.inter_closure ⟨hxW, hd hx⟩
  have key := ContinuousWithinAt.closure_le (f := fun y => ∑ z ∈ A, F (T y z)) (g := G) hClosure
    ((hψ x ⟨hxW, hx⟩).mono fun y hy => ⟨hy.1, hS hy.2⟩) ((hG x hx).mono fun y hy => hS hy.2) (by
      intro y hy
      rw [← Finset.sum_image (f := F) (g := fun z => T y z)
        fun z hz z' hz' he => hTInj y hy.1 z z' (hA z hz) (hA z' hz') he]
      refine h y hy.2 _ fun w hw => ?_
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
      exact hProjT y hy.1 z ((hA z hz) ▸ hxW))
  have hfix : ∀ z ∈ A, T x z = z := fun z hz => by
    have := hTSelf z ((hA z hz) ▸ hxW)
    rwa [hA z hz] at this
  calc ∑ z ∈ A, F z = ∑ z ∈ A, F (T x z) := Finset.sum_congr rfl fun z hz => by rw [hfix z hz]
    _ ≤ G x := key

private lemma sum_norm_sq_nonneg5 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ normSq2 v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma norm_sq_le_sum_norm_sq (ξ : ComplexVec n) : ‖ξ‖ ^ 2 ≤ normSq2 ξ := by
  have h : ‖ξ‖ ≤ √(normSq2 ξ) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
    rw [← abs_norm]
    exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => by positivity)
      (Finset.mem_univ i))
  calc ‖ξ‖ ^ 2 ≤ √(normSq2 ξ) ^ 2 := by gcongr
    _ = normSq2 ξ := Real.sq_sqrt (sum_norm_sq_nonneg5 ξ)

private lemma max_one_dist_sq_le (ξ basePoint28 : ComplexVec n) {r : ℝ} (hr : 0 < r) :
    max 1 (‖ξ - basePoint28‖ / r) ^ (2 * 1) ≤ (1 + 2 * (1 + normSq2 basePoint28) / r ^ 2) * (1 + normSq2 ξ) := by
  have h1 := norm_sq_le_sum_norm_sq ξ
  have h2 := norm_sq_le_sum_norm_sq basePoint28
  have hn := sum_norm_sq_nonneg5 ξ
  have hn₀ := sum_norm_sq_nonneg5 basePoint28
  have ht : ‖ξ - basePoint28‖ ^ 2 ≤ 2 * normSq2 ξ + 2 * normSq2 basePoint28 := by
    have := norm_sub_le ξ basePoint28
    nlinarith [mul_self_le_mul_self (norm_nonneg _) this, sq_nonneg (‖ξ‖ - ‖basePoint28‖)]
  have hm : max 1 (‖ξ - basePoint28‖ / r) ^ (2 * 1) ≤ 1 + ‖ξ - basePoint28‖ ^ 2 / r ^ 2 := by
    rcases le_total 1 (‖ξ - basePoint28‖ / r) with h | h
    · rw [max_eq_right h, show 2 * 1 = 2 from rfl, div_pow]
      linarith
    · rw [max_eq_left h]
      norm_num
      positivity
  have h3 : 2 * normSq2 ξ + 2 * normSq2 basePoint28 ≤ 2 * (1 + normSq2 basePoint28) * (1 + normSq2 ξ) := by nlinarith
  have h4 : (2 * normSq2 ξ + 2 * normSq2 basePoint28) / r ^ 2 ≤ 2 * (1 + normSq2 basePoint28) * (1 + normSq2 ξ) / r ^ 2 := by gcongr
  have h5 : ‖ξ - basePoint28‖ ^ 2 / r ^ 2 ≤ (2 * normSq2 ξ + 2 * normSq2 basePoint28) / r ^ 2 := by gcongr
  calc _ ≤ 1 + ‖ξ - basePoint28‖ ^ 2 / r ^ 2 := hm
    _ ≤ 1 + 2 * (1 + normSq2 basePoint28) * (1 + normSq2 ξ) / r ^ 2 := by linarith
    _ ≤ _ := by
      rw [add_mul, one_mul, div_mul_eq_mul_div]
      linarith

private lemma pull_fiber_finite {U : BranchedDomain X n} (hU : U.IsFiniteCover) {X' : Type} [TopologicalSpace X'] {π : X' → X}
    {e : ℕ} (hπ : U.IsCoveringOfDegree π e) (ξ : ComplexVec n) : ((U.pull π).stableLead ξ).Finite :=
  (hU.2.2.2 ξ).preimage' fun y hy => Set.finite_of_encard_eq_coe (hπ.2 y hy.1)

private lemma exists_local_weighted_fiber_bound (additionLawsExistIff : BoxEstimates) {U V : BranchedDomain X n} (hU : U.IsFiniteCover) (hV : V.IsFiniteCover)
    (hVNonempty2 : V.Ω.Nonempty) (hVU : V.Ω ⊆ U.Ω) {ι : Type} [Fintype ι] {k : ι → X → ℂ} (hk : ∀ i, V.IsRegularAlong (k i)) :
    ∃ (K : Set (ComplexVec n)) (C : ℝ), IsCompactAwayFromZeros U.Δ K ∧ 0 ≤ C ∧ ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X)
      (e : ℕ) (b : ℝ), U.IsCoveringOfDegree π e → V.IsCoveringOfDegree π e → 0 ≤ b → ∀ f : X' → ℂ, (V.pull π).IsRegularAlong f →
      (∃ c : ℝ, ∀ z, π z ∈ V.Ω → ‖f z‖ ^ 2 * exists_lattice_matrix_factorization k (π z) ≤ c * (1 + normSq2 (V.p (π z)))) →
      (∀ ξ ∈ K, ∑ᶠ z ∈ (U.pull π).stableLead ξ, ‖f z‖ ^ 2 ≤ b) → ∀ x ∈ V.Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) →
        (∑ z ∈ A, ‖f z‖ ^ 2) * exists_lattice_matrix_factorization k x ≤ C * b * (1 + normSq2 (V.p x)) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hVNonempty2
  set basePoint28 := V.p x₀
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ball basePoint28 ε ⊆ {ξ | MvPolynomial.eval ξ V.Δ ≠ 0} :=
    Metric.isOpen_iff.1 (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const) basePoint28 (hV.2.1 x₀ hx₀)
  set r := ε / 2 with hrDef
  have hr : 0 < r := by positivity
  have hrε : closedBall basePoint28 r ⊆ ball basePoint28 ε := closedBall_subset_ball (by rw [hrDef]; linarith)
  obtain ⟨σ, hσ, hbij⟩ := (additionLawsExistIff.hAddition3 n X V hV).2.2.1 (ball basePoint28 ε) isOpen_ball (convex_ball _ _) hball
  have hUp : ContinuousOn U.p U.Ω := (additionLawsExistIff.hAddition3 n X U hU).1
  have hFactor6 : ∀ i, ContinuousOn (fun ξ => MilnorWood2.exists_lattice_matrix_factorization k (σ i ξ)) (ball basePoint28 ε) := fun i => by
    simp only [MilnorWood2.exists_lattice_matrix_factorization, normSq2]
    exact continuousOn_finsetSum _ fun j _ => ((hk j _ _ (hσ i)).continuousOn.norm.pow 2)
  choose M hM using fun i => (isCompact_closedBall basePoint28 r).exists_bound_of_continuousOn ((hFactor6 i).mono hrε)
  set absSum := ∑ i, |M i|
  have hBoundSum : ∀ i, ∀ ξ ∈ closedBall basePoint28 r, MilnorWood2.exists_lattice_matrix_factorization k (σ i ξ) ≤ absSum := fun i ξ hξ =>
    calc _ ≤ ‖MilnorWood2.exists_lattice_matrix_factorization k (σ i ξ)‖ := Real.le_norm_self _
      _ ≤ M i := hM i ξ hξ
      _ ≤ |M i| := le_abs_self _
      _ ≤ absSum := Finset.single_le_sum (f := fun j => |M j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have hSumNonneg19 : 0 ≤ absSum := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hmem : ∀ i, ∀ ξ ∈ closedBall basePoint28 r, σ i ξ ∈ V.Ω := fun i ξ hξ => ((hσ i).2.2 ξ (hrε hξ)).1
  set K := ⋃ i, (fun ξ => U.p (σ i ξ)) '' closedBall basePoint28 r
  set C₁ := 1 + 2 * (1 + normSq2 basePoint28) / r ^ 2
  have hC₁ : 0 ≤ C₁ := by have := sum_norm_sq_nonneg5 basePoint28; positivity
  refine ⟨K, V.indexWeight * absSum * C₁, ⟨isCompact_iUnion fun i => (isCompact_closedBall _ _).image_of_continuousOn
    (hUp.comp ((hσ i).2.1.mono hrε) fun ξ hξ => hVU (hmem i ξ hξ)), ?_⟩, by positivity, ?_⟩
  · intro ξ hξ
    obtain ⟨i, η, hη, rfl⟩ := mem_iUnion.1 hξ
    exact hU.2.1 _ (hVU (hmem i η hη))
  intro X' _ π e b hcU hEmbed hb f hf ⟨c, hc⟩ hK x hx A hA
  have hcov := additionLawsExistIff.cover n X X' V π e hV hEmbed
  let g : ι → X' → ℂ := fun i z => if π z ∈ V.Ω then f z * k i (π z) else 0
  have hPullback : ∀ z, π z ∈ V.Ω → MilnorWood2.exists_lattice_matrix_factorization g z = ‖f z‖ ^ 2 * MilnorWood2.exists_lattice_matrix_factorization k (π z) := by
    intro z hz
    simp only [MilnorWood2.exists_lattice_matrix_factorization, normSq2, g, hz, ite_true, norm_mul, mul_pow, Finset.mul_sum]
  have hNormSqNonneg3 : ∀ z, 0 ≤ MilnorWood2.exists_lattice_matrix_factorization g z := fun z => sum_norm_sq_nonneg5 _
  have hg : ∀ i, g i ∈ (V.pull π).boundedStepPoints (((1 : ℕ) : ℝ) • (V.pull π).α) := by
    intro i
    refine ⟨holomorphic_of_eq_on (holomorphic_mul hf (hcov.2.2.1 _ (hk i))) fun z hz => ?_, fun z hz => by simp [g, show π z ∉ V.Ω from hz], |c|,
      fun z hz => ?_⟩
    · simp only [g, show π z ∈ V.Ω from hz, ite_true]
      rfl
    · have hz' : π z ∈ V.Ω := hz
      have h1 : ‖g i z‖ ^ 2 ≤ MilnorWood2.exists_lattice_matrix_factorization g z :=
        Finset.single_le_sum (f := fun j => ‖g j z‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
      have hExpEq7 : Real.exp ((((1 : ℕ) : ℝ) • (V.pull π).α) z) = 1 + normSq2 (V.p (π z)) := by
        simp only [Nat.cast_one, one_smul, BranchedDomain.α, BranchedDomain.pull, Function.comp]
        exact Real.exp_log (by have := sum_norm_sq_nonneg5 (V.p (π z)); positivity)
      rw [hExpEq7]
      have := sum_norm_sq_nonneg5 (V.p (π z))
      calc ‖g i z‖ ^ 2 ≤ MilnorWood2.exists_lattice_matrix_factorization g z := h1
        _ = ‖f z‖ ^ 2 * MilnorWood2.exists_lattice_matrix_factorization k (π z) := hPullback z hz'
        _ ≤ c * (1 + normSq2 (V.p (π z))) := hc z hz'
        _ ≤ |c| * (1 + normSq2 (V.p (π z))) := by gcongr; exact le_abs_self c
  have hB := additionLawsExistIff.bernstein n X' (V.pull π) ι g 1 basePoint28 r (V.indexWeight * absSum * b) hcov.1 hg hr (fun ξ hξ => by
    refine ⟨hball (hrε hξ), ?_⟩
    have hFiberEq : (V.pull π).stableLead ξ = ⋃ i, π ⁻¹' {σ i ξ} := by
      ext z
      simp only [BranchedDomain.stableLead, BranchedDomain.pull, mem_inter_iff, mem_preimage, mem_iUnion, mem_singleton_iff,
        Function.comp]
      constructor
      · rintro ⟨hz, hpzMem⟩
        obtain ⟨i, -, hi⟩ := (hbij ξ (hrε hξ)).surjOn (show π z ∈ V.stableLead ξ from ⟨hz, hpzMem⟩)
        exact ⟨i, hi.symm⟩
      · rintro ⟨i, hi⟩
        rw [hi]
        exact (hbij ξ (hrε hξ)).mapsTo (mem_univ i)
    have hfin : ∀ i, (π ⁻¹' {σ i ξ}).Finite := fun i => Set.finite_of_encard_eq_coe (hEmbed.2 _ (hmem i ξ hξ))
    rw [hFiberEq, finsum_mem_iUnion (fun i j hij => Disjoint.preimage π (disjoint_singleton.2 fun h =>
      hij ((hbij ξ (hrε hξ)).injOn (mem_univ _) (mem_univ _) h))) hfin, finsum_eq_sum_of_fintype]
    calc ∑ i, ∑ᶠ z ∈ π ⁻¹' {σ i ξ}, MilnorWood2.exists_lattice_matrix_factorization g z ≤ ∑ _i : Fin V.indexWeight, absSum * b := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hy := hmem i ξ hξ
          have hF := pull_fiber_finite hU hcU (U.p (σ i ξ))
          have hKBound := hK (U.p (σ i ξ)) (mem_iUnion.2 ⟨i, mem_image_of_mem _ hξ⟩)
          rw [finsum_mem_eq_finite_toFinset_sum _ hF] at hKBound
          rw [finsum_mem_eq_finite_toFinset_sum _ (hfin i)]
          have hsum : ∑ z ∈ (hfin i).toFinset, MilnorWood2.exists_lattice_matrix_factorization g z =
              (∑ z ∈ (hfin i).toFinset, ‖f z‖ ^ 2) * MilnorWood2.exists_lattice_matrix_factorization k (σ i ξ) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun z hz => ?_
            have hz' : π z = σ i ξ := (hfin i).mem_toFinset.1 hz
            rw [hPullback z (hz' ▸ hy), hz']
          have hle : ∑ z ∈ (hfin i).toFinset, ‖f z‖ ^ 2 ≤ b := by
            refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun _ _ _ => by positivity) hKBound
            have hz' : π z = σ i ξ := (hfin i).mem_toFinset.1 hz
            exact hF.mem_toFinset.2 ⟨show π z ∈ U.Ω from hz' ▸ hVU hy, by show U.p (π z) = U.p (σ i ξ); rw [hz']⟩
          rw [hsum, mul_comm absSum b]
          exact mul_le_mul hle (hBoundSum i ξ hξ) (sum_norm_sq_nonneg5 _) hb
      _ = V.indexWeight * absSum * b := by simp [Finset.sum_const, mul_assoc])
  have hLocalBound := pull_fiber_finite hV hEmbed (V.p x)
  have hx' := hB (V.p x)
  rw [finsum_mem_eq_finite_toFinset_sum _ hLocalBound] at hx'
  have hA' : ∑ z ∈ A, MilnorWood2.exists_lattice_matrix_factorization g z ≤ ∑ z ∈ hLocalBound.toFinset, MilnorWood2.exists_lattice_matrix_factorization g z :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => hLocalBound.mem_toFinset.2
      ⟨show π z ∈ V.Ω from (hA z hz).symm ▸ hx, by simp [BranchedDomain.pull, Function.comp, hA z hz]⟩)
      fun z _ _ => hNormSqNonneg3 z
  have hSumFactor : ∑ z ∈ A, MilnorWood2.exists_lattice_matrix_factorization g z = (∑ z ∈ A, ‖f z‖ ^ 2) * MilnorWood2.exists_lattice_matrix_factorization k x := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun z hz => by rw [hPullback z ((hA z hz).symm ▸ hx), hA z hz]
  have hMb : 0 ≤ (V.indexWeight : ℝ) * absSum * b := by positivity
  calc (∑ z ∈ A, ‖f z‖ ^ 2) * MilnorWood2.exists_lattice_matrix_factorization k x = ∑ z ∈ A, MilnorWood2.exists_lattice_matrix_factorization g z := hSumFactor.symm
    _ ≤ V.indexWeight * absSum * b * max 1 (‖V.p x - basePoint28‖ / r) ^ (2 * 1) := hA'.trans hx'
    _ ≤ V.indexWeight * absSum * b * (C₁ * (1 + normSq2 (V.p x))) := by gcongr; exact max_one_dist_sq_le _ _ hr
    _ = V.indexWeight * absSum * C₁ * b * (1 + normSq2 (V.p x)) := by ring

private def extendedCoordinate (ξ : ComplexVec n) (l : Option (Fin n)) : ℂ := l.elim 1 ξ

private lemma sum_norm_sq_augment (ξ : ComplexVec n) : normSq2 (extendedCoordinate ξ) = 1 + normSq2 ξ := by
  simp [normSq2, extendedCoordinate, Fintype.sum_option]

private lemma sum_norm_sq_tensor_mul {ι κ : Type} [Fintype ι] [Fintype κ] (u : ι → ℂ) (v : κ → ℂ) :
    normSq2 (fun q : ι × κ => u q.1 * v q.2) = normSq2 u * normSq2 v := by
  rw [normSq2, normSq2, normSq2, Fintype.sum_prod_type, Finset.sum_mul_sum]
  simp [mul_pow]

private lemma sum_norm_sq_mul_const {ι : Type} [Fintype ι] (u : ι → ℂ) (c : ℂ) :
    normSq2 (fun i => u i * c) = normSq2 u * ‖c‖ ^ 2 := by
  simp [normSq2, mul_pow, Finset.sum_mul]

theorem fiber_bound_of_box_estimates : FiberBoundFromBoxEstimates := by
  intro additionLawsExistIff n X _ U L hU hL
  obtain ⟨B, B', ⟨levelA, algOrbits, hWAux, hA⟩, ⟨growthFactor, thetaBase, hWeightedCoeff, hB⟩, rfl⟩ := hL
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have hRegSpec2 := additionLawsExistIff.hData27 n X U hU.1
  have hChangeVars := additionLawsExistIff.hAddition3 n X U hU.1
  obtain ⟨k₀, hk₀⟩ : ∃ k, algOrbits k x₀ ≠ 0 := by
    by_contra! h0
    have := (hA x₀ hx₀).1
    simp [MilnorWood2.exists_lattice_matrix_factorization, normSq2, h0] at this
  have hRegularCoord : ∀ l : Option (Fin n), U.IsRegularFunction fun x => extendedCoordinate (U.p x) l := by
    intro l
    refine hRegSpec2.2.2.1 _ _ (hRegSpec2.1 (l.elim 1 MvPolynomial.X)) fun x _ => ?_
    cases l <;> simp [extendedCoordinate]
  set W : Fin levelA × Option (Fin n) → X → ℂ := fun q x => algOrbits q.1 x * extendedCoordinate (U.p x) q.2 with hCast2
  have hRegularW : ∀ q, U.IsRegularFunction (W q) := fun q => (hRegSpec2.2.1 _ _ (hWAux q.1) (hRegularCoord q.2)).2
  have hWFactor : ∀ x, MilnorWood2.exists_lattice_matrix_factorization W x = MilnorWood2.exists_lattice_matrix_factorization algOrbits x * (1 + normSq2 (U.p x)) := fun x => by
    simp only [MilnorWood2.exists_lattice_matrix_factorization, W]
    rw [sum_norm_sq_tensor_mul (fun k => algOrbits k x) (extendedCoordinate (U.p x)), sum_norm_sq_augment]
  have hind : U.Indep (W ∘ fun i => (k₀, some i)) (W (k₀, none)) := by
    intro Q hQ
    obtain ⟨x, hx, hgx, hQx⟩ := exists_point_nonvanishing_poly additionLawsExistIff hU.1 (hWAux k₀).1 hx₀ hk₀ hQ
    refine ⟨x, hx, by simpa [W, extendedCoordinate] using hgx, ?_⟩
    convert hQx using 3
    funext i
    simp [W, extendedCoordinate, hgx]
  obtain ⟨V, J, h, hJProp, hV, hhProperty, hDomain⟩ :=
    additionLawsExistIff.regularity5 n X U (Fin levelA × Option (Fin n)) W (k₀, none) (fun i => (k₀, some i)) hU hRegularW hind
  obtain ⟨hCover, hVNonempty2, ⟨h', hRegularH, hHNonzero, -⟩, hUV, -⟩ := id hV
  have hVU : V.Ω ⊆ U.Ω := by rw [hHNonzero]; exact fun x hx => hx.1
  set k : Fin growthFactor × Option (Fin n) → X → ℂ := fun q x => thetaBase q.1 x * extendedCoordinate (U.p x) q.2 * (h x)⁻¹ with hkDef2
  have hk : ∀ q, V.IsRegularAlong (k q) := fun q => by
    have hRegSpec := additionLawsExistIff.hData27 n X V hCover
    have hinv : V.IsRegularFunction h⁻¹ := hRegSpec.2.2.2.2.1 h (hUV h hhProperty) fun x hx => (hDomain x hx).1
    exact ((hRegSpec.2.1 _ _ (hRegSpec.2.1 _ _ (hUV _ (hWeightedCoeff q.1)) (hUV _ (hRegularCoord q.2))).2 hinv).2).1
  have hFactor6 : ∀ x, MilnorWood2.exists_lattice_matrix_factorization k x = MilnorWood2.exists_lattice_matrix_factorization thetaBase x * (1 + normSq2 (U.p x)) * (‖h x‖ ^ 2)⁻¹ := fun x => by
    simp only [MilnorWood2.exists_lattice_matrix_factorization, k]
    rw [sum_norm_sq_mul_const (fun q : Fin growthFactor × Option (Fin n) => thetaBase q.1 x * extendedCoordinate (U.p x) q.2) (h x)⁻¹,
      sum_norm_sq_tensor_mul (fun j => thetaBase j x) (extendedCoordinate (U.p x)), sum_norm_sq_augment, norm_inv, inv_pow]
  have hExpEq7 : ∀ x ∈ U.Ω, Real.exp ((B - B') x) = MilnorWood2.exists_lattice_matrix_factorization algOrbits x / MilnorWood2.exists_lattice_matrix_factorization thetaBase x := fun x hx => by
    rw [Pi.sub_apply, (hA x hx).2, (hB x hx).2, Real.exp_sub, Real.exp_log (hA x hx).1, Real.exp_log (hB x hx).1]
  obtain ⟨K, C, hK, hKProp, hbound⟩ := exists_local_weighted_fiber_bound additionLawsExistIff hU.1 hCover hVNonempty2 hVU hk
  refine ⟨K, C * max hJProp 0, hK, ?_⟩
  intro X' _ π e b hcov hb f hf hfCond
  obtain ⟨hfhol, -, c, hc⟩ := hf
  have hch := (additionLawsExistIff.change n X U V J hU hV).2.2.2 X' π e hcov
  have hbdd : ∃ c' : ℝ, ∀ z, π z ∈ V.Ω → ‖f z‖ ^ 2 * MilnorWood2.exists_lattice_matrix_factorization k (π z) ≤ c' * (1 + normSq2 (V.p (π z))) := by
    refine ⟨max c 0 * hJProp, fun z hz => ?_⟩
    have hzMem := hVU hz
    obtain ⟨hInDomain4, hFormProp, -⟩ := hDomain (π z) hz
    have hAAt := (hA _ hzMem).1
    have hB0 := (hB _ hzMem).1
    have hP : 0 < 1 + normSq2 (U.p (π z)) := by linarith [sum_norm_sq_nonneg5 (U.p (π z))]
    have hH : 0 < ‖h (π z)‖ ^ 2 := pow_pos (norm_pos_iff.2 hInDomain4) 2
    have hf2 : ‖f z‖ ^ 2 ≤ max c 0 * (MilnorWood2.exists_lattice_matrix_factorization algOrbits (π z) / MilnorWood2.exists_lattice_matrix_factorization thetaBase (π z)) := by
      have := hc z hzMem
      rw [Function.comp_apply, hExpEq7 _ hzMem] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    rw [hFactor6, hWFactor] at *
    calc ‖f z‖ ^ 2 * (MilnorWood2.exists_lattice_matrix_factorization thetaBase (π z) * (1 + normSq2 (U.p (π z))) * (‖h (π z)‖ ^ 2)⁻¹)
        ≤ max c 0 * (MilnorWood2.exists_lattice_matrix_factorization algOrbits (π z) / MilnorWood2.exists_lattice_matrix_factorization thetaBase (π z)) *
          (MilnorWood2.exists_lattice_matrix_factorization thetaBase (π z) * (1 + normSq2 (U.p (π z))) * (‖h (π z)‖ ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_right hf2 (by positivity)
      _ = max c 0 * (MilnorWood2.exists_lattice_matrix_factorization algOrbits (π z) * (1 + normSq2 (U.p (π z)))) / ‖h (π z)‖ ^ 2 := by
          field_simp
      _ ≤ max c 0 * (hJProp * (‖h (π z)‖ ^ 2 * (1 + normSq2 (V.p (π z))))) / ‖h (π z)‖ ^ 2 := by
          gcongr
      _ = max c 0 * hJProp * (1 + normSq2 (V.p (π z))) := by
          field_simp
  have hV' := hbound X' π e b hcov hch.1 hb f (hch.2.1 f hfhol) hbdd hfCond
  have hCover2 := (additionLawsExistIff.cover n X X' U π e hU.1 hcov).1
  have hFamilyClosure : ∀ {r : ℕ} (Y : Fin r → X → ℂ), (∀ i, U.IsRegularFunction (Y i)) →
      ContinuousOn (MilnorWood2.exists_lattice_matrix_factorization Y) U.Ω := fun Y hY => by
    have : ContinuousOn (fun x => ∑ i, ‖Y i x‖ ^ 2) U.Ω :=
      continuousOn_finsetSum _ fun i _ => ((hChangeVars.2.2.2.2.2.1 (Y i) (hY i).1).norm).pow 2
    exact this
  have hDiffContOn : ContinuousOn (B - B') U.Ω :=
    (((hFamilyClosure algOrbits hWAux).log fun x hx => (hA x hx).1.ne').sub ((hFamilyClosure thetaBase hWeightedCoeff).log fun x hx => (hB x hx).1.ne')).congr
      fun x hx => by simp [(hA x hx).2, (hB x hx).2]
  obtain ⟨y, hy⟩ := hVNonempty2
  have hy' : y ∈ {x ∈ U.Ω | h' x ≠ 0} := hHNonzero ▸ hy
  have hSubsetClosure : U.Ω ⊆ closure V.Ω := by
    rw [hHNonzero]; exact (hChangeVars.2.2.2.2.2.2.1 hU.2.isPreconnected h' hRegularH.1 ⟨y, hy'.1, hy'.2⟩).1
  refine fiber_sum_bound_of_dense hcov.1 (F := fun z => ‖f z‖ ^ 2)
    ((((additionLawsExistIff.hAddition3 n X' (U.pull π) hCover2).2.2.2.2.2.1 f hfhol).norm).pow 2)
    (continuousOn_const.mul (hDiffContOn.rexp)) hVU hSubsetClosure fun x hx A hA' => ?_
  have hxU := hVU hx
  obtain ⟨hInDomain4, -, hFormSpec⟩ := hDomain x hx
  have hs := hV' x hx A hA'
  have hAAt := (hA _ hxU).1
  have hB0 := (hB _ hxU).1
  have hP : 0 < 1 + normSq2 (U.p x) := by linarith [sum_norm_sq_nonneg5 (U.p x)]
  have hH : 0 < ‖h x‖ ^ 2 := pow_pos (norm_pos_iff.2 hInDomain4) 2
  rw [hFactor6] at hs
  rw [hWFactor] at hFormSpec
  rw [hExpEq7 x hxU]
  set s := ∑ z ∈ A, ‖f z‖ ^ 2
  have hCbNonneg : 0 ≤ C * b := mul_nonneg hKProp hb
  have h1 : s * MilnorWood2.exists_lattice_matrix_factorization thetaBase x * (1 + normSq2 (U.p x)) ≤ C * b * ((1 + normSq2 (V.p x)) * ‖h x‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_right hs hH.le
    field_simp at this
    nlinarith [this]
  have h2 : s * MilnorWood2.exists_lattice_matrix_factorization thetaBase x * (1 + normSq2 (U.p x)) ≤
      C * max hJProp 0 * b * (MilnorWood2.exists_lattice_matrix_factorization algOrbits x * (1 + normSq2 (U.p x))) := by
    refine h1.trans ?_
    have : (1 + normSq2 (V.p x)) * ‖h x‖ ^ 2 ≤ max hJProp 0 * (MilnorWood2.exists_lattice_matrix_factorization algOrbits x * (1 + normSq2 (U.p x))) := by
      rw [mul_comm]; exact hFormSpec.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    calc C * b * ((1 + normSq2 (V.p x)) * ‖h x‖ ^ 2) ≤ C * b * (max hJProp 0 * (MilnorWood2.exists_lattice_matrix_factorization algOrbits x * (1 + normSq2 (U.p x)))) :=
          mul_le_mul_of_nonneg_left this hCbNonneg
      _ = _ := by ring
  rw [mul_div_assoc', le_div_iff₀ hB0]
  have h3 : s * MilnorWood2.exists_lattice_matrix_factorization thetaBase x * (1 + normSq2 (U.p x)) ≤
      C * max hJProp 0 * b * MilnorWood2.exists_lattice_matrix_factorization algOrbits x * (1 + normSq2 (U.p x)) := h2.trans_eq (by ring)
  exact le_of_mul_le_mul_right h3 hP

end ArithmeticCore.MilnorWood2.Order
