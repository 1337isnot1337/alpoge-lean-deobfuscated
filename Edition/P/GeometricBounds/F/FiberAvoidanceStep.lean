/- Reading edition
Establishes connectedness, fiber cardinality, and zero-measure image results for covering
spaces and combines them to prove the fiber avoidance step.
-/

import P.GeometricBounds.T.TowerVolumeArgumentCore

noncomputable section

open MeasureTheory Set Filter Topology

namespace ArithmeticCore.MilnorWood2.Core
open Hyperbolic2 (ComplexVec)

private theorem finite_zero_set_of_univariate_ne_zero {Δ : MvPolynomial (Fin 1) ℂ} (hΔ : Δ ≠ 0) :
    {s : ComplexVec 1 | MvPolynomial.eval s Δ = 0}.Finite := by
  have key : ∀ (Q : MvPolynomial (Fin 1) ℂ) (s : ComplexVec 1),
      MvPolynomial.eval s Q = (MvPolynomial.aeval (fun _ => Polynomial.X) Q).eval (s 0) := by
    intro Q s
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, Fin.fin_one_eq_zero i]
  set P : Polynomial ℂ := MvPolynomial.aeval (fun _ => Polynomial.X) Δ
  have hP : P ≠ 0 := by
    intro h0
    apply hΔ
    apply MvPolynomial.funext
    intro s
    simp [key, P, h0]
  refine ((P.roots.toFinset.finite_toSet).image fun t : ℂ => fun _ : Fin 1 => t).subset ?_
  intro s hs
  refine ⟨s 0, ?_, ?_⟩
  · rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot, ← key]
    exact hs
  · funext i
    rw [Fin.fin_one_eq_zero i]

private theorem isConnected_nonvanishing_one {Δ : MvPolynomial (Fin 1) ℂ} (hΔ : Δ ≠ 0) :
    IsConnected {s : ComplexVec 1 | MvPolynomial.eval s Δ ≠ 0} := by
  have hrank : 1 < Module.rank ℝ (ComplexVec 1) := by
    rw [← Module.finrank_eq_rank]
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
  exact (finite_zero_set_of_univariate_ne_zero hΔ).countable.isConnected_compl_of_one_lt_rank hrank

private theorem infinite_nonvanishing_one {Δ : MvPolynomial (Fin 1) ℂ} (hΔ : Δ ≠ 0) :
    {s : ComplexVec 1 | MvPolynomial.eval s Δ ≠ 0}.Infinite := by
  have : Infinite (ComplexVec 1) :=
    Infinite.of_injective (fun t : ℂ => fun _ : Fin 1 => t) fun a b h => congrFun h 0
  exact (finite_zero_set_of_univariate_ne_zero hΔ).infinite_compl

private theorem subset_image_of_isCoveringMapOn {T B : Type} [TopologicalSpace T] [TopologicalSpace B] {Ω : Set T}
    {p : T → B} {O : Set B} (hc : IsCoveringMapOn (Ω.domRestrict p) O) (hmaps : ∀ x ∈ Ω, p x ∈ O)
    (hO : IsPreconnected O) (hNonzero : Ω.Nonempty) : O ⊆ p '' Ω := by
  set f := Ω.domRestrict p
  have hrange : range f = p '' Ω := by
    ext y
    constructor
    · rintro ⟨e, rfl⟩
      exact ⟨e.1, e.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hcover : ∀ x ∈ O, x ∈ interior (range f) ∨ x ∈ interior (range f)ᶜ := by
    intro x hx
    obtain ⟨-, W, hxW, hW, -, H, hH⟩ := hc x hx
    by_cases hx' : x ∈ range f
    · obtain ⟨e₀, he₀⟩ := hx'
      refine Or.inl (mem_interior.2 ⟨W, fun y hy => ?_, hW, hxW⟩)
      refine ⟨(H.symm (⟨y, hy⟩, ⟨e₀, he₀⟩)).1, ?_⟩
      rw [← hH, H.apply_symm_apply]
    · refine Or.inr (mem_interior.2 ⟨W, ?_, hW, hxW⟩)
      rintro y hy ⟨e, rfl⟩
      exact hx' ⟨(H ⟨e, hy⟩).2.1, (H ⟨e, hy⟩).2.2⟩
  rw [← hrange]
  by_contra hsub
  obtain ⟨x₁, hx1Mem, hx₁⟩ := not_subset.1 hsub
  obtain ⟨ω, hω⟩ := hNonzero
  have hRange : p ω ∈ range f := ⟨⟨ω, hω⟩, rfl⟩
  have hu : (O ∩ interior (range f)).Nonempty := by
    refine ⟨p ω, hmaps ω hω, ?_⟩
    rcases hcover (p ω) (hmaps ω hω) with h | h
    · exact h
    · exact absurd hRange (interior_subset h)
  have hCompl : (O ∩ interior (range f)ᶜ).Nonempty := by
    refine ⟨x₁, hx1Mem, ?_⟩
    rcases hcover x₁ hx1Mem with h | h
    · exact absurd (interior_subset h) hx₁
    · exact h
  obtain ⟨y, -, hyMem, hyv⟩ := hO _ _ isOpen_interior isOpen_interior (fun x hx => hcover x hx) hu hCompl
  exact interior_subset hyv (interior_subset hyMem)

private theorem exists_fiber_same_connectedComponent (hS : BranchedDomainBasicProperties) {T : Type} [TopologicalSpace T] {n : ℕ}
    (V : BranchedDomain T n) (hV : V.IsFiniteCover) (hO : IsPreconnected {ξ | MvPolynomial.eval ξ V.Δ ≠ 0}) {s₀ : ComplexVec n}
    (hs₀ : MvPolynomial.eval s₀ V.Δ ≠ 0) {z : T} (hz : z ∈ V.Ω) :
    ∃ w ∈ V.stableLead s₀, connectedComponentIn V.Ω z = connectedComponentIn V.Ω w := by
  obtain ⟨-, -, -, -, -, -, -, hcomp⟩ := hS n T V hV
  have hK := hcomp z hz
  obtain ⟨w, hw, hwSpec⟩ :=
    subset_image_of_isCoveringMapOn hK.1.2.2.1 hK.1.2.1 hO hK.2.nonempty (show s₀ ∈ _ from hs₀)
  exact ⟨w, ⟨connectedComponentIn_subset _ _ hw, hwSpec⟩, connectedComponentIn_eq hw⟩

private theorem fiber_encard_eq_degree (hS : BranchedDomainBasicProperties) {T : Type} [TopologicalSpace T] {n : ℕ}
    (V : BranchedDomain T n) (hV : V.IsFiniteCover) {t : ComplexVec n} (ht : MvPolynomial.eval t V.Δ ≠ 0) :
    (V.Ω.domRestrict V.p ⁻¹' {t}).encard = V.indexWeight := by
  obtain ⟨-, hStableLead, -⟩ := hS n T V hV
  have himage : Subtype.val '' (V.Ω.domRestrict V.p ⁻¹' {t}) = V.stableLead t := by
    ext x
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨e.2, he⟩
    · rintro ⟨hx, hpx⟩
      exact ⟨⟨x, hx⟩, hpx, rfl⟩
  rw [← Subtype.val_injective.encard_image, himage, ← (hV.2.2.2 t).cast_ncard_eq, hStableLead t ht]

private theorem fiber_ncard_le_degree (hS : BranchedDomainBasicProperties) {T : Type} [TopologicalSpace T] {n : ℕ} (V : BranchedDomain T n)
    (hV : V.IsFiniteCover) (ξ : ComplexVec n) : (V.stableLead ξ).ncard ≤ V.indexWeight := by
  by_cases hξ : MvPolynomial.eval ξ V.Δ = 0
  · have hempty : V.stableLead ξ = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => hV.2.1 x hx.1 ?_
      rw [show V.p x = ξ from hx.2]
      exact hξ
    rw [hempty, ncard_empty]
    exact Nat.zero_le _
  · exact ((hS n T V hV).2.1 ξ hξ).le

private theorem holomorphic_of_subset {T : Type} [TopologicalSpace T] {n : ℕ} {V : BranchedDomain T n} {Ω' : Set T}
    (hSubset62 : Ω' ⊆ V.Ω) {f : T → ℂ} (hf : V.IsRegularAlong f) : (⟨Ω', V.p, V.Δ⟩ : BranchedDomain T n).IsRegularAlong f :=
  fun O σ h => hf O σ ⟨h.1, h.2.1, fun ξ hξ => ⟨hSubset62 (h.2.2 ξ hξ).1, (h.2.2 ξ hξ).2⟩⟩

private theorem polyGrowth_of_subset {T : Type} [TopologicalSpace T] {n : ℕ} {V : BranchedDomain T n} {Ω' : Set T}
    (hSubset62 : Ω' ⊆ V.Ω) {f : T → ℂ} (hf : V.IsRegularFunction f) : (⟨Ω', V.p, V.Δ⟩ : BranchedDomain T n).IsRegularFunction f := by
  obtain ⟨hDomain, a, C, hC⟩ := hf
  exact ⟨holomorphic_of_subset hSubset62 hDomain, a, C, fun x hx => hC x (hSubset62 hx)⟩

private theorem pullback_degree_le_mul {Y X L : Type} {n N r : ℕ} (C : BranchedDomain Y 1) (U : BranchedDomain X n) (pj : L → X)
    (γ : Y → ComplexVec n) (g : Fin r → L → ℂ) (hFinite54 : ∀ ξ, (C.stableLead ξ).Finite) (hDegreeAux5 : ∀ ξ, (C.stableLead ξ).ncard ≤ C.indexWeight)
    (hUFinite : ∀ ξ, ((U.pull pj).stableLead ξ).Finite)
    (hN : ∀ ξ, {z ∈ (U.pull pj).stableLead ξ | ∀ i, g i z = 0}.ncard ≤ N)
    (K : BranchedDomain {w : {z : Y × U.Ω // γ z.1 = U.Ω.domRestrict U.p z.2} × L // w.1.1.2.1 = pj w.2} 1)
    (hProjEq11 : ∀ w, K.p w = C.p w.1.1.1.1) (hFiber11 : ∀ w ∈ K.Ω, w.1.1.1.1 ∈ C.Ω ∧ ∀ i, g i w.1.2 = 0) :
    K.indexWeight ≤ N * C.indexWeight := by
  classical
  show ⨆ ξ, (K.stableLead ξ).ncard ≤ N * C.indexWeight
  refine ciSup_le' fun ξ => ?_
  have hFinite : ∀ η, {z ∈ (U.pull pj).stableLead η | ∀ i, g i z = 0}.Finite := fun η =>
    (hUFinite η).subset fun z hz => hz.1
  let S : Finset (Y × L) := (hFinite54 ξ).toFinset.biUnion fun y => ({y} : Finset Y) ×ˢ (hFinite (γ y)).toFinset
  have hS : S.card ≤ N * C.indexWeight := by
    calc S.card ≤ ∑ y ∈ (hFinite54 ξ).toFinset, (({y} : Finset Y) ×ˢ (hFinite (γ y)).toFinset).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ (hFinite54 ξ).toFinset, N := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [Finset.card_product, Finset.card_singleton, one_mul, ← Set.ncard_eq_toFinset_card _ (hFinite (γ y))]
          exact hN (γ y)
      _ = (hFinite54 ξ).toFinset.card * N := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ N * C.indexWeight := by
          rw [mul_comm]
          refine Nat.mul_le_mul_left N ?_
          rw [← Set.ncard_eq_toFinset_card _ (hFinite54 ξ)]
          exact hDegreeAux5 ξ
  refine le_trans ?_ hS
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun w => (w.1.1.1.1, w.1.2)) ?_ ?_ (Finset.finite_toSet S)
  · intro w hw
    obtain ⟨hwMem, hwp⟩ := hw
    obtain ⟨hy, hg⟩ := hFiber11 w hwMem
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨w.1.1.1.1, (Set.Finite.mem_toFinset _).2 ⟨hy, ?_⟩, ?_⟩
    · show C.p w.1.1.1.1 ∈ ({ξ} : Set (ComplexVec 1))
      rw [← hProjEq11]
      exact hwp
    · rw [Finset.mem_product, Finset.mem_singleton, Set.Finite.mem_toFinset]
      refine ⟨rfl, ⟨?_, ?_⟩, hg⟩
      · show pj w.1.2 ∈ U.Ω
        rw [← w.2]
        exact w.1.1.1.2.2
      · show U.p (pj w.1.2) ∈ ({γ w.1.1.1.1} : Set (ComplexVec n))
        rw [← w.2, Set.mem_singleton_iff]
        exact w.1.1.2.symm
  · rintro ⟨⟨⟨⟨y, x⟩, hx⟩, l⟩, hw⟩ - ⟨⟨⟨⟨y', x'⟩, hx'⟩, l'⟩, hw'⟩ - h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hxx : x = x' := Subtype.ext (hw.trans hw'.symm)
    subst hxx
    rfl

private theorem volume_image_common_zeros_eq_zero (hS : BranchedDomainBasicProperties) {T : Type} [TopologicalSpace T] {n r : ℕ}
    (V : BranchedDomain T n) (hV : V.IsFiniteCover) (hO : IsPreconnected {ξ | MvPolynomial.eval ξ V.Δ ≠ 0})
    (hs : ∃ s₀, MvPolynomial.eval s₀ V.Δ ≠ 0) (G : Fin r → T → ℂ) (hG : ∀ i, V.IsRegularAlong (G i))
    (hNonzero : ∀ w ∈ V.Ω, ∃ i, ∃ x ∈ connectedComponentIn V.Ω w, G i x ≠ 0) :
    volume (V.p '' {x ∈ V.Ω | ∀ i, G i x = 0}) = 0 := by
  obtain ⟨s₀, hs₀⟩ := hs
  choose i y hy hyEq3 using hNonzero
  have : Countable (V.stableLead s₀) := (hV.2.2.2 s₀).countable.to_subtype
  have hNullImage : ∀ w : V.stableLead s₀,
      volume (V.p '' {x ∈ connectedComponentIn V.Ω w | G (i w w.2.1) x = 0}) = 0 := by
    rintro ⟨w, hw⟩
    have hPropagate : BranchedDomain.IsConnectedFiniteCover (⟨connectedComponentIn V.Ω w, V.p, V.Δ⟩ : BranchedDomain T n) :=
      (hS n T V hV).2.2.2.2.2.2.2 w hw.1
    exact ((hS n T _ hPropagate.1).2.2.2.2.2.2.1 isPreconnected_connectedComponentIn (G (i w hw.1))
      (holomorphic_of_subset (connectedComponentIn_subset _ _) (hG _)) ⟨y w hw.1, hy w hw.1, hyEq3 w hw.1⟩).2
  have hsub : V.p '' {x ∈ V.Ω | ∀ i, G i x = 0} ⊆
      ⋃ w : V.stableLead s₀, V.p '' {x ∈ connectedComponentIn V.Ω w | G (i w w.2.1) x = 0} := by
    rintro _ ⟨x, ⟨hx, hxFiber⟩, rfl⟩
    obtain ⟨w, hw, hxw⟩ := exists_fiber_same_connectedComponent hS V hV hO hs₀ hx
    refine mem_iUnion.2 ⟨⟨w, hw⟩, x, ⟨?_, hxFiber _⟩, rfl⟩
    rw [← hxw]
    exact mem_connectedComponentIn hx
  exact measure_mono_null hsub (measure_iUnion_null hNullImage)

theorem fiber_avoidance_step : FiberAvoidanceStep := by
  intro hL rescaledSupportFiber hCSpec hDensity hFiniteFibre hCoverInput n N X _ A U I hU hNLe supportFiberLimit
  obtain ⟨Y, _, C, γ, i₀, hStd, hGamma, hMeas, hγ⟩ := hDensity n I U.Δ supportFiberLimit
  have hC : C.IsFiniteCover := hStd.1
  have hbase : IsConnected {s : ComplexVec 1 | MvPolynomial.eval s C.Δ ≠ 0} := isConnected_nonvanishing_one hC.1
  obtain ⟨s₀, hs₀⟩ := hbase.nonempty
  have hπ₁ : C.IsCoveringOfDegree (fiberProductFst γ (U.Ω.domRestrict U.p)) U.indexWeight :=
    (hFiniteFibre 1 U.indexWeight Y U.Ω (ComplexVec n) C γ (U.Ω.domRestrict U.p) {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} hGamma
      (fun y _ => (hγ y).2.1) hU.2.2.1).2 fun t ht => fiber_encard_eq_degree hL.hAddition3 U hU ht
  have hFirstCover2 := hL.cover 1 Y _ C _ _ hC hπ₁
  set C₁ := C.pull (fiberProductFst γ (U.Ω.domRestrict U.p)) with hFirstConstantDef
  have hC₁ : C₁.IsFiniteCover := hFirstCover2.1
  let ι₁ : {z : Y × U.Ω // γ z.1 = U.Ω.domRestrict U.p z.2} → X := fun z => z.1.2.1
  have hι₁ : Continuous ι₁ := continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have hPullbackEq : ∀ z, U.p (ι₁ z) = γ z.1.1 := fun z => z.2.symm
  have hRegular : ∀ l, C₁.IsRegularFunction fun z => U.p (ι₁ z) l := fun l => by
    have := hFirstCover2.2.2.2.1 _ (hMeas l)
    convert this using 2 with z
    exact congrFun (hPullbackEq z) l
  have hEventually : ∀ᶠ j in atTop, ∀ w₁ ∈ C₁.stableLead s₀,
      ∀ z ∈ ((C₁.comp w₁).pull (fiberProductFst ι₁ (A.proj j))).Ω,
        N * C.indexWeight < (((C₁.comp w₁).pull (fiberProductFst ι₁ (A.proj j))).comp z).indexWeight := by
    refine (Filter.eventually_all_finite (hC₁.2.2.2 s₀)).2 fun w₁ hw₁ => ?_
    have hK : (C₁.comp w₁).IsConnectedFiniteCover := (hL.hAddition3 1 _ C₁ hC₁).2.2.2.2.2.2.2 w₁ hw₁.1
    refine hCoverInput n (N * C.indexWeight) X _ A U (C₁.comp w₁) ι₁ hNLe hK hι₁ (fun z _ => z.1.2.2)
      (fun l => polyGrowth_of_subset (connectedComponentIn_subset _ _) (hRegular l)) ?_
    rintro ⟨ξ, hξ⟩
    have hsurj := subset_image_of_isCoveringMapOn hK.1.2.2.1 hK.1.2.1 hbase.isPreconnected hK.2.nonempty
    obtain ⟨a, ha, b, hb, hab⟩ := (infinite_nonvanishing_one hC.1).nontrivial
    obtain ⟨za, hza, rfl⟩ := hsurj ha
    obtain ⟨zb, hzb, rfl⟩ := hsurj hb
    apply hab
    funext k
    fin_cases k
    have e₁ := (hγ za.1.1).1
    have e₂ := (hγ zb.1.1).1
    rw [← hPullbackEq, hξ za hza] at e₁
    rw [← hPullbackEq, hξ zb hzb] at e₂
    exact e₁.symm.trans e₂
  filter_upwards [hEventually] with j hj
  intro r g hg hN
  by_contra hcon
  push Not at hcon
  have hFiber := (rescaledSupportFiber X A j).2.1 n U
  have hπ₂ : C₁.IsCoveringOfDegree (fiberProductFst ι₁ (A.proj j)) (A.N j).index :=
    (hFiniteFibre 1 _ _ (A.recursiveStep j) X C₁ ι₁ (A.proj j) U.Ω hι₁ (fun z _ => z.1.2.2) hFiber.1).2 hFiber.2
  have hSecondCover2 := hL.cover 1 _ _ C₁ _ _ hC₁ hπ₂
  set C₂ := C₁.pull (fiberProductFst ι₁ (A.proj j)) with hSecondConstantDef
  have hC₂ : C₂.IsFiniteCover := hSecondCover2.1
  have hCover : (U.pull (A.proj j)).IsFiniteCover := (hL.cover n X _ U _ _ hU hFiber).1
  let G : Fin r → {w : {z : Y × U.Ω // γ z.1 = U.Ω.domRestrict U.p z.2} × A.recursiveStep j // ι₁ w.1 = A.proj j w.2} → ℂ :=
    fun i w => g i w.1.2
  have hGRegular : ∀ i, C₂.IsRegularFunction (G i) := by
    intro i
    have hCSpecOne := (hCSpec n (A.recursiveStep j) (U.pull (A.proj j)) hCover).2 1 _ C₂ (fun w => w.1.2) hC₂
      (continuous_snd.comp continuous_subtype_val).continuousOn
      (fun w _ => by
        show A.proj j w.1.2 ∈ U.Ω
        rw [← w.2]
        exact w.1.1.1.2.2)
      (fun l => by
        have := hSecondCover2.2.2.2.1 _ (hRegular l)
        convert this using 2 with w
        show U.p (A.proj j w.1.2) l = U.p (ι₁ w.1.1) l
        rw [w.2])
    exact hCSpecOne.2.1 (g i) (hg i)
  by_cases imported_bound_spec : ∃ w ∈ C₂.Ω, ∀ i, ∀ x ∈ connectedComponentIn C₂.Ω w, G i x = 0
  · obtain ⟨w, hw, hw0⟩ := imported_bound_spec
    obtain ⟨w₁, hw₁, hcomp⟩ :=
      exists_fiber_same_connectedComponent hL.hAddition3 C₁ hC₁ hbase.isPreconnected hs₀ hw
    have hwK : w ∈ ((C₁.comp w₁).pull (fiberProductFst ι₁ (A.proj j))).Ω := by
      show fiberProductFst ι₁ (A.proj j) w ∈ connectedComponentIn C₁.Ω w₁
      rw [← hcomp]
      exact mem_connectedComponentIn hw
    have hlt := hj w₁ hw₁ w hwK
    refine absurd (pullback_degree_le_mul C U (A.proj j) γ g hC.2.2.2 (fiber_ncard_le_degree hL.hAddition3 C hC)
      hCover.2.2.2 hN _ (fun _ => rfl) fun x hx => ?_) (not_le.2 hlt)
    have hx' : x ∈ connectedComponentIn C₂.Ω w :=
      connectedComponentIn_mono _ (preimage_mono (connectedComponentIn_subset _ _)) hx
    exact ⟨connectedComponentIn_subset C₂.Ω w hx', fun i => hw0 i x hx'⟩
  · push Not at imported_bound_spec
    have hNullImage := volume_image_common_zeros_eq_zero hL.hAddition3 C₂ hC₂ hbase.isPreconnected ⟨s₀, hs₀⟩ G
      (fun i => (hGRegular i).1) imported_bound_spec
    have hsub : {s : ComplexVec 1 | MvPolynomial.eval s C.Δ ≠ 0} ⊆ C₂.p '' {x ∈ C₂.Ω | ∀ i, G i x = 0} := by
      intro s hs
      obtain ⟨y, hy, rfl⟩ :=
        subset_image_of_isCoveringMapOn hC.2.2.1 hC.2.1 hbase.isPreconnected hStd.2.nonempty hs
      obtain ⟨z, hz, hzEq⟩ := hcon (γ y) (hγ y).2.1 (hγ y).2.2
      have hzMem : A.proj j z ∈ U.Ω := hz.1
      have hGammaEq : γ y = U.Ω.domRestrict U.p ⟨A.proj j z, hzMem⟩ := (hz.2 : U.p (A.proj j z) = γ y).symm
      exact ⟨⟨(⟨(y, ⟨A.proj j z, hzMem⟩), hGammaEq⟩, z), rfl⟩, ⟨hy, hzEq⟩, rfl⟩
    have hpos : 0 < volume {s : ComplexVec 1 | MvPolynomial.eval s C.Δ ≠ 0} :=
      (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const).measure_pos volume hbase.nonempty
    exact absurd (measure_mono_null hsub hNullImage) hpos.ne'

end ArithmeticCore.MilnorWood2.Core
