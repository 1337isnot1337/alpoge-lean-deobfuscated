/- Reading edition
Constructs local monodromy towers using clopen classes of compatible edge labelings, group
transport on a covering space and uniqueness of continuous lifts.
-/

import P.GeometricBounds.M.MarkedMonodromyProofDependencies

noncomputable section

open Set Filter Topology

namespace ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding
open ArithmeticCore.MilnorWood2.Order Monodromy RootMonodromy

private lemma isClopen_of_locally_constant_mem {X : Type} [TopologicalSpace X] {s : Set X}
    (h : ∀ x, ∀ᶠ y in 𝓝 x, (y ∈ s ↔ x ∈ s)) : IsClopen s := by
  refine ⟨?_, ?_⟩
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [h x] with y hy
    exact fun hxMem => hx (hy.1 hxMem)
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [h x] with y hy
    exact hy.2 hx

section IsLabelingIsomorphism

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private lemma affine_compatible_one2 (hC : ConjugacyGroupoidLaws) (ε : Fin (d + 2) → Sym2 V) : IsLabelingIsomorphism 1 ε ε :=
  (hC _ _ ε).1

private lemma IsLabelingIsomorphism.inv' (hC : ConjugacyGroupoidLaws) {ε ε' : Fin (d + 2) → Sym2 V} {φ : MulAut (Order.InvolutionGroup (d + 2))}
    (h : IsLabelingIsomorphism φ ε ε') : IsLabelingIsomorphism φ⁻¹ ε' ε :=
  ((hC _ _ ε).2.1 φ ε' h).1

private lemma IsLabelingIsomorphism.trans' (hC : ConjugacyGroupoidLaws) {ε ε' ε'' : Fin (d + 2) → Sym2 V}
    {φ ψ : MulAut (Order.InvolutionGroup (d + 2))} (h : IsLabelingIsomorphism φ ε ε') (h' : IsLabelingIsomorphism ψ ε' ε'') :
    IsLabelingIsomorphism (ψ * φ) ε ε'' :=
  ((hC _ _ ε).2.1 φ ε' h).2.1 ψ ε'' h'

end IsLabelingIsomorphism

variable {k d n : ℕ}

private def compatibleSet (Q : MarkedBranchData k d n) (u : AdmissibleParameters2 k (d + 2) n) : Set (AdmissibleParameters2 k (d + 2) n) := {x | ∃ β, IsLabelingIsomorphism β (Q.ε' x) (Q.ε' u)}

private lemma eventually_transport_compatible (hE : MarkedBranchCompatibility) (Q : MarkedBranchData k d n) (x : AdmissibleParameters2 k (d + 2) n) :
    ∀ᶠ y in 𝓝 x, IsLabelingIsomorphism (Q.R'.K (Q.all x) (Q.all y)) (Q.ε' x) (Q.ε' y) :=
  (hE k d n Q).1 x

private lemma isClopen_compatibleClass (hC : ConjugacyGroupoidLaws) (hE : MarkedBranchCompatibility) (Q : MarkedBranchData k d n) (u : AdmissibleParameters2 k (d + 2) n) :
    IsClopen (compatibleSet Q u) := by
  refine isClopen_of_locally_constant_mem fun x => ?_
  filter_upwards [eventually_transport_compatible hE Q x] with y hy
  simp only [compatibleSet, mem_ofPred_eq]
  constructor
  · rintro ⟨β, hβ⟩
    exact ⟨β * Q.R'.K (Q.all x) (Q.all y), IsLabelingIsomorphism.trans' hC hy hβ⟩
  · rintro ⟨β, hβ⟩
    exact ⟨β * (Q.R'.K (Q.all x) (Q.all y))⁻¹, IsLabelingIsomorphism.trans' hC (IsLabelingIsomorphism.inv' hC hy) hβ⟩

private def classTransport (Q : MarkedBranchData k d n) (u : AdmissibleParameters2 k (d + 2) n) (v : Fin k) (P : MonodromyGroupData (Q.ε' u) v) (x y : AdmissibleParameters2 k (d + 2) n) : P.G :=
  open Classical in
  if x ∈ compatibleSet Q u ∧ y ∈ compatibleSet Q u then P.κ (Q.ε' x) (Q.R'.K (Q.all x) (Q.all y)) (Q.ε' y) else 1

private lemma classTransport_local_laws (hC : ConjugacyGroupoidLaws) (hE : MarkedBranchCompatibility) (Q : MarkedBranchData k d n) (hContAll : Continuous Q.all)
    (u : AdmissibleParameters2 k (d + 2) n) (v : Fin k) (P : MonodromyGroupData (Q.ε' u) v) : HasWeightedTransitions (classTransport Q u v P) := by
  have hClassClopen2 := isClopen_compatibleClass hC hE Q u
  have hK := Q.R'.cocycle
  refine ⟨fun x => ?_, fun x => ?_⟩
  · unfold classTransport
    split_ifs with h
    · rw [hK.1 (Q.all x)]
      exact ((P.additionLawsExistIff (Q.ε' x) h.1).2.1 1 (affine_compatible_one2 hC _)).2 fun _ _ => rfl
    · rfl
  · by_cases hx : x ∈ compatibleSet Q u
    · have hKx : ∀ᶠ x' in 𝓝 x, ∀ᶠ x'' in 𝓝 x',
          Q.R'.K (Q.all x) (Q.all x'') = Q.R'.K (Q.all x') (Q.all x'') * Q.R'.K (Q.all x) (Q.all x') := by
        filter_upwards [(hContAll.tendsto x).eventually (hK.2 (Q.all x))] with x' h'
        exact (hContAll.tendsto x').eventually h'
      filter_upwards [hClassClopen2.isOpen.mem_nhds hx, eventually_transport_compatible hE Q x, hKx] with x' hx' hc1 hk
      filter_upwards [hClassClopen2.isOpen.mem_nhds hx', eventually_transport_compatible hE Q x', hk] with x'' hx'' hNear12 hkBound6
      simp only [classTransport, hx, hx', hx'', and_self, ite_true]
      rw [hkBound6]
      exact ((P.additionLawsExistIff (Q.ε' x) hx).1 _ _ hc1).1 _ _ hNear12
    · have hO := hClassClopen2.isClosed.isOpen_compl
      filter_upwards [hO.mem_nhds hx] with x' hx'
      filter_upwards [hO.mem_nhds hx'] with x'' hx''
      rw [Set.mem_compl_iff] at hx' hx''
      simp only [classTransport, hx, hx', hx'', and_false, ite_false, mul_one]

@[reducible] private def inverseRightAction (B G : Type) [Group G] : MulAction G (B × G) where
  smul g z := (z.1, z.2 * g⁻¹)
  one_smul z := by
    show (z.1, z.2 * (1 : G)⁻¹) = z
    simp
  mul_smul g h z := by
    show (z.1, z.2 * (g * h)⁻¹) = (z.1, z.2 * h⁻¹ * g⁻¹)
    simp [mul_assoc]

private lemma principal_cover_of_transport_nhds {B G : Type} [TopologicalSpace B] [Group G] (K : B → B → G)
    (t : TopologicalSpace (B × G)) (hcov : @IsCoveringMap (B × G) B t _ Prod.fst)
    (hn : ∀ x f, @nhds _ t (x, f) = map (fun x' => (x', K x x' • f)) (𝓝 x)) :
    letI := t; letI := inverseRightAction B G; IsPrincipalCoverOn G (Prod.fst : B × G → B) univ := by
  let _ : TopologicalSpace (B × G) := t
  let _ : MulAction G (B × G) := inverseRightAction B G
  refine ⟨hcov.isCoveringMapOn, fun g => ?_, fun g z => rfl, fun x _ => ⟨(x, 1), rfl⟩, fun z z' _ hz => ?_⟩
  · refine continuous_iff_continuousAt.2 fun z => ?_
    obtain ⟨x, f⟩ := z
    show Tendsto (fun z : B × G => (z.1, z.2 * g⁻¹)) (𝓝 (x, f)) (𝓝 (x, f * g⁻¹))
    rw [hn, hn, tendsto_map'_iff]
    have e : ((fun z : B × G => (z.1, z.2 * g⁻¹)) ∘ fun x' => (x', K x x' • f)) =
        fun x' => (x', K x x' • (f * g⁻¹)) := by
      funext x'
      simp [smul_eq_mul, mul_assoc]
    rw [e]
    exact tendsto_map
  · obtain ⟨x, f⟩ := z
    obtain ⟨x', f'⟩ := z'
    have hx : x' = x := hz
    subst hx
    refine ⟨f'⁻¹ * f, ?_, fun g hg => ?_⟩
    · show (x', f * (f'⁻¹ * f)⁻¹) = (x', f')
      simp
    · have h2 : f * g⁻¹ = f' := congrArg Prod.snd (hg : (x', f * g⁻¹) = (x', f'))
      rw [← h2]
      group

private lemma eventually_snd_eq_transport_mul {B G : Type} [TopologicalSpace B] [Group G] (K : B → B → G)
    (t : TopologicalSpace (B × G)) (hn : ∀ x f, @nhds _ t (x, f) = map (fun x' => (x', K x x' • f)) (𝓝 x))
    (γ : ℝ → B × G) (hγ : @Continuous _ _ _ t γ) (θ : ℝ) :
    ∀ᶠ θ' in 𝓝 θ, (γ θ').2 = K (γ θ).1 (γ θ').1 * (γ θ).2 := by
  have hmem : range (fun x' => (x', K (γ θ).1 x' • (γ θ).2)) ∈ @nhds _ t (γ θ) := by
    have e := hn (γ θ).1 (γ θ).2
    rw [Prod.mk.eta] at e
    rw [e]
    exact mem_map.2 (univ_mem' fun x' => mem_range_self x')
  filter_upwards [(@Continuous.tendsto _ _ _ t γ hγ θ).eventually_mem hmem] with θ' hInt2
  obtain ⟨x', hx'⟩ := hInt2
  rw [← hx']
  simp [smul_eq_mul]

private lemma transport_solution_unique {G : Type} [Group G] (L : ℝ → ℝ → G) (F F' : ℝ → G)
    (hF : ∀ θ, ∀ᶠ θ' in 𝓝 θ, F θ' = L θ θ' * F θ) (hF' : ∀ θ, ∀ᶠ θ' in 𝓝 θ, F' θ' = L θ θ' * F' θ)
    (h0 : F 0 = F' 0) (θ : ℝ) : F θ = F' θ := by
  have hs : IsClopen {θ | F θ = F' θ} := isClopen_of_locally_constant_mem fun θ => by
    filter_upwards [hF θ, hF' θ] with θ' h1 h2
    simp only [h1, h2, mul_left_cancel_iff]
  have h := hs.eq_univ ⟨0, h0⟩
  have hθ : θ ∈ {θ | F θ = F' θ} := by
    rw [h]
    exact mem_univ θ
  exact hθ

private lemma affine_compatible_along_path (hC : ConjugacyGroupoidLaws) (hE : MarkedBranchCompatibility) (Q : MarkedBranchData k d n) (x : ℝ → AdmissibleParameters2 k (d + 2) n)
    (hx : Continuous x) (f : ℝ → MulAut (Order.InvolutionGroup (d + n + 2))) (hf : isLocallyTransported Q.R'.K (Q.all ∘ x) f)
    (hFZero12 : f 0 = 1) (θ : ℝ) : IsLabelingIsomorphism (f θ) (Q.ε' (x 0)) (Q.ε' (x θ)) := by
  have hs : IsClopen {θ | IsLabelingIsomorphism (f θ) (Q.ε' (x 0)) (Q.ε' (x θ))} := isClopen_of_locally_constant_mem fun θ => by
    filter_upwards [hf θ, (hx.tendsto θ).eventually (eventually_transport_compatible hE Q (x θ))] with θ' h1 h2
    show IsLabelingIsomorphism (f θ') _ _ ↔ IsLabelingIsomorphism (f θ) _ _
    simp only [Function.comp_apply] at h1
    rw [h1]
    constructor
    · intro h
      have h3 := IsLabelingIsomorphism.trans' hC h (IsLabelingIsomorphism.inv' hC h2)
      rwa [inv_mul_cancel_left] at h3
    · intro h
      exact IsLabelingIsomorphism.trans' hC h h2
  have h0 : (0 : ℝ) ∈ {θ | IsLabelingIsomorphism (f θ) (Q.ε' (x 0)) (Q.ε' (x θ))} := by
    show IsLabelingIsomorphism (f 0) _ _
    rw [hFZero12]
    exact affine_compatible_one2 hC _
  have h := hs.eq_univ ⟨0, h0⟩
  have hθ : θ ∈ {θ | IsLabelingIsomorphism (f θ) (Q.ε' (x 0)) (Q.ε' (x θ))} := by
    rw [h]
    exact mem_univ θ
  exact hθ

theorem local_monodromy_tower_exists : LocalMonodromyTowerStep := by
  intro hAssembledAndClosing hWordMonodromy hTorusMulJ hE k d n Q u v
  have hP := hAssembledAndClosing.monodromy_package_assembled
  have hClosing := hAssembledAndClosing.hOrderInput2
  have hC := hP.carry
  have hTorusSpec := hTorusMulJ k d n Q
  obtain ⟨P⟩ := hWordMonodromy.cm_main (d + n) (Fin k) (Q.ε' u) v (hTorusSpec.2 u).1 ((hTorusSpec.2 u).2.1 v).2
  have hClassClopen : IsClopen (compatibleSet Q u) := isClopen_compatibleClass hC hE Q u
  obtain ⟨t, hcov, hn⟩ := hClosing (AdmissibleParameters2 k (d + 2) n) P.G P.G (classTransport Q u v P)
    (classTransport_local_laws hC hE Q hTorusSpec.1 u v P)
  refine ⟨{
      G := P.G
      Z := AdmissibleParameters2 k (d + 2) n × P.G
      top := t
      act := inverseRightAction _ _
      π := Prod.fst
      principal := principal_cover_of_transport_nhds _ t hcov hn
      N := P.N
      residual := P.residual
      anti := P.anti
      free := P.free
      T := P.T
      basePoint30 := P.act
      t₀ := P.pt (Q.ε' u) 1
      c := P.c
      orderLaws := P.orderLaws
      compose2 := P.compose2 }, compatibleSet Q u, ⟨1, affine_compatible_one2 hC _⟩, hClassClopen, ?_⟩
  intro x φ g hx hx0 hφ hg
  obtain ⟨f, hf, hFZero12, hf2⟩ := hφ
  obtain ⟨γ, hGammaCont, hGammaZero, hGammaLift⟩ := hg
  have hxInClass : ∀ θ, x θ ∈ compatibleSet Q u := by
    have h := (hClassClopen.preimage hx).eq_univ ⟨0, hx0⟩
    intro θ
    have : θ ∈ x ⁻¹' compatibleSet Q u := h ▸ mem_univ θ
    exact this
  have hPathSpec := affine_compatible_along_path hC hE Q x hx f hf hFZero12
  have hAdditionLawsIff := P.additionLawsExistIff (Q.ε' (x 0)) hx0
  set E : ℝ → P.G := fun θ => P.κ (Q.ε' (x 0)) (f θ) (Q.ε' (x θ)) with hEEq2
  have hELocal : ∀ θ, ∀ᶠ θ' in 𝓝 θ, E θ' = classTransport Q u v P (x θ) (x θ') * E θ := by
    intro θ
    filter_upwards [hf θ, (hx.tendsto θ).eventually (eventually_transport_compatible hE Q (x θ))] with θ' h1 h2
    simp only [E, classTransport, hxInClass θ, hxInClass θ', and_self, ite_true]
    rw [h1]
    exact (hAdditionLawsIff.1 (f θ) (Q.ε' (x θ)) (hPathSpec θ)).1 _ _ h2
  have hGammaLocal : ∀ θ, ∀ᶠ θ' in 𝓝 θ, (γ θ').2 = classTransport Q u v P (x θ) (x θ') * (γ θ).2 := by
    intro θ
    filter_upwards [eventually_snd_eq_transport_mul _ t hn γ hGammaCont θ] with θ' h
    have e1 : (γ θ).1 = x θ := hGammaZero θ
    have e2 : (γ θ').1 = x θ' := hGammaZero θ'
    rwa [e1, e2] at h
  have hEZero : E 0 = 1 := by
    simp only [E, hFZero12]
    exact (hAdditionLawsIff.2.1 1 (affine_compatible_one2 hC _)).2 fun _ _ => rfl
  have hFE : ∀ θ, (γ θ).2 = E θ * (γ 0).2 := fun θ =>
    transport_solution_unique (fun a b => classTransport Q u v P (x a) (x b)) (fun θ => (γ θ).2) (fun θ => E θ * (γ 0).2) hGammaLocal
      (fun θ => (hELocal θ).mono fun θ' h => by rw [h, mul_assoc]) (by simp [hEZero]) θ
  have h2 : γ (2 * Real.pi) = ((γ 0).1, (γ 0).2 * g⁻¹) := hGammaLift
  have hx2 : x (2 * Real.pi) = x 0 := by
    rw [← hGammaZero (2 * Real.pi), ← hGammaZero 0]
    show (γ (2 * Real.pi)).1 = (γ 0).1
    rw [h2]
  have hφc : IsLabelingIsomorphism φ (Q.ε' (x 0)) (Q.ε' (x 0)) := by
    have := hPathSpec (2 * Real.pi)
    rwa [hf2, hx2] at this
  have hg' : g = (γ 0).2⁻¹ * (P.κ (Q.ε' (x 0)) φ (Q.ε' (x 0)))⁻¹ * (γ 0).2 := by
    have h := hFE (2 * Real.pi)
    rw [h2] at h
    simp only [E, hf2, hx2] at h
    rw [mul_inv_eq_iff_eq_mul] at h
    calc g = (P.κ (Q.ε' (x 0)) φ (Q.ε' (x 0)) * (γ 0).2)⁻¹ * (P.κ (Q.ε' (x 0)) φ (Q.ε' (x 0)) * (γ 0).2 * g) := by
          group
      _ = _ := by rw [← h]; group
  refine ⟨?_, ?_⟩
  · rw [← (hAdditionLawsIff.2.1 φ hφc), hg']
    constructor
    · intro h
      have := congrArg (fun y => (γ 0).2 * y * (γ 0).2⁻¹) h
      simpa [mul_assoc] using this
    · intro h
      simp [h]
  · intro w n hw hφw
    refine ⟨(γ 0).2⁻¹ • P.pt (Q.ε' (x 0)) (φ w), fun s => ?_⟩
    have h1 := (hAdditionLawsIff.1 φ (Q.ε' (x 0)) hφc).2 w hw
    have h3 := hAdditionLawsIff.2.2 w hw n ((γ 0).2 • s)
    rw [Fintype.card_fin, ← hφw, ← h1] at h3
    have key : ∀ y, P.c s ((γ 0).2⁻¹ • y) = P.c ((γ 0).2 • s) y := fun y => by
      rw [← P.compose2 (γ 0).2⁻¹ ((γ 0).2 • s) y, inv_smul_smul]
    show P.c s (g • _) = P.c s _ - n
    rw [← h1, key, h3, hg']
    simp only [mul_smul, smul_inv_smul, inv_smul_smul, key]
    ring
end ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding
