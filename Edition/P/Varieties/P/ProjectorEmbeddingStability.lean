/- Reading edition
Develops sesquilinear and continuity properties of the Hermitian Gram pairing and rank-one
projectors, then proves projector images stay in open sets and that local family
trivializations exist.
-/

import P.Varieties.P.ProjectiveVarietyDeformationFramework
set_option autoImplicit false
noncomputable section
open MvPolynomial Filter Topology Set
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel
namespace ProjectiveVarieties2.OperatorModel.FamilyProjectorStability
theorem eval_smul_of_isHomogeneous30 {N d : ℕ} {P : MvPolynomial (Fin N) ℂ} (h : P.IsHomogeneous d) (c : ℂ) (x : Fin N → ℂ) :
    eval (c • x) P = c ^ d * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α m => ?_
  have e : ∑ i, α i = d := by
    rw [← Finsupp.degree_eq_sum]
    exact by_contra fun n => mem_support_iff.1 m (h.coeff_eq_zero n)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

theorem continuousAt_eval_family {B : Type} [TopologicalSpace B] {N d : ℕ} {G : B → MvPolynomial (Fin N) ℂ} {s : B}
    (h : ∀ᶠ t in 𝓝 s, (G t).IsHomogeneous d) (c : ∀ α, ContinuousAt (fun t => (G t).coeff α) s) (x : Fin N → ℂ) :
    ContinuousAt (fun q : B × (Fin N → ℂ) => eval q.2 (G q.1)) (s, x) := by
  have : ContinuousAt (fun q : B × (Fin N → ℂ) => ∑ α ∈ (Finsupp.finite_of_degree_le (σ := Fin N) d).toFinset,
      (G q.1).coeff α * ∏ i, q.2 i ^ α i) (s, x) := tendsto_finsetSum _ fun α _ =>
    ((c α).comp_of_eq continuousAt_fst rfl).mul (Continuous.continuousAt (f := fun q : B × (Fin N → ℂ) => ∏ i, q.2 i ^ α i)
      (by fun_prop))
  refine this.congr ((continuousAt_fst.eventually (p := fun t => (G t).IsHomogeneous d) h).mono fun q k => ?_)
  refine ((eval_eq' _ _).trans (Finset.sum_subset (fun α m => ?_) fun α _ m => ?_)).symm
  · exact (Finite.mem_toFinset _).2 (le_of_eq (by_contra fun n => mem_support_iff.1 m (k.coeff_eq_zero n)))
  · rw [notMem_support_iff.1 m, zero_mul]

variable {n N k d : ℕ} {J : Type} {x x' z : E N}

theorem gram_self_ne_zero4 (h : x ≠ 0) : pairing2 x x ≠ 0 := fun e => h (dotProduct_star_self_eq_zero.1 e)
theorem gram_smul_left2 (c : ℂ) (x y : E N) : pairing2 (c • x) y = star c * pairing2 x y := by rw [pairing2, star_smul, smul_dotProduct]; rfl
theorem gram_smul_right2 (c : ℂ) (x y : E N) : pairing2 x (c • y) = c * pairing2 x y := by rw [pairing2, dotProduct_smul]; rfl
theorem gram_add_left2 (x x' y : E N) : pairing2 (x + x') y = pairing2 x y + pairing2 x' y := by rw [pairing2, star_add, add_dotProduct]; rfl
theorem gram_add_right (x y y' : E N) : pairing2 x (y + y') = pairing2 x y + pairing2 x y' := by rw [pairing2, dotProduct_add]; rfl
theorem projector_mulVec (x z : E N) : projectorMatrix x *ᵥ z = (pairing2 x z / pairing2 x x) • x := by
  ext i
  show ∑ j, x i * star (x j) / pairing2 x x * z j = (∑ j, star (x j) * z j) / pairing2 x x * x i
  rw [Finset.sum_div, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring
theorem eq_smul_ne_zero_of_projector_eq (h : x' ≠ 0) (e : projectorMatrix x' = projectorMatrix x) : ∃ c : ℂ, c ≠ 0 ∧ x' = c • x := by
  have := projector_mulVec x' x'
  rw [div_self (gram_self_ne_zero4 h), one_smul, e, projector_mulVec] at this
  exact ⟨_, fun c => h (by rw [← this, c, zero_smul]), this.symm⟩
theorem projector_smul (h : x ≠ 0) {c : ℂ} (hc : c ≠ 0) : projectorMatrix (c • x) = projectorMatrix x := by
  ext i j
  have := gram_self_ne_zero4 h
  have : star c ≠ 0 := star_ne_zero.2 hc
  show c * x i * star (c * x j) / pairing2 (c • x) (c • x) = x i * star (x j) / pairing2 x x
  rw [gram_smul_left2, gram_smul_right2, star_mul']
  field_simp
theorem continuousAt_gram {T : Type} [TopologicalSpace T] {a b : T → E N} {q : T} (ha : ContinuousAt a q) (hb : ContinuousAt b q) :
    ContinuousAt (fun q => pairing2 (a q) (b q)) q :=
  tendsto_finsetSum (f := fun j q => star (a q j) * b q j) Finset.univ fun j _ =>
    (continuousAt_pi.1 ha j).star.mul (continuousAt_pi.1 hb j)
def prob (x : E N) : Fin N → Fin N → ℂ := projectorMatrix x
theorem continuousAt_projector (h : x ≠ 0) : ContinuousAt prob x :=
  continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ((continuous_apply i).continuousAt.mul
    (continuous_apply j).continuousAt.star).div (continuousAt_gram continuousAt_id continuousAt_id) (gram_self_ne_zero4 h)
theorem contDiffAt_gram2 {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {a b : T → E N} {q : T} (ha : ContDiffAt ℝ ∞ a q)
    (hb : ContDiffAt ℝ ∞ b q) : ContDiffAt ℝ ∞ (fun q => pairing2 (a q) (b q)) q :=
  ContDiffAt.sum (f := fun j q => star (a q j) * b q j) (s := Finset.univ) fun j _ =>
    (Complex.conjCLE.contDiff.contDiffAt.comp q (contDiffAt_pi.1 ha j)).mul (contDiffAt_pi.1 hb j)
theorem fubiniStudyForm_smul_add (x z w w' : E N) (c : ℂ) : fubiniStudyForm x z (c • w + w') = star c * fubiniStudyForm x z w + fubiniStudyForm x z w' := by
  simp only [fubiniStudyForm, gram_add_left2, gram_smul_left2]
  ring
theorem fubiniStudyForm_vanishes_on_tangent {p : E n → E N} {y : E n} (h : ∀ l, fubiniStudyForm x z (partialDeriv3 p y l) = 0) (u : E n) : fubiniStudyForm x z (fderiv ℂ p y u) = 0 := by
  rw [pi_eq_sum_univ' u, map_sum]
  refine Finset.sum_induction _ (fun w => fubiniStudyForm x z w = 0) (fun a b ha hb => ?_) (by simp [fubiniStudyForm, pairing2]) fun l _ => ?_
  · rw [← one_smul ℂ a, fubiniStudyForm_smul_add, ha, hb, mul_zero, add_zero]
  · have := fubiniStudyForm_smul_add x z (partialDeriv3 p y l) 0 (u l)
    rw [add_zero, h l, mul_zero, zero_add] at this
    rw [map_smul]
    exact this.trans (by simp [fubiniStudyForm, pairing2])
theorem lam (x : E N) (W : Fin n → E N) : ∃ Λ : E N →L[ℂ] E n, ∀ z, (fun l => fubiniStudyForm x z (W l)) = Λ z :=
  ⟨LinearMap.toContinuousLinearMap ⟨⟨fun z l => fubiniStudyForm x z (W l), fun a b => funext fun l => by
    simp only [fubiniStudyForm, gram_add_right, Pi.add_apply]; ring⟩, fun c a => funext fun l => by
    simp only [fubiniStudyForm, gram_smul_right2, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring⟩, fun _ => rfl⟩

def TangentOrthogonalCondition (G : J → ComplexPolynomial N) (a b : Fin N → Fin N → ℂ) : Prop :=
  ∀ x z : E N, x ≠ 0 → z ≠ 0 → projectorMatrix x = a → projectorMatrix z = b → ∀ w, dirDerivAt G x w = 0 → fubiniStudyForm x z w = 0
theorem tangentOrth_iff {G : J → ComplexPolynomial N} (hom : ∀ j, (G j).IsHomogeneous d) (x0 : x ≠ 0) (z0 : z ≠ 0) :
    TangentOrthogonalCondition G (projectorMatrix x) (projectorMatrix z) ↔ ∀ w, dirDerivAt G x w = 0 → fubiniStudyForm x z w = 0 := by
  refine ⟨fun h => h x z x0 z0 rfl rfl, fun h x' z' a b e e' w hw => ?_⟩
  obtain ⟨c, c0, rfl⟩ := eq_smul_ne_zero_of_projector_eq a e
  obtain ⟨c', -, rfl⟩ := eq_smul_ne_zero_of_projector_eq b e'
  have h1 := h w (funext fun j => by
    have := congrFun hw j
    simp only [dirDerivAt, eval_smul_of_isHomogeneous30 (hom j).pderiv, mul_assoc, ← Finset.mul_sum] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ c0))
  have := gram_self_ne_zero4 x0
  have : star c ≠ 0 := star_ne_zero.2 c0
  rw [← mul_zero (c' / (star c * c)), ← h1]
  simp only [fubiniStudyForm, gram_smul_left2, gram_smul_right2]
  field_simp

theorem family_local_trivialization (fl : pullbackMetricFacts) (size2 : parametricImplicitFunction) {G : E k → J → ComplexPolynomial N} {Ω D O l L P} (g : IsAnalyticConeParam (n := n) G Ω D O l L P) {s : E k}
    (hom : ∀ j, (G s j).IsHomogeneous d) {y₀ : E n} (hy : y₀ ∈ D) (hs : s ∈ O) (im : IsConeImmersionAt (fun y => P (y, s)) y₀) :
    ∃ (D₁ : Set (E n × E k)) (D' : Set (E n)) (φ : E n × E k → E n), IsOpen D₁ ∧ D' ∈ 𝓝 y₀ ∧ (y₀, s) ∈ D₁ ∧ φ (y₀, s) = y₀ ∧
      ContDiffOn ℝ ∞ φ D₁ ∧ (∀ q ∈ D₁, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2 ∧
        0 < (fderiv ℝ (fun y => φ (y, q.2)) q.1).det ∧ φ q ∈ D') ∧
      (∀ q ∈ D₁ ∩ D ×ˢ O, ∀ y' ∈ D' ∩ D, TangentOrthogonalCondition (G s) (projectorMatrix (P (q.1, s))) (projectorMatrix (P (y', q.2))) ↔ y' = φ q) ∧
      InjOn (fun q => (φ q, q.2)) D₁ ∧ 𝓝 (y₀, s) ≤ Filter.map (fun q => (φ q, q.2)) (𝓝 (y₀, s)) := by
  have ne : ∀ y ∈ D, ∀ t ∈ O, P (y, t) ≠ 0 := fun y a t b => (g.mem y a t b).1.1.1
  have hOpenNhds := g.opens.2.1.mem_nhds hy
  have ap : ∀ y ∈ D, AnalyticAt ℂ (fun y => P (y, s)) y := fun y a =>
    (g.hAnalytic2 (y, s) ⟨a, hs⟩).comp (f := fun y => (y, s)) (analyticAt_id.prod analyticAt_const)
  have hFormZero : ∀ x z : E N, x ≠ 0 → fubiniStudyForm x z x = 0 ∧ fubiniStudyForm x x z = 0 := fun x z h => by
    have := gram_self_ne_zero4 h
    constructor <;> rw [fubiniStudyForm] <;> field_simp <;> ring
  obtain ⟨D₁, D', φ, h1, h2, h3, h4, h5, hFormBound5, h7⟩ := size2 n k
    (fun q l => fubiniStudyForm (P (q.1, s)) (P (q.2.2, q.2.1)) (partialDeriv3 (fun y => P (y, s)) q.1 l)) y₀ s
    (mem_of_superset (prod_mem_nhds hOpenNhds (prod_mem_nhds (g.opens.2.2.mem_nhds hs) hOpenNhds)) fun q hq => by
      have a2 := g.hAnalytic2 (q.2.2, q.2.1) ⟨hq.2.2, hq.2.1⟩
      constructor
      · have c1 : ContDiffAt ℝ ∞ (fun q : E n × E k × E n => P (q.1, s)) q :=
          ((ap _ hq.1).contDiffAt.restrict_scalars ℝ).comp q contDiffAt_fst
        have c2 : ContDiffAt ℝ ∞ (fun q : E n × E k × E n => P (q.2.2, q.2.1)) q :=
          (a2.contDiffAt.restrict_scalars ℝ).comp q (f := fun q : E n × E k × E n => (q.2.2, q.2.1)) (by fun_prop)
        refine contDiffAt_pi.2 fun l => ?_
        have hSmooth29 : ContDiffAt ℝ ∞ (fun q : E n × E k × E n => partialDeriv3 (fun y => P (y, s)) q.1 l) q :=
          (((ap _ hq.1).fderiv.contDiffAt.clm_apply contDiffAt_const).restrict_scalars ℝ).comp q contDiffAt_fst
        have i0 := gram_self_ne_zero4 (ne _ hq.1 s hs)
        simp only [fubiniStudyForm, div_eq_mul_inv]
        exact ((contDiffAt_gram2 hSmooth29 c2).mul ((contDiffAt_gram2 c1 c1).inv i0)).sub
          (((contDiffAt_gram2 c1 c2).mul (contDiffAt_gram2 hSmooth29 c1)).mul (((contDiffAt_gram2 c1 c1).pow 2).inv (pow_ne_zero 2 i0)))
      · obtain ⟨Λ, hΛ⟩ := lam (P (q.1, s)) (partialDeriv3 (fun y => P (y, s)) q.1)
        exact (Λ.differentiableAt.comp q.2 (a2.differentiableAt.comp q.2 (f := fun r : E k × E n => (r.2, r.1))
          (by fun_prop))).congr_of_eventuallyEq (Eventually.of_forall fun r => hΛ _))
    (mem_of_superset hOpenNhds fun y a => funext fun l => (hFormZero _ _ (ne y a s hs)).2) (by
      obtain ⟨Λ, hΛ⟩ := lam (P (y₀, s)) (partialDeriv3 (fun y => P (y, s)) y₀)
      have hd : HasFDerivAt (fun y' l => fubiniStudyForm (P (y₀, s)) (P (y', s)) (partialDeriv3 (fun y => P (y, s)) y₀ l)) _ y₀ :=
        ((Λ.hasFDerivAt.comp y₀ im.1.differentiableAt.hasFDerivAt).restrictScalars ℝ).congr_of_eventuallyEq
          (Eventually.of_forall fun r => hΛ _)
      rw [hd.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
      have t := (fl n N _ (fun _ => 0) y₀ im).2.2.2.2.1
      have t1 := (t (-u)).2 fun v => by
        rw [map_neg, zero_sub, neg_neg]
        exact fubiniStudyForm_vanishes_on_tangent (congrFun ((hΛ _).trans hu)) v
      exact neg_eq_zero.1 (t1.symm.trans ((t 0).2 fun v => by simp [fubiniStudyForm, pairing2])))
  refine ⟨D₁, D', φ, h1, h2.mem_nhds (h4 ▸ (hFormBound5 _ h3).2.2.1), h3, h4, h5, fun q a => ⟨(hFormBound5 q a).1, (hFormBound5 q a).2.1, (hFormBound5 q a).2.2.1⟩,
    fun q a y' b => ?_, h7⟩
  rw [tangentOrth_iff hom (ne _ a.2.1 s hs) (ne _ b.2 _ a.2.2), ← (hFormBound5 q a.1).2.2.2 y' b.1]
  have m := (g.mem _ a.2.1 s hs).2.2.2
  refine ⟨fun h => funext fun l => h _ ((m _).2 ⟨0, Pi.single l 1, by rw [zero_smul, zero_add]; rfl⟩), fun h w hw => ?_⟩
  obtain ⟨c, u, rfl⟩ := (m w).1 hw
  rw [fubiniStudyForm_smul_add, (hFormZero _ _ (ne _ a.2.1 s hs)).1, fubiniStudyForm_vanishes_on_tangent (congrFun h), mul_zero, add_zero]

theorem closed2 {a b : ℕ} [Fintype J] {U : Set (E k)} {G : E k → J → ComplexPolynomial N} (hPrimeLift : ProjectiveVarieties2.HolomorphicSmoothFamily n d a b U G) {s : E k} (hs : s ∈ U)
    (A : Set (Fin N → Fin N → ℂ)) (hA : IsOpen A) (h : ∀ x ∈ vanishingLocus2 (G s), projectorMatrix x ∈ A) : ∀ᶠ t in 𝓝 s, ∀ x ∈ vanishingLocus2 (G t), projectorMatrix x ∈ A := by
  have hUNhds2 := hPrimeLift.isOpen.mem_nhds hs
  filter_upwards [hUNhds2, (isCompact_sphere (0 : E N) 1).eventually_forall_of_forall_eventually (x₀ := s)
    (P := fun t x => (∀ j, eval x (G t j) = 0) → projectorMatrix x ∈ A) fun x hx => by
      have x0 : x ≠ 0 := Metric.ne_of_mem_sphere hx one_ne_zero
      by_cases c : ∀ j, eval x (G s j) = 0
      · exact (((continuousAt_projector x0).comp_of_eq (continuousAt_snd (p := (s, x))) rfl).eventually (hA.mem_nhds (h x ⟨x0, c⟩))).mono
          fun _ k _ => k
      · obtain ⟨j, c⟩ := not_forall.1 c
        exact ((continuousAt_eval_family (mem_of_superset hUNhds2 fun t a => hPrimeLift.form t a j) (fun α => (hPrimeLift.holo j α s hs).continuousAt) x).eventually_ne c).mono
          fun _ k m => absurd (m j) k] with t hMem129 ht x hx
  have n0 := norm_ne_zero_iff.2 hx.1
  rw [← projector_smul hx.1 (inv_ne_zero (Complex.ofReal_ne_zero.2 n0))]
  exact ht _ (by simp [norm_smul, n0]) fun j => by rw [eval_smul_of_isHomogeneous30 (hPrimeLift.form t hMem129 j), hx.2 j, mul_zero]

section
theorem exists_equiv_of_bijective_rel {A B : Type} (ρ : A → B → Prop) (h : ∀ x, ∃! z, ρ x z) (h' : ∀ z, ∃! x, ρ x z) :
    ∃ e : A ≃ B, ∀ x z, ρ x z → e x = z := by
  choose f f1 f2 using h
  choose g g1 g2 using h'
  exact ⟨⟨f, g, fun x => (g2 _ _ (f1 x)).symm, fun z => (f2 _ _ (g1 z)).symm⟩, fun x z k => (f2 x z k).symm⟩

theorem pull {A B X : Type} {ε : A → X} {ε' : B → X} (i : Function.Injective ε') {ρ : X → X → Prop}
    (h : ∀ x ∈ range ε, ∃! z, z ∈ range ε' ∧ ρ x z) (x : A) : ∃! z, ρ (ε x) (ε' z) := by
  obtain ⟨_, ⟨⟨z, rfl⟩, k⟩, u⟩ := h _ ⟨x, rfl⟩
  exact ⟨z, k, fun z' k' => i (u _ ⟨⟨z', rfl⟩, k'⟩)⟩

variable {X B Y : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Y]
theorem eventually_rel_matching {M : B → Set X} {R : X → X → Prop} {s : B} {y₀ : Y} {A : Set X} {f : X → Y} {D D' : Set Y} {O : Set B}
    {Q : Y × B → X} {D₁ : Set (Y × B)} {φ : Y × B → Y} (hA : IsOpen A) (hf : ContinuousOn f A) (hD : D ∈ 𝓝 y₀) (hO : O ∈ 𝓝 s)
    (hD' : D' ∈ 𝓝 y₀) (hDOneNhds : D₁ ∈ 𝓝 (y₀, s)) (hQ : ContinuousAt Q (y₀, s)) (hφ : ContinuousAt φ (y₀, s)) (hFixed63 : φ (y₀, s) = y₀)
    (al : ∀ t ∈ O, ∀ a ∈ M t ∩ A, f a ∈ D ∧ Q (f a, t) = a) (be : ∀ t ∈ O, ∀ y ∈ D, Q (y, t) ∈ M t ∩ A ∧ f (Q (y, t)) = y)
    (rel : ∀ q ∈ D₁ ∩ D ×ˢ O, ∀ y' ∈ D' ∩ D, R (Q (q.1, s)) (Q (y', q.2)) ↔ y' = φ q) (inj : InjOn (fun q => (φ q, q.2)) D₁)
    (hNhdsLeMap : 𝓝 (y₀, s) ≤ Filter.map (fun q => (φ q, q.2)) (𝓝 (y₀, s))) :
    (∃ A ∈ 𝓝 (Q (y₀, s)), ∀ᶠ t in 𝓝 s, ∀ x ∈ M s ∩ A, ∀ x' ∈ M s ∩ A, ∀ z ∈ M t ∩ A, ∀ z' ∈ M t ∩ A,
      R x z → R x' z' → (x = x' ↔ z = z')) ∧ ∀ A ∈ 𝓝 (Q (y₀, s)), ∃ A' ∈ 𝓝 (Q (y₀, s)), ∀ᶠ t in 𝓝 s,
    (∀ x ∈ M s ∩ A', ∃ z ∈ M t ∩ A, R x z) ∧ ∀ z ∈ M t ∩ A', ∃ x ∈ M s ∩ A, R x z := by
  have hsO := mem_of_mem_nhds hO
  obtain ⟨⟨-, a1⟩, a2⟩ := be s hsO y₀ (mem_of_mem_nhds hD)
  have nb : ∀ V ∈ 𝓝 y₀, A ∩ f ⁻¹' V ∈ 𝓝 (Q (y₀, s)) := fun V hV =>
    inter_mem (hA.mem_nhds a1) ((hf.continuousAt (hA.mem_nhds a1)).preimage_mem_nhds (a2.symm ▸ hV))
  refine ⟨?_, fun A₂ h₂ => ?_⟩
  · obtain ⟨V, hV, W, hW, sub⟩ := mem_nhds_prod_iff.1 hDOneNhds
    refine ⟨_, nb _ (inter_mem hV hD'), mem_of_superset (inter_mem hW hO) fun t ht => ?_⟩
    have k : ∀ x ∈ M s ∩ (A ∩ f ⁻¹' (V ∩ D')), ∀ z ∈ M t ∩ (A ∩ f ⁻¹' (V ∩ D')), R x z → f z = φ (f x, t) := fun x hx z hz r => by
      obtain ⟨x1, hX1Spec⟩ := al s hsO x ⟨hx.1, hx.2.1⟩
      obtain ⟨hTraceBounds, hTopGram⟩ := al t ht.2 z ⟨hz.1, hz.2.1⟩
      exact (rel (f x, t) ⟨sub ⟨hx.2.2.1, ht.1⟩, x1, ht.2⟩ _ ⟨hz.2.2.2, hTraceBounds⟩).1 (by rwa [hX1Spec, hTopGram])
    intro x hx x' hx' z hz z' hz' r r'
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [← (al t ht.2 z ⟨hz.1, hz.2.1⟩).2, ← (al t ht.2 z' ⟨hz'.1, hz'.2.1⟩).2, k x hx z hz r, k x' hx' z' hz' r', e]
    · have := inj (x₁ := (f x, t)) (x₂ := (f x', t)) (sub ⟨hx.2.2.1, ht.1⟩) (sub ⟨hx'.2.2.1, ht.1⟩)
        (Prod.ext (by rw [← k x hx z hz r, ← k x' hx' z' hz' r', e] : φ (f x, t) = φ (f x', t)) rfl)
      rw [← (al s hsO x ⟨hx.1, hx.2.1⟩).2, ← (al s hsO x' ⟨hx'.1, hx'.2.1⟩).2, (Prod.mk.inj this).1]
  have t1 : Tendsto φ (𝓝 (y₀, s)) (𝓝 y₀) := by have := hφ.tendsto; rwa [hFixed63] at this
  have E₁ : {q | q ∈ D₁ ∩ D ×ˢ O ∧ φ q ∈ D' ∩ D ∧ Q (φ q, q.2) ∈ A₂ ∧ Q (q.1, s) ∈ A₂} ∈ 𝓝 (y₀, s) :=
    inter_mem (inter_mem hDOneNhds (prod_mem_nhds hD hO)) (inter_mem (t1 (inter_mem hD' hD)) (inter_mem
      ((hQ.tendsto.comp (t1.prodMk_nhds continuousAt_snd)) h₂) ((hQ.tendsto.comp (continuousAt_fst.prodMk_nhds tendsto_const_nhds)) h₂)))
  obtain ⟨V, hV, W, hW, sub⟩ := mem_nhds_prod_iff.1 (inter_mem E₁ (hNhdsLeMap (image_mem_map E₁)))
  refine ⟨_, nb V hV, mem_of_superset hW fun t ht => ⟨fun x hx => ?_, fun z hz => ?_⟩⟩
  · obtain ⟨hyV2, htW, hMemThird, -⟩ := (sub (show (f x, t) ∈ V ×ˢ W from ⟨hx.2.2, ht⟩)).1
    exact ⟨_, ⟨(be t hyV2.2.2 _ htW.2).1.1, hMemThird⟩, by have := (rel _ hyV2 _ htW).2 rfl; rwa [(al s hsO x ⟨hx.1, hx.2.1⟩).2] at this⟩
  · obtain ⟨⟨y, t'⟩, ⟨hyV2, htW, -, hMemFiber⟩, e⟩ := (sub (show (f z, t) ∈ V ×ˢ W from ⟨hz.2.2, ht⟩)).2
    obtain rfl : t' = t := (Prod.ext_iff.1 e).2
    refine ⟨_, ⟨(be s hsO _ hyV2.2.1).1.1, hMemFiber⟩, ?_⟩
    have := (rel _ hyV2 _ htW).2 rfl
    rwa [show φ (y, t') = f z from (Prod.ext_iff.1 e).1, (al t' hyV2.2.2 z ⟨hz.1, hz.2.1⟩).2] at this

end

variable {a b : ℕ} [Fintype J] {U : Set (E k)} {G : E k → J → ComplexPolynomial N} {Z : E k → KahlerManifold n}
  {ε : ∀ t, (Z t).M → Fin N → Fin N → ℂ} {s : E k}

theorem family_local_lift_data (fl : pullbackMetricFacts) (ge : localGraphParamExists) (gc : graphGivesCharts) (size2 : parametricImplicitFunction) (hPrimeLift : ProjectiveVarieties2.HolomorphicSmoothFamily n d a b U G)
    (pj : ∀ t ∈ U, IsProjectiveEmbedding d (G t) (Z t) (ε t)) (hs : s ∈ U) (x : (Z s).M) :
    ((∃ A ∈ 𝓝 (ε s x), ∀ᶠ t in 𝓝 s, ∀ x ∈ range (ε s) ∩ A, ∀ x' ∈ range (ε s) ∩ A, ∀ z ∈ range (ε t) ∩ A, ∀ z' ∈ range (ε t) ∩ A,
      TangentOrthogonalCondition (G s) x z → TangentOrthogonalCondition (G s) x' z' → (x = x' ↔ z = z')) ∧ ∀ A ∈ 𝓝 (ε s x), ∃ A' ∈ 𝓝 (ε s x), ∀ᶠ t in 𝓝 s,
      (∀ x ∈ range (ε s) ∩ A', ∃ z ∈ range (ε t) ∩ A, TangentOrthogonalCondition (G s) x z) ∧ ∀ z ∈ range (ε t) ∩ A', ∃ x ∈ range (ε s) ∩ A, TangentOrthogonalCondition (G s) x z) ∧
    ∀ δ > (0 : ℝ), ∃ (D : Set (E n × E k)) (O : Set (E k)) (c₀ : ComplexChart n (Z s).M) (c : ∀ t ∈ O, ComplexChart n (Z t).M)
      (φ : E n × E k → E n) (P : E n × E k → E N), IsOpen D ∧ x ∈ c₀.source ∧ (c₀ x, s) ∈ D ∧ IsHolomorphicChart c₀ ∧ (∀ t h, IsHolomorphicChart (c t h)) ∧
      ContDiffOn ℝ ∞ φ D ∧ ∀ y t, (y, t) ∈ D → ∃ h : t ∈ O, (y ∈ c₀.target ∧ φ (y, t) ∈ (c t h).target ∧
        DifferentiableAt ℂ (fun t => φ (y, t)) t ∧ 0 < (fderiv ℝ (fun y => φ (y, t)) y).det) ∧
        (dist (ε s (c₀.symm y)) (ε t ((c t h).symm (φ (y, t)))) < δ ∧ TangentOrthogonalCondition (G s) (ε s (c₀.symm y)) (ε t ((c t h).symm (φ (y, t))))) ∧
        IsRegularProjectiveLiftAt (G t) (ε t) (c t h) (fun y' => P (y', t)) ((c t h).symm (φ (y, t))) ∧ IsRegularProjectiveLiftAt (G s) (ε s) c₀ (fun y' => P (y', s)) (c₀.symm y) ∧
        AnalyticAt ℂ P (φ (y, t), t) ∧ (∀ᶠ q in 𝓝 (φ (y, t), t), P q ∈ vanishingLocus2 (G q.2)) ∧ pairing2 (P (y, s)) (P (φ (y, t), t)) ≠ 0 := by
  obtain ⟨x₀, h₀, e₀⟩ := (pj s hs).lines.2.le ⟨x, rfl⟩
  obtain ⟨Ω, D, O, l, L, P, g, g1, hsO, hGOpen, g2⟩ := ge n N k d a b J U G hPrimeLift s hs x₀ h₀
  obtain ⟨hJetBlock, hJetSpec⟩ := g.hLeftInverse5 s hsO x₀ ⟨h₀, g1⟩ g2
  generalize L x₀ = y₀ at hJetBlock hJetSpec
  obtain ⟨A, hANhds, f, cf, ch⟩ := gc n N k d J G Ω D O l L P g ⟨y₀, hJetBlock⟩
  choose c c1 c2 hSmooth29 using fun t (h : t ∈ O) => ch t h (hPrimeLift.form t (hGOpen h)) _ (ε t) (pj t (hGOpen h)).lines
  have hChartInverse : ∀ t h, ∀ y ∈ D, (c t h).symm y ∈ (c t h).source ∧ c t h ((c t h).symm y) = y ∧ ε t ((c t h).symm y) = prob (P (y, t)) :=
    fun t h y m => by
      have m' := (c1 t h).ge m
      have := (hSmooth29 t h _ ((c t h).map_target m')).2.1
      rw [(c t h).right_inv m'] at this
      exact ⟨(c t h).map_target m', (c t h).right_inv m', this⟩
  obtain ⟨s1, s2, hRatSymp2⟩ := hChartInverse s hsO y₀ hJetBlock
  obtain rfl : x = (c s hsO).symm y₀ := (pj s hs).lines.1.injective (e₀.symm.trans (by rw [hRatSymp2, hJetSpec]; rfl))
  obtain ⟨D₁, D', φ, h1, h2, h3, h4, h5, hFormBound5, h7, hCompare, hCompareAux⟩ := family_local_trivialization fl size2 g (hPrimeLift.form s hs) hJetBlock hsO
    (by have := (hSmooth29 s hsO _ s1).2.2.2.self_of_nhds.1; rwa [s2] at this)
  have hOpenNhds := g.opens.2.1.mem_nhds hJetBlock
  have hNhds := g.opens.2.2.mem_nhds hsO
  have hPCont := (g.hAnalytic2 (y₀, s) ⟨hJetBlock, hsO⟩).continuousAt
  have P0 : P (y₀, s) ≠ 0 := (g.mem y₀ hJetBlock s hsO).1.1.1
  have hPointCont : ContinuousAt (fun q => prob (P q)) (y₀, s) := (continuousAt_projector P0).comp hPCont
  have hPhiContAt := h5.continuousOn.continuousAt (h1.mem_nhds h3)
  refine ⟨?_, fun δ δ0 => ?_⟩
  · rw [hRatSymp2]
    refine eventually_rel_matching (M := fun t => range (ε t)) (Q := fun q => prob (P q)) (A := A) (f := f) hANhds cf hOpenNhds hNhds h2
      (h1.mem_nhds h3) hPointCont hPhiContAt h4 ?_ (fun t h y m => ?_) h7 hCompare hCompareAux
    · rintro t h _ ⟨⟨z, rfl⟩, m⟩
      have m' := (c2 t h).ge m
      obtain ⟨e1, e2, -⟩ := hSmooth29 t h z m'
      exact ⟨e1 ▸ (c1 t h).le ((c t h).map_source m'), (congrArg (fun y => projectorMatrix (P (y, t))) e1).symm.trans e2.symm⟩
    · obtain ⟨t1, t2, hValEq36⟩ := hChartInverse t h y m
      exact ⟨⟨⟨_, hValEq36⟩, hValEq36 ▸ (c2 t h).le t1⟩, (congrArg f hValEq36).symm.trans ((hSmooth29 t h _ t1).1.symm.trans t2)⟩
  have u1 : ContinuousAt (fun q : E n × E k => (q.1, s)) (y₀, s) := continuousAt_fst.prodMk continuousAt_const
  have hPairCont : ContinuousAt (fun q : E n × E k => (φ q, q.2)) (y₀, s) := hPhiContAt.prodMk continuousAt_snd
  have hPhiFix : (φ (y₀, s), s) = (y₀, s) := by rw [h4]
  have nb : {q | q ∈ D₁ ∩ D ×ˢ O ∧ φ q ∈ D ∧ dist (prob (P (q.1, s))) (prob (P (φ q, q.2))) < δ ∧
      pairing2 (P (q.1, s)) (P (φ q, q.2)) ≠ 0} ∈ 𝓝 (y₀, s) :=
    inter_mem (inter_mem (h1.mem_nhds h3) (prod_mem_nhds hOpenNhds hNhds)) (inter_mem (hPhiContAt.preimage_mem_nhds (h4.symm ▸ hOpenNhds)) (inter_mem
      (((hPointCont.comp_of_eq u1 rfl).dist (hPointCont.comp_of_eq hPairCont hPhiFix)).eventually_lt_const (by simpa [h4] using δ0))
      ((continuousAt_gram (hPCont.comp_of_eq u1 rfl) (hPCont.comp_of_eq hPairCont hPhiFix)).eventually_ne (by simpa [h4] using gram_self_ne_zero4 P0))))
  have hc := fun t h => ((pj t (hGOpen h)).holomorphic (c t h)).2 fun x m => ⟨_, (hSmooth29 t h x m).2.2⟩
  refine ⟨_, O, c s hsO, c, φ, P, isOpen_interior, s1, s2.symm ▸ mem_interior_iff_mem_nhds.2 nb, hc s hsO, hc,
    h5.mono fun q m => (interior_subset m).1.1, fun y t m => ?_⟩
  obtain ⟨⟨hyV2, htW, hMemThird⟩, hMemFiber, hSecondMem, hLastMem⟩ := interior_subset m
  obtain ⟨t1, -, hValEq36⟩ := hChartInverse t hMemThird _ hMemFiber
  obtain ⟨r1, -, hRatSymp⟩ := hChartInverse s hsO y htW
  refine ⟨hMemThird, ⟨(c1 s hsO).ge htW, (c1 t hMemThird).ge hMemFiber, (hFormBound5 _ hyV2).1, (hFormBound5 _ hyV2).2.1⟩, ?_, (hSmooth29 t hMemThird _ t1).2.2, (hSmooth29 s hsO _ r1).2.2,
    g.hAnalytic2 _ ⟨hMemFiber, hMemThird⟩, mem_of_superset ((g.opens.2.1.prod g.opens.2.2).mem_nhds ⟨hMemFiber, hMemThird⟩) fun q m => (g.mem _ m.1 _ m.2).1.1, hLastMem⟩
  rw [hValEq36, hRatSymp]
  exact ⟨hSecondMem, (h7 _ ⟨hyV2, htW, hMemThird⟩ _ ⟨(hFormBound5 _ hyV2).2.2, hMemFiber⟩).2 rfl⟩
end ProjectiveVarieties2.OperatorModel.FamilyProjectorStability
namespace ProjectiveVarieties2.OperatorModel

open FamilyProjectorStability in
theorem local_trivialization_exists : pullbackMetricFacts → liftChartCompatibility → localGraphParamExists → graphGivesCharts → parametricImplicitFunction → localMatchingStability → localTrivializationExists2 := by
  intro fl _ ge gc size2 nb n N k d a b J _ U G Z ε hPrimeLift pj s hs
  classical
  have key := family_local_lift_data fl ge gc size2 hPrimeLift pj hs
  have hUNhds2 := hPrimeLift.isOpen.mem_nhds hs
  obtain ⟨δ, δ0, ev⟩ := nb (Fin N → Fin N → ℂ) (E k) (fun t => range (ε t)) (TangentOrthogonalCondition (G s)) s
    (isCompact_range (pj s hs).lines.1.continuous) (fun A hANhds h => by
      filter_upwards [hUNhds2, closed2 hPrimeLift hs A hANhds fun x m => h ((pj s hs).lines.2.ge ⟨x, m, rfl⟩)] with t hMem129 ht z m
      obtain ⟨x, m', rfl⟩ := (pj t hMem129).lines.2.le m
      exact ht x m') (by rintro _ ⟨x, rfl⟩; exact (key x).1)
  choose D O c₀ c φ P h1 h2 h3 h4 h5 hFormBound5 h7 using fun x => (key x).2 δ δ0
  have hChartMem : ∀ x₀ x t, x ∈ (c₀ x₀).source → (c₀ x₀ x, t) ∈ D x₀ →
      ∀ᶠ q : E k × (Z s).M in 𝓝 (t, x), q.2 ∈ (c₀ x₀).source ∧ (c₀ x₀ q.2, q.1) ∈ D x₀ := fun x₀ x t m m' =>
    (continuousAt_snd.eventually ((c₀ x₀).open_source.eventually_mem m)).and
      (((((c₀ x₀).continuousAt m).comp_of_eq (continuousAt_snd (p := (t, x))) rfl).prodMk continuousAt_fst).eventually
        ((h1 x₀).eventually_mem m'))
  obtain ⟨W, hW, hWOpen, hsMem⟩ := mem_nhds_iff.1 (ev.and (((isCompact_univ (X := (Z s).M)).eventually_forall_of_forall_eventually
    (P := fun t x => ∃ x₀, x ∈ (c₀ x₀).source ∧ (c₀ x₀ x, t) ∈ D x₀)
      fun x _ => (hChartMem x x s (h2 x) (h3 x)).mono fun _ m => ⟨x, m⟩).and hUNhds2))
  choose e he using fun t : W => FamilyProjectorStability.exists_equiv_of_bijective_rel _ (FamilyProjectorStability.pull (pj t (hW t.2).2.2).lines.1.injective (hW t.2).1.1)
    (FamilyProjectorStability.pull (ρ := fun z x => dist (α := Fin N → Fin N → ℂ) x z < δ ∧ TangentOrthogonalCondition (G s) x z) (pj s hs).lines.1.injective (hW t.2).1.2)
  have heCont : ∀ t, Continuous (e t) := fun t => continuous_iff_continuousAt.2 fun x => by
    obtain ⟨x₀, m, m'⟩ := (hW t.2).2.1 x trivial
    obtain ⟨ht, q, -⟩ := h7 x₀ _ _ m'
    have c1 : ContinuousAt (fun x => φ x₀ (c₀ x₀ x, t.1)) x := ((hFormBound5 x₀).continuousOn.continuousAt ((h1 x₀).mem_nhds m')).comp
      (f := fun x => (c₀ x₀ x, t.1)) (((c₀ x₀).continuousAt m).prodMk continuousAt_const)
    refine (((c x₀ t ht).continuousAt_symm q.2.1).comp (f := fun x => φ x₀ (c₀ x₀ x, t.1)) c1).congr
      (((Continuous.prodMk_right t.1).continuousAt.eventually (hChartMem x₀ x t m m')).mono fun x' r => ?_)
    obtain ⟨_, -, q, -⟩ := h7 x₀ _ _ r.2
    exact (he t _ _ q).symm.trans (congrArg (e t) ((c₀ x₀).left_inv r.1))
  refine ⟨W, hWOpen, hsMem, fun t m => (hW m).2.2, fun t => (heCont t).homeoOfEquivCompactToT2, fun x t hXMem => ?_⟩
  obtain ⟨x₀, m, m'⟩ := (hW hXMem).2.1 x trivial
  refine ⟨D x₀ ∩ univ ×ˢ W, c₀ x₀, fun t => if h : t.1 ∈ O x₀ then c x₀ t h else chartAt (E n) (e t x), φ x₀, P x₀,
    ⟨(h1 x₀).inter (isOpen_univ.prod hWOpen), fun q r => (h7 x₀ _ _ r.1).elim fun _ v => ⟨v.1.1, r.2.2⟩, h4 x₀, fun t => ?_,
      (hFormBound5 x₀).mono inter_subset_left, fun q r => (h7 x₀ _ _ r.1).elim fun _ v => v.1.2.2.1,
      fun q r => (h7 x₀ _ _ r.1).elim fun _ v => v.1.2.2.2, fun t y r => ?_⟩, m, m', trivial, hXMem⟩
  · split_ifs with h
    exacts [h5 x₀ t h, (Z t).holomorphic _]
  · obtain ⟨ht, hyV2, htW, hMemThird⟩ := h7 x₀ _ _ r.1
    have q : (heCont t).homeoOfEquivCompactToT2 ((c₀ x₀).symm y) = _ := he t _ _ htW
    simp only [dif_pos ht, q]
    exact ⟨(c x₀ t ht).right_inv hyV2.2.1, hMemThird⟩

end ProjectiveVarieties2.OperatorModel
