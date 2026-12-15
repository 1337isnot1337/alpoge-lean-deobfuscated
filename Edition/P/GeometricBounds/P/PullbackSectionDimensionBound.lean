/- Reading edition
Uses finite fiber enumerations and holomorphic determinants to bound pulled section
dimensions by the cover degree times the base dimension after a uniform α twist.
-/

import P.GeometricBounds.V.VolumeEstimatesAndPositivityAssembly

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ArithmeticCore.MilnorWood2.Normalization2.PullbackDimension
open Hyperbolic2 (ComplexVec normSq2)

variable {X X' : Type} {n : ℕ}

section IsRegularAlong
variable [TopologicalSpace X] (W : BranchedDomain X n)

private lemma holomorphic_const (a : ℂ) : W.IsRegularAlong fun _ => a := fun _ _ _ => differentiableOn_const a

private lemma holomorphic_add {f g : X → ℂ} (hf : W.IsRegularAlong f) (hg : W.IsRegularAlong g) : W.IsRegularAlong fun x => f x + g x :=
  fun O σ hσ => (hf O σ hσ).add (hg O σ hσ)

private lemma holomorphic_mul {f g : X → ℂ} (hf : W.IsRegularAlong f) (hg : W.IsRegularAlong g) : W.IsRegularAlong fun x => f x * g x :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

private lemma holomorphic_finset_sum3 {ι : Type} (s : Finset ι) {f : ι → X → ℂ} (hf : ∀ i ∈ s, W.IsRegularAlong (f i)) :
    W.IsRegularAlong fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using holomorphic_const W 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact holomorphic_add W (hf i (Finset.mem_insert_self _ _)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma holomorphic_prod {ι : Type} (s : Finset ι) {f : ι → X → ℂ} (hf : ∀ i ∈ s, W.IsRegularAlong (f i)) :
    W.IsRegularAlong fun x => ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using holomorphic_const W 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact holomorphic_mul W (hf i (Finset.mem_insert_self _ _)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma holomorphic_det {e : ℕ} {M : X → Matrix (Fin e) (Fin e) ℂ} (hM : ∀ a b, W.IsRegularAlong fun x => M x a b) :
    W.IsRegularAlong fun x => (M x).det := by
  simp only [Matrix.det_apply']
  exact holomorphic_finset_sum3 W _ fun σ _ => holomorphic_mul W (holomorphic_const W _) (holomorphic_prod W _ fun i _ => hM _ _)

private lemma holomorphic_supported_of_mem_span {A : Set (X → ℂ)} (hA : ∀ f ∈ A, W.IsRegularAlong f ∧ ∀ x ∉ W.Ω, f x = 0)
    {f : X → ℂ} (hf : f ∈ Submodule.span ℂ A) : W.IsRegularAlong f ∧ ∀ x ∉ W.Ω, f x = 0 := by
  induction hf using Submodule.span_induction with
  | mem g hg => exact hA g hg
  | zero => exact ⟨fun O σ _ => differentiableOn_const (0 : ℂ), fun _ _ => rfl⟩
  | add g g' _ _ hg hg' =>
    refine ⟨fun O σ hσ => ?_, fun x hx => by simp [hg.2 x hx, hg'.2 x hx]⟩
    exact (hg.1 O σ hσ).add (hg'.1 O σ hσ)
  | smul c g _ hg =>
    refine ⟨fun O σ hσ => ?_, fun x hx => by simp [hg.2 x hx]⟩
    exact (hg.1 O σ hσ).const_smul c

end IsRegularAlong

private lemma exists_fin_equiv_fiber {π : X' → X} {s : Set X} {e : ℕ} (h : ∀ x ∈ s, (π ⁻¹' {x}).encard = e)
    {x : X} (hx : x ∈ s) : Nonempty (Fin e ≃ π ⁻¹' {x}) := by
  have hfin : (π ⁻¹' {x}).Finite := Set.finite_of_encard_eq_coe (h x hx)
  have : Finite (π ⁻¹' {x}) := hfin.to_subtype
  have hcard : Nat.card (π ⁻¹' {x}) = e := by
    rw [Nat.card_coe_set_eq, Set.ncard_def, h x hx]
    rfl
  exact ⟨(Finite.equivFinOfCardEq hcard).symm⟩

private lemma finsum_fiber_eq_sum {π : X' → X} {x : X} {e : ℕ} (Z : Fin e ≃ π ⁻¹' {x}) (F : X' → ℂ) :
    ∑ᶠ z ∈ π ⁻¹' {x}, F z = ∑ b, F (Z b) := by
  set t : Finset X' := Finset.univ.map ⟨fun b => (Z b : X'), Subtype.val_injective.comp Z.injective⟩ with htDef2
  have ht : (t : Set X') = π ⁻¹' {x} := by
    ext z
    simp only [htDef2, Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨b, rfl⟩
      exact (Z b).2
    · intro hz
      exact ⟨Z.symm ⟨z, hz⟩, by simp⟩
  have h := finsum_mem_coe_finset F t
  rw [ht] at h
  rw [h, htDef2, Finset.sum_map]
  rfl

private lemma tsum_fiber_eq_sum {π : X' → X} {x : X} {e : ℕ} (Z : Fin e ≃ π ⁻¹' {x}) (F : X' → ℝ≥0∞) :
    ∑' z : π ⁻¹' {x}, F z = ∑ b, F (Z b) :=
  (Z.tsum_eq (fun z : π ⁻¹' {x} => F z)).symm.trans (tsum_fintype _)

variable [TopologicalSpace X]

private lemma preimage_subset_closure_of_cover [TopologicalSpace X'] {π : X' → X} {s D : Set X}
    (hπ : IsCoveringMapOn π s) (hD : s ⊆ closure D) : π ⁻¹' s ⊆ closure (π ⁻¹' D) := by
  intro z hz
  obtain ⟨e, hzSource, rfl⟩ := hπ.isLocalHomeomorphOn z hz
  rw [mem_closure_iff_nhds]
  intro t ht
  obtain ⟨_, ⟨z', hzMem, rfl⟩, hIntersect⟩ := mem_closure_iff_nhds.mp (hD hz) _ (e.image_mem_nhds hzSource ht)
  exact ⟨z', hzMem, hIntersect⟩

variable [TopologicalSpace X']

theorem exists_uniform_pullback_dim_bound (l : BoxEstimates) (sep : SeparatesFiberPoints) (U : BranchedDomain X n) (π : X' → X) (e : ℕ)
    (hU : U.IsConnectedFiniteCover) (hπ : U.IsCoveringOfDegree π e) :
    ∃ c : ℕ, ∀ ψ, U.IsAdmissibleFunction ψ → dim ((U.pull π).bergmanSpaceWithPotential (ψ ∘ π)) ≤ e * dim (U.bergmanSpaceWithPotential (ψ + (c : ℝ) • U.α)) := by
  classical
  have hRegularU : U.IsFiniteCover := hU.1
  have cover := l.cover n X X' U π e hRegularU hπ
  set P := U.pull π with hP
  have hSepX := l.hAddition3 n X' P cover.1
  have hSepU := l.hAddition3 n X U hRegularU
  obtain ⟨c, hc⟩ := sep n X' P cover.1
  choose! E hE using hc
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  obtain ⟨Z₀⟩ := exists_fin_equiv_fiber hπ.2 hx₀
  have hZFiberBase : ∀ a, π (Z₀ a) = x₀ := fun a => (Z₀ a).2
  have hZ0Mem : ∀ a, (Z₀ a : X') ∈ P.Ω := fun a => show π (Z₀ a) ∈ U.Ω by rw [hZFiberBase a]; exact hx₀
  set ε : Fin e → X' → ℂ := fun a => E (Z₀ a) with hEpsDef
  have hEpsMem2 : ∀ a, ε a ∈ P.boundedStepPoints ((c : ℝ) • P.α) := fun a => (hE _ (hZ0Mem a)).1
  have hEpsZero : ∀ a, ∀ z ∉ P.Ω, ε a z = 0 := fun a => (hEpsMem2 a).2.1
  have hTraceZero5 : ∀ x ∉ U.Ω, ∀ (F : X' → ℂ) a, ∑ᶠ z ∈ π ⁻¹' {x}, F z * ε a z = 0 := by
    intro x hx F a
    refine finsum_mem_eq_zero_of_forall_eq_zero fun z hz => ?_
    have hz' : z ∉ P.Ω := fun h => hx (by rw [← show π z = x from hz]; exact h)
    rw [hEpsZero a z hz', mul_zero]
  let T : (X' → ℂ) →ₗ[ℂ] (Fin e → X → ℂ) :=
    { toFun := fun f a x => ∑ᶠ z ∈ π ⁻¹' {x}, f z * ε a z
      map_add' := fun f g => by
        funext a x
        by_cases hx : x ∈ U.Ω
        · obtain ⟨Z⟩ := exists_fin_equiv_fiber hπ.2 hx
          simp only [Pi.add_apply, finsum_fiber_eq_sum Z, add_mul, Finset.sum_add_distrib]
        · simp only [Pi.add_apply, hTraceZero5 x hx, add_zero]
      map_smul' := fun r f => by
        funext a x
        by_cases hx : x ∈ U.Ω
        · obtain ⟨Z⟩ := exists_fin_equiv_fiber hπ.2 hx
          simp only [Pi.smul_apply, smul_eq_mul, finsum_fiber_eq_sum Z, RingHom.id_apply, Finset.mul_sum, mul_assoc]
        · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hTraceZero5 x hx, mul_zero] }
  have hT : ∀ f a x, T f a x = ∑ᶠ z ∈ π ⁻¹' {x}, f z * ε a z := fun _ _ _ => rfl
  set D : X → ℂ := fun x => (Matrix.of fun a b => ∑ᶠ z ∈ π ⁻¹' {x}, ε a z * ε b z).det with hDDef
  have hDHol : U.IsRegularAlong D := holomorphic_det U fun a b =>
    cover.2.2.2.2.2.2.1 (fun z => ε a z * ε b z) (holomorphic_mul P (hEpsMem2 a).1 (hEpsMem2 b).1)
  have hDiscFormula : ∀ x ∈ U.Ω, ∀ Z : Fin e ≃ π ⁻¹' {x}, D x = (Matrix.of fun a b => ε a (Z b)).det ^ 2 := by
    intro x _ Z
    have hM : (Matrix.of fun a b => ∑ᶠ z ∈ π ⁻¹' {x}, ε a z * ε b z) =
        (Matrix.of fun a b => ε a (Z b)) * (Matrix.of fun a b => ε a (Z b)).transpose := by
      ext a b
      simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, finsum_fiber_eq_sum Z]
    show (Matrix.of fun a b => ∑ᶠ z ∈ π ⁻¹' {x}, ε a z * ε b z).det = _
    rw [hM, Matrix.det_mul, Matrix.det_transpose, pow_two]
  have hDNeZero : D x₀ ≠ 0 := by
    rw [hDiscFormula x₀ hx₀ Z₀]
    have h1 : (Matrix.of fun a b => ε a (Z₀ b)) = 1 := by
      ext a b
      simp only [Matrix.of_apply, Matrix.one_apply]
      split_ifs with hab
      · subst hab
        exact (hE _ (hZ0Mem a)).2.1
      · refine (hE _ (hZ0Mem a)).2.2 _ ⟨hZ0Mem b, ?_⟩ fun h => hab (Z₀.injective (Subtype.val_injective h)).symm
        show U.p (π (Z₀ b)) = U.p (π (Z₀ a))
        rw [hZFiberBase, hZFiberBase]
    rw [h1, Matrix.det_one]
    norm_num
  have hTZero : ∀ f, T f = 0 → ∀ z ∈ P.Ω, D (π z) * f z = 0 := by
    intro f hf z hz
    obtain ⟨Z⟩ := exists_fin_equiv_fiber (x := π z) hπ.2 hz
    set M := Matrix.of fun a b => ε a (Z b) with hMDef
    set v : Fin e → ℂ := fun b => f (Z b) with hvDef
    have hMulVecZero : Matrix.mulVec M v = 0 := by
      funext a
      have h : ∑ b, f (Z b) * ε a (Z b) = 0 := by
        have h0 := congrFun (congrFun hf a) (π z)
        rw [hT, finsum_fiber_eq_sum Z] at h0
        simpa using h0
      simp only [Matrix.mulVec, dotProduct, hMDef, hvDef, Matrix.of_apply, Pi.zero_apply]
      rw [← h]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have hDetMulZero : ∀ b, M.det * v b = 0 := by
      have h1 : Matrix.mulVec (M.adjugate * M) v = M.det • v := by
        rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [← Matrix.mulVec_mulVec, hMulVecZero, Matrix.mulVec_zero] at h1
      intro b
      simpa using (congrFun h1 b).symm
    have hzb := hDetMulZero (Z.symm ⟨z, rfl⟩)
    simp only [hvDef, Equiv.apply_symm_apply] at hzb
    rw [hDiscFormula (π z) hz Z, pow_two, mul_assoc, hzb, mul_zero]
  have hDense : P.Ω ⊆ closure (π ⁻¹' {x ∈ U.Ω | D x ≠ 0}) :=
    preimage_subset_closure_of_cover hπ.1 (hSepU.2.2.2.2.2.2.1 hU.2.isPreconnected D hDHol ⟨x₀, hx₀, hDNeZero⟩).1
  have hTMem : ∀ ψ, ∀ f ∈ P.bergmanSpaceWithPotential (ψ ∘ π), ∀ a, T f a ∈ U.bergmanSpaceWithPotential (ψ + (c : ℝ) • U.α) := by
    intro ψ f hf a
    obtain ⟨hHol, -, hfBound⟩ := hf
    obtain ⟨hEpsHol, -, C, hC⟩ := hEpsMem2 a
    refine ⟨cover.2.2.2.2.2.2.1 (fun z => f z * ε a z) (holomorphic_mul P hHol hEpsHol), fun x hx => hTraceZero5 x hx f a, ?_⟩
    set C₀ := max C 0
    have hC₀ : 0 ≤ C₀ := le_max_right _ _
    have key : ∀ x ∈ U.Ω, ‖T f a x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(ψ + (c : ℝ) • U.α) x)) ≤
        ENNReal.ofReal (e * C₀) * ∑' z : π ⁻¹' {x}, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(ψ ∘ π) z)) := by
      intro x hx
      obtain ⟨Z⟩ := exists_fin_equiv_fiber hπ.2 hx
      have hZFiber : ∀ b, π (Z b) = x := fun b => (Z b).2
      have hZMemOmega : ∀ b, (Z b : X') ∈ P.Ω := fun b => show π (Z b) ∈ U.Ω by rw [hZFiber b]; exact hx
      have hEpsSqBound : ∀ b, ‖ε a (Z b)‖ ^ 2 ≤ C₀ * Real.exp (c * U.α x) := by
        intro b
        have h : ‖ε a (Z b)‖ ^ 2 ≤ C * Real.exp (c * U.α (π (Z b))) := hC _ (hZMemOmega b)
        rw [hZFiber b] at h
        exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      rw [hT, finsum_fiber_eq_sum Z, tsum_fiber_eq_sum Z (fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(ψ ∘ π) z)))]
      simp only [Function.comp_apply, hZFiber, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h1 : ‖∑ b, f (Z b) * ε a (Z b)‖ ^ 2 ≤ e * ∑ b, ‖f (Z b)‖ ^ 2 * (C₀ * Real.exp (c * U.α x)) := by
        calc ‖∑ b, f (Z b) * ε a (Z b)‖ ^ 2 ≤ (∑ b, ‖f (Z b)‖ * ‖ε a (Z b)‖) ^ 2 := by
              gcongr
              exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => norm_mul _ _))
          _ ≤ e * ∑ b, (‖f (Z b)‖ * ‖ε a (Z b)‖) ^ 2 := by
              have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun b => ‖f (Z b)‖ * ‖ε a (Z b)‖)
              simpa using this
          _ ≤ e * ∑ b, ‖f (Z b)‖ ^ 2 * (C₀ * Real.exp (c * U.α x)) := by
              gcongr with b
              rw [mul_pow]
              exact mul_le_mul_of_nonneg_left (hEpsSqBound b) (sq_nonneg _)
      have hExpMulEq : Real.exp (c * U.α x) * Real.exp (-(ψ x + c * U.α x)) = Real.exp (-ψ x) := by
        rw [← Real.exp_add]
        ring_nf
      calc ‖∑ b, f (Z b) * ε a (Z b)‖ ^ 2 * Real.exp (-(ψ x + c * U.α x))
          ≤ (e * ∑ b, ‖f (Z b)‖ ^ 2 * (C₀ * Real.exp (c * U.α x))) * Real.exp (-(ψ x + c * U.α x)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = e * C₀ * ∑ b, ‖f (Z b)‖ ^ 2 * Real.exp (-ψ x) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [← hExpMulEq]
            ring
    calc U.mass2 (fun x => ‖T f a x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(ψ + (c : ℝ) • U.α) x)))
        ≤ U.mass2 (fun x => ENNReal.ofReal (e * C₀) *
            ∑' z : π ⁻¹' {x}, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(ψ ∘ π) z))) :=
          lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => key x x.2.1
      _ = ENNReal.ofReal (e * C₀) * P.mass2 (fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(ψ ∘ π) z))) := by
          rw [cover.2.2.2.2.2.2.2.1]
          simp only [BranchedDomain.mass2, ENNReal.tsum_mul_left]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfBound
  refine ⟨c, fun ψ hψ => ?_⟩
  have hShiftedMem : U.IsAdmissibleFunction (ψ + (c : ℝ) • U.α) :=
    Submodule.add_mem _ hψ (Submodule.smul_mem _ _ (Submodule.subset_span (l.hData27 n X U hRegularU).2.2.2.2.2.2.1))
  set A := U.bergmanSpaceWithPotential (ψ + (c : ℝ) • U.α)
  have : Module.Finite ℂ (Submodule.span ℂ A) := ((l.chartAux n X U hRegularU).2 _ hShiftedMem).1
  have hle : Submodule.span ℂ (P.bergmanSpaceWithPotential (ψ ∘ π)) ≤
      (Submodule.pi Set.univ fun _ : Fin e => Submodule.span ℂ A).comap T :=
    Submodule.span_le.mpr fun f hf => by
      simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.mem_pi]
      exact fun a _ => Submodule.subset_span (hTMem ψ f hf a)
  let Φ : Submodule.span ℂ (P.bergmanSpaceWithPotential (ψ ∘ π)) →ₗ[ℂ] (Fin e → Submodule.span ℂ A) :=
    { toFun := fun g a => ⟨T g a, Submodule.mem_pi.mp (hle g.2) a (Set.mem_univ a)⟩
      map_add' := fun g h => by
        funext a
        ext1
        simp [map_add]
      map_smul' := fun r g => by
        funext a
        ext1
        simp [map_smul] }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨g, hg⟩ hΦ
    have hTgZero : T g = 0 := by
      funext a x
      exact congrArg (fun w : Fin e → Submodule.span ℂ A => ((w a : Submodule.span ℂ A) : X → ℂ) x) hΦ
    obtain ⟨hPSpec17, hPBound7⟩ := holomorphic_supported_of_mem_span P (fun f hf => ⟨hf.1, hf.2.1⟩) hg
    have hcont := hSepX.2.2.2.2.2.1 g hPSpec17
    have heq : EqOn g 0 P.Ω := by
      refine EqOn.of_subset_closure (s := π ⁻¹' {x ∈ U.Ω | D x ≠ 0}) ?_ hcont continuousOn_const
        (fun z hz => hz.1) hDense
      intro z hz
      have := hTZero g hTgZero z hz.1
      exact (mul_eq_zero.mp this).resolve_left hz.2
    ext1
    funext z
    by_cases hz : z ∈ P.Ω
    · exact heq hz
    · exact hPBound7 z hz
  calc dim (P.bergmanSpaceWithPotential (ψ ∘ π)) ≤ Module.finrank ℂ (Fin e → Submodule.span ℂ A) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = e * dim A := by
        rw [Module.finrank_pi_fintype]
        simp [dim]

end ArithmeticCore.MilnorWood2.Normalization2.PullbackDimension
