/- Reading edition
Combines eventual trace compatibility with reduction rules for finitely generated
submodules to transport bounded data and recursively defined spaces to residue fields.
-/

import P.AdditionalResults.R.ResidueBasisTraceAndFrameDescent
set_option autoImplicit false

namespace DerivationHeights.Frame2.ResidueBasis
open Filter Submodule
noncomputable section
section
variable {K L : Type} [Field K] [Field L] (α : K →+* L)
theorem trace_along_add (a b : L) : traceAlong α (a + b) = traceAlong α a + traceAlong α b := by
  letI := α.toAlgebra
  exact (Algebra.trace K L).map_add a b
theorem trace_along_map_mul (c : K) (a : L) : traceAlong α (α c * a) = c * traceAlong α a := by
  letI := α.toAlgebra
  exact (congrArg (Algebra.trace K L) (Algebra.smul_def c a).symm).trans ((Algebra.trace K L).map_smul c a)
theorem eventually_trace_along_reduce {W : ValuationFamily} (r : IntegralChangeOfBasis W) [boundedStrip K] [boundedStrip L] {g : L} (h : traceAlong α g ≠ 0) : ∀ᶠ p in primesAtTop, ∃ β, CompatibleReduction (W K p) (W L p) α β ∧
    ∀ a ∈ W L p, traceAlong α a ∈ W K p ∧ traceAlong β (residueImage2 _ a) = residueImage2 _ (traceAlong α a) := by
  letI := α.toAlgebra
  have fd : FiniteDimensional K L := by
    by_contra n
    exact h (LinearMap.congr_fun (Algebra.trace_eq_zero_of_not_exists_basis K fun ⟨_, ⟨b⟩⟩ => n (Module.Finite.of_basis b)) g)
  filter_upwards [(residue_degree_trace_compat W r K L).1 fd, r.map K L α] with p h1 h2
  obtain ⟨β, e⟩ := exists_residueMap_of_comap_eq α h2
  exact ⟨β, e, (@h1 ⟨β, e⟩).2⟩
end

variable (W : ValuationFamily) {ν : IsPlaneNorm} {Ω Y R : Type} [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Y R] (S : FrameSetup2 ν Ω Y R)
structure LevelFunction (p : ℕ) [Corresponds (W Ω p) (W R p)] (S' : FrameSetup2 ν (upperThreshold (W Ω p)) (upperThreshold (W Y p)) (upperThreshold (W R p))) : Prop where
  y : S'.y = residueImage2 _ ∘ S.y
  x : S'.x = residueImage2 _ ∘ S.x
  φ : ∀ a, S'.φ (residueImage2 _ a) = residueImage2 _ (S.φ a)
  lam : S'.lam = residueImage2 _ S.lam ∧ residueImage2 (W R p) S.lam ≠ 0
  τ : ∀ g ∈ W R p, S'.τ (residueImage2 _ g) = residueImage2 _ (S.τ g)
variable (ν Ω Y R) in
abbrev ResidueSubmoduleFamily := ∀ (p : ℕ) [Corresponds (W Ω p) (W R p)] [Corresponds (W Y p) (W R p)], FrameSetup2 ν (upperThreshold (W Ω p)) (upperThreshold (W Y p)) (upperThreshold (W R p)) →
  Submodule (upperThreshold (W Ω p)) (upperThreshold (W R p))
def G (U : Submodule Ω R) (f : ResidueSubmoduleFamily W ν Ω Y R) : Prop :=
  U.FG ∧ ∀ᶠ p in primesAtTop, ∀ [Corresponds (W Ω p) (W R p)] [Corresponds (W Y p) (W R p)] S', LevelFunction W S p S' → f p S' = residueImageSpan _ _ U
variable {W S} {U U' : Submodule Ω R} {f f' : ResidueSubmoduleFamily W ν Ω Y R}
theorem G.le (h : G W S U f) (h' : G W S U' f') (l : U ≤ U') :
    ∀ᶠ p in primesAtTop, ∀ [Corresponds (W Ω p) (W R p)] [Corresponds (W Y p) (W R p)] S', LevelFunction W S p S' → f p S' ≤ f' p S' := by
  filter_upwards [h.2, h'.2] with p a b _ _ S' d
  rw [a S' d, b S' d]; exact reduced_span_mono l
variable [boundedStrip Ω] [boundedStrip R] (reductionAxioms_holds : ReductionAxioms) (r : IntegralChangeOfBasis W)
include reductionAxioms_holds r
theorem G_of_finite_span {s : Set R} (n : s.Finite)
    (h : ∀ᶠ p in primesAtTop, ∀ [Corresponds (W Ω p) (W R p)] [Corresponds (W Y p) (W R p)] S', LevelFunction W S p S' → f p S' = span _ (residueImage2 _ '' s)) : G W S (span Ω s) f := by
  refine ⟨fg_span n, ?_⟩
  filter_upwards [h, (reductionAxioms_holds W r Ω R).2.2.1 s n] with p a b _ _ S' d
  rw [a S' d, b.1]
theorem mul44 (h : G W S U f) (h' : G W S U' f') : G W S (U * U') fun p _ _ S' => f p S' * f' p S' := by
  refine ⟨h.1.mul h'.1, ?_⟩
  filter_upwards [h.2, h'.2, ((reductionAxioms_holds W r Ω R).2.2.2 U U' h.1 h'.1).1] with p a b c _ _ S' d
  rw [a S' d, b S' d, c.1]
theorem G_sup (h : G W S U f) (h' : G W S U' f') : G W S (U ⊔ U') fun p _ _ S' => f p S' ⊔ f' p S' := by
  refine ⟨h.1.sup h'.1, ?_⟩
  filter_upwards [h.2, h'.2, ((reductionAxioms_holds W r Ω R).2.2.2 U U' h.1 h'.1).1] with p a b c _ _ S' d
  rw [a S' d, b S' d, c.2.1]
theorem G_pow (h : G W S U f) (n : ℕ) : G W S (U ^ n) fun p _ _ S' => f p S' ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, one_eq_span]
    exact G_of_finite_span reductionAxioms_holds r (Set.finite_singleton 1) (.of_forall fun p _ _ S' _ => by rw [pow_zero, one_eq_span, Set.image_singleton, reduce_one3])
  | succ n ih => simpa only [pow_succ] using mul44 reductionAxioms_holds r ih h
theorem map17 (h : G W S U f) (a : ℕ) : G W S (U.map (S.T a)) fun p _ _ S' => (f p S').map (S'.T a) := by
  obtain ⟨s, n, rfl⟩ := fg_def.1 h.1
  rw [map_span]
  refine G_of_finite_span reductionAxioms_holds r (n.image _) ?_
  filter_upwards [h.2, (reductionAxioms_holds W r Ω R).2.2.1 s n, (eventually_all_finite n).2 fun g _ => r.mem R g] with p b c m _ _ S' d
  rw [b S' d, c.1, map_span, Set.image_image, Set.image_image]
  refine congrArg _ (Set.image_congr fun g k => ?_)
  have i := inv_mem_of_reduce_ne_zero d.lam.2
  show S'.τ (S'.lam⁻¹ ^ a * residueImage2 _ g) = residueImage2 _ (S.τ (S.lam⁻¹ ^ a * g))
  rw [d.lam.1, ← reduce_inv2 d.lam.2, ← reduce_pow3 i, ← reduce_mul4 (pow_mem i a) (m g k), d.τ _ (mul_mem (pow_mem i a) (m g k))]
variable (S)
theorem G_V : G W S S.V fun _ _ _ S' => S'.V :=
  G_of_finite_span reductionAxioms_holds r (Set.finite_range _) (.of_forall fun p _ _ S' d => by rw [FrameSetup2.V, d.x, Set.range_comp])
theorem G_V_pow (n : ℕ) : G W S (S.V ^ n) fun _ _ _ S' => S'.V ^ n := G_pow reductionAxioms_holds r (G_V S reductionAxioms_holds r) n
theorem G_P : G W S S.P fun _ _ _ S' => S'.P :=
  G_of_finite_span reductionAxioms_holds r ((Set.finite_range _).insert 1) (.of_forall fun p _ _ S' d => by
    rw [FrameSetup2.P, d.y, Set.image_insert_eq, reduce_one3, ← Set.range_comp]
    exact congrArg (fun u => span _ (insert 1 (Set.range u))) (funext fun i => algebraMap_reduce _))
theorem G_scaled_image_span : G W S S.FiniteHeightLogJacobianCondition fun _ _ _ S' => S'.FiniteHeightLogJacobianCondition := by
  refine G_of_finite_span reductionAxioms_holds r (Set.finite_range _) ?_
  filter_upwards [eventually_all.2 fun i => r.mem R (S.φ (S.x i))] with p m _ _ S' d
  rw [FrameSetup2.FiniteHeightLogJacobianCondition, ← Set.range_comp]
  refine congrArg (fun u => span _ (Set.range u)) (funext fun i => ?_)
  rw [d.x, d.lam.1, Function.comp_apply, Function.comp_apply, d.φ, reduce_mul4 (mem_of_reduce_ne_zero d.lam.2) (m i)]
theorem G_E (n : ℕ) : ∀ a, G W S (S.E n a) fun _ _ _ S' => S'.E n a := by
  induction n with
  | zero => exact fun a => G_V_pow S reductionAxioms_holds r _
  | succ n ih => exact fun a => G_sup reductionAxioms_holds r (G_V_pow S reductionAxioms_holds r _) (map17 reductionAxioms_holds r (ih _) a)

end
end DerivationHeights.Frame2.ResidueBasis
namespace DerivationHeights.Frame2
open ResidueBasis Filter Submodule
theorem reduction_of_axioms (reductionAxioms_holds : ReductionAxioms) : ReductionPreservesFrame := fun W r ν a n e Ω Y R _ _ _ _ _ _ _ _ _ S ok hInput => by
  haveI := rat2
  obtain ⟨⟨D₁, f₁⟩, ⟨D₂, f₂⟩, D, f₃, hFrEq, hτ⟩ := ok.fr
  obtain ⟨g₀, hTauNe⟩ : ∃ g, S.τ g ≠ 0 := by_contra fun k => ok.right_base_of_compatible_forms.2.1 (LinearMap.ext fun g => by_contra fun z => k ⟨g, z⟩)
  obtain ⟨Δ, d1, d2, d3⟩ := hInput.del
  have fd : FiniteDimensional Y R := ⟨fg_def.2 ⟨_, Set.finite_range _, ok.bas.2.1⟩⟩
  have V := G_V_pow S reductionAxioms_holds r
  have c := Set.finite_le_nat ν.c
  filter_upwards [(residue_degree_trace_compat W r Ω Ω).2 _ _ _ f₁, (residue_degree_trace_compat W r Y Y).2 _ _ _ f₂, (residue_degree_trace_compat W r R R).2 _ _ _ f₃, eventually_trace_along_reduce _ r (hτ g₀ ▸ hTauNe),
    eventually_reduce_ne_zero r hFrEq, eventually_reduce_ne_zero r ok.right_base_of_compatible_forms.1, eventually_reduce_ne_zero r hTauNe, r.mem R g₀, eventually_reduce_ne_zero r d2, eventually_all.2 fun b => r.mem R (S.φ (S.z b)),
    (reductionAxioms_holds W r ℚ R).2.2.1 _ (Set.finite_range S.x), (reductionAxioms_holds W r Ω Y).2.2.1 _ (Set.finite_range S.y),
    (reductionAxioms_holds W r Y R).2.2.1 _ (Set.finite_range S.m), r.ind Y R _ _ ok.bas.1, (residue_degree_trace_compat W r Y R).1 fd, (V ν.d).2,
    (V _).le (mul44 reductionAxioms_holds r (G_P S reductionAxioms_holds r) (V _)) ok.int.1,
    (eventually_all_finite c).2 fun j _ => (V j).2.and (G_pow reductionAxioms_holds r (G_P S reductionAxioms_holds r) j).2,
    (G_scaled_image_span S reductionAxioms_holds r).le (V _) ok.right_base_of_compatible_forms.2.2.1, (V _).le (mul44 reductionAxioms_holds r (G_scaled_image_span S reductionAxioms_holds r) (V _)) ok.right_base_of_compatible_forms.2.2.2,
    (eventually_all_finite c).2 fun j k => (map17 reductionAxioms_holds r (mul44 reductionAxioms_holds r (V _) (G_E S reductionAxioms_holds r n a)) _).le
      (mul44 reductionAxioms_holds r (V j) (G_E S reductionAxioms_holds r n a)) (hInput.diagonal_equalizer_stable j k), (V e).2, (V (e + a - (ν.κ + 1))).2, (G_E S reductionAxioms_holds r n a).2]
    with p h1 h2 h3 h4 hUnit23 ul hInj37 sizeLogCost hDeltaMem8 hMemZ6 k1_2 hShiftedCoeffMem hCoeffMem40 hBase66 hReduce18 v1 v2 v3 hInitialBound4 hLast12 v6 hGenEq7 hSpanEq34 hRangeEq5 _ _ _ _ _ _
  obtain ⟨β, hScaledLe, hTagCapacity⟩ := h4
  obtain ⟨D', f', d'⟩ := h3
  have cm : ∀ x, β (algebraMap (upperThreshold (W Ω p)) _ x) = algebraMap _ _ x := fun x => by
    obtain ⟨x, -, rfl⟩ := reduce_surjective2 x
    rw [algebraMap_reduce, hScaledLe.2]; exact congrArg _ (S.φ.commutes x)
  let S' : FrameSetup2 ν (upperThreshold (W Ω p)) (upperThreshold (W Y p)) (upperThreshold (W R p)) := ⟨residueImage2 _ ∘ S.t, residueImage2 _ ∘ S.y, residueImage2 _ ∘ S.x, residueImage2 _ ∘ S.m, ⟨β, cm⟩, residueImage2 _ S.lam,
    ⟨⟨fun g => traceAlong β (g / residueImage2 _ (base_scale_input D (S.φ ∘ S.z))), fun x y => by rw [add_div, trace_along_add]⟩, fun x g => by
      show traceAlong β (x • g / _) = x • traceAlong β (g / _)
      rw [Algebra.smul_def, Algebra.smul_def, mul_div_assoc, ← trace_along_map_mul, cm]⟩⟩
  have d : LevelFunction W S p S' := ⟨rfl, rfl, hScaledLe.2, ⟨rfl, ul⟩, fun g m => by
    show traceAlong β (_ / _) = _
    rw [hτ, div_eq_mul_inv, div_eq_mul_inv, ← reduce_inv2 hUnit23, ← reduce_mul4 m (inv_mem_of_reduce_ne_zero hUnit23), (hTagCapacity _ (mul_mem m (inv_mem_of_reduce_ne_zero hUnit23))).2]⟩
  have e2 : Sum.elim (algebraMap (upperThreshold (W Ω p)) (upperThreshold (W Y p)) ∘ S'.t) S'.y = residueImage2 _ ∘ Sum.elim (algebraMap Ω Y ∘ S.t) S.y :=
    funext fun i => by cases i; exacts [algebraMap_reduce _, rfl]
  have hZEq : S'.z = residueImage2 _ ∘ S.z := by rw [FrameSetup2.z, e2]; exact funext fun i => algebraMap_reduce _
  have hValEq : base_scale_input D' (S'.φ ∘ S'.z) = residueImage2 _ (base_scale_input D (S.φ ∘ S.z)) := by
    rw [base_scale_input, base_scale_input, reduce_det (Matrix.of fun i j => D i ((S.φ ∘ S.z) j)) fun i j => (d' i _ (hMemZ6 j)).1, hZEq]
    exact congrArg Matrix.det (Matrix.ext fun i j => (congrArg (D' i) (d.φ _)).trans (d' i _ (hMemZ6 j)).2)
  have hBoundedSlope := fun U x => ((reductionAxioms_holds W r Ω R).2.1 p U x).1
  refine ⟨S', ⟨⟨expTower ok.tow.1, expTower ok.tow.2.1, expTower ok.tow.2.2⟩, ok.two, ⟨h1.imp fun _ h => h.1, ?_, D', ?_, ?_, fun g => ?_⟩, ?_, ?_,
    ⟨hBase66, ?_, fun l => ?_⟩, ⟨v2 S' d, fun j k g m => ?_⟩, ul, fun z => hInj37 ?_, hInitialBound4 S' d, hLast12 S' d⟩,
    ⟨hInput.le, fun j k => v6 j k S' d, residueImage2 _ Δ, ?_, hDeltaMem8, fun g m => ?_⟩, rfl, rfl, rfl, hRangeEq5 S' d⟩
  · rw [e2]; exact h2.imp fun _ h => h.1
  · rw [hZEq]; exact f'
  · rw [hValEq]; exact hUnit23
  · rw [hValEq]; rfl
  · rw [d.x, Set.range_comp (residueImage2 _), ← k1_2.1]
    rintro _ (rfl | ⟨i, rfl⟩)
    · rw [← reduce_one3]; exact reduce_mem_reduceSpan (ok.lin (.inl rfl))
    · rw [d.y, Function.comp_apply, Function.comp_apply, algebraMap_reduce]; exact reduce_mem_reduceSpan (ok.lin (.inr ⟨i, rfl⟩))
  · rw [d.y, Set.range_comp]; exact hShiftedCoeffMem.2 ok.top
  · show span _ (Set.range (residueImage2 _ ∘ S.m)) = ⊤
    rw [Set.range_comp, ← hCoeffMem40.1, ok.bas.2.1, lift_top2]
  · exact (v1 S' d).ge (reduce_mem_reduceSpan (ok.bas.2.2 l))
  · obtain ⟨g, m1, hgMem14, rfl⟩ := hBoundedSlope _ _ (((v3 j k).1 S' d).le m)
    rw [(hReduce18.2 g hgMem14).2, algebraMap_reduce]
    exact ((v3 j k).2 S' d).ge (reduce_mem_reduceSpan (ok.int.2 j k g m1))
  · rw [← d.τ _ sizeLogCost, z, LinearMap.zero_apply]
  · exact (hGenEq7 S' d).ge (reduce_mem_reduceSpan d1)
  · obtain ⟨g, m1, hgMem14, rfl⟩ := hBoundedSlope _ _ ((hRangeEq5 S' d).le m)
    rw [← reduce_mul4 (mem_of_reduce_ne_zero hDeltaMem8) hgMem14]
    exact (hSpanEq34 S' d).ge (reduce_mem_reduceSpan (d3 g m1))
end DerivationHeights.Frame2
