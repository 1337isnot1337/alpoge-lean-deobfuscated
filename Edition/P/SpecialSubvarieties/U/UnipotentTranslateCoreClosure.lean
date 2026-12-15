/- Reading edition
Defines the set of points whose unipotent translates all stay in a given set and proves
this core is closed and cut out compatibly, so closure data pass between reduced and full
settings.
-/

import P.SpecialSubvarieties.S.ShimuraComponentBoundDefinitions
import P.Shimura.F.FrameCoordinatesAndModerateGrowth
import P.Shimura.A.ArithmeticActionOnHermitianDomain

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.IsSaturated2
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3 MixedShimura3.S Set Siegel2.F
open MixedShimura3.productCoeff (nu2 unipotent_zero KernelTestBounds CharactersAgreeOn charactersAgree_of_exp_eq mem_weightTwo_of_mem_span ad_mulVec_mem_weightTwo ofReal_mem_weightSpace expTwoPiI_add)
open MixedShimura2 (hIdem4)
open Siegel4.FiniteIndexZilberPink (closed_iff2 subset_of_closed3)

section
variable {A : Type} {X : Set A} {𝓕 𝓖 : Set (A → ℂ)} {SubFamily ReducedFourVertexData : Set A → Prop} {c : ℕ}
theorem exists_minimal_coarser_subvariety (cl : ∀ W, Closed2 X 𝓖 W → Closed2 X 𝓕 W) {W} (w : Subvariety2 X 𝓕 W) :
    ∃ W', Subvariety2 X 𝓖 W' ∧ W ⊆ W' ∧ ∀ Z, Closed2 X 𝓖 Z → W ⊆ Z → W' ⊆ Z := by
  have k : ∀ Z, Closed2 X 𝓖 Z → W ⊆ Z → {x ∈ X | ∀ f ∈ {f ∈ 𝓖 | ∀ y ∈ W, f y = 0}, f x = 0} ⊆ Z := by
    rintro _ ⟨T, t, rfl⟩ s x m
    exact ⟨m.1, fun f u => m.2 f ⟨t u, fun y v => (s v).2 f u⟩⟩
  have s : W ⊆ {x ∈ X | ∀ f ∈ {f ∈ 𝓖 | ∀ y ∈ W, f y = 0}, f x = 0} := fun x m => ⟨subset_of_closed3 w.1 m, fun f u => u.2 x m⟩
  exact ⟨_, ⟨⟨_, fun _ u => u.1, rfl⟩, w.2.1.mono s, fun Y Z y z u =>
    (w.2.2 Y Z (cl Y y) (cl Z z) (s.trans u)).imp (k Y y) (k Z z)⟩, s, k⟩
theorem optimal_transfer_of_closed_le (cl : ∀ W, Closed2 X 𝓖 W → Closed2 X 𝓕 W) (hSubvar : ∀ W, Subvariety2 X 𝓖 W → Subvariety2 X 𝓕 W)
    (complexDimension2 : ∀ W, Subvariety2 X 𝓖 W → dim X 𝓕 W = dim X 𝓖 W + c ∧ BddAbove (chains2 X 𝓕 W)) (top : ReducedFourVertexData X)
    (s1 : ∀ S, ReducedFourVertexData S → SubFamily S ∧ Subvariety2 X 𝓖 S) (s2 : ∀ S W, SubFamily S → Subvariety2 X 𝓖 W → W ⊆ S → ReducedFourVertexData S) {V W} (v : Closed2 X 𝓖 V)
    (o : Optimal2 X 𝓖 ReducedFourVertexData V W) : Optimal2 X 𝓕 SubFamily V W := by
  have sd : ∀ Y Y', W ⊆ Y → Y ⊆ Y' → Y' ⊆ X → (∀ Z, Closed2 X 𝓖 Z → Y ⊆ Z → Y' ⊆ Z) →
      sInf {n | ∃ S, SubFamily S ∧ Y ⊆ S ∧ dim X 𝓕 S = n} = sInf {n | ∃ S, ReducedFourVertexData S ∧ Y' ⊆ S ∧ dim X 𝓖 S = n} + c := fun Y Y' a b x k => by
    obtain ⟨S, p, q, e⟩ := Nat.sInf_mem (s := {n | ∃ S, ReducedFourVertexData S ∧ Y' ⊆ S ∧ dim X 𝓖 S = n}) ⟨_, X, top, x, rfl⟩
    obtain ⟨S', p', q', e'⟩ := Nat.sInf_mem (s := {n | ∃ S, SubFamily S ∧ Y ⊆ S ∧ dim X 𝓕 S = n}) ⟨_, X, (s1 X top).1, b.trans x, rfl⟩
    have t := s2 S' W p' o.1 (a.trans q')
    refine le_antisymm (Nat.sInf_le ⟨S, (s1 S p).1, b.trans q, by rw [(complexDimension2 S (s1 S p).2).1, e]⟩) ?_
    rw [← e', (complexDimension2 S' (s1 S' t).2).1]
    refine Nat.add_le_add_right (Nat.sInf_le ?_) c
    exact ⟨S', t, k S' (s1 S' t).2.1 q', rfl⟩
  refine ⟨hSubvar W o.1, o.2.1, fun W' w l m => ?_⟩
  obtain ⟨W'', u1, hSubset, hCover⟩ := exists_minimal_coarser_subvariety cl w
  have := o.2.2 W'' u1 (l.trans_subset hSubset) (hCover V v m)
  have d : dim X 𝓕 W' ≤ dim X 𝓕 W'' := csSup_le_csSup' (complexDimension2 _ u1).2 (Siegel4.FiniteIndexZilberPink.chains_mono hSubset)
  unfold Siegel2.F.sectionMassDefect at this ⊢
  rw [sd W W subset_rfl subset_rfl (subset_of_closed3 o.1.1) fun _ _ => id, sd W' W'' l.1 hSubset (subset_of_closed3 u1.1) hCover, (complexDimension2 W o.1).1]
  rw [(complexDimension2 _ u1).1] at d
  omega
end

variable {n k δ : ℕ} {D : ActionCompatibilityData n} {μ₀ μ s : Vec2 n ℂ} {Γ : Subgroup (IntGL n)} {W Y Z S : Set (Vec2 n ℂ)} {F : Vec2 n ℂ → ℂ}
  {σ : Finset (Vec2 n ℚ)} {f : Vec2 n ℚ → MixedShimura3.Frame2 D μ₀ → ℂ} {B : MixedShimura3.Frame2 D μ₀}
abbrev hShiftIndep2 (D : ActionCompatibilityData n) : Submodule ℂ (Vec2 n ℂ) := MixedShimura2.spanOver2 ℂ (D.u : Set (Vec2 n ℚ))
def invariantDomainSlice (D : ActionCompatibilityData n) (μ₀ : Vec2 n ℂ) (Z : Set (Vec2 n ℂ)) : Set (Vec2 n ℂ) := {μ ∈ MixedShimura3.hermitianDomain2 D μ₀ | ∀ s ∈ hShiftIndep2 D, nu2 D (-s) *ᵥ μ ∈ Z}
theorem core_subset : invariantDomainSlice D μ₀ Z ⊆ Z := fun μ m => by simpa [unipotent_zero] using m.2 0 (zero_mem _)
theorem subset_core_of_stable (w : W ⊆ MixedShimura3.hermitianDomain2 D μ₀) (h : HasLocalProductExpansion.IsStableUnderUnipotentAction D W) (l : W ⊆ Z) : W ⊆ invariantDomainSlice D μ₀ Z :=
  fun μ m => ⟨w m, fun _ u => l (h _ (neg_mem u) μ m)⟩
theorem exists_translate_not_mem_of_not_core (m : μ ∈ MixedShimura3.hermitianDomain2 D μ₀) (h : μ ∉ invariantDomainSlice D μ₀ Z) : ∃ s ∈ hShiftIndep2 D, nu2 D (-s) *ᵥ μ ∉ Z := by
  by_contra! h'; exact h ⟨m, h'⟩
theorem parameterFiber {χ} {f : MixedShimura3.Frame2 D μ₀ → ℂ} (h : MixedShimura3.IsForm2 D.trivialValue2 μ₀ Γ k χ f) : MixedShimura3.IsForm2 D μ₀ Γ k χ f := ⟨h.1, h.2, h.3, h.4, h.5⟩
theorem homogeneous_vanishes_at_point (h : CutOutInWeight2 D μ₀ Γ δ Z) : CutOutInWeight2 D.trivialValue2 μ₀ Γ δ Z := h.imp fun _ t => ⟨fun _ y =>
  let ⟨k, l, σ, f, p, q⟩ := t.1 y
  ⟨k, l, σ, f, fun χ o => ⟨(p χ o).1, ⟨(p χ o).2.1.1, (p χ o).2.1.2, (p χ o).2.1.3, (p χ o).2.1.4, (p χ o).2.1.5⟩, fun _ _ x v => by
    rw [(Submodule.mem_bot _).1 v, dotProduct_zero, dotProduct_zero]⟩, q⟩, t.2⟩
theorem ad_mulVec_eq_self_of_period (h : μ ∈ MixedShimura3.periodPoints2 D) (u : s ∈ G D ℂ 2) : ad D.L ℂ s *ᵥ μ = s := by
  obtain ⟨J, v, t, h, hvMem, ht, rfl⟩ := h
  have v1 : permutationTags v ∈ G D ℂ 1 := ofReal_mem_weightSpace hvMem
  have e : (1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2).map ofReal =
      1 + ad D.L ℂ (permutationTags v) + (2 : ℂ)⁻¹ • (ad D.L ℂ (permutationTags v) * ad D.L ℂ (permutationTags v)) := by
    have a : ofRealHom.mapMatrix (ad D.L ℝ v) = ad D.L ℂ (permutationTags v) := MixedShimura3.S.ad_map_ringHom ofRealHom v
    show ofRealHom.mapMatrix _ = _
    rw [map_add, map_add, map_one, mapMatrix_inv_two_smul, map_pow, a, pow_two]
  have z : ∀ x, ad D.L ℂ s *ᵥ ad D.L ℂ (permutationTags v) *ᵥ x = 0 := fun x => by
    rw [base_scale_input, ad_grade_two_one_eq_zero u v1, ad_zero, zero_mulVec, ad_mulVec_eq_zero v1 (ad_mulVec_mem_weightTwo u x), add_zero]
  have j : ad D.L ℂ s *ᵥ permutationTags J = 0 := by
    have : ∀ x ∈ G D ℝ 2, ad D.L ℂ (permutationTags J) *ᵥ permutationTags x = 0 := fun x m => by
      have := congrArg (fun y : Vec2 n ℝ => ofRealHom ∘ y) (h.2.2.2 x m)
      simp only [HasLocalProductExpansion.map_comp_mulVec, HasLocalProductExpansion.ad_map_ringHom] at this
      exact this.trans (funext fun _ => ofReal_zero)
    obtain ⟨p, p1, q, hqMem, rfl⟩ := MixedShimura3.productCoeff.exists_real_imaginary_decomposition u
    rw [ad_mul_vec_antisymm, mulVec_add, mulVec_smul, this p p1, this q hqMem, smul_zero, add_zero, neg_zero]
  rw [e, show (fun i => -I * J i - D.w i / 2 : Vec2 n ℂ) = (-I) • permutationTags J - (2 : ℂ)⁻¹ • splitting_map ℂ D.w from funext fun i => by
    simp [permutationTags, MixedShimura3.splitting_map, div_eq_inv_mul], ← mulVec_mulVec, add_mulVec, one_mulVec, mulVec_add, ad_grade_two_two_eq_zero u (ad_mulVec_mem_weightTwo ht _), add_zero, add_mulVec,
    add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_add, mulVec_smul, z, z, smul_zero, add_zero, add_zero,
    mulVec_sub, mulVec_smul, mulVec_smul, j, ad_mulVec_grading_vector u]
  simp [smul_smul]
theorem heightLeftTail_of_bot (aut : MixedShimura3.domainAutomorphismProperties) (p : μ₀ ∈ MixedShimura3.periodPoints2 D) (h : MixedShimura3.IsSpecialSet D μ₀ Γ S) : MixedShimura3.IsSpecialSet D.trivialValue2 μ₀ Γ S :=
  (HasLocalProductExpansion.isSpecial_iff_orbit_subdomain (D := D.trivialValue2) aut p).2 (((HasLocalProductExpansion.isSpecial_iff_orbit_subdomain aut p).1 h).imp fun _ u => ⟨⟨u.1.1, bot_le⟩, u.2⟩)
theorem left_tail_of_bot_of_stable (aut : MixedShimura3.domainAutomorphismProperties) (p : μ₀ ∈ MixedShimura3.periodPoints2 D) (a : MixedShimura3.IsArithmeticSubgroup D μ₀ Γ) (h : MixedShimura3.IsSpecialSet D.trivialValue2 μ₀ Γ S) (w : HasLocalProductExpansion.IsStableUnderUnipotentAction D W) (m : μ ∈ W)
    (d : μ ∈ MixedShimura3.hermitianDomain2 D μ₀) (l : W ⊆ S) : MixedShimura3.IsSpecialSet D μ₀ Γ S := by
  obtain ⟨U, u, t, rfl⟩ := (HasLocalProductExpansion.isSpecial_iff_orbit_subdomain (D := D.trivialValue2) aut p).1 h
  refine (HasLocalProductExpansion.isSpecial_iff_orbit_subdomain aut p).2 ⟨U, ⟨u.1, fun x v => ?_⟩, t, rfl⟩
  have x1 : splitting_map ℂ x ∈ hShiftIndep2 D := Submodule.subset_span ⟨x, v, rfl⟩
  choose γ g y theta_mem_projective_cone y2 using fun t : ℂ => l (w _ (Submodule.smul_mem _ t x1) μ m)
  have : Countable (IntGL n) := Function.Injective.countable (β := Fin n → Fin n → ℤ) (Units.val_injective (α := SquareMatrix n ℤ))
  have : Uncountable ℂ := ofReal_injective.uncountable
  obtain ⟨t, t', e, ne⟩ := Function.not_injective_iff.1 (not_injective_uncountable_countable γ)
  have e2 : (t - t') • splitting_map ℂ x = y t - y t' := by
    have k : ∀ t, HasLocalProductExpansion.ac (γ t) (y t) = μ + t • splitting_map ℂ x := fun t => by
      rw [← y2, add_mulVec, one_mulVec, ad_mulVec_eq_self_of_period (connectedComponentIn_subset _ _ d) (mem_weightTwo_of_mem_span (Submodule.smul_mem _ t x1))]
    have f := HasLocalProductExpansion.IsIntegralAutomorph.perm_apply_eq_of_fixes_torsion (a.1 _ (inv_mem (g t))) (mem_weightTwo_of_mem_span x1)
    rw [← HasLocalProductExpansion.act_inv_act (γ t) (y t), ← HasLocalProductExpansion.act_inv_act (γ t') (y t'), k, k, ← e, HasLocalProductExpansion.ac, HasLocalProductExpansion.ac, ← mulVec_sub, add_sub_add_left_eq_sub,
      ← sub_smul, mulVec_smul, f]
  have hSplitMem : splitting_map ℂ x ∈ MixedShimura2.spanOver2 ℂ (U : Set (Vec2 n ℚ)) :=
    (Submodule.smul_mem_iff _ (sub_ne_zero.2 ne)).1 (e2 ▸ sub_mem (theta_mem_projective_cone t).2 (theta_mem_projective_cone t').2)
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  have := mem_span_iff_functionals.1 hSplitMem φ
  rwa [show φ ∘ splitting_map ℂ x = x from funext fun i => LinearMap.congr_fun hφ (x i)] at this

variable (c : KernelTestBounds D μ₀)
include c
theorem shift (p : ∀ χ ∈ σ, MixedShimura3.IsForm2 D μ₀ Γ k χ (f χ)) (q : ∀ μ B, MixedShimura3.IsAdaptedFrame2 D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ σ, f χ B = 0))
    (y : MixedShimura3.IsAdaptedFrame2 D μ₀ μ B) (u : s ∈ hShiftIndep2 D) : F (nu2 D (-s) *ᵥ μ) = 0 ↔ ∑ χ ∈ σ, hIdem4 (splitting_map ℂ χ ⬝ᵥ s) * f χ B = 0 :=
  (q _ _ (c.isFrame_unipotent_shift (mem_weightTwo_of_mem_span u) y)).trans (Eq.to_iff (congrArg (· = 0) (Finset.sum_congr rfl fun χ v => (p χ v).index s (mem_weightTwo_of_mem_span u) _ _ y)))
theorem split (p : ∀ χ ∈ σ, MixedShimura3.IsForm2 D μ₀ Γ k χ (f χ)) (q : ∀ μ B, MixedShimura3.IsAdaptedFrame2 D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ σ, f χ B = 0))
    (m : μ ∈ MixedShimura3.hermitianDomain2 D μ₀) (u : s ∈ hShiftIndep2 D) (ne : F (nu2 D (-s) *ᵥ μ) ≠ 0) : ∃ σ' ⊆ σ, (∀ χ ∈ σ', ∀ χ' ∈ σ', CharactersAgreeOn D χ χ') ∧
      ∃ Φ : Vec2 n ℂ → ℂ, (∀ μ B, MixedShimura3.IsAdaptedFrame2 D μ₀ μ B → (Φ μ = 0 ↔ ∑ χ ∈ σ', f χ B = 0)) ∧ Φ μ ≠ 0 ∧
        ∀ μ' ∈ MixedShimura3.hermitianDomain2 D μ₀, (∀ s ∈ hShiftIndep2 D, F (nu2 D (-s) *ᵥ μ') = 0) → Φ μ' = 0 := by
  classical
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Vec2 n ℚ → Multiplicative (hShiftIndep2 D) →* ℂ, ∀ χ s, ψ χ s = hIdem4 (splitting_map ℂ χ ⬝ᵥ s.toAdd.1) :=
    ⟨fun χ => ⟨⟨fun s => hIdem4 (splitting_map ℂ χ ⬝ᵥ s.toAdd.1), by simp [hIdem4]⟩, fun s t => by simp [expTwoPiI_add]⟩, fun _ _ => rfl⟩
  have hCharSum : ∀ (t : Multiplicative (hShiftIndep2 D)) B, ∑ χ ∈ σ, hIdem4 (splitting_map ℂ χ ⬝ᵥ t.toAdd.1) * f χ B =
      ∑ j ∈ σ.image ψ, (∑ χ ∈ σ with ψ χ = j, f χ B) * j t := fun t B => by
    rw [← Finset.sum_fiberwise_of_maps_to (fun χ o => Finset.mem_image_of_mem ψ o : ∀ χ ∈ σ, ψ χ ∈ σ.image ψ)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun χ v => by rw [← (Finset.mem_filter.1 v).2, hψ, mul_comm]
  obtain ⟨B, y⟩ := c.ex μ m
  obtain ⟨j, o, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hCharSum (.ofAdd ⟨s, u⟩) B).symm.trans_ne (mt (shift c p q y u).2 ne))
  have hPairwise5 : ∀ χ ∈ σ.filter (ψ · = j), ∀ χ' ∈ σ.filter (ψ · = j), CharactersAgreeOn D χ χ' := fun χ v χ' v' => charactersAgree_of_exp_eq fun s u =>
    (hψ χ (.ofAdd ⟨s, u⟩)).symm.trans (by rw [(Finset.mem_filter.1 v).2.trans (Finset.mem_filter.1 v').2.symm, hψ]; rfl)
  obtain ⟨χ₁, hChiMem, e1⟩ := Finset.mem_image.1 o
  obtain ⟨Φ, -, a2⟩ := c.forms2 (Γ := Γ) (k := k) (χ := χ₁) (F := ∑ χ ∈ σ with ψ χ = j, f χ) (sum_mem fun χ v =>
    Submodule.subset_span ⟨χ, p χ (Finset.mem_filter.1 v).1, hPairwise5 χ v χ₁ (Finset.mem_filter.2 ⟨hChiMem, e1⟩)⟩)
  simp only [Finset.sum_apply] at a2
  refine ⟨_, Finset.filter_subset _ _, hPairwise5, Φ, a2, mt (a2 μ B y).1 (left_ne_zero_of_mul ne), fun μ' m' z => ?_⟩
  obtain ⟨B', y'⟩ := c.ex μ' m'
  refine (a2 μ' B' y').2 (linearIndependent_iff'.1 (linearIndependent_monoidHom _ ℂ) _ (fun j => ∑ χ ∈ σ with ψ χ = j, f χ B')
    (funext fun t => ?_) _ o)
  rw [Finset.sum_apply]
  exact (hCharSum t B').symm.trans ((shift c p q y' t.toAdd.2).1 (z _ t.toAdd.2))
theorem core_closed_of_bot_closed (h : Closed2 (MixedShimura3.hermitianDomain2 D μ₀) (MixedShimura3.forms2 D.trivialValue2 μ₀ Γ) Z) : Closed2 (MixedShimura3.hermitianDomain2 D μ₀) (MixedShimura3.forms2 D μ₀ Γ) (invariantDomainSlice D μ₀ Z) :=
  closed_iff2.2 ⟨fun _ m => m.1, fun μ m z => by
    obtain ⟨s, u, t⟩ := exists_translate_not_mem_of_not_core m z
    obtain ⟨F, ⟨k, σ, f, p, q⟩, b2, first_index_card_le_two_pow_T⟩ := (closed_iff2.1 h).2 _ (c.domainStable μ m _ (neg_mem (mem_weightTwo_of_mem_span u))) t
    obtain ⟨σ', l, hPairwise5, Φ, a1, a2, a3⟩ := split (D := D) c (f := f) (fun χ v => parameterFiber (p χ v).1) q m u b2
    exact ⟨Φ, ⟨k, σ', f, fun χ v => ⟨parameterFiber (p χ (l v)).1, hPairwise5 χ v⟩, a1⟩, a2, fun μ' m' => a3 μ' m'.1 fun s u => first_index_card_le_two_pow_T _ (m'.2 s u)⟩⟩
theorem core_cut_out_of_bot (h : CutOutInWeight2 D.trivialValue2 μ₀ Γ δ Z) : CutOutInWeight2 D μ₀ Γ δ (invariantDomainSlice D μ₀ Z) :=
  (closed_iff2 (X := MixedShimura3.hermitianDomain2 D μ₀) (𝓕 := formsLe2 D μ₀ Γ δ)).2 ⟨fun _ m => m.1, fun μ m z => by
    obtain ⟨s, u, t⟩ := exists_translate_not_mem_of_not_core m z
    obtain ⟨F, ⟨k, kl, σ, f, p, q⟩, b2, first_index_card_le_two_pow_T⟩ := ((closed_iff2 (X := MixedShimura3.hermitianDomain2 D μ₀) (𝓕 := formsLe2 D.trivialValue2 μ₀ Γ δ)).1 h).2 _
      (c.domainStable μ m _ (neg_mem (mem_weightTwo_of_mem_span u))) t
    obtain ⟨σ', l, hPairwise5, Φ, a1, a2, a3⟩ := split (D := D) c (f := f) (fun χ v => parameterFiber (p χ v).2.1) q m u b2
    exact ⟨Φ, ⟨k, kl, σ', f, fun χ v => ⟨(p χ (l v)).1, parameterFiber (p χ (l v)).2.1, hPairwise5 χ v⟩, a1⟩, a2,
      fun μ' m' => a3 μ' m'.1 fun s u => first_index_card_le_two_pow_T _ (m'.2 s u)⟩⟩
theorem core_union_subset_union (y : Closed2 (MixedShimura3.hermitianDomain2 D μ₀) (MixedShimura3.forms2 D.trivialValue2 μ₀ Γ) Y) (z : Closed2 (MixedShimura3.hermitianDomain2 D μ₀) (MixedShimura3.forms2 D.trivialValue2 μ₀ Γ) Z)
    (m : μ ∈ invariantDomainSlice D μ₀ (Y ∪ Z)) : μ ∈ invariantDomainSlice D μ₀ Y ∪ invariantDomainSlice D μ₀ Z := by
  by_contra h
  obtain ⟨s, u, t⟩ := exists_translate_not_mem_of_not_core m.1 (mt Or.inl h)
  obtain ⟨s', u', t'⟩ := exists_translate_not_mem_of_not_core m.1 (mt Or.inr h)
  obtain ⟨B, b⟩ := c.ex μ m.1
  have L : ∀ t : ℂ, s + t • (s' - s) ∈ hShiftIndep2 D := fun t => add_mem u (Submodule.smul_mem _ t (sub_mem u' u))
  have k : ∀ {Y}, Closed2 (MixedShimura3.hermitianDomain2 D μ₀) (MixedShimura3.forms2 D.trivialValue2 μ₀ Γ) Y → ∀ t₀ : ℂ, nu2 D (-(s + t₀ • (s' - s))) *ᵥ μ ∉ Y → ∃ φ : ℂ → ℂ,
      AnalyticOnNhd ℂ φ univ ∧ φ t₀ ≠ 0 ∧ ∀ t, nu2 D (-(s + t • (s' - s))) *ᵥ μ ∈ Y → φ t = 0 := fun y t₀ n => by
    obtain ⟨F, ⟨k, σ, f, p, q⟩, b2, first_index_card_le_two_pow_T⟩ := (closed_iff2.1 y).2 _ (c.domainStable μ m.1 _ (neg_mem (mem_weightTwo_of_mem_span (L t₀)))) n
    have sh := fun t => shift (D := D) c (f := f) (fun χ v => parameterFiber (p χ v).1) q b (L t)
    refine ⟨fun t => ∑ χ ∈ σ, hIdem4 (splitting_map ℂ χ ⬝ᵥ (s + t • (s' - s))) * f χ B, fun t _ => Differentiable.analyticAt ?_ t,
      mt (sh t₀).2 b2, fun t v => (sh t).1 (first_index_card_le_two_pow_T _ v)⟩
    simp only [hIdem4, dotProduct_add, dotProduct_smul, smul_eq_mul]
    fun_prop
  obtain ⟨φ, a1, a2, a3⟩ := k y 0 (by rwa [zero_smul, add_zero])
  obtain ⟨φ', hPhiSpec, b2, first_index_card_le_two_pow_T⟩ := k z 1 (by rwa [one_smul, add_sub_cancel])
  rcases a1.eq_zero_or_eq_zero_of_mul_eq_zero hPhiSpec (fun t _ => mul_eq_zero.2 ((m.2 _ (L t)).imp (a3 t) (first_index_card_le_two_pow_T t))) isPreconnected_univ
    with o | o
  exacts [a2 (o 0 trivial), b2 (o 1 trivial)]
theorem subvariety_of_bot (a : MixedShimura3.IsArithmeticSubgroup D μ₀ Γ) (w : Subvariety2 (MixedShimura3.hermitianDomain2 D μ₀) (MixedShimura3.forms2 D μ₀ Γ) W) :
    Subvariety2 (MixedShimura3.hermitianDomain2 D μ₀) (MixedShimura3.forms2 D.trivialValue2 μ₀ Γ) W :=
  have h := (c.closed_iff_bot_closed_and_hull a W).1 w.1
  ⟨h.1, w.2.1, fun _ _ y z l => (w.2.2 _ _ (core_closed_of_bot_closed c y) (core_closed_of_bot_closed c z) fun _ m =>
    core_union_subset_union c y z (subset_core_of_stable (subset_of_closed3 w.1) (HasLocalProductExpansion.stable_of_hull_eq h.2) l m)).imp (·.trans core_subset) (·.trans core_subset)⟩

end ShimuraComponentBounds.IsSaturated2
