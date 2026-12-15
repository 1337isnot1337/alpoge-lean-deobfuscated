/- Reading edition
Develops a bound on separated finite subsets, proving monotonicity and local-to-global
properties, and shows degenerate loci pulled back along compatible definable maps form
closed sets.
-/

import P.PureShimura.P.ProductDecompositionOfPeriodData
import P.PureShimura.Z.ZilberPinkReductionStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteCoords
open Matrix Set PureShimura2.HasLocalProductExpansion PureShimura2.LinearGroup PureShimura2.LinearGroup.isChartPlace MvPolynomial
open Siegel4.FiniteIndexZilberPink (closed_iff2 subset_of_closed3)
open Siegel2.F (coordForm IsOptimalAt)

section
variable {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {𝓕 : Set (A → ℂ)} {c c' δ : ℕ} {V V' : Set A}
theorem SeparatedCountBound.mono (h : SeparatedCountBound θ c V) (l : V' ⊆ V) : SeparatedCountBound θ c V' := fun S a => h S (a.trans l)
theorem SeparatedCountBound.le (h : SeparatedCountBound θ c V) (l : c ≤ c') : SeparatedCountBound θ c' V := fun S a b => (h S a b).trans l
theorem fewOptimal_of_local (h : ∀ p ∈ V, SeparatedCountBound θ c V) : SeparatedCountBound θ c V := fun S a =>
  S.eq_empty_or_nonempty.elim (fun z _ => by simp [z]) fun ⟨p, u⟩ => h p (a u) S a
theorem SeparatedCountBound.union2 (h : SeparatedCountBound θ c V) (h' : SeparatedCountBound θ c' V') : SeparatedCountBound θ (c + c') (V ∪ V') := fun S a b => by
  classical
  rw [← Finset.card_filter_add_card_filter_not (s := S) (· ∈ V)]
  have k := fun (P : A → Prop) p (u : p ∈ S.filter P) q (w : q ∈ S.filter P) => b p (Finset.mem_filter.1 u).1 q (Finset.mem_filter.1 w).1
  exact add_le_add (h _ (fun _ u => (Finset.mem_filter.1 u).2) (k _))
    (h' _ (fun _ u => (a (Finset.mem_filter.1 u).1).resolve_left (Finset.mem_filter.1 u).2) (by convert k fun p => p ∉ V))
theorem exists_subvariety_minimal_failure (n1 : Siegel2.F.hNPos4) (n : Siegel2.F.NoetherianClosedSystem X 𝓕) {T : Set A → Prop} (t0 : T ∅) (t1 : ∀ Y Z W, T Y → T Z → W ⊆ Y ∪ Z → T W)
    (v : Siegel2.F.Closed2 X 𝓕 V) (h : ¬ T V) :
    ∃ W ⊆ V, Siegel2.F.Subvariety2 X 𝓕 W ∧ ∀ W', Siegel2.F.Closed2 X 𝓕 W' → ¬ W ⊆ W' → ¬ T (W \ W') := by
  obtain ⟨W, ⟨a, b, c⟩, m⟩ := n.wf {W | Siegel2.F.Closed2 X 𝓕 W ∧ W ⊆ V ∧ ¬ T W} ⟨V, v, subset_rfl, h⟩ fun _ u => u.1
  have k : ∀ Y, Siegel2.F.Closed2 X 𝓕 Y → ¬ W ⊆ Y → T (W ∩ Y) := fun Y y z => by_contra fun t =>
    z ((m ⟨(n1 _ _ _ n).1 W Y a y, inter_subset_left.trans b, t⟩ inter_subset_left).trans inter_subset_right)
  exact ⟨W, b, ⟨a, nonempty_iff_ne_empty.2 fun z => c (z ▸ t0), fun Y Z y z l => by_contra fun t => c (t1 _ _ _
    (k Y y (not_or.1 t).1) (k Z z (not_or.1 t).2) fun p u => (l u).imp (And.intro u) (And.intro u))⟩,
    fun Y y z t => c (t1 _ _ _ (k Y y z) t (inter_union_diff W Y).ge)⟩
variable (θ δ) in
def DegreeDependent {r : ℕ} (y : Fin r → A) : Prop :=
  ∀ P : Fin r → MvPolynomial κ ℂ, (∀ i, (P i).IsHomogeneous δ) → (of fun i l => eval (θ (y l)) (P i)).det = 0
theorem hull2 [Fintype κ] (δ : ℕ) : ∃ μ : ℕ, ∀ V, CutOutInWeight2 X θ δ V → ∃ r ≤ μ, ∃ y : Fin r → A, (∀ l, y l ∈ X) ∧
    V = {p ∈ X | DegreeDependent θ δ (Fin.cons p y : Fin (r + 1) → A)} := by
  refine ⟨Module.finrank ℂ (restrictTotalDegree κ ℂ δ), fun V ⟨T, t, e⟩ => ?_⟩
  have hFinrankUpper : Module.finrank ℂ (restrictTotalDegree κ ℂ δ) ∈ upperBounds {r | ∃ y : Fin r → A, (∀ l, y l ∈ V) ∧ ¬ DegreeDependent θ δ y} := by
    rintro r ⟨y, -, d⟩
    obtain ⟨P, d⟩ := not_forall.1 d
    obtain ⟨p, d⟩ := Classical.not_imp.1 d
    simpa using (LinearIndependent.of_comp (v := fun i => (⟨P i, (mem_restrictTotalDegree _ _ _).2 (p i).totalDegree_le⟩ :
      restrictTotalDegree κ ℂ δ)) ((LinearMap.pi fun l => (aeval (θ (y l))).toLinearMap).comp (Submodule.subtype _))
      (linearIndependent_rows_of_det_ne_zero d)).fintype_card_le_finrank
  have m := Nat.sSup_mem (s := {r | ∃ y : Fin r → A, (∀ l, y l ∈ V) ∧ ¬ DegreeDependent θ δ y}) ⟨0, Fin.elim0, nofun, fun d => one_ne_zero (det_fin_zero.symm.trans (d Fin.elim0 nofun))⟩ ⟨_, hFinrankUpper⟩
  obtain ⟨y, a, d⟩ := id m
  refine ⟨_, hFinrankUpper m, y, fun l => (e.le (a l)).1, Subset.antisymm (fun p u => ⟨(e.le u).1, by_contra fun z =>
    (Nat.lt_succ_self _).not_ge (le_csSup ⟨_, hFinrankUpper⟩ ⟨_, Fin.cases u a, z⟩)⟩) fun p u => e.ge ⟨u.1, fun Q q => by_contra fun z =>
      d fun P w => ?_⟩⟩
  have := u.2 (Fin.cons Q P) (Fin.cases (t Q q) w)
  rw [det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun l _ => by simp [(e.le (a l)).2 Q q], add_zero] at this
  exact (mul_eq_zero.1 this).resolve_left (by simpa using z)
end

variable {D D' E : Datum2} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {κ : Type} [Fintype κ] {θ : Vec2 D'.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)}
  {𝓕 : Set (Vec2 D.n ℝ → ℂ)} {𝓖 : Set (Vec2 E.n ℝ → ℂ)} {δ r : ℕ}
structure CompatibleMorphism (D D' : Datum2) (π : Vec2 D.n ℝ → Vec2 D'.n ℝ) : Prop where
  mem : ∀ x ∈ D.X, π x ∈ D'.X
  hFinMod : ∀ f ∈ D'.polynomialGrowthFunctions, (fun x => f (π x)) ∈ D.polynomialGrowthFunctions
  eqv : ∀ γ ∈ D.level2 3, ∃ β ∈ D'.level2 3, ∀ x, π (act2 γ x) = act2 β (π x)
theorem CompatibleMorphism.comp {π ρ} (a : CompatibleMorphism D D' π) (b : CompatibleMorphism E D ρ) : CompatibleMorphism E D' fun z => π (ρ z) :=
  ⟨fun z u => a.mem _ (b.mem z u), fun f u => b.hFinMod _ (a.hFinMod f u), fun γ u =>
    let ⟨β, w, k⟩ := b.eqv γ u; (a.eqv β w).imp fun _ t => ⟨t.1, fun z => (congrArg π (k z)).trans (t.2 _)⟩⟩
variable (v : Environment)
include v
theorem projections_compatible (h : IsProductDatum e) : CompatibleMorphism E D (fun z i => z (e (.inl i))) ∧ CompatibleMorphism E D' fun z i => z (e (.inr i)) := by
  refine ⟨⟨fun z u => ?_, fun _ => growth_pullback_left h v.ch, fun γ u => ?_⟩, fun z u => ?_, fun _ => growth_pullback_right h v.ch, fun γ u => ?_⟩
  · obtain ⟨x, y, rfl⟩ := exists_concat_eq e z
    exact (concat_left_part x y).symm ▸ ((concat_mem_domain_iff h x y).1 u).1
  · obtain ⟨α, a, β, -, rfl⟩ := (level_three_isProduct h v γ).1 u
    exact ⟨α, a, fun z => by obtain ⟨x, y, rfl⟩ := exists_concat_eq e z; rw [action_pair_concat, concat_left_part, concat_left_part]⟩
  · obtain ⟨x, y, rfl⟩ := exists_concat_eq e z
    exact (concat_right_part x y).symm ▸ ((concat_mem_domain_iff h x y).1 u).2
  · obtain ⟨α, -, β, a, rfl⟩ := (level_three_isProduct h v γ).1 u
    exact ⟨β, a, fun z => by obtain ⟨x, y, rfl⟩ := exists_concat_eq e z; rw [action_pair_concat, concat_right_part, concat_right_part]⟩
theorem scale2 (D' : Datum2) (r : ℕ) : ∃ (D : Datum2) (π : Fin r → Vec2 D.n ℝ → Vec2 D'.n ℝ), (∀ l, CompatibleMorphism D D' (π l)) ∧
    ∀ y : Fin r → Vec2 D'.n ℝ, (∀ l, y l ∈ D'.X) → ∃ x ∈ D.X, (fun l => π l x) = y := by
  induction r with
  | zero => exact ⟨D', Fin.elim0, nofun, fun _ _ => ⟨_, base_proof D', funext nofun⟩⟩
  | succ r ih =>
    obtain ⟨D, π, a, b⟩ := ih
    obtain ⟨E, e, h⟩ := posDef_succ_smul_sub_of_form_le D D'
    refine ⟨E, Fin.cons (fun z i => z (e (.inr i))) fun l z => π l fun i => z (e (.inl i)),
      Fin.cases (projections_compatible v h).2 fun l => (a l).comp (projections_compatible v h).1, fun y u => ?_⟩
    obtain ⟨x, w, k⟩ := b (fun l => y l.succ) fun l => u _
    exact ⟨_, (concat_mem_domain_iff h x _).2 ⟨w, u 0⟩, funext (Fin.cases (concat_right_part _ _) fun l => (congrArg (π l) (concat_left_part _ _)).trans (congrFun k l))⟩
variable (B : D'.Base 3 θ 𝒯) (a : ArithmeticFamilyModel D (D.level2 3) 𝓕)
include B a
theorem closed_preimage_degenerate {π : Fin r → Vec2 D.n ℝ → Vec2 D'.n ℝ} (p : ∀ l, CompatibleMorphism D D' (π l)) :
    Siegel2.F.Closed2 D.X 𝓕 {x ∈ D.X | DegreeDependent θ δ fun l => π l x} := by
  refine (a.cl _).2 ⟨closed_iff2.2 ⟨fun _ u => u.1, fun x u n => ?_⟩, orbit_eq_saturation.2 fun γ g x u => ⟨arithmeticAction_mem_of_terms v.lv g u.1, fun P w => ?_⟩⟩
  · obtain ⟨P, d⟩ := not_forall.1 fun z => n ⟨u, z⟩
    obtain ⟨w, d⟩ := Classical.not_imp.1 d
    refine ⟨fun x => (of fun i l => eval (θ (π l x)) (P i)).det, ?_, d, fun y t => t.2 P w⟩
    simp only [det_apply', of_apply]
    exact adjustedPlaceLogSum (R := hFinMod D) fun s _ => mul_mem (const_mem_holomorphic_growth _) (prod_mem_subring (R := hFinMod D) fun l _ => (p l).hFinMod _ (eval_poly_mem_holomorphic_growth B.holomorphic _))
  · choose β b k using fun l => (p l).eqv γ g
    choose s _ t using fun l => (B.sep _ ((p l).mem x u.1) _ (arithmeticAction_mem_of_terms v.lv (b l) ((p l).mem x u.1))).2 ⟨_, b l, rfl⟩
    simp only [k, t, fun i => eval_smul_of_isHomogeneous11 (w i)]
    exact (det_mul_row (fun l => s l ^ δ) _).trans (mul_eq_zero_of_right _ (u.2 P w))
variable (h : IsProductDatum e) (b : ArithmeticFamilyModel E (E.level2 3) 𝓖) {Z : Set (Vec2 D.n ℝ)} {W : Set (Vec2 E.n ℝ)} (w : Siegel2.F.Subvariety2 E.X 𝓖 W)
include h b w
theorem exists_closed_product_descent (fb : RelativeScaledBasisBound) (z : Siegel2.F.Subvariety2 D.X 𝓕 Z) (l : ∀ x y, hJT e x y ∈ W → x ∈ Z) :
    ∃ (m c : ℕ) (W' : Set (Vec2 E.n ℝ)), Siegel2.F.Closed2 E.X 𝓖 W' ∧ ¬ W ⊆ W' ∧ Siegel2.F.dim E.X 𝓖 W ≤ Siegel2.F.dim D.X 𝓕 Z + m ∧
      (∀ x y, hJT e x y ∈ W \ W' → ∃ F, Siegel2.F.Subvariety2 D'.X (coordForm θ) F ∧ y ∈ F ∧ (∀ t ∈ F, hJT e x t ∈ W) ∧
        m ≤ Siegel2.F.dim D'.X (coordForm θ) F) ∧ (m = 0 → ∀ x, SeparatedCountBound θ c {y | hJT e x y ∈ W \ W'}) := by
  obtain ⟨_, η, 𝒰, B'⟩ := v.hDistLe6 D 3 three_pos dvd_rfl
  have e1 := a.e.symm.trans (arithmeticFamilyModel_of_base v B').e
  have e2 := b.e.symm.trans (b.congr fun W => (v.product_theta_base_assembly D D' E e h 3 _ _ η 𝒰 θ 𝒯 three_pos dvd_rfl B' B W).symm).e
  unfold Siegel2.F.Subvariety2 at z w
  unfold Siegel2.F.dim Siegel2.F.chains2 Siegel2.F.Subvariety2
  rw [e1] at z ⊢
  rw [e2] at w ⊢
  exact fb _ _ _ _ _ _ _ _ (hJT e) η θ _ 𝒰 𝒯 B'.model B.model (exists_concat_eq e) (fun x y => ⟨concat_mem_domain_iff h x y, product_theta_concat_apply η θ⟩) Z W z w l
theorem height_add_defect_lt {x y F V} (d : ∀ Y, Siegel2.F.Closed2 D.X 𝓕 Y → (∀ x y, hJT e x y ∈ W → x ∈ Y) → Z ⊆ Y)
    (f : Siegel2.F.Subvariety2 D'.X (coordForm θ) F) (u : y ∈ F) (l : F ⊆ certificateBoxes e x W) (l' : F ⊆ V) (m : 1 ≤ Siegel2.F.dim D'.X (coordForm θ) F)
    (m' : Siegel2.F.dim E.X 𝓖 W ≤ Siegel2.F.dim D.X 𝓕 Z + Siegel2.F.dim D'.X (coordForm θ) F) (j : ¬ IsOptimalAt D'.X θ D'.pointSpecialClosure V y) :
    E.sd (hJT e x y) + Siegel2.F.sectionMassDefect D.X 𝓕 D.SpecialSet2 Z < D.sd x + Siegel2.F.sectionMassDefect E.X 𝓖 E.SpecialSet2 W := by
  have a' := arithmeticFamilyModel_of_base v B
  obtain ⟨T, t⟩ := (b.snd v).2 W w
  obtain ⟨G, g, rfl, k⟩ := change_support_weight_bound h v (level_three_isProduct h v) a' b t.1.1 f (fun _ s => t.1.2 (l s)) u
  have i := a.finite_orbit_dim_eq _ _ (L.compatible_of_admissible (admissible_firstProj h g))
  have hWSpec := defect_le_dim_sub2 (X := D.X) (𝓕 := 𝓕) (isSpecial_orbitSet_of_admissible (admissible_firstProj h g)) (d _ i.1.1 fun p q s => by
    obtain ⟨γ, c, z, o, s⟩ := t.1.2 s
    obtain ⟨α, c', β, -, rfl⟩ := (level_three_isProduct h v γ).1 c
    obtain ⟨p', q', rfl⟩ := exists_concat_eq e z
    rw [action_pair_concat] at s
    exact ⟨α, c', p', ⟨((concat_mem_domain_iff h _ _).1 o.1).1, mem_realSpan_firstProj_iff.2 ⟨_, (congrArg (· ∈ project2 G) (concat_sub _ _ _ _)).mp o.2⟩⟩, ((concat_inj_iff _ _ _ _).1 s).1⟩)
  have n := (secondSlice_fiber_eq h g).1
  obtain ⟨hCompLeft, hCompRight⟩ := (v.hBlock5 D' _ y).2 n
  have hOverflowLe := (v.overflow_le_bucket_capacity D' _ y (L.compatible_inf n (L.compatible_of_admissible (L.admissible_minimal_subspace n.1)))).2.2.2.2.2.2.1
  rw [Datum2.slice, L.complexSpan_inf, inf_inf_distrib_right] at hOverflowLe
  rw [Datum2.slice, Datum2.slice, hOverflowLe] at hCompRight
  have hDecomp := specialDim_product_le h g
  have o : ∀ p ∈ F, Siegel2.F.dim D'.X (coordForm θ) (D'.pointSpecialClosure p) = D'.sd p := fun p s =>
    (a'.finite_orbit_dim_eq _ p (L.compatible_of_admissible (L.admissible_minimal_subspace (subset_of_closed3 f.1 s)))).2
  have hNotLe : ¬ D'.hFinMod (tensor2 e G ⊔ D'.partner y) y ≤ D'.sd y + Siegel2.F.dim D'.X (coordForm θ) F := fun z => j ⟨F, f, u, l', m, fun p s => by
    rw [o p s, o y u]
    exact ((a'.height_le_dim_of_special v (isSpecial_orbitSet_of_admissible hCompLeft) (orbitSet_mono (fun _ c => And.intro c.1 (L.realSpan_le_realSpan_iff.2 le_sup_left c.2)) (k s))).trans
      (a'.finite_orbit_dim_eq _ _ (L.compatible_of_admissible hCompLeft)).2.le).trans z⟩
  rw [defect_eq_of_isLeast v.n1 b.n t, (b.finite_orbit_dim_eq _ _ (L.compatible_of_admissible g)).2, weight_product_eq_add h g]
  rw [i.2] at hWSpec
  change Siegel2.F.sectionMassDefect D.X 𝓕 D.SpecialSet2 Z ≤ _ at hWSpec
  omega

end PureShimura2.FiniteCoords
