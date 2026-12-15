/- Reading edition
Uses finite families of forms and simultaneous transport of two cones under complex
automorphisms to obtain defining equations for closed sets over finitely generated fields.
-/

import P.SpecialPoints.P.PeriodRepresentationCountingBounds
import P.SpecialPoints.L.LinearFactorMatchingAndEvaluation
import P.SpecialPoints.A.AutomorphicFormsAndSinglePointCones
import P.SpecialPoints.O.OptimalBoundsUnderCoordinateChanges

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.FinitenessProof.WronskianPowerBounds
open Matrix PureShimura2 HermitianTransfer.B HermitianTransfer.FrameTransport B.FormAlgebra MvPolynomial
open PureShimura2.HasLocalProductExpansion (isAut_unipotent_real arithmeticAction_mem_of_terms arithmeticAction_mul_apply arithmetic_action_inv_apply2)
variable {D : Datum2} {Γ N : Subgroup (IntGL D.n)} {M R k w r r' : ℕ} {θ : Fin r → Frame2 D.L D.y₀ → ℂ} {Θ : Fin r' → Frame2 D.L D.y₀ → ℂ} {ζ : ℂ}
  (lv : F.CanonicalHeights2) (fr : HasLocalProductExpansion.LocalStructureStatement) (coordForm : HasLocalProductExpansion.AnalyticFrameCoordinates) (exists_bezout_on_zero_locus : B.HasBoundedEqualityExpansion) {Q : Type} [Fintype Q] {o : Q → IntGL D.n} (weight_one : ∀ q, o q ∈ D.level2 M)
  (hNormalizer : ∀ μ ∈ D.level2 M, (∃ q, o q * μ ∈ Γ) ∧ ∃ π : Q ≃ Q, ∀ q, o (π q) * μ * (o q)⁻¹ ∈ Γ)
include lv fr coordForm exists_bezout_on_zero_locus weight_one hNormalizer in
theorem embed2 (m : ImportedModel D.L D.y₀ θ M R ζ) (a : IsArithmeticSubgroup D.L D.y₀ (D.level2 M)) (h : ∀ i, IsForm2 D.L D.y₀ (D.level2 M) k (θ i))
    (ch : ∀ j f, IsForm2 D.L D.y₀ (D.level2 M) (k * j) f → ∀ x ∈ cone2 D.L D.y₀ θ D.X, ∃ (e : ℕ) (P T : MvPolynomial (Fin r) ℂ),
      P.IsHomogeneous (e + j) ∧ T.IsHomogeneous e ∧ eval x T ≠ 0 ∧ ∀ J B, IsAdaptedFrame2 D.L D.y₀ J B → f B * eval (θ · B) T = eval (θ · B) P)
    (h' : ∀ i, IsForm2 D.L D.y₀ Γ (k * w) (Θ i)) (ne : ∀ J B, IsAdaptedFrame2 D.L D.y₀ J B → (Θ · B) ≠ 0) :
    ∃ S : Set ℂ, S.Finite ∧ ζ ∈ S ∧ ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ S, σ z = z) → ∀ J ∈ D.X, ∃ J' ∈ D.X,
      (σ ∘ ·) '' cone2 D.L D.y₀ θ {J} = cone2 D.L D.y₀ θ {J'} ∧ (σ ∘ ·) '' cone2 D.L D.y₀ Θ {J} = cone2 D.L D.y₀ Θ {J'} := by
  obtain ⟨g, hg⟩ : ∃ g : (Fin r' → Fin (Fintype.card Q + 1)) → Frame2 D.L D.y₀ → ℂ, ∀ x B, g x B = ∏ q, ∑ i, ((x i).1 : ℂ) * Θ i (modularAction (o q) B) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, ∑ _ : Q, k * w = k * j := ⟨_, (Finset.mul_sum _ _ _).symm⟩
  have fg : ∀ x, IsForm2 D.L D.y₀ (D.level2 M) (k * j) (g x) := fun x => by
    have := isForm_prod (Γ := ⊥) Finset.univ (k := fun _ => k * w) (f := fun q => ∑ i, ((x i).1 : ℂ) • (Θ i ∘ modularAction (o q))) fun q =>
      (nonzeroPointFinset ⊥ (k * w)).sum_mem fun i _ => (nonzeroPointFinset ⊥ _).smul_mem _ (isForm_comp_of_conjugation (isAut_unipotent_real lv (weight_one q)) (h' i) fun β u => by
        rw [Subgroup.mem_bot.1 u, mul_one, mul_inv_cancel]; exact one_mem _)
    rw [hj, show (∏ q, ∑ i, ((x i).1 : ℂ) • (Θ i ∘ modularAction (o q))) = g x from funext fun B => by simp [hg]] at this
    refine ⟨this.1, this.2, fun μ u J B v => ?_, this.4⟩
    obtain ⟨π, p⟩ := (hNormalizer μ u).2
    show g x (modularAction μ B) = g x B
    rw [hg, hg, ← π.prod_comp]
    refine Finset.prod_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (Eq.trans (congrArg (Θ i) ?_)
      ((h' i).inv _ (p q) _ _ (frame_of_aut (isAut_unipotent_real lv (weight_one q)) v)))
    show modularAction _ (modularAction μ B) = modularAction _ (modularAction (o q) B)
    rw [← actOn_mul, ← actOn_mul, inv_mul_cancel_right]
  choose s s1 s2 using fun x => fin lv coordForm exists_bezout_on_zero_locus a (fun (c : {c : ℕ × MvPolynomial (Fin r) ℂ × MvPolynomial (Fin r) ℂ //
    c.2.1.IsHomogeneous (c.1 + j) ∧ c.2.2.IsHomogeneous c.1 ∧ ∀ J B, IsAdaptedFrame2 D.L D.y₀ J B → g x B * eval (θ · B) c.2.2 = eval (θ · B) c.2.1})
      B => eval (θ · B) c.1.2.2) fun c => ⟨_, is_form_eval_homogeneous2 h c.2.2.1⟩
  refine ⟨insert ζ (⋃ x, ⋃ c ∈ s x, c.1.2.1.coeff '' c.1.2.1.support ∪ c.1.2.2.coeff '' c.1.2.2.support), (Set.finite_iUnion fun x =>
    (s1 x).biUnion fun c _ => ((Finset.finite_toSet _).image _).union ((Finset.finite_toSet _).image _)).insert ζ, .inl rfl, fun σ t J u => ?_⟩
  obtain ⟨B, b, b'⟩ := tor fr u
  have hThetaMem : (θ · B) ∈ cone2 D.L D.y₀ θ D.X := ⟨J, u, B, b, 1, one_ne_zero, funext fun _ => (one_mul _).symm⟩
  obtain ⟨𝓔, 𝓧, -, e⟩ := m.eqn
  have ae := aeval_option_of_aut_fixing_parameter σ (t ζ (.inl rfl)) (θ · B)
  obtain ⟨J₁, u₁, B₁, b₁, c, c0, e₁⟩ : σ ∘ (θ · B) ∈ cone2 D.L D.y₀ θ D.X := e.ge ⟨fun P p => (ae P).trans
    ((congrArg σ ((e.le hThetaMem).1 P p)).trans (map_zero σ)), (e.le hThetaMem).2.imp fun P p => ⟨p.1, (ae P).trans_ne ((map_ne_zero σ).2 p.2)⟩⟩
  replace e₁ : ∀ i, σ (θ i B) = c * θ i B₁ := congrFun e₁
  obtain ⟨q₀, p₀⟩ := (hNormalizer 1 (one_mem _)).1
  rw [mul_one] at p₀
  obtain ⟨q, c', c1, c2⟩ := branchSelector (u := fun q i => σ (Θ i (modularAction (o q) B))) (v := fun q i => Θ i (modularAction (o q) B₁)) (pow_ne_zero j c0)
    (fun q => ne _ _ (frame_of_aut (isAut_unipotent_real lv (weight_one q)) b₁)) (fun x => by
      obtain ⟨d, y, z⟩ : ∃ d ∈ s x, eval (θ · B) d.1.2.2 ≠ 0 := by_contra fun n =>
        let ⟨e, P, T, p1, p2, hStep16, transpose_mul_killingForm_comm⟩ := ch j _ (fg x) _ hThetaMem
        hStep16 (s2 x J u (fun d y => b' _ _ _ (is_form_eval_homogeneous2 h d.2.2.1) (by_contra fun z => n ⟨d, y, z⟩)) ⟨(e, P, T), p1, p2, transpose_mul_killingForm_comm⟩ B b)
      have k1_2 := aut_eval_homogeneous_of_fixed_coeffs σ d.2.1 (fun μ v => t _ (.inr (Set.mem_iUnion.2 ⟨x, Set.mem_biUnion y (.inl ⟨μ, v, rfl⟩)⟩))) e₁
      have k2 := aut_eval_homogeneous_of_fixed_coeffs σ d.2.2.1 (fun μ v => t _ (.inr (Set.mem_iUnion.2 ⟨x, Set.mem_biUnion y (.inr ⟨μ, v, rfl⟩)⟩))) e₁
      rw [← d.2.2.2 J B b, ← d.2.2.2 J₁ B₁ b₁, map_mul] at k1_2
      have : σ (g x B) = c ^ j * g x B₁ := mul_right_cancel₀ ((map_ne_zero σ).2 z) (by rw [k1_2, k2]; ring)
      simpa only [hg, map_prod, map_sum, map_mul, map_natCast] using this) q₀
  have b₂ := frame_of_aut (isAut_unipotent_real lv (weight_one q)) b₁
  exact ⟨_, b₂.1, image_cone_eq_of_aut_proportional fr h σ b b₂ c0 fun i => (e₁ i).trans (congrArg (c * ·) ((h i).inv _ (weight_one q) _ _ b₁).symm),
    image_cone_eq_of_aut_proportional fr h' σ b b₂ c1 fun i => (congrArg σ ((h' i).inv _ p₀ _ _ b)).symm.trans (c2 i)⟩
include lv coordForm exists_bezout_on_zero_locus weight_one in
theorem exists_finite_forms_detecting_orbits (a : IsArithmeticSubgroup D.L D.y₀ Γ) (a' : IsArithmeticSubgroup D.L D.y₀ N) (l : N ≤ Γ) (n : ∀ γ ∈ D.level2 M, ∀ β ∈ N, γ * β * γ⁻¹ ∈ Γ) :
    ∃ S : Set {p : ℕ × (Frame2 D.L D.y₀ → ℂ) // IsForm2 D.L D.y₀ Γ p.1 p.2}, S.Finite ∧ ∀ q, ∀ J ∈ D.X, (∀ p ∈ S, ∀ B, IsAdaptedFrame2 D.L D.y₀ J B →
      p.1.2 (modularAction (o q) B) ^ (k + 1) = p.1.2 B ^ (k + 1)) → ∃ γ ∈ Γ, act2 (o q) J = act2 γ J := by
  choose s s1 s2 using fun q => fin lv coordForm exists_bezout_on_zero_locus a' (fun p : {p : ℕ × (Frame2 D.L D.y₀ → ℂ) // IsForm2 D.L D.y₀ Γ p.1 p.2} =>
    (p.1.2 ∘ modularAction (o q)) ^ (k + 1) - p.1.2 ^ (k + 1)) fun p => ⟨_, (nonzeroPointFinset N _).sub_mem (isForm_pow (isForm_comp_of_conjugation (isAut_unipotent_real lv (weight_one q)) p.2 (n _ (weight_one q))) _)
      (isForm_pow (le_partition2 l p.2) _)⟩
  refine ⟨_, Set.finite_iUnion s1, fun q J u h => ?_⟩
  obtain ⟨T, t, e⟩ := ((exists_bezout_on_zero_locus D Γ a).2.1 J u).1
  refine e.ge ⟨arithmeticAction_mem_of_terms lv (weight_one q) u, fun f v => (frame_vanishing_translate lv (HasLocalProductExpansion.mem_level_one_of_isAut lv (isAut_unipotent_real lv (weight_one q)))).1 fun B b => ?_⟩
  obtain ⟨j, x⟩ := t f v
  have : f (modularAction (o q) B) ^ (k + 1) - f B ^ (k + 1) = 0 :=
    s2 q J u (fun p y B b => sub_eq_zero.2 (h p (Set.mem_iUnion.2 ⟨q, y⟩) B b)) ⟨(j, f), x⟩ B b
  simpa [(e.le ⟨1, one_mem _, (HasLocalProductExpansion.arithmeticAction_one_apply J).symm⟩).2 f v B b] using this
include lv fr coordForm exists_bezout_on_zero_locus
theorem exists_chart_cut_out_over_finitely_gen_field (finiteIndex : HasLocalProductExpansion.ComponentBoundsTransfer) (M0 : 0 < M) (m : ImportedModel D.L D.y₀ θ M R ζ) (a : IsArithmeticSubgroup D.L D.y₀ Γ) {V} (cl : Closed2 D.L D.y₀ Γ V) :
    ∃ (s r' : ℕ) (Θ : Fin r' → Frame2 D.L D.y₀ → ℂ) (δ d : ℕ) (K : IntermediateField ℚ ℂ),
      FinitelyGeneratedOfDegree2 d K ∧ ζ ∈ K ∧ PeriodRepresentation D.L D.y₀ θ (Γ ⊓ D.level2 M) Θ K s ∧ CutOutOverField2 D.L D.y₀ Θ K δ V := by
  obtain ⟨T, t, rfl⟩ := cl
  obtain ⟨g1, Λ, le, f1, -, nm⟩ := (finiteIndex D).2 Γ a
  have f2 := (finiteIndex D).1 M M0
  have hFiniteIndex : ((Λ ⊓ D.level2 M).subgroupOf (D.level2 1)).FiniteIndex := by
    have := f1.2
    have := f2.2
    exact inferInstanceAs (Λ.subgroupOf (D.level2 1) ⊓ (D.level2 M).subgroupOf (D.level2 1)).FiniteIndex
  have hInfLe := inf_le_inf_right (D.level2 M) le
  have a0 := arithmetic_of_contains_finite_index lv hInfLe (inf_le_right.trans f2.1) hFiniteIndex
  obtain ⟨T₀, t1, t2⟩ := a0.2
  obtain ⟨Q, _, o, -, weight_one, hNormalizer⟩ := exists_finite_coset_reps (Λ := D.level2 M) (T := t1.toFinset) fun γ u => (t2 γ (isAut_unipotent_real lv u)).imp fun _ v => ⟨t1.mem_toFinset.2 v.1, v.2⟩
  obtain ⟨k, hkPos, -, h, ch⟩ := m.form
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hkPos.ne'
  replace h : ∀ i, IsForm2 D.L D.y₀ (D.level2 M) (k + 1) (θ i) := h
  obtain ⟨S, s1, s2⟩ := exists_finite_forms_detecting_orbits (k := k) lv coordForm exists_bezout_on_zero_locus weight_one a0 (arithmetic_of_contains_finite_index lv le_rfl (inf_le_right.trans f2.1) hFiniteIndex) hInfLe fun γ u β v =>
    ⟨le (nm γ (f2.1 u) β v.1), (D.level2 M).mul_mem ((D.level2 M).mul_mem u v.2) ((D.level2 M).inv_mem u)⟩
  obtain ⟨S', hSSub, hSSpec⟩ := fin lv coordForm exists_bezout_on_zero_locus a (fun f : T => f.1) fun f => t f f.2
  choose w hw using fun f : T => t f f.2
  have := s1.fintype
  have := hSSub.fintype
  obtain ⟨φ, c, p0, p1, p2, hStep16⟩ : ∃ (φ : Fin r ⊕ S ⊕ S' → Frame2 D.L D.y₀ → ℂ) (c : _ → ℕ), (∀ a, IsForm2 D.L D.y₀ (Γ ⊓ D.level2 M) ((k + 1) * c a) (φ a)) ∧
      (∀ i, φ (.inl i) = θ i ∧ c (.inl i) = 1) ∧ (∀ p B, φ (.inr (.inl p)) B = p.1.1.2 B ^ (k + 1)) ∧
        ∀ f B, φ (.inr (.inr f)) B = f.1.1 B ^ (k + 1) :=
    ⟨Sum.elim θ (Sum.elim (fun p => p.1.1.2 ^ (k + 1)) fun f => f.1.1 ^ (k + 1)), Sum.elim 1 (Sum.elim (fun p => p.1.1.1) fun f => w f.1),
      fun a => by
        rw [mul_comm]
        rcases a with i | p | f
        exacts [(congrArg (IsForm2 _ _ _ · (θ i)) (one_mul _)).mpr (le_partition2 inf_le_right (h i)), isForm_pow p.1.2 _, isForm_pow (le_partition2 inf_le_left (hw f.1)) _],
      fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, ∀ a, c a ≤ W := ⟨_, fun a => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)⟩
  have e := Fintype.equivFin ((Fin r ⊕ S ⊕ S') × Fin r)
  obtain ⟨Θ, h', hThetaSpec⟩ : ∃ Θ : Fin _ → Frame2 D.L D.y₀ → ℂ, (∀ i, IsForm2 D.L D.y₀ (Γ ⊓ D.level2 M) ((k + 1) * W) (Θ i)) ∧
      ∀ a j B, Θ (e (a, j)) B = φ a B * θ j B ^ (W - c a) :=
    ⟨fun i => φ (e.symm i).1 * θ (e.symm i).2 ^ (W - c (e.symm i).1), fun i => by
      have := isForm_mul (p0 (e.symm i).1) (isForm_pow (le_partition2 inf_le_right (h (e.symm i).2)) (W - c (e.symm i).1))
      rwa [← mul_add, Nat.add_sub_cancel' (hW _)] at this, fun a j B => by simp⟩
  have nz : ∀ J B, IsAdaptedFrame2 D.L D.y₀ J B → ∃ j, θ j B ≠ 0 := fun J B b => by_contra fun z =>
    m.ne ⟨J, b.1, B, b, 1, one_ne_zero, funext fun j => ((one_mul _).trans (by_contra fun y => z ⟨j, y⟩)).symm⟩
  obtain ⟨Z, hTraceBound, topGram, hRatioBound⟩ := embed2 lv fr coordForm exists_bezout_on_zero_locus weight_one hNormalizer m (arithmetic_of_contains_finite_index lv le_rfl f2.1 f2.2) h ch h' fun J B b z => (nz J B b).elim fun j y =>
    mul_ne_zero ((congrFun (p1 j).1 B).trans_ne y) (pow_ne_zero _ y) ((hThetaSpec (.inl j) j B).symm.trans (congrFun z _))
  obtain ⟨d, K, k1_2, k2⟩ := Closure3.CoordinateBoundTransfer.exists_field_containing_finset hTraceBound.toFinset
  refine ⟨_, _, Θ, 1, d, K, k1_2, k2 ζ (hTraceBound.mem_toFinset.2 topGram), ⟨⟨_, le_rfl, h'⟩, fun J u J' u' v => ?_, fun σ x =>
    hRatioBound σ fun z y => x z (k2 z (hTraceBound.mem_toFinset.2 y))⟩, Set.range fun p : S' × Fin r => X (e (.inr (.inr p.1), p.2)),
      Set.forall_mem_range.2 fun p => ⟨by simp, fun μ => by rw [MvPolynomial.X, coeff_monomial]; split_ifs; exacts [one_mem K, zero_mem K]⟩,
        Set.ext fun J => and_congr_right fun u => ⟨fun x => Set.forall_mem_range.2 fun p => ?_, fun x f y => hSSpec J u (fun f y B b => ?_) ⟨f, y⟩⟩⟩
  · have pa : ∀ B B', IsAdaptedFrame2 D.L D.y₀ J B → IsAdaptedFrame2 D.L D.y₀ J' B' → ∃ s : ℂ, s ≠ 0 ∧
        ∀ a j, φ a B' * θ j B' ^ (W - c a) = s * (φ a B * θ j B ^ (W - c a)) := fun B B' b b' =>
      ((mem_singleton_cone_iff fr h' b).1 (v.ge ((mem_singleton_cone_iff fr h' b').2 ⟨1, one_ne_zero, rfl⟩))).imp fun s x => ⟨x.1, fun a j => by
        simpa only [hThetaSpec, one_mul] using congrFun x.2 (e (a, j))⟩
    obtain ⟨B, b, -⟩ := tor fr u
    obtain ⟨B', b', -⟩ := tor fr u'
    obtain ⟨s, s0, x⟩ := pa B B' b b'
    obtain ⟨j, y⟩ := nz J' B' b'
    replace x : ∀ i, θ i B' = s * θ j B ^ (W - 1) / θ j B' ^ (W - 1) * θ i B := fun i => by
      have := x (.inl i) j
      rw [(p1 i).1, (p1 i).2] at this
      rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ y), this]; ring
    obtain ⟨γ, g, rfl⟩ := m.sep J u J' u' ((image_cone_eq_of_aut_proportional fr h (.refl ℂ) b' b (left_ne_zero_of_mul ((x j).symm.trans_ne y)) x).symm.trans
      (Set.image_id _))
    replace g : γ ∈ D.level2 M := g
    obtain ⟨q, i⟩ := (hNormalizer _ (inv_mem g)).1
    obtain ⟨β, i', z⟩ := s2 q J u fun p y B b => by
      have b' := frame_of_aut (isAut_unipotent_real lv g) b
      obtain ⟨s, -, x⟩ := pa B (modularAction γ B) b b'
      obtain ⟨j, y'⟩ := nz J B b
      have hThetaInv : θ j (modularAction γ B) = θ j B := (h j).inv γ g _ _ b
      have x1 := x (.inl j) j
      have hxj := x (.inr (.inl ⟨p, y⟩)) j
      rw [(p1 j).1, hThetaInv, right_eq_mul₀ (mul_ne_zero y' (pow_ne_zero _ y'))] at x1
      rw [x1, hThetaInv, one_mul, mul_left_inj' (pow_ne_zero _ y'), p2, p2] at hxj
      refine Eq.trans ?_ hxj
      rw [← inv_mul_cancel_right (o q) γ, actOn_mul]
      exact congrArg (· ^ (k + 1)) (p.2.inv _ i _ _ b')
    exact ⟨_, mul_mem (inv_mem i) i', by rw [arithmeticAction_mul_apply, ← z, ← arithmeticAction_mul_apply, _root_.mul_inv_rev, inv_inv, inv_mul_cancel_right]⟩
  · rintro _ ⟨_, rfl, B, b, s, -, rfl⟩
    rw [eval_X, hThetaSpec, hStep16, x _ p.1.1.2 B b, zero_pow k.succ_ne_zero, zero_mul, mul_zero]
  · obtain ⟨j, y'⟩ := nz J B b
    simpa [hThetaSpec, hStep16, y'] using x _ ⟨(⟨f, y⟩, j), rfl⟩ _ ⟨J, rfl, B, b, 1, one_ne_zero, rfl⟩
theorem additional_companion (finiteIndex : HasLocalProductExpansion.ComponentBoundsTransfer) : AdmissibleCondition := fun n L J₀ _ _ h₀ _ M0 _ _ _ _ _ m _ a _ cl =>
  exists_chart_cut_out_over_finitely_gen_field (D := ⟨n, L, J₀, h₀⟩) lv fr coordForm exists_bezout_on_zero_locus finiteIndex M0 m a cl
end PureShimuraBounds2.FinitenessProof.WronskianPowerBounds
