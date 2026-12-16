/- Reading edition
Defines weighted holomorphic invariant functions on frames over real period points and
shows the closed sets equal zero loci of such forms, transferring forms between real and
complexified models.
-/

import P.Shimura.C.ComplexifiedRealPeriodModel
import P.Shimura.Z.ZilberPinkTransferAlongMaps

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.C
open Matrix Complex
open PureShimura2 (LieLattice2 ad killingMatrix2 permutationTags act2)
open PureShimura2.L (harm killing_det_ne_zero ad_zero hgZero2 cast_integral_matrix_inv_products cast_matrix_preserves_killing)
variable {n : ℕ} {L : LieLattice2 n} {J₀ J : Fin n → ℝ} {Γ : Subgroup (GL (Fin n) ℤ)} {k : ℕ}

variable (L J₀ Γ) in
structure IsBoundedAutomorphicForm {d : ℕ} (k : ℕ) (f : (Fin n → Fin d → ℂ) → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ J, IsEigenFrame L J₀ J B}
  wt : ∀ J B, IsEigenFrame L J₀ J B → ∀ g : Matrix (Fin d) (Fin d) ℂ, g.det ≠ 0 → f (of B * g :) * g.det ^ k = f B
  inv : ∀ γ ∈ Γ, ∀ J B, IsEigenFrame L J₀ J B → f (hgZero2 ℂ γ * of B :) = f B
  bdd : ∃ C : ℝ, ∀ J B, IsEigenFrame L J₀ J B → ‖f B‖ ^ 2 * ‖((of B)ᴴ * killingMatrix2 L ℂ * of B).det‖ ^ k ≤ C
variable (L J₀ Γ) in
def vanishingFunctions (d : ℕ) : Set ((Fin n → ℝ) → ℂ) := {F | ∃ (k : ℕ) (f : (Fin n → Fin d → ℂ) → ℂ), IsBoundedAutomorphicForm L J₀ Γ k f ∧
  ∀ J ∈ PureShimura2.hermitianDomain2 L J₀, F J = 0 ↔ ∀ B, IsEigenFrame L J₀ J B → f B = 0}

theorem closed_siegel_eq : PureShimura2.Closed2 L J₀ Γ = MixedShimura2.Closed2 (PureShimura2.hermitianDomain2 L J₀) (vanishingFunctions L J₀ Γ (PureShimura2.complexDimension2 L J₀)) := by
  classical
  ext W
  constructor
  · rintro ⟨T, t, rfl⟩
    refine ⟨(fun f J => if ∀ B, IsEigenFrame L J₀ J B → f B = 0 then 0 else 1) '' T, ?_, Set.ext fun J => and_congr_right fun _ => ?_⟩
    · rintro _ ⟨f, m, rfl⟩
      obtain ⟨k, a, b, c, d⟩ := t f m
      exact ⟨k, f, ⟨a, b, c, d⟩, fun J _ => by simp⟩
    · rw [Set.forall_mem_image]
      exact forall₂_congr fun f _ => show (∀ B, IsEigenFrame L J₀ J B → f B = 0) ↔ _ by simp
  · rintro ⟨T, t, rfl⟩
    refine ⟨{f | (∃ k, PureShimura2.IsForm2 L J₀ Γ k f) ∧ ∃ F ∈ T, ∀ J ∈ PureShimura2.hermitianDomain2 L J₀, F J = 0 ↔ ∀ B, IsEigenFrame L J₀ J B → f B = 0},
      fun f m => m.1, Set.ext fun J => and_congr_right fun j => ⟨fun e f ⟨_, F, p, q⟩ => (q J j).1 (e F p), fun e F p => ?_⟩⟩
    obtain ⟨k, f, ⟨a, b, c, d⟩, q⟩ := t p
    exact (q J j).2 (e f ⟨⟨k, a, b, c, d⟩, F, p, q⟩)

theorem analyticOn_left_mul_frame {d : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (s : Set (Fin n → Fin d → ℂ)) :
    AnalyticOn ℂ (fun B : Fin n → Fin d → ℂ => (fun i j => (M * of B) i j : Fin n → Fin d → ℂ)) s :=
  (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := Fin n → Fin d → ℂ) (F' := Fin n → Fin d → ℂ)
    { toFun := fun B i j => (M * of B) i j
      map_add' := fun a b => Matrix.mul_add M (of a) (of b)
      map_smul' := fun c a => Matrix.mul_smul M c (of a) }).analyticOn s

theorem stepIndex (μ₀ : Fin n → ℂ) (f : Frame2 (trivialDatum L) μ₀ → ℂ) (s : Fin n → ℂ) (hs : s ∈ inducedMap L 0 ℂ 2) (B : Frame2 (trivialDatum L) μ₀) :
    f ((1 + ad L ℂ s)ᵀ * of B :) = MixedShimura2.hIdem4 (splitting_map ℂ 0 ⬝ᵥ s) * f B := by
  rw [eq_zero_of_mem two_ne_zero hs, ad_zero, add_zero, transpose_one, Matrix.one_mul, dotProduct_zero, MixedShimura2.hIdem4, mul_zero, exp_zero, one_mul]
  rfl

theorem sum3 {μ₀ : Fin n → ℂ} {s : Finset (Fin n → ℚ)} {f : (Fin n → ℚ) → Frame2 (trivialDatum L) μ₀ → ℂ}
    (h : ∀ χ ∈ s, IsForm2 (trivialDatum L) μ₀ Γ k χ (f χ)) : IsForm2 (trivialDatum L) μ₀ Γ k 0 fun B => ∑ χ ∈ s, f χ B where
  holo := Finset.analyticOn_fun_sum s fun χ m => (h χ m).holo
  wt μ B b g e := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun χ m => (h χ m).wt μ B b g e
  inv γ c μ B b := Finset.sum_congr rfl fun χ m => (h χ m).inv γ c μ B b
  index t ht _ B _ := stepIndex μ₀ (fun B => ∑ χ ∈ s, f χ B) t ht B
  bdd μ B b := by
    choose! C c using fun χ m => (h χ m).bdd μ B b
    exact ⟨∑ χ ∈ s, C χ, fun a p => (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ m => c χ m a p)⟩

theorem vanishing_iff_at_one_frame (h : J₀ ∈ PureShimura2.periodPoints2 L) {d : ℕ} (hd : d = PureShimura2.complexDimension2 L J₀) {f : (Fin n → Fin d → ℂ) → ℂ} (m : IsBoundedAutomorphicForm L J₀ Γ k f)
    {F : Fin n → Fin d → ℂ} (p : IsEigenFrame L J₀ J F) : (∀ B, IsEigenFrame L J₀ J B → f B = 0) ↔ f F = 0 := by
  refine ⟨fun e => e F p, fun e B q => ?_⟩
  obtain ⟨B₀, b, c⟩ := frames h hd p.1
  obtain ⟨-, u, u1, hUnitSpec⟩ := c F p
  obtain ⟨-, v, v1, v2⟩ := c B q
  have e1 : f F * u.det ^ k = f B₀ := (congrArg (fun x => f x * u.det ^ k) hUnitSpec).trans (m.wt J B₀ b u u1)
  have e2 : f B * v.det ^ k = f B₀ := (congrArg (fun x => f x * v.det ^ k) v2).trans (m.wt J B₀ b v v1)
  rw [← e1, e, zero_mul] at e2
  exact (mul_eq_zero.1 e2).resolve_right (pow_ne_zero _ v1)

theorem map_cast_eq (γ : GL (Fin n) ℤ) : (γ.1.map (Int.cast : ℤ → ℝ)).map ofReal = hgZero2 ℂ γ := Matrix.ext fun _ _ => ofReal_intCast _

theorem up (h : J₀ ∈ PureShimura2.periodPoints2 L) (ar : ∀ γ ∈ Γ, PureShimura2.IsAut2 L J₀ γ) {f : Frame2 (trivialDatum L) (twistedBlock J₀) → ℂ} (m : IsBoundedAutomorphicForm L J₀ Γ k f) :
    IsForm2 (trivialDatum L) (twistedBlock J₀) Γ k 0 fun B => f fun i j => ((killingMatrix2 L ℂ)⁻¹ * of B) i j := by
  have c : ∀ F : Matrix (Fin n) (Fin (complexDimension2 (trivialDatum L) (twistedBlock J₀))) ℂ, (killingMatrix2 L ℂ)⁻¹ * (killingMatrix2 L ℂ * F) = F := fun F =>
    nonsing_inv_mul_cancel_left _ F (killing_det_ne_zero (R := ℂ) h).isUnit
  refine ⟨m.holo.comp (analyticOn_left_mul_frame _ _) ?_, fun μ B b g e => ?_, fun γ g μ B b => ?_,
    fun s hs _ B _ => stepIndex _ (fun B => f fun i j => ((killingMatrix2 L ℂ)⁻¹ * of B) i j) s hs B, fun μ B b => ?_⟩
  · rintro B ⟨μ, b⟩
    obtain ⟨J, F, p, rfl, rfl⟩ := exists_of_frame h b
    exact ⟨J, show IsEigenFrame L J₀ J ((killingMatrix2 L ℂ)⁻¹ * (killingMatrix2 L ℂ * of F) :) by rwa [c]⟩
  all_goals obtain ⟨J, F, p, rfl, rfl⟩ := exists_of_frame h b
  · show f ((killingMatrix2 L ℂ)⁻¹ * (killingMatrix2 L ℂ * of F * g) :) * _ = f ((killingMatrix2 L ℂ)⁻¹ * (killingMatrix2 L ℂ * of F) :)
    rw [Matrix.mul_assoc, c, c]
    exact m.wt J F p g e
  · obtain ⟨J', F', p', -, e1, e2, -⟩ := frame_of_aut h ((isAut_intCast_iff h).2 (ar γ g)) p
    rw [map_cast_eq] at e1 e2
    show f ((killingMatrix2 L ℂ)⁻¹ * ((hgZero2 ℂ γ)ᵀ * (killingMatrix2 L ℂ * of F)) :) = f ((killingMatrix2 L ℂ)⁻¹ * (killingMatrix2 L ℂ * of F) :)
    rw [e2, c, c, e1]
    exact (m.inv γ g J' F' p').symm
  · obtain ⟨C, q⟩ := m.bdd
    obtain ⟨B₀, -, r⟩ := frames h (complex_dimension_sl_two h) p.1
    have r := pow_pos (norm_pos_iff.2 (r F p).1) k
    refine ⟨√(C / ‖((of F)ᴴ * killingMatrix2 L ℂ * of F).det‖ ^ k), fun a u => Real.le_sqrt_of_sq_le ((le_div_iff₀ r).2 ?_)⟩
    obtain ⟨J', F', p', -, -, e2, e3⟩ := frame_of_aut h u p
    show ‖f ((killingMatrix2 L ℂ)⁻¹ * ((a.map ofReal)ᵀ * (killingMatrix2 L ℂ * of F)) :)‖ ^ 2 * _ ≤ C
    rw [e2, c, e3]
    exact q J' F' p'

theorem homogeneous_of_form (h : J₀ ∈ PureShimura2.periodPoints2 L) (ar : ∀ γ ∈ Γ, PureShimura2.IsAut2 L J₀ γ) {f : Frame2 (trivialDatum L) (twistedBlock J₀) → ℂ}
    (m : IsForm2 (trivialDatum L) (twistedBlock J₀) Γ k 0 f) : IsBoundedAutomorphicForm L J₀ Γ k fun F => f fun i j => (killingMatrix2 L ℂ * of F) i j := by
  refine ⟨m.holo.comp (analyticOn_left_mul_frame _ _) fun F ⟨J, p⟩ => ⟨_, (isFrame_complexModel_iff h F).2 p⟩, fun J F p g e => ?_, fun γ g J F p => ?_, ?_⟩
  · show f (killingMatrix2 L ℂ * (of F * g) :) * _ = _
    rw [← Matrix.mul_assoc]
    exact m.wt _ _ ((isFrame_complexModel_iff h F).2 p) g e
  · refine Eq.trans (congrArg f ?_) (m.inv γ⁻¹ (inv_mem g) _ _ ((isFrame_complexModel_iff h F).2 p))
    show killingMatrix2 L ℂ * (hgZero2 ℂ γ * of F) = (hgZero2 ℂ γ⁻¹)ᵀ * (killingMatrix2 L ℂ * of F)
    conv_lhs => rw [← cast_matrix_preserves_killing (ar _ (inv_mem g))]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (hgZero2 ℂ γ⁻¹), (cast_integral_matrix_inv_products γ).2, Matrix.one_mul, Matrix.mul_assoc]
  · obtain ⟨B₀, b, c⟩ := frames h (complex_dimension_sl_two h) (mem_connectedComponentIn h)
    obtain ⟨C, q⟩ := m.bdd _ _ ((isFrame_complexModel_iff h B₀).2 b)
    refine ⟨C ^ 2 * ‖((of B₀)ᴴ * killingMatrix2 L ℂ * of B₀).det‖ ^ k, fun J F p => ?_⟩
    obtain ⟨a, u, e⟩ := trans h p.1
    obtain ⟨J', F', p', e0, -, e2, e3⟩ := frame_of_aut h u b
    obtain rfl : J' = J := mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 u.1.isUnit) (e0.trans e.symm)
    obtain ⟨B, -, r⟩ := frames h (complex_dimension_sl_two h) p.1
    obtain ⟨-, v, v1, v2⟩ := r F p
    obtain ⟨-, w, hWidthBound, hFactorEq⟩ := r F' p'
    have z : of F = of F' * (w⁻¹ * v) := by rw [v2, hFactorEq, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hWidthBound.isUnit]
    have hDetNeZero : (w⁻¹ * v).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero (isUnit_nonsing_inv_det _ hWidthBound.isUnit).ne_zero v1
    generalize w⁻¹ * v = t at z hDetNeZero
    have y := m.wt _ _ ((isFrame_complexModel_iff h F').2 p') t hDetNeZero
    have x := q a u
    change ‖f ((a.map ofReal)ᵀ * (killingMatrix2 L ℂ * of B₀) :)‖ ≤ C at x
    change f (killingMatrix2 L ℂ * of F' * t :) * _ = f (killingMatrix2 L ℂ * of F' :) at y
    rw [e2, ← y, Matrix.mul_assoc, ← z, norm_mul, norm_pow] at x
    show ‖f (killingMatrix2 L ℂ * of F :)‖ ^ 2 * _ ≤ _
    generalize ‖f (killingMatrix2 L ℂ * of F :)‖ = N, norm_nonneg (f (killingMatrix2 L ℂ * of F :)) = hN at x ⊢
    rw [e3, z, HermitianTransfer.FrameTransport.blockMinGram, mul_pow, ← mul_assoc, ← pow_mul, mul_comm 2 k, pow_mul, ← mul_pow]
    gcongr

theorem mem_span_iff (U : Set (Fin n → ℚ)) :
    twistedBlock J ∈ MixedShimura2.spanOver2 ℂ U ↔ J ∈ Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' U) := by
  refine ⟨fun m => ?_, fun m => Submodule.smul_mem _ (-I) (x := permutationTags J) ?_⟩
  · rw [← negIm_negIMul_eq J, ← one_smul ℂ (twistedBlock J)]
    generalize twistedBlock J = z at m
    generalize (1 : ℂ) = c
    induction m using Submodule.span_induction generalizing c with
    | mem x p =>
      obtain ⟨x, p, rfl⟩ := p
      convert Submodule.smul_mem _ (-c.im) (Submodule.subset_span (Set.mem_image_of_mem _ p)) using 1
      funext i; simp [negImPart]
    | zero => convert Submodule.zero_mem _; funext i; simp [negImPart]
    | add x y _ _ p q => convert Submodule.add_mem _ (p c) (q c) using 1; funext i; simp [negImPart]; ring
    | smul a x _ p => rw [smul_smul]; exact p _
  · induction m using Submodule.span_induction with
    | mem x p =>
      obtain ⟨x, p, rfl⟩ := p
      exact Submodule.subset_span ⟨x, p, funext fun i => by simp [permutationTags]⟩
    | zero => convert Submodule.zero_mem _; funext i; simp [permutationTags]
    | add x y _ _ p q => convert Submodule.add_mem _ p q using 1; funext i; simp [permutationTags]
    | smul a x _ p => convert Submodule.smul_mem _ (a : ℂ) p using 1; funext i; simp [permutationTags]

theorem equiv_iff_exists {J' : Fin n → ℝ} : Eqv (trivialDatum L) Γ (twistedBlock J) (twistedBlock J') ↔ ∃ γ ∈ Γ, J' = act2 γ J := by
  have e : ∀ γ : GL (Fin n) ℤ, (γ.1.map (Int.cast : ℤ → ℂ) * (1 + ad L ℂ 0)) *ᵥ twistedBlock J = twistedBlock (act2 γ J) := fun γ => by
    rw [ad_zero, add_zero, mul_one, act2, ← realMatrix_mulVec_negIMul, map_cast_eq]
  refine exists_congr fun γ => and_congr_right fun _ => ⟨fun ⟨s, m, p⟩ => ?_, fun p => ⟨0, zero_mem _, p ▸ (e γ).symm⟩⟩
  obtain rfl : s = 0 := by
    refine (Submodule.mem_bot ℂ).1 (Submodule.span_le.2 ?_ m)
    rintro _ ⟨x, p, rfl⟩
    obtain rfl : x = 0 := p
    exact funext fun i => Rat.cast_zero
  exact negIMul_injective (p.trans (e γ))

theorem real_zilber_pink_of_complex : zilberPinkTransfer := fun H n L J₀ Γ h ar => by
  have z := H n (trivialDatum L) (twistedBlock J₀) Γ (period_point_of_trivial L J₀ h) ⟨fun γ g => (isAut_intCast_iff h).2 (ar.1 γ g),
    ar.2.imp fun T t => ⟨t.1, fun γ g => t.2 γ ((isAut_intCast_iff h).1 g)⟩⟩
  have mp : Set.MapsTo twistedBlock (PureShimura2.hermitianDomain2 L J₀) (MixedShimura3.hermitianDomain2 (trivialDatum L) (twistedBlock J₀)) := fun J j => (mem_domain_iff2 h).2 j
  have ac : ∀ γ ∈ Γ, ∀ J ∈ PureShimura2.hermitianDomain2 L J₀, act2 γ J ∈ PureShimura2.hermitianDomain2 L J₀ := fun γ g J j => (ar.1 γ g).2.le ⟨J, j, rfl⟩
  have hImageEq : ∀ U, domain2 (trivialDatum L) (twistedBlock J₀) U = twistedBlock '' PureShimura2.domain2 L J₀ U := fun U => Set.ext fun μ =>
    ⟨fun m => by
      obtain ⟨J, j, rfl⟩ := (hermitianDomain_complexModel_eq_image h).le m.1
      exact ⟨J, ⟨j, (mem_span_iff _).1 m.2⟩, rfl⟩, by
      rintro ⟨J, j, rfl⟩
      exact ⟨mp j.1, (mem_span_iff _).2 j.2⟩⟩
  have hl : ∀ U, {J | ∃ γ ∈ Γ, ∃ J' ∈ PureShimura2.domain2 L J₀ U, J = act2 γ J'} =
      PureShimura2.hermitianDomain2 L J₀ ∩ twistedBlock ⁻¹' MixedShimura2.hull2 (Eqv (trivialDatum L) Γ) (domain2 (trivialDatum L) (twistedBlock J₀) U) := fun U => Set.ext fun J => by
    rw [hImageEq]
    constructor
    · rintro ⟨γ, g, J', j, rfl⟩
      exact ⟨ac γ g J' j.1, _, ⟨J', j, rfl⟩, equiv_iff_exists.2 ⟨γ, g, rfl⟩⟩
    · rintro ⟨-, _, ⟨J', j, rfl⟩, e⟩
      obtain ⟨γ, g, e⟩ := equiv_iff_exists.1 e
      exact ⟨γ, g, J', j, e⟩
  replace z := transfer_of_domain_lifts (𝓕 := vanishingFunctions L J₀ Γ (complexDimension2 (trivialDatum L) (twistedBlock J₀))) (S := PureShimura2.IsSpecialSet L J₀ Γ) (R := fun p q => ∃ γ ∈ Γ, q = act2 γ p)
    (𝓖 := forms2 (trivialDatum L) (twistedBlock J₀) Γ) (T := IsSpecialSet (trivialDatum L) (twistedBlock J₀) Γ) (R' := Eqv (trivialDatum L) Γ) (hermitianDomain_complexModel_eq_image h).symm
    (closed_preimage mp fun F ⟨k, s, f, a, b⟩ => ⟨F ∘ twistedBlock, ⟨k, _, homogeneous_of_form h ar.1 (sum3 fun χ m => (a χ m).1), fun J j => by
      obtain ⟨B, p, -⟩ := frames h (complex_dimension_sl_two h) j
      exact ⟨fun e B p => (b _ _ ((isFrame_complexModel_iff h B).2 p)).1 e, fun e => (b _ _ ((isFrame_complexModel_iff h B).2 p)).2 (e B p)⟩⟩,
      fun _ _ => Iff.rfl⟩)
    (exists_closed_preimage_rep mp fun F ⟨k, f, a, b⟩ => ⟨F ∘ negImPart, ⟨k, {0}, fun _ B => f fun i j => ((killingMatrix2 L ℂ)⁻¹ * of B) i j, fun χ m => by
      rw [Finset.mem_singleton.1 m]
      exact ⟨up h ar.1 a, fun χ' m' x _ => by rw [Finset.mem_singleton.1 m']⟩, fun μ B p => by
      obtain ⟨J, E, q, rfl, rfl⟩ := exists_of_frame h p
      rw [Finset.sum_singleton, Function.comp_apply, negIm_negIMul_eq, b J q.1, vanishing_iff_at_one_frame h (complex_dimension_sl_two h) a q]
      show _ ↔ f ((killingMatrix2 L ℂ)⁻¹ * (killingMatrix2 L ℂ * of E) :) = 0
      rw [nonsing_inv_mul_cancel_left _ _ (killing_det_ne_zero (R := ℂ) h).isUnit]
      rfl⟩, fun J _ => by rw [Function.comp_apply, negIm_negIMul_eq]⟩)
    (fun W => ⟨fun ⟨U, a, b, c⟩ => ⟨_, ⟨U, a, bot_le, hImageEq U ▸ b.image _, rfl⟩, c.trans (hl U)⟩,
      fun ⟨_, ⟨U, a, _, b, c⟩, e⟩ => ⟨U, a, (hImageEq U ▸ b).of_image, by rw [e, c, hl]⟩⟩)
    (fun p hp q => ⟨fun ⟨γ, g, e⟩ => ⟨e ▸ ac γ g p hp, equiv_iff_exists.2 ⟨γ, g, e⟩⟩, fun e => equiv_iff_exists.1 e.2⟩) z
  rw [show Module.finrank ℚ (trivialDatum L).u = 0 from finrank_bot ℚ _, Nat.sub_zero, complex_dimension_sl_two h] at z
  unfold PureShimura2.FinitenessConditions PureShimura2.AtypFinite2 PureShimura2.Atypical2 PureShimura2.Optimal2 PureShimura2.sectionMassDefect PureShimura2.dim PureShimura2.chains2 PureShimura2.Subvariety2
  rw [closed_siegel_eq]
  refine ⟨⟨fun x hx => ?_, z.1.2.2⟩, z.2⟩
  have := z.1.1 x hx
  rwa [show MixedShimura2.hull2 (fun p q => ∃ γ ∈ Γ, q = act2 γ p) {x} = {q | ∃ γ ∈ Γ, q = act2 γ x} from
    Set.ext fun _ => exists_eq_left] at this
end MixedShimura3.C
