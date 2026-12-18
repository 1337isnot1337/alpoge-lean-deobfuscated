/- Reading edition
Shows points in the polynomial closure of projectivized theta images are themselves
images, relates level-M and level-3 coordinates, and checks that automorphisms act
compatibly on projective theta coordinates.
-/

import P.PureShimura.T.ThetaLocalInverseViaUltralimits
import P.PureShimura.S.SlashActionOnGrowthFunctions
import P.PureShimura.C.CayleyChartComplexProjectors

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.Z.logT
open Matrix Complex MvPolynomial PureShimura2.Datum2 PureShimura2.H PureShimura2.L PureShimura2.LinearGroup
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F (embed2 AlgNumbers)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open PureShimura2.EntrywiseAnalyticAt (ProjectiveThetaImageInvariance)
open PureShimura2.EntrywiseAnalyticAt.P (relMatrix)
variable {M k l : ℕ} {D : Datum2} {α : SquareMatrix D.n ℚ} {γ : IntGL D.n} {x y : Vec2 D.n ℝ} {f f' : Vec2 D.n ℝ → ℂ} {ι ι' : Type}

def transport2 (E : Set (ι → ℂ)) (z : ι → ℂ) : Prop := ∀ P : MvPolynomial ι ℂ, (∀ e ∈ E, eval e P = 0) → eval z P = 0
theorem transport2.map {E : Set (ι → ℂ)} {E' : Set (ι' → ℂ)} {z : ι → ℂ} (h : transport2 E z) (g : ι' → ι) (m : ∀ e ∈ E, e ∘ g ∈ E') :
    transport2 E' (z ∘ g) := fun P a => (eval_rename _ _ _).symm.trans (h _ fun e b => (eval_rename _ _ _).trans (a _ (m e b)))
theorem transport2.eq {E : Set (ι → ℂ)} {z : ι → ℂ} (h : transport2 E z) (P Q : MvPolynomial ι ℂ) (a : ∀ e ∈ E, eval e P = eval e Q) :
    eval z P = eval z Q := sub_eq_zero.1 ((map_sub _ _ _).symm.trans (h _ fun e b => (map_sub _ _ _).trans (sub_eq_zero.2 (a e b))))
theorem isHomogeneous_eval_smul [Fintype ι] {P : MvPolynomial ι ℂ} (h : P.IsHomogeneous k) (c : ℂ) (u : ι → ℂ) :
    eval (c • u) P = c ^ k * eval u P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d a => ?_
  rw [← h (mem_support_iff.1 a), Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, mul_left_comm,
    ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => by simp [mul_pow])
theorem projectiveEmbedding_eq_inv_smul (θ : Vec2 D.n ℝ → ι → ℂ) (c₀ : ι) (x : Vec2 D.n ℝ) : embed2 θ c₀ x = (θ x c₀)⁻¹ • θ x :=
  _root_.funext fun _ => div_eq_inv_mul _ _
theorem eq_projEmbed_of_polyClosure [Fintype ι] {θ : Vec2 D.n ℝ → ι → ℂ} {𝒯} (h : D.Base M θ 𝒯) {c₀ : ι} {u : ι → ℂ}
    (z : transport2 {e | ∃ x ∈ D.X, θ x c₀ ≠ 0 ∧ e = embed2 θ c₀ x} u) (t : ∃ T ∈ 𝒯, ∏ i ∈ T, u i ≠ 0) :
    ∃ x ∈ D.X, θ x c₀ ≠ 0 ∧ u = embed2 θ c₀ x := by
  have o : u c₀ = 1 := by
    simpa only [eval_X, map_one] using z.eq (MvPolynomial.X c₀) 1 (by
      rintro _ ⟨x, -, a, rfl⟩
      rw [eval_X, map_one]; exact div_self a)
  obtain ⟨x, m, p⟩ := h.model.image u (Function.ne_iff.2 ⟨c₀, o.trans_ne one_ne_zero⟩) t fun k P a b => z P (by
    rintro _ ⟨x, m, -, rfl⟩
    rw [projectiveEmbedding_eq_inv_smul, isHomogeneous_eval_smul a, b x m, mul_zero])
  exact ⟨x, m, (ne_zero_iff_of_proportional3 p c₀).1 (o.trans_ne one_ne_zero), _root_.funext fun b =>
    ((congrArg (u b / ·) o).trans (div_one _)).symm.trans (ratio_eq_of_proportional2 p c₀ b)⟩

theorem homogeneous_mul (h : D.IsAutomorphicForm M k f) (h' : D.IsAutomorphicForm M l f') : D.IsAutomorphicForm M (k + l) fun y => f y * f' y :=
  ⟨(relMatrix D).mul_mem h.1 h'.1, fun γ g y m => by beta_reduce; rw [h.2 γ g y m, h'.2 γ g y m]; ring⟩
theorem homogeneous_pow3 (h : D.IsAutomorphicForm M k f) (l : ℕ) : D.IsAutomorphicForm M (k * l) fun y => f y ^ l :=
  ⟨(relMatrix D).pow_mem h.1 l, fun γ g y m => by beta_reduce; rw [h.2 γ g y m]; ring⟩
variable (cn : ProjectiveThetaImageInvariance) (c : ThetaCoordinateChange D) (I : D.EquivariantBasisChanges D α) (L : ∀ γ ∈ D.level2 M, ∃ δ ∈ D.level2 3, α * castMap2 γ = castMap2 δ * α)
include cn c I L
theorem homogeneousCoefficients_scale (h : D.IsAutomorphicForm 3 k f) : D.IsAutomorphicForm M k (scaleFactor5.certificateBoxes D (realMatrix α) k f) := by
  refine ⟨scaleFactor5.K.slash_mem_growthFunctions cn cayley_param_bijection lie_domain_chart_structure c (scaleFactor5.K.isGood_realMatrix_of_rational I) h.1, fun γ g y m => ?_⟩
  obtain ⟨δ, d, e⟩ := L γ g
  have z : ∀ γ : IntGL D.n, (hgZero2 ℝ γ).map ofReal = γ.1.map (Int.cast : ℤ → ℂ) := fun γ => Matrix.ext fun _ _ => ofReal_intCast _
  have e0 := congrArg (fun A => (realMatrix A).map ofRealHom) e
  simp only [ratMatrixToReal_mul, realMatrix_evalPolynomial_eq_cast, Matrix.map_mul] at e0
  have e1 := ((scaleFactor5.K.spliceComm cn (scaleFactor5.K.realAut_of_intAut cn g) m).2 _).symm.trans ((congrArg (D.idx5 · y) e0).trans
    ((scaleFactor5.K.spliceComm cn (scaleFactor5.K.isGood_realMatrix_of_rational I) m).2 _))
  have e2 : D.idx5 ((realMatrix α).map ofReal) (act2 γ y) * D.idx5 (γ.1.map Int.cast) y =
      D.idx5 (δ.1.map Int.cast) (modularAction D α y) * D.idx5 ((realMatrix α).map ofReal) y := by rw [← z, ← z]; exact e1
  have hEquivariant : modularAction D α (act2 γ y) = act2 δ (modularAction D α y) := by rw [← actOn_intCast_eq_arithmeticAction, ← actOn_intCast_eq_arithmeticAction, ← action_mul4, e, action_mul4]
  change f (modularAction D α (act2 γ y)) / _ = _ * (f (modularAction D α y) / _)
  rw [hEquivariant, h.2 δ d _ (mapsTo2 I m), mul_div_assoc', div_eq_div_iff (pow_ne_zero _ (scaleFactor5.K.spliceComm cn (scaleFactor5.K.isGood_realMatrix_of_rational I) (action_mem_domain2 g m)).1)
    (pow_ne_zero _ (scaleFactor5.K.spliceComm cn (scaleFactor5.K.isGood_realMatrix_of_rational I) m).1), mul_right_comm, ← mul_pow, ← e2, mul_pow]
  ring
theorem thetaThree_of_polyClosure (C : D.ThetaFamilyData) (M0 : 0 < M) (hCubeMul : 3 ∣ M) {c₀ : Fin (C.r M)} {a : Fin (C.r 3)} {z : Fin (C.r M) ⊕ Fin (C.r 3) → ℂ}
    (h : transport2 {e | ∃ x ∈ D.X, C.θ M x c₀ ≠ 0 ∧ e ∘ .inl = embed2 (C.θ M) c₀ x ∧ e ∘ .inr = embed2 (C.θ 3) a (modularAction D α x)} z)
    (m : x ∈ D.X) (n : C.θ M x c₀ ≠ 0) (e : z ∘ .inl = embed2 (C.θ M) c₀ x) : z ∘ .inr = embed2 (C.θ 3) a (modularAction D α x) := by
  obtain ⟨k, -, h3⟩ := (first_index_card_le_two_pow_T C).full
  obtain ⟨K, K0, hM⟩ := (C.base M M0 hCubeMul).1.full
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero K0.ne'
  have f := fun b => homogeneousCoefficients_scale cn c I L ((h3 1 fun y => C.θ 3 y b).2 ⟨_, isHomogeneous_X ℂ b, fun y _ => (eval_X _).symm⟩)
  choose B b1 b2 using fun a b => (hM (k * 1) _).1 ((show k * 1 * K + k * 1 = (K + 1) * (k * 1) by ring) ▸
    homogeneous_mul (homogeneous_pow3 (f a) K) (f b))
  have hExistsJ : ∀ x ∈ D.X, C.θ M x c₀ ≠ 0 → ∃ J, J ≠ 0 ∧ ∀ a b,
      eval (embed2 (C.θ M) c₀ x) (B a b) = J * (C.θ 3 (modularAction D α x) a ^ K * C.θ 3 (modularAction D α x) b) := fun x m n =>
    ⟨_, mul_ne_zero (pow_ne_zero (k * 1) (inv_ne_zero n)) (pow_ne_zero (K + 1) (inv_ne_zero (pow_ne_zero (k * 1)
      (scaleFactor5.K.spliceComm cn (scaleFactor5.K.isGood_realMatrix_of_rational I) m).1))), fun a b => by
        rw [projectiveEmbedding_eq_inv_smul, isHomogeneous_eval_smul (b1 a b), ← b2 a b x m]
        change _ * ((C.θ 3 (modularAction D α x) a / _) ^ K * (C.θ 3 (modularAction D α x) b / _)) = _
        generalize D.idx5 ((realMatrix α).map ofReal) x ^ (k * 1) = j
        ring⟩
  have r : ∀ (s t s' t' : Fin (C.r 3)) (P Q : MvPolynomial (Fin (C.r 3)) ℂ), (∀ w : Fin (C.r 3) → ℂ,
      w s ^ K * w t * eval (fun b => w b / w a) P = w s' ^ K * w t' * eval (fun b => w b / w a) Q) →
      C.θ 3 (modularAction D α x) s ^ K * C.θ 3 (modularAction D α x) t * eval (z ∘ .inr) P =
        C.θ 3 (modularAction D α x) s' ^ K * C.θ 3 (modularAction D α x) t' * eval (z ∘ .inr) Q := fun s t s' t' P Q w => by
    have := h.eq (rename .inl (B s t) * rename .inr P) (rename .inl (B s' t') * rename .inr Q) (by
      rintro y ⟨x, m, n, e, e'⟩
      obtain ⟨J, -, hIndexJ⟩ := hExistsJ x m n
      simp only [map_mul, eval_rename, e, e', hIndexJ, mul_assoc J]
      exact congrArg _ (w _))
    obtain ⟨J, hJNe, hIndexJ⟩ := hExistsJ x m n
    simp only [map_mul, eval_rename, e, hIndexJ, mul_assoc J] at this
    exact mul_left_cancel₀ hJNe this
  funext b
  change z (.inr b) = C.θ 3 (modularAction D α x) b / C.θ 3 (modularAction D α x) a
  obtain ⟨s, s0⟩ := Function.ne_iff.1 ((first_index_card_le_two_pow_T C).model.ne _ (mapsTo2 I m))
  have r1 := r a a a b (MvPolynomial.X b) (MvPolynomial.X a) fun w => by simp only [eval_X]; ring
  have r2 := r a a a a (MvPolynomial.X a) 1 fun w => by by_cases o : w a = 0 <;> simp [o]
  have hInst := r s s a a (MvPolynomial.X b) (MvPolynomial.X s ^ (K + 1) * MvPolynomial.X b) fun w => by
    by_cases o : w a = 0
    · simp [o]
    · simp only [map_mul, map_pow, eval_X, div_pow]
      field_simp
      ring
  simp only [eval_X, map_one, Function.comp_apply] at r1 r2 hInst
  generalize C.θ 3 (modularAction D α x) = w at r1 r2 hInst s0
  by_cases o : w a = 0
  · rw [o, mul_zero, zero_mul] at hInst
    rw [o, div_zero]
    exact (mul_eq_zero.1 hInst).resolve_left (mul_ne_zero (pow_ne_zero _ s0) s0)
  · rw [mul_left_cancel₀ (mul_ne_zero (pow_ne_zero K o) o) r2, mul_one, mul_assoc] at r1
    exact (eq_div_iff o).2 ((mul_comm _ _).trans (mul_left_cancel₀ (pow_ne_zero K o) r1))
omit cn c I L

variable (C : D.ThetaFamilyData) {σ : ℂ ≃+* ℂ}
theorem rootOfUnity_mem_algebraic (M0 : 0 < M) (hCubeMul : 3 ∣ M) : C.ζ M ∈ AlgNumbers := mem_algebraicClosure_iff.2 (C.base M M0 hCubeMul).2
theorem theta_ne_zero_iff_of_translation {θ : Vec2 D.n ℝ → ι → ℂ} (h : Siegel2.F.GaloisRelated D.X θ σ x y) (a : ι) : θ y a ≠ 0 ↔ θ x a ≠ 0 :=
  (ne_zero_iff_of_proportional3 h.2.2 a).trans (map_ne_zero σ)
theorem aut_projEmbed_eq {θ : Vec2 D.n ℝ → ι → ℂ} (h : Siegel2.F.GaloisRelated D.X θ σ x y) (a b : ι) : σ (embed2 θ a x b) = embed2 θ a y b :=
  (map_div₀ σ _ _).trans (ratio_eq_of_proportional2 h.2.2 a b).symm
theorem exists_mem_congruence_of_galois_fixed (M0 : 0 < M) (hCubeMul : 3 ∣ M) (hDetNe22 : σ (C.ζ 3) = C.ζ 3) (hZetaMem11 : σ (C.ζ M) = C.ζ M) (m : x ∈ D.X) {c₁}
    (n : C.θ 3 x c₁ ≠ 0) (h : ∀ i, σ (embed2 (C.θ 3) c₁ x i) = embed2 (C.θ 3) c₁ x i) :
    ∃ γ ∈ D.level2 3, ∃ u, C.GaloisCompatibleData σ x (act2 γ x) u ∧ sameValueAt M (u M) 1 := by
  obtain ⟨x', u, a, b⟩ := (C.ex M σ M0 hCubeMul hZetaMem11).1 x m
  have j := (C.ex 3 σ three_pos dvd_rfl hDetNe22).2 _ _ _ a (C.wf _ _ _ _ a).2.2.1
  obtain ⟨γ, g, rfl⟩ := ((first_index_card_le_two_pow_T C).sep _ m _ j.2.1).1 (proportional_of_div_eq n ((theta_ne_zero_iff_of_translation j _).2 n) fun i => (aut_projEmbed_eq j _ i).symm.trans (h i))
  exact ⟨γ, g, u, a, b⟩

theorem level2 (cn : ProjectiveThetaImageInvariance) (ch : FunctionalTranscendence.PeriodCoordinateTopology) (idealUnit : Siegel2.F.GaloisTransitivity) (powAct : DefiningIdealOfGaloisVanishing) (ga : GaloisActionOnDomainPoints) : uniformGeneralTypeBound := by
  intro D C M a 𝒜 c₀ L p m n
  obtain ⟨c, -⟩ := ch D
  have hCubeMul := residue_zero_iff_exists_nsmul L
  refine ⟨fun y hy t => ?_, fun c₁ j n1 => ?_⟩
  · have z : transport2 {e | ∃ x ∈ D.X, C.θ M x c₀ ≠ 0 ∧ e = etaOfScale C M 𝒜 c₀ x} y := fun P h => hy P (powAct _ _ P fun σ s => by
      have hZetaMem11 := s _ (rootOfUnity_mem_algebraic C L.1 hCubeMul)
      obtain ⟨x, u, a1, a2⟩ := (C.ex M σ L.1 hCubeMul hZetaMem11).1 p m
      have j := (C.ex M σ L.1 hCubeMul hZetaMem11).2 _ _ _ a1 a2
      exact h _ ⟨x, j.2.1, (theta_ne_zero_iff_of_translation j _).2 n, _root_.funext
        (ga D C M a 𝒜 σ p x u L (s _ (rootOfUnity_mem_algebraic C three_pos dvd_rfl)) hZetaMem11 a1 a2 c₀)⟩)
    obtain ⟨x, a1, a2, a3⟩ := eq_projEmbed_of_polyClosure (C.base M L.1 hCubeMul).1 (z.map .inl (by
      rintro _ ⟨x, a1, a2, rfl⟩; exact ⟨x, a1, a2, rfl⟩)) t
    refine ⟨x, a1, a2, _root_.funext ?_⟩
    rintro (j | ⟨i, s, b⟩)
    · exact (congrFun a3 j).symm
    · exact (congrFun (thetaThree_of_polyClosure cn c (L.2.1.choose_spec.2 i).1.1 (L.2.2 i) C L.1 hCubeMul (a := s)
        (z.map (Sum.map id fun b => (i, s, b)) (by rintro _ ⟨x, a1, a2, rfl⟩; exact ⟨x, a1, a2, rfl, rfl⟩)) a1 a2 a3) b).symm
  · rw [← IntermediateField.isAlgebraic_adjoin_iff]
    have k : ∀ i, embed2 (C.θ 3) c₁ p i ∈ IntermediateField.adjoin ℚ (Set.range (embed2 (C.θ 3) c₁ p)) := fun i =>
      IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    haveI : Countable (IntermediateField.adjoin ℚ (Set.range (embed2 (C.θ 3) c₁ p))) := Cardinal.mk_le_aleph0_iff.1
      ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans (max_le (max_le Cardinal.mk_le_aleph0
        (Set.finite_range _).countable.le_aleph0) le_rfl))
    generalize IntermediateField.adjoin ℚ (Set.range (embed2 (C.θ 3) c₁ p)) = F at *
    haveI : Countable (SquareMatrix D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
    haveI : Countable (IntGL D.n) := Units.val_injective.countable
    have z : ∀ M, 0 < M → 3 ∣ M → C.ζ M ∈ algebraicClosure F ℂ := fun M a b =>
      mem_algebraicClosure_iff.2 ((C.base M a b).2.tower_top F)
    have : IsAlgebraic (algebraicClosure F ℂ) (etaOfScale C M 𝒜 c₀ p j) := (idealUnit (algebraicClosure F ℂ).toSubfield
      ((Algebraic.countable F ℂ).mono fun a h => mem_algebraicClosure_iff.1 h).to_subtype).2.1 _
        ((Set.countable_range fun γ : IntGL D.n => etaOfScale C M 𝒜 c₀ (act2 γ p) j).mono (by
          rintro _ ⟨σ, s, rfl⟩
          have hDetNe22 := s _ (z 3 three_pos dvd_rfl)
          have hZetaMem11 := s _ (z M L.1 hCubeMul)
          obtain ⟨γ, -, u, a1, a2⟩ := exists_mem_congruence_of_galois_fixed C L.1 hCubeMul hDetNe22 hZetaMem11 m n1 fun i =>
            s _ ((algebraicClosure F ℂ).algebraMap_mem ⟨_, k i⟩)
          exact ⟨γ, (ga D C M a 𝒜 σ p _ u L hDetNe22 hZetaMem11 a1 a2 c₀ j).symm⟩))
    exact this.restrictScalars F

end PureShimura2.Z.logT
