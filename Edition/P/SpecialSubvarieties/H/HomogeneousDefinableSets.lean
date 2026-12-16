/- Reading edition
Defines sets cut out by bounded-degree homogeneous equations and their differences,
proving closure under conjunction, pullback along linear maps, and projective invariance
of membership.
-/

import P.SpecialSubvarieties.S.SecondaryBranchSpecializationConditions
import P.Shimura.C.CountingFamilyBoundReduction
import P.Shimura.T.ThetaModelsAndOrbitCriteria
import P.SpecialSubvarieties.E.ExtensionDegreeBoundAssembly

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.extendedDegree
open PureShimura2 MixedShimura3 MixedShimura3.MixedDatum MixedShimura3.T MvPolynomial Filter Topology Metric
open Siegel2 (NonzeroScalarProportional IsHolomorphicAtIdentity)
open MixedShimura2 (toFiltration_smul2 FixesLowVectors co)

theorem eval_eq_zero_iff_of_orthogonal {κ : Type} {Q : MvPolynomial κ ℂ} {k : ℕ} (h : Q.IsHomogeneous k) {x y : κ → ℂ} (p : NonzeroScalarProportional x y) : eval x Q = 0 ↔ eval y Q = 0 := by
  obtain ⟨s, s0, rfl⟩ := p
  rw [toFiltration_smul2 h, mul_eq_zero, or_iff_right (pow_ne_zero _ s0)]
section
variable {A κ : Type} (Y : Set A) (Θ : A → κ → ℂ) (δ : ℕ)
def scaledOrbitSet (P : A → Prop) : Prop := ∃ 𝒢 : Set (MvPolynomial κ ℂ), (∀ Q ∈ 𝒢, ∃ k ≤ δ, Q.IsHomogeneous k) ∧
  ∀ z ∈ Y, P z ↔ ∀ Q ∈ 𝒢, eval (Θ z) Q = 0
def paddedTensor (W : A → Prop) : Prop := ∃ (P : A → Prop) (ι : Type) (_ : Finite ι) (U : ι → A → Prop), scaledOrbitSet Y Θ δ P ∧ (∀ k, scaledOrbitSet Y Θ δ (U k)) ∧
  ∀ z ∈ Y, W z ↔ P z ∧ ∀ k, ¬ U k z
def HasLinearLift (φ : A → A) : Prop := ∃ G : κ → MvPolynomial κ ℂ, (∀ i, (G i).IsHomogeneous 1) ∧
  ∀ z ∈ Y, φ z ∈ Y ∧ NonzeroScalarProportional (Θ (φ z)) fun i => eval (Θ z) (G i)
variable {Y Θ δ} {P W : A → Prop} {φ : A → A} {z z' : A}
theorem scaledOrbitSet.all {ι : Type} {P : ι → A → Prop} (h : ∀ i, scaledOrbitSet Y Θ δ (P i)) : scaledOrbitSet Y Θ δ fun z => ∀ i, P i z := by
  choose 𝒢 a b using h
  exact ⟨⋃ i, 𝒢 i, fun Q m => let ⟨i, u⟩ := Set.mem_iUnion.1 m; a i Q u, fun z m => ⟨fun u Q v =>
    let ⟨i, v⟩ := Set.mem_iUnion.1 v; (b i z m).1 (u i) Q v, fun u i => (b i z m).2 fun Q v => u Q (Set.mem_iUnion.2 ⟨i, v⟩)⟩⟩
theorem scaledOrbitSet.congr (h : scaledOrbitSet Y Θ δ P) (e : ∀ z ∈ Y, W z ↔ P z) : scaledOrbitSet Y Θ δ W := h.imp fun _ u => ⟨u.1, fun z m => (e z m).trans (u.2 z m)⟩
theorem scaledOrbitSet.admissible_of_choice (h : scaledOrbitSet Y Θ δ P) (m : z ∈ Y) (m' : z' ∈ Y) (p : NonzeroScalarProportional (Θ z) (Θ z')) : P z ↔ P z' :=
  let ⟨_, a, b⟩ := h
  (b z m).trans ((forall₂_congr fun Q v => let ⟨_, _, u⟩ := a Q v; eval_eq_zero_iff_of_orthogonal u p).trans (b z' m').symm)
theorem scaledOrbitSet.pull (h : scaledOrbitSet Y Θ δ P) (l : HasLinearLift Y Θ φ) : scaledOrbitSet Y Θ δ fun z => P (φ z) := by
  obtain ⟨⟨𝒢, a, b⟩, G, g, m⟩ := And.intro h l
  refine ⟨bind₁ G '' 𝒢, Set.forall_mem_image.2 fun Q v => (a Q v).imp fun k u => ⟨u.1, by simpa using! u.2.aeval G g⟩, fun z o =>
    (b _ (m z o).1).trans (Iff.trans (forall₂_congr fun Q v => ?_) Set.forall_mem_image.symm)⟩
  obtain ⟨k, -, u⟩ := a Q v
  rw [MixedShimura2.eval_bind]
  exact eval_eq_zero_iff_of_orthogonal u (m z o).2
theorem scaledOrbitSet.cut2 (h : scaledOrbitSet Y Θ δ P) : GrowthBounds.IsCutOutByHomogeneousEquations Y Θ Set.univ δ {z ∈ Y | P z} :=
  h.imp fun _ u => ⟨fun Q v => ⟨u.1 Q v, fun _ => trivial⟩, Set.ext fun z => and_congr_right (u.2 z)⟩
theorem scaledOrbitSet.ev (h : scaledOrbitSet Y Θ δ P) {x : ℂ → A} (o : IsHolomorphicAtIdentity fun t => Θ (x t)) (m : ∀ t ∈ ball (0 : ℂ) 1, x t ∈ Y) (n : ¬ P (x 0)) :
    ∀ᶠ t in 𝓝 0, ¬ P (x t) := by
  obtain ⟨𝒢, -, b⟩ := h
  obtain ⟨Q, v, u⟩ : ∃ Q ∈ 𝒢, eval (Θ (x 0)) Q ≠ 0 := by simpa [b _ (m 0 (mem_ball_self one_pos))] using n
  filter_upwards [ball_mem_nhds (0 : ℂ) one_pos, (MixedShimura2.N.analytic_on_nhd_eval o Q 0 (mem_ball_self one_pos)).continuousAt.eventually_ne u] with t t1 t2
  exact fun w => t2 ((b _ (m t t1)).1 w Q v)
theorem paddedTensor.admissible_of_choice (h : paddedTensor Y Θ δ W) (m : z ∈ Y) (m' : z' ∈ Y) (p : NonzeroScalarProportional (Θ z) (Θ z')) : W z ↔ W z' :=
  let ⟨_, _, _, _, a, b, c⟩ := h
  (c z m).trans ((and_congr (a.admissible_of_choice m m' p) (forall_congr' fun k => ((b k).admissible_of_choice m m' p).not)).trans (c z' m').symm)
theorem paddedTensor.pull (h : paddedTensor Y Θ δ W) (l : HasLinearLift Y Θ φ) : paddedTensor Y Θ δ fun z => W (φ z) :=
  let ⟨_, ι, i, _, a, b, c⟩ := h
  ⟨_, ι, i, _, a.pull l, fun k => (b k).pull l, fun z m => c _ (l.choose_spec.2 z m).1⟩
variable {α β : Type} {u : A → α → ℂ} {v : A → β → ℂ} (n : ∀ z ∈ Y, u z ≠ 0 ∧ v z ≠ 0) {p p' : MvPolynomial α ℂ} {k : ℕ}
  (h : p.IsHomogeneous k) (h' : p'.IsHomogeneous k) (l : k < δ)
include n h h' l
theorem segre_closed_of_scaled_vanishing (j j' : β) : scaledOrbitSet Y (fun z => htPos2 (u z) (v z)) δ fun z => eval (u z) p * v z j = eval (u z) p' * v z j' := by
  refine ⟨Set.range fun i : α × β => rename (·, i.2) p * X (i.1, j) - rename (·, i.2) p' * X (i.1, j'), Set.forall_mem_range.2 fun i =>
    ⟨k + 1, l, (h.rename_isHomogeneous.mul (isHomogeneous_X _ _)).sub (h'.rename_isHomogeneous.mul (isHomogeneous_X _ _))⟩, fun z m => ?_⟩
  have e : ∀ i : α × β, eval (htPos2 (u z) (v z)) (rename (·, i.2) p * X (i.1, j) - rename (·, i.2) p' * X (i.1, j')) =
      v z i.2 ^ k * u z i.1 * (eval (u z) p * v z j - eval (u z) p' * v z j') := fun i => by
    have y : htPos2 (u z) (v z) ∘ (·, i.2) = v z i.2 • u z := funext fun _ => mul_comm _ _
    simp only [map_sub, map_mul, eval_X, eval_rename, y, toFiltration_smul2 h, toFiltration_smul2 h', htPos2]
    ring
  obtain ⟨⟨i, a⟩, i', b⟩ := And.intro (Function.ne_iff.1 (n z m).1) (Function.ne_iff.1 (n z m).2)
  simp only [Set.forall_mem_range, e]
  exact ⟨fun w i => by rw [w, sub_self, mul_zero], fun w => sub_eq_zero.1 ((mul_eq_zero.1 (w (i, i'))).resolve_left
    (mul_ne_zero (pow_ne_zero _ b) a))⟩
theorem definable_eval_eq : scaledOrbitSet Y (fun z => htPos2 (u z) (v z)) δ fun z => eval (u z) p = eval (u z) p' :=
  (scaledOrbitSet.all fun j => segre_closed_of_scaled_vanishing n h h' l j j).congr fun z m => ⟨fun w _ => by rw [w], fun w =>
    let ⟨j, b⟩ := Function.ne_iff.1 (n z m).2; mul_right_cancel₀ b (w j)⟩
end

variable {g r M : ℕ} {B : MixedDatum g} {κ : Type} [Fintype κ] {θ : Vec2 B.D.n ℝ → κ → ℂ} {𝒯}
theorem modularAction_linearizable (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (M0 : 0 < M) (h2 : 2 ∣ M) (hb : B.D.Base M θ 𝒯) {γ : Siegel2.SubFamily (g + r)} (i : FixesLowVectors γ) {δ : IntGL B.D.n}
    (d : δ ∈ B.D.level2 3) : HasLinearLift (B.X r) (stateAt (co M) θ) (modularAction γ δ) := by
  obtain ⟨π, m, H⟩ := (MixedShimura2.SymmetricOrbitExtensions.toValueContext2 a.G a.l a.b).exists_coord_permutation_of_fixesLow M0 h2 i
  obtain ⟨G, g1, g2⟩ := MixedShimura3.M.ratio_scalar_descends x hb (inv_mem (roundedWeight_le_scaled x.lv _ (one_dvd 3) d))
  refine ⟨fun k => C (Siegel2.ex (m (k.1.1, π.symm k.1.2) / (4 * M))) * rename (((k.1.1, π.symm k.1.2), ·)) (G k.2),
    fun k => (g1 _).rename_isHomogeneous.C_mul _, fun z o => ⟨⟨MixedShimura2.arithmeticAction_mem_of_terms a.G a.l i o.1, HasLocalProductExpansion.arithmeticAction_mem_of_terms x.lv d o.2⟩, ?_⟩⟩
  obtain ⟨s, s0, e⟩ := H _ o.1
  obtain ⟨t, t0, e'⟩ := g2 _ (HasLocalProductExpansion.arithmeticAction_mem_of_terms x.lv d o.2)
  rw [HasLocalProductExpansion.arithmetic_action_inv_apply2] at e'
  refine ⟨t / s, div_ne_zero t0 s0, funext fun k => ?_⟩
  have e1 := e (k.1.1, π.symm k.1.2)
  have y : stateAt (co M) θ z ∘ (((k.1.1, π.symm k.1.2), ·)) = co M z.1 (k.1.1, π.symm k.1.2) • θ z.2 := rfl
  simp only [Equiv.apply_symm_apply] at e1
  rw [map_mul, eval_C, eval_rename, y, toFiltration_smul2 (g1 _), congrFun e' k.2]
  change _ * (_ * (t * _)) = t / s * (co M (Siegel2.act2 γ.1 z.1) (k.1.1, k.1.2) * θ (act2 δ z.2) k.2)
  rw [e1]
  field_simp

theorem exists_finite_coset_representatives5 (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (M0 : 0 < M) (h2 : 2 ∣ M) : ∃ G : Finset (Siegel2.SubFamily (g + r) × IntGL B.D.n),
    G.card ≤ (Fintype.card (Siegel2.LayeredIndex g M)).factorial * (4 * M) ^ Fintype.card (MixedShimura2.PreservesUpper g r M) * (M ^ B.D.n) ^ B.D.n ∧ ∀ γ, FixesLowVectors γ →
      ∀ δ ∈ B.D.level2 3, ∃ t ∈ G, FixesLowVectors t.1 ∧ t.2 ∈ B.D.level2 3 ∧ t.1⁻¹ * γ ∈ MixedShimura2.degree_closure_realization g r M ∧ t.2⁻¹ * δ ∈ B.D.level2 M := by
  classical
  haveI : NeZero M := ⟨M0.ne'⟩
  obtain ⟨Γ, g1, g2⟩ := (MixedShimura2.SymmetricOrbitExtensions.toValueContext2 a.G a.l a.b).exists_bounded_level_representatives (g := g) (r := r) M0 h2
  choose! ρ r1 r2 using fun (t : Fin B.D.n → Fin B.D.n → ZMod M) (h : ∃ γ ∈ B.D.level2 3, γ.1.map (Int.castRingHom (ZMod M)) = t) => h
  refine ⟨Γ ×ˢ Finset.univ.image ρ, (Finset.card_product _ _).trans_le (Nat.mul_le_mul g1 (Finset.card_image_le.trans (by simp))),
    fun γ i δ d => ?_⟩
  obtain ⟨γ', u1, hGammaProp, hGammaSpec⟩ := g2 γ i
  obtain ⟨δ', v0, v1, v2⟩ : ∃ δ' ∈ Finset.univ.image ρ, δ' ∈ B.D.level2 3 ∧
      δ'.1.map (Int.castRingHom (ZMod M)) = δ.1.map (Int.castRingHom (ZMod M)) :=
    ⟨_, Finset.mem_image_of_mem ρ (Finset.mem_univ _), r1 _ ⟨δ, d, rfl⟩, r2 _ ⟨δ, d, rfl⟩⟩
  refine ⟨(γ', δ'), Finset.mem_product.2 ⟨u1, v0⟩, hGammaProp, v1, hGammaSpec,
    ((x.lv _ M).1 _).2 ⟨(((x.lv _ 3).1 _).1 (mul_mem (inv_mem v1) d)).1, fun p q => ?_⟩⟩
  have : (δ'⁻¹ * δ).1.map (Int.castRingHom (ZMod M)) = (1 : SquareMatrix B.D.n ℤ).map (Int.castRingHom (ZMod M)) := by
    rw [Units.val_mul, Matrix.map_mul, ← v2, ← Matrix.map_mul, δ'.inv_mul]
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).1 (congrFun₂ this p q).symm
end ShimuraComponentBounds.extendedDegree
