/- Reading edition
Defines the localization of a function subalgebra on a set and arithmetic orbits of point
sets, then shows orbit hulls, analytic charts and zero loci combine to separate points
outside cut-out sets.
-/

import P.Shimura.M.MixedShimuraFrameFormsAndEmbeddings
import P.PureShimura.S.StructureConstantAdjointAlgebra
import P.SpecialSubvarieties.F.FiniteIndexClosedSetTransfer

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.Sc
section
open Set Filter Topology PureShimura2 PureShimura2.FunctionalTranscendence
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set E} (o : IsOpen Ω) (c : IsPreconnected Ω)
include o c
theorem eq_zero_of_zsmul_eq_zero {f g : E → ℂ} (a : AnalyticOnNhd ℂ f Ω) (b : AnalyticOnNhd ℂ g Ω) (x : ∃ v ∈ Ω, f v ≠ 0) (y : ∃ v ∈ Ω, g v ≠ 0) :
    ∃ v ∈ Ω, f v * g v ≠ 0 := by
  obtain ⟨v, m, x⟩ := x
  obtain ⟨w, m', y⟩ := y
  by_contra n
  exact y (b.eqOn_zero_of_preconnected_of_eventuallyEq_zero c m (((o.eventually_mem m).and
    ((a v m).continuousAt.eventually_ne x)).mono fun u t => by_contra fun z => n ⟨u, t.1, mul_ne_zero t.2 z⟩) m')
theorem exists_prod_ne_zero_of_analytic_on_nhd {ι : Type} (s : Finset ι) {f : ι → E → ℂ} (ne : Ω.Nonempty) (a : ∀ i ∈ s, AnalyticOnNhd ℂ (f i) Ω)
    (x : ∀ i ∈ s, ∃ v ∈ Ω, f i v ≠ 0) : ∃ v ∈ Ω, ∏ i ∈ s, f i v ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ne.imp fun v m => ⟨m, by simp⟩
  | insert i s n ih =>
    rw [Finset.forall_mem_insert] at a x
    simpa only [Finset.prod_insert n] using
      eq_zero_of_zsmul_eq_zero o c a.1 (fun v m => Finset.analyticAt_fun_prod s fun j t => a.2 j t v m) x.1 (ih a.2 x.2)
end
variable {A : Type} {R : Subalgebra ℂ (A → ℂ)} {O : Set A} {φ : A → ℂ}
theorem eval_mvPolynomial_mem {d : Type} {a : A → d → ℂ} (h : ∀ i, (fun u => a u i) ∈ R) (P : MvPolynomial d ℂ) :
    (fun u => MvPolynomial.eval (a u) P) ∈ R := by
  induction P using MvPolynomial.induction_on with
  | C t => simp only [MvPolynomial.eval_C]; exact R.algebraMap_mem t
  | add P Q a b => simp only [map_add]; exact R.add_mem a b
  | mul_X P i a => simp only [map_mul, MvPolynomial.eval_X]; exact R.mul_mem a (h i)
def Q (R : Subalgebra ℂ (A → ℂ)) (O : Set A) : Subalgebra ℂ (A → ℂ) where
  carrier := {φ | ∃ d ∈ R, ∃ F ∈ R, ∀ x ∈ O, d x ≠ 0 ∧ φ x * d x = F x}
  mul_mem' := fun ⟨_, a, _, b, h⟩ ⟨_, a', _, b', h'⟩ => ⟨_, mul_mem a a', _, mul_mem b b', fun x m =>
    ⟨mul_ne_zero (h x m).1 (h' x m).1, by simp only [Pi.mul_apply, ← (h x m).2, ← (h' x m).2]; ring⟩⟩
  add_mem' := fun ⟨_, a, _, b, h⟩ ⟨_, a', _, b', h'⟩ => ⟨_, mul_mem a a', _, add_mem (mul_mem b a') (mul_mem b' a), fun x m =>
    ⟨mul_ne_zero (h x m).1 (h' x m).1, by simp only [Pi.mul_apply, Pi.add_apply, ← (h x m).2, ← (h' x m).2]; ring⟩⟩
  algebraMap_mem' := fun c => ⟨1, one_mem _, _, R.algebraMap_mem c, fun _ _ => ⟨one_ne_zero, mul_one _⟩⟩
theorem mem_localized_of_mem (h : φ ∈ R) : φ ∈ Q R O := ⟨1, one_mem _, _, h, fun _ _ => ⟨one_ne_zero, mul_one _⟩⟩
theorem inv_mem_localized (h : φ ∈ R) (n : ∀ x ∈ O, φ x ≠ 0) : (fun x => (φ x)⁻¹) ∈ Q R O :=
  ⟨_, h, 1, one_mem _, fun x m => ⟨n x m, inv_mul_cancel₀ (n x m)⟩⟩
theorem localized_mem_of_eqOn {φ' : A → ℂ} (h : φ ∈ Q R O) (e : ∀ x ∈ O, φ' x = φ x) : φ' ∈ Q R O :=
  let ⟨d, a, F, b, h⟩ := h; ⟨d, a, F, b, fun x m => e x m ▸ h x m⟩
theorem comp_mem_localized {t : A → A} (h : φ ∈ Q R O) (r : ∀ F ∈ R, (fun x => F (t x)) ∈ R) (m : MapsTo t O O) : (fun x => φ (t x)) ∈ Q R O :=
  let ⟨d, a, F, b, h⟩ := h; ⟨_, r d a, _, r F b, fun _ u => h _ (m u)⟩

variable (hInvExt2 : invariantCoordinateExtension) {G : ActionDatum} {m : Type} [Fintype m] (U : Uniform2 G m) {P : Ideal (MvPolynomial m ℂ)} (z : IsDefiningPrime U P)
  (c : IsPreconnected U.Ω) (ne : U.Ω.Nonempty)
include hInvExt2 z c ne
theorem exists_ideal_zeroLocus_eq_image {φ : Point3 G → ℂ} (a : AnalyticOnNhd ℂ φ U.Ω) (t : ShiftChainCondition U φ) {ι : Type} (s : Finset ι) {f : ι → Point3 G → ℂ}
    (b : ∀ i ∈ s, AnalyticOnNhd ℂ (f i) U.Ω) (h : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∃ i ∈ s, φ (act5 γ v) = f i v) :
    ∃ P' : Ideal (MvPolynomial (Option m) ℂ), MvPolynomial.zeroLocus ℂ P' = (fun v o => Option.elim o (φ v) (U.x v)) '' U.Ω := by
  have mu : ∀ γ', ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, act5 (γ' * γ) v = act5 γ' (act5 γ v) := fun γ' γ u v m =>
    (((action_identities_hold G v).2 γ (U.boundary_condition_of_approx γ u v m)).2.2.2 γ').2
  let Λ : Subgroup (SubFamily G) :=
    { carrier := {γ | γ ∈ U.Γ ∧ ∀ v ∈ U.Ω, φ (act5 γ v) = φ v}
      one_mem' := ⟨one_mem _, fun v _ => congrArg φ (action_identities_hold G v).1⟩
      mul_mem' := fun x y => ⟨mul_mem x.1 y.1, fun v m => by rw [mu _ _ y.1 v m, x.2 _ (U.exists_stabilize_of_monotone _ y.1 v m).1, y.2 v m]⟩
      inv_mem' := fun x => ⟨inv_mem x.1, fun v m => by
        rw [← x.2 _ (U.exists_stabilize_of_monotone _ (inv_mem x.1) v m).1, ← mu _ _ (inv_mem x.1) v m, mul_inv_cancel, (action_identities_hold G v).1]⟩ }
  have k : ∀ γ : U.Γ, ∃ i : s, ∀ v ∈ U.Ω, φ (act5 γ.1⁻¹ v) = f i v := fun γ => by_contra fun n => by
    obtain ⟨v, m, e⟩ := exists_prod_ne_zero_of_analytic_on_nhd U.isOpen c s (f := fun i v => φ (act5 γ.1⁻¹ v) - f i v) ne (fun i u v m =>
      ((a _ (U.exists_stabilize_of_monotone _ (inv_mem γ.2) v m).1).comp ((action_identities_hold G v).2 _ (U.boundary_condition_of_approx _ (inv_mem γ.2) v m)).1).sub (b i u v m))
      fun i u => by_contra fun y => n ⟨⟨i, u⟩, fun v m => by_contra fun w => y ⟨v, m, sub_ne_zero.2 w⟩⟩
    obtain ⟨i, u, w⟩ := h _ (inv_mem γ.2) v m
    exact Finset.prod_ne_zero_iff.1 e i u (sub_eq_zero.2 w)
  choose k hk using k
  have : Finite (U.Γ ⧸ Λ.subgroupOf U.Γ) := .of_injective (fun q => k q.out) fun q q' (e : k _ = k _) =>
    (QuotientGroup.out_eq' q).symm.trans ((QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 <| show (q.out⁻¹ * q'.out).1 ∈ Λ from ⟨(q.out⁻¹ * q'.out).2, fun v m => by
      have s := (U.exists_stabilize_of_monotone _ q'.out.2 v m).1
      refine (congrArg φ (mu q.out.1⁻¹ _ q'.out.2 v m)).trans ?_
      rw [hk _ _ s, e, ← hk _ _ s, ← mu _ _ q'.out.2 v m, inv_mul_cancel, (action_identities_hold G v).1]⟩)).trans (QuotientGroup.out_eq' q'))
  obtain ⟨U', -, e1, e2, P', -, hPProp⟩ := hInvExt2 G m U P Λ φ z c (fun _ u => u.1) Subgroup.finiteIndex_of_finite_quotient a (fun _ u => u.2) t
  exact ⟨P', by rw [hPProp, e1, e2]⟩
theorem cut2 {ν : Point3 G → A} {x : A → m → ℂ} (hAnalytic2 : ∀ F ∈ R, AnalyticOnNhd ℂ (fun v => F (ν v)) U.Ω) (no : MapsTo ν U.Ω O)
    (hXCompat2 : ∀ v ∈ U.Ω, U.x v = x (ν v)) (hCoordMem13 : ∀ i, (fun p => x p i) ∈ Q R O) (hPhiMem14 : φ ∈ Q R O) (t : ShiftChainCondition U fun v => φ (ν v))
    {ι : Type} (s : Finset ι) {f : ι → A → ℂ} (b : ∀ i ∈ s, f i ∈ Q R O)
    (h : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∃ i ∈ s, φ (ν (act5 γ v)) = f i (ν v)) {q} (hq : q ∈ O)
    (n : ∀ v ∈ U.Ω, x (ν v) = x q → φ (ν v) ≠ φ q) :
    ∃ F ∈ R, F q ≠ 0 ∧ ∀ p ∈ O, ∀ v ∈ U.Ω, x p = x (ν v) → φ p = φ (ν v) → F p = 0 := by
  have hAnalyticComp : ∀ φ ∈ Q R O, AnalyticOnNhd ℂ (fun v => φ (ν v)) U.Ω := fun φ ⟨d, a, F, b, h⟩ v m =>
    ((hAnalytic2 F b v m).div (hAnalytic2 d a v m) (h _ (no m)).1).congr ((U.isOpen.eventually_mem m).mono fun w u =>
      (div_eq_iff (h _ (no u)).1).2 (h _ (no u)).2.symm)
  obtain ⟨P', e⟩ := exists_ideal_zeroLocus_eq_image hInvExt2 U z c ne (hAnalyticComp φ hPhiMem14) t s (fun i u => hAnalyticComp _ (b i u)) h
  obtain ⟨T, t1, t2⟩ : ∃ T ∈ P', MvPolynomial.eval (fun o => Option.elim o (φ q) (x q)) T ≠ 0 := by_contra fun y =>
    let ⟨v, m, w⟩ := e.subset (show (fun o => Option.elim o (φ q) (x q)) ∈ _ from fun T u => by_contra fun w => y ⟨T, u, w⟩)
    n v m ((hXCompat2 v m).symm.trans (funext fun i => congrFun w (some i))) (congrFun w none)
  obtain ⟨d, -, F, b, k⟩ := eval_mvPolynomial_mem (R := Q R O) (a := fun p o => Option.elim o (φ p) (x p)) (Option.rec hPhiMem14 hCoordMem13) T
  refine ⟨F, b, (k q hq).2 ▸ mul_ne_zero t2 (k q hq).1, fun p u v m e1 e2 => (k p u).2 ▸ mul_eq_zero_of_left ?_ _⟩
  simp only [e1, e2, ← hXCompat2 v m]
  exact e.ge ⟨v, m, rfl⟩ T t1
end

open Matrix Complex PureShimura2 PureShimura2.L Set
variable {n : ℕ} {D : ActionCompatibilityData n} {μ₀ μ μ' : Vec2 n ℂ} {Γ Λ : Subgroup (IntGL n)} {A W : Set (Vec2 n ℂ)} {R : Subalgebra ℂ (Vec2 n ℂ → ℂ)}
def hbMem (Γ : Subgroup (IntGL n)) (A : Set (Vec2 n ℂ)) : Set (Vec2 n ℂ) := {q | ∃ γ ∈ Γ, ∃ p ∈ A, q = hgZero2 ℂ γ *ᵥ p}
def IsUnipotentStable (D : ActionCompatibilityData n) (W : Set (Vec2 n ℂ)) : Prop := ∀ s ∈ MixedShimura2.spanOver2 ℂ (D.u : Set (Vec2 n ℚ)), ∀ μ ∈ W, (1 + ad D.L ℂ s) *ᵥ μ ∈ W
theorem gl_mul_mulVec (γ δ : IntGL n) (μ : Vec2 n ℂ) : hgZero2 ℂ (γ * δ) *ᵥ μ = hgZero2 ℂ γ *ᵥ hgZero2 ℂ δ *ᵥ μ := by rw [cast_integral_matrix_mul, mulVec_mulVec]
theorem gl_one_mulVec (μ : Vec2 n ℂ) : hgZero2 ℂ (1 : IntGL n) *ᵥ μ = μ := by rw [cast_integral_matrix_one, one_mulVec]
theorem subset_gammaOrbit : W ⊆ hbMem Γ W := fun p u => ⟨1, one_mem _, p, u, (gl_one_mulVec p).symm⟩
theorem gammaOrbit_gammaOrbit : hbMem Γ (hbMem Γ W) = hbMem Γ W := Subset.antisymm
  (fun _ ⟨γ, u, _, ⟨δ, v, p, w, e⟩, e'⟩ => ⟨γ * δ, mul_mem u v, p, w, by rw [gl_mul_mulVec, ← e, e']⟩) subset_gammaOrbit
theorem hull_eq_gammaOrbit_of_stable (h : IsUnipotentStable D W) : MixedShimura2.hull2 (Eqv D Γ) W = hbMem Γ W := Subset.antisymm
  (fun _ ⟨p, u, γ, v, s, w, e⟩ => ⟨γ, v, _, h s w p u, e.trans (mulVec_mulVec _ _ _).symm⟩)
  fun _ ⟨γ, v, p, u, e⟩ => ⟨p, u, γ, v, 0, zero_mem _, by rw [ad_zero, add_zero, mul_one, e]⟩
theorem isUnipotentStable_bot : IsUnipotentStable D.trivialValue2 W := fun s u μ m => by
  rwa [show s = 0 from (Submodule.span_le (p := ⊥)).2 (forall_mem_image.2 fun x v => by
    rw [show x = 0 from v]; exact funext fun _ => Rat.cast_zero) u, ad_zero, add_zero, one_mulVec]
theorem equiv_bot_iff_exists_gamma : Eqv D.trivialValue2 Γ μ μ' ↔ ∃ γ ∈ Γ, μ' = hgZero2 ℂ γ *ᵥ μ := by
  simpa [MixedShimura2.hull2, hbMem] using Set.ext_iff.1 (hull_eq_gammaOrbit_of_stable (Γ := Γ) (isUnipotentStable_bot (D := D) (W := {μ}))) μ'
theorem gl_mulVec_mem_domain (a : IsArithmeticSubgroup D μ₀ Γ) {γ} (u : γ ∈ Γ) (m : μ ∈ hermitianDomain2 D μ₀) : hgZero2 ℂ γ *ᵥ μ ∈ hermitianDomain2 D μ₀ :=
  (a.1 γ u).2.2.2.le ⟨μ, m, congrArg (· *ᵥ μ) (Matrix.ext fun _ _ => ofReal_intCast _)⟩
theorem exists_finite_coset_reps (a : IsArithmeticSubgroup D μ₀ Γ) (a' : IsArithmeticSubgroup D μ₀ Λ) (le : Λ ≤ Γ) :
    ∃ s : Finset (IntGL n), (∀ t ∈ s, t ∈ Γ) ∧ ∀ γ ∈ Γ, ∃ t ∈ s, t * γ ∈ Λ := by
  obtain ⟨T, f, h⟩ := a'.2
  refine ⟨((f.preimage inv_injective.injOn).inter_of_left Γ).toFinset, fun t u => ((Finite.mem_toFinset _).1 u).2, fun γ u => ?_⟩
  obtain ⟨t, v, w⟩ := h γ (a.1 γ u)
  exact ⟨t⁻¹, (Finite.mem_toFinset _).2 ⟨by simpa using v, (Γ.mul_mem_cancel_right u).1 (le w)⟩, w⟩
def SeparatesOutsideOnDomain (D : ActionCompatibilityData n) (μ₀ : Vec2 n ℂ) (R : Subalgebra ℂ (Vec2 n ℂ → ℂ)) (W : Set (Vec2 n ℂ)) : Prop := ∀ q ∈ hermitianDomain2 D μ₀, q ∉ W → ∃ F ∈ R, F q ≠ 0 ∧ ∀ p ∈ W, F p = 0
variable (D μ₀ Γ R) in
structure LocalAlgebraicChart {G : FunctionalTranscendence.ActionDatum} (ν : FunctionalTranscendence.Point3 G → Vec2 n ℂ) {m : Type} [Fintype m] (U : FunctionalTranscendence.Uniform2 G m) (O : Set (Vec2 n ℂ)) (x : Vec2 n ℂ → m → ℂ) : Prop where
  op : ∃ h ∈ R, O = {μ ∈ hermitianDomain2 D μ₀ | h μ ≠ 0}
  zc : (U.Ω.Nonempty → ∃ P, FunctionalTranscendence.IsDefiningPrime U P) ∧ IsPreconnected U.Ω ∧ U.Ω = G.X ∩ ν ⁻¹' O
  hXCompat2 : (∀ v ∈ U.Ω, U.x v = x (ν v)) ∧ ∀ i, (fun p => x p i) ∈ Q R O
  st : ∀ γ ∈ Γ, ∀ μ ∈ O, hgZero2 ℂ γ *ᵥ μ ∈ O ∧ x (hgZero2 ℂ γ *ᵥ μ) = x μ
  sep : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → ∃ γ ∈ Γ, ν v' = hgZero2 ℂ γ *ᵥ ν v
  hZeroSetMatch : ∀ Λ ≤ Γ, ∀ F ∈ forms2 D.trivialValue2 μ₀ Λ, ∃ φ ∈ Q R O, (∀ μ ∈ O, φ μ = 0 ↔ F μ = 0) ∧
    (∀ γ ∈ Λ, ∀ μ ∈ hermitianDomain2 D μ₀, φ (hgZero2 ℂ γ *ᵥ μ) = φ μ) ∧ FunctionalTranscendence.ShiftChainCondition U fun v => φ (ν v)
variable (D μ₀ Γ A R) in
structure AnalyticCoverData {G : FunctionalTranscendence.ActionDatum} (ν : FunctionalTranscendence.Point3 G → Vec2 n ℂ) : Prop where
  ar : IsArithmeticSubgroup D μ₀ Γ
  im : Convex ℝ G.X ∧ ν '' G.X = A ∧ A ⊆ hermitianDomain2 D μ₀
  hAnalytic2 : ∀ F ∈ R, AnalyticOnNhd ℂ (fun v => F (ν v)) G.X
  cl : SeparatesOutsideOnDomain D μ₀ R (hbMem Γ A)
  ch : ∀ p ∈ A, ∃ (m : Type) (_ : Fintype m) (U : FunctionalTranscendence.Uniform2 G m), ∃ O x, p ∈ O ∧ LocalAlgebraicChart D μ₀ Γ R ν U O x
variable (c : ∀ γ ∈ Γ, ∀ F ∈ R, (fun μ => F (hgZero2 ℂ γ *ᵥ μ)) ∈ R)
include c
theorem up (a : IsArithmeticSubgroup D μ₀ Γ) (a' : IsArithmeticSubgroup D μ₀ Λ) (le : Λ ≤ Γ) (h : SeparatesOutsideOnDomain D μ₀ R (hbMem Λ A)) : SeparatesOutsideOnDomain D μ₀ R (hbMem Γ A) := fun q m y => by
  obtain ⟨s, s1, s2⟩ := exists_finite_coset_reps a a' le
  choose! F f1 f2 hCombined3 using fun t (u : t ∈ s) => h _ (gl_mulVec_mem_domain a (s1 t u) m) fun ⟨l, v, p, w, e⟩ =>
    y ⟨t⁻¹ * l, mul_mem (inv_mem (s1 t u)) (le v), p, w, by rw [gl_mul_mulVec, ← e, ← gl_mul_mulVec, inv_mul_cancel, gl_one_mulVec]⟩
  refine ⟨_, prod_mem fun t u => c t (s1 t u) _ (f1 t u), ?_, fun _ ⟨γ, u, p, w, e⟩ => ?_⟩ <;> rw [Finset.prod_apply]
  · exact Finset.prod_ne_zero_iff.2 f2
  · obtain ⟨t, v, z⟩ := s2 γ u
    exact Finset.prod_eq_zero v (hCombined3 t v _ ⟨_, z, p, w, by rw [gl_mul_mulVec, e]⟩)
variable (hInvExt2 : invariantCoordinateExtension) (hOrderAux : formClosureAndSeparation) (h₀ : μ₀ ∈ periodPoints2 D) {G : FunctionalTranscendence.ActionDatum} {ν : FunctionalTranscendence.Point3 G → Vec2 n ℂ} (k : AnalyticCoverData D μ₀ Γ A R ν)
include hInvExt2 hOrderAux h₀ k
theorem dropUnit (a' : IsArithmeticSubgroup D μ₀ Λ) (le : Λ ≤ Γ) : SeparatesOutsideOnDomain D μ₀ R (hbMem Λ A) := fun q m y => by
  by_cases z : q ∈ hbMem Γ A
  swap
  · exact (k.cl q m z).imp fun F u => ⟨u.1, u.2.1, fun _ ⟨γ, v, w⟩ => u.2.2 _ ⟨γ, le v, w⟩⟩
  obtain ⟨γ₀, u₀, p, w₀, e₀⟩ := z
  obtain ⟨ι, _, U, O, x, hxMem, ⟨h, h1, hhProp⟩, ⟨z, cn, om⟩, hXCompat2, st, sep, hZeroSetMatch⟩ := k.ch p w₀
  obtain ⟨s, s1, s2⟩ := exists_finite_coset_reps k.ar a' le
  replace s2 : ∀ γ ∈ Γ, ∃ t ∈ s, ∃ l ∈ Λ, ∀ μ, hgZero2 ℂ t *ᵥ μ = hgZero2 ℂ l *ᵥ hgZero2 ℂ γ *ᵥ μ := fun γ u =>
    let ⟨t, v, w⟩ := s2 _ (inv_mem u); ⟨t, v, _, w, fun μ => by rw [← gl_mul_mulVec, inv_mul_cancel_right]⟩
  obtain ⟨F, f1, f2, hCombined3⟩ := (hOrderAux n D.trivialValue2 μ₀ h₀ Λ a').2 q m ((fun t => hgZero2 ℂ t *ᵥ q) '' s ∩ {p | ¬ Eqv D.trivialValue2 Λ p q})
    (fun _ ⟨⟨t, u, e⟩, _⟩ => e ▸ gl_mulVec_mem_domain k.ar (s1 t u) m) ((s.finite_toSet.image _).inter_of_left _) fun ⟨_, u, v⟩ => u.2 v
  obtain ⟨φ, g1, g2, hPhiProp, hPhiSpec⟩ := hZeroSetMatch Λ le F f1
  have n746359 : ∀ v ∈ U.Ω, ν v ∈ A := fun v u => k.im.2.1.le ⟨v, (om.le u).1, rfl⟩
  have hSurjOnO : ∀ p ∈ A, p ∈ O → ∃ v ∈ U.Ω, ν v = p := fun p u o =>
    let ⟨v, a, b⟩ := k.im.2.1.ge u; ⟨v, om.ge ⟨a, b.symm.subst (motive := (· ∈ O)) o⟩, b⟩
  obtain ⟨v₀, m₀, rfl⟩ := hSurjOnO p w₀ hxMem
  obtain ⟨P, z⟩ := z ⟨v₀, m₀⟩
  have hStable := st _ u₀ _ hxMem
  rw [← e₀] at hStable
  obtain ⟨T, t1, t2, hTBound⟩ := cut2 hInvExt2 U z cn ⟨v₀, m₀⟩ (fun F u => (k.hAnalytic2 F u).mono fun _ v => (om.le v).1) (fun _ v => (om.le v).2) hXCompat2.1 hXCompat2.2 g1 hPhiSpec
    s (f := fun t μ => φ (hgZero2 ℂ t *ᵥ μ)) (fun t u => comp_mem_localized g1 (c t (s1 t u)) fun μ o => (st t (s1 t u) μ o).1)
    (fun g u v o => by
      obtain ⟨γ, a, b⟩ := sep v o _ (U.exists_stabilize_of_monotone g u v o).1 (U.exists_stabilize_of_monotone g u v o).2.symm
      obtain ⟨t, i, l, j, e⟩ := s2 γ a
      exact ⟨t, i, by rw [b, e, hPhiProp l j _ (gl_mulVec_mem_domain k.ar a (k.im.2.2 (n746359 v o)))]⟩) hStable.1 fun v o e1 e2 => by
      obtain ⟨γ, a, b⟩ := sep v₀ m₀ v o (by rw [hXCompat2.1 v o, hXCompat2.1 v₀ m₀, e1, hStable.2])
      obtain ⟨t, i, l, j, e⟩ := s2 _ (mul_mem a (inv_mem u₀))
      replace e : hgZero2 ℂ t *ᵥ q = hgZero2 ℂ l *ᵥ ν v := by rw [e, e₀, ← gl_mul_mulVec _ γ₀, inv_mul_cancel_right, b]
      refine f2 ((g2 q hStable.1).1 ?_)
      rw [← e2, ← hPhiProp l j _ (k.im.2.2 (n746359 v o)), ← e]
      refine (g2 _ (st t (s1 t i) q hStable.1).1).2 (hCombined3 _ ⟨⟨t, i, rfl⟩, fun r => ?_⟩)
      obtain ⟨l', j', e'⟩ := equiv_bot_iff_exists_gamma.1 r
      exact y ⟨l' * l, mul_mem j' j, _, n746359 v o, by rw [gl_mul_mulVec, ← e, ← e']⟩
  refine ⟨_, mul_mem t1 h1, mul_ne_zero t2 (hhProp.le hStable.1).2, fun p' ⟨l, j, p, w, e⟩ => mul_eq_zero.2 (or_iff_not_imp_right.2 fun r => ?_)⟩
  have o' : p' ∈ O := hhProp.ge ⟨e ▸ gl_mulVec_mem_domain a' j (k.im.2.2 w), r⟩
  have o := (st _ (le (inv_mem j)) _ o').1
  rw [e, ← gl_mul_mulVec, inv_mul_cancel, gl_one_mulVec] at o
  obtain ⟨v, m', rfl⟩ := hSurjOnO p w o
  exact hTBound _ o' v m' (e ▸ (st l (le j) _ o).2) (e ▸ hPhiProp l j _ (k.im.2.2 w))
end MixedShimura3.Sc
