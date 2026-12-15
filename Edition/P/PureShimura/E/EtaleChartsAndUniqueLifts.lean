/- Reading edition
Proves étale chart lifting results over adically complete rings by approximating ring maps
modulo successive ideal powers, giving unique lifts and selecting a unit Jacobian minor
modulo p.
-/

import P.PureShimura.F.FrobeniusFrameReductionInputs
import P.PureShimura.F.FirstOrderTaylorEstimates
import P.PureShimura.E.EtaleLiftingAcrossAdicQuotients

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HeightCountStatement.IsRelated2
open Matrix PureShimura2.IsPrimrecBoundedIndex TrivSqZeroExt
variable {p m : ℕ} {R B : Type} [CommRing R] [CommRing B] {t₀ t : Fin m → R} {d : Fin m → Derivation ℤ R R} (e : EtaleIdentityChart p t₀)
  (dt : ∀ i j, d i (t₀ j) = if i = j then 1 else 0) {x x' : R →+* B}

theorem etaleIdentityChart_of_boundedStrip (r : EtaleCoordinates3 p t) : EtaleIdentityChart p t := fun B _ I c pIdeal x τ s => by
  simpa only [RingHom.ext_iff, RingHom.comp_apply, Ideal.Quotient.eq] using
    LatticeModel.EtaleLifting.levelSubgroupEtaleReduction_holds p m R t r.1 r.2.2 B I c pIdeal ((Ideal.Quotient.mk I).comp x) τ fun i => Ideal.Quotient.eq.2 (s i)
theorem vecMul_mem_of_mem_ideal (K : Ideal B) {v : Fin m → B} (M : Matrix (Fin m) (Fin m) B) (h : ∀ i, v i ∈ K) (j : Fin m) : (v ᵥ* M) j ∈ K :=
  K.sum_mem (t := Finset.univ) (f := fun i => v i * M i j) fun i _ => K.mul_mem_right _ (h i)
theorem countable_algebraicClosure_rat (I K : Ideal B) {k : ℕ} (h : I ^ k ≤ K) : IsAdicComplete (I.map (Ideal.Quotient.mk K)) (B ⧸ K) :=
  isAdicComplete_of_nilpotent ⟨k, by rw [← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]; exact h⟩
include e
theorem controlled_approx_of_same_point {I : Ideal B} (pIdeal : (p : B) ∈ I) (k : ℕ) (h : ∀ f, x' f - x f ∈ I) (z : ∀ i, x' (t₀ i) - x (t₀ i) ∈ I ^ k) (f : R) :
    x' f - x f ∈ I ^ k := by
  have := countable_algebraicClosure_rat I _ (le_refl (I ^ k))
  exact Ideal.Quotient.eq.1 (DFunLike.congr_fun (e.ext (I := I.map (Ideal.Quotient.mk (I ^ k))) (x := (Ideal.Quotient.mk _).comp x)
    (x' := (Ideal.Quotient.mk _).comp x') (map_natCast (Ideal.Quotient.mk (I ^ k)) p ▸ Ideal.mem_map_of_mem _ pIdeal)
    (fun f => Ideal.mem_map_of_mem _ (h f)) fun i => Ideal.Quotient.eq.2 (z i)) f)
include dt
theorem binomialMatrix {K : Ideal B} {k : ℕ} (selectByKeyOrder : (p : B) ^ k ∈ K) (h : ∀ f g, (x' f - x f) * (x' g - x g) ∈ K) (f : R) :
    x' f - x f - ∑ j, (x' (t₀ j) - x (t₀ j)) * x (d j f) ∈ K := by
  have := countable_algebraicClosure_rat (.span {(p : B)}) K (k := k) (by rwa [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem])
  refine Ideal.Quotient.eq.1 ((e.chain_of_normal (I := (Ideal.span {(p : B)}).map (Ideal.Quotient.mk K)) (x := (Ideal.Quotient.mk K).comp x)
    (δ := .mk' (fun f => Ideal.Quotient.mk K (x' f - x f)) fun f g => by simp only [map_add, map_sub]; ring)
    (map_natCast (Ideal.Quotient.mk K) p ▸ Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)) (fun f g => ?_) dt f).trans ?_)
  · have := Ideal.Quotient.eq_zero_iff_mem.2 (h f g)
    simp only [AddMonoidHom.mk'_apply, RingHom.comp_apply, map_mul, map_sub] at this ⊢
    linear_combination this
  · simp only [AddMonoidHom.mk'_apply, RingHom.comp_apply, map_sum, map_mul]
variable (u : IsUnit (of fun i j => d i (t j)).det)
include u
theorem exists_power_series_correction {K : Ideal B} {k : ℕ} (selectByKeyOrder : (p : B) ^ k ∈ K) (h : ∀ f g, (x' f - x f) * (x' g - x g) ∈ K) (z : ∀ j, x' (t j) = x (t j))
    (f : R) : x' f - x f ∈ K := by
  have a : ∀ i, ((fun j => x' (t₀ j) - x (t₀ j)) ᵥ* (of fun i j => d i (t j)).map x) i ∈ K := fun i => by
    have := binomialMatrix e dt selectByKeyOrder h (t i)
    rwa [z, sub_self, zero_sub, neg_mem_iff] at this
  have b : ∀ j, x' (t₀ j) - x (t₀ j) ∈ K := fun j => by
    have := vecMul_mem_of_mem_ideal K ((of fun i j => d i (t j))⁻¹.map x) a j
    rwa [vecMul_vecMul, ← Matrix.map_mul, mul_nonsing_inv _ u, Matrix.map_one _ (map_zero x) (map_one x), vecMul_one] at this
  simpa using K.add_mem (binomialMatrix e dt selectByKeyOrder h f) (K.sum_mem (t := Finset.univ) fun j _ => K.mul_mem_right (x (d j f)) (b j))
theorem intervalProjection2 : EtaleIdentityChart p t := fun B _ I c pIdeal x τ s => by
  have sq : ∀ (n : ℕ) {y y' : R →+* B}, (∀ f, y' f - y f ∈ I ^ (n + 1)) → ∀ f g, (y' f - y f) * (y' g - y g) ∈ I ^ (n + 2) :=
    fun n _ _ h f g => pow_succ I (n + 1) ▸ Ideal.mul_mem_mul (h f) (Ideal.pow_le_self n.succ_ne_zero (h g))
  have hLiftStep : ∀ (n : ℕ) (y : {y : R →+* B // ∀ i, τ i - y (t i) ∈ I ^ (n + 1)}), ∃ y' : {y : R →+* B // ∀ i, τ i - y (t i) ∈ I ^ (n + 2)},
      ∀ f, y'.1 f - y.1 f ∈ I ^ (n + 1) := fun n ⟨y, h⟩ => by
    let δ := (fun i => τ i - y (t i)) ᵥ* (of fun i j => d i (t j))⁻¹.map y
    have a : ∀ j, δ j ∈ I ^ (n + 1) := vecMul_mem_of_mem_ideal _ _ h
    obtain ⟨y', ⟨b, b'⟩, -⟩ := e B I c pIdeal y (fun j => y (t₀ j) + δ j) fun j => by
      simpa using Ideal.pow_le_self n.succ_ne_zero (a j)
    have w := controlled_approx_of_same_point e pIdeal (n + 1) b fun j => by simpa [b'] using a j
    refine ⟨⟨y', fun i => ?_⟩, w⟩
    have q : ∑ j, δ j * y (d j (t i)) = τ i - y (t i) := congrFun (show δ ᵥ* (of fun i j => d i (t j)).map y = fun i => τ i - y (t i) by
      rw [vecMul_vecMul, ← Matrix.map_mul, nonsing_inv_mul _ u, Matrix.map_one _ (map_zero y) (map_one y), vecMul_one]) i
    have := neg_mem (binomialMatrix e dt (Ideal.pow_mem_pow pIdeal (n + 2)) (sq n w) (t i))
    simp only [b', add_sub_cancel_left, q] at this
    convert this using 1; ring
  choose F hF using hLiftStep
  obtain ⟨y, hYZero, hYApprox, y2⟩ : ∃ y : ℕ → R →+* B, y 0 = x ∧ (∀ n i, τ i - y n (t i) ∈ I ^ (n + 1)) ∧
      ∀ n f, y (n + 1) f - y n f ∈ I ^ (n + 1) :=
    let y : ∀ n : ℕ, {y : R →+* B // ∀ i, τ i - y (t i) ∈ I ^ (n + 1)} := fun n => Nat.rec ⟨x, by simpa using s⟩ F n
    ⟨fun n => (y n).1, rfl, fun n => (y n).2, fun n => hF n (y n)⟩
  have hYDiffMem : ∀ n k f, y (n + k) f - y n f ∈ I ^ (n + 1) := fun n k f => by
    induction k with
    | zero => simp
    | succ k h => simpa [← add_assoc] using Ideal.add_mem _ (Ideal.pow_le_pow_right (by omega) (y2 (n + k) f)) h
  have lim : ∀ j, ∃ σ, ∀ n, σ - y n (t₀ j) ∈ I ^ (n + 1) := fun j => by
    obtain ⟨σ, h⟩ := IsPrecomplete.prec c.toIsPrecomplete (f := fun n => y n (t₀ j)) fun {a b} l => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
      exact (SModEq.sub_mem.2 (by simpa using Ideal.pow_le_pow_right a.le_succ (hYDiffMem a k _))).symm
    refine ⟨σ, fun n => ?_⟩
    have := SModEq.sub_mem.1 (h (n + 1)).symm
    rw [smul_eq_mul, Ideal.mul_top] at this
    simpa using Ideal.add_mem _ this (y2 n (t₀ j))
  choose σ hσ using lim
  obtain ⟨z, ⟨b, b'⟩, -⟩ := e B I c pIdeal x σ fun j => by simpa [hYZero] using hσ j 0
  have k : ∀ i, z (t i) = τ i := fun i => sub_eq_zero.1 (eq_zero_of_mem_all_pow (I := I) fun n => by
    have : ∀ f, z f - y n f ∈ I := fun f => by
      have := hYDiffMem 0 n f
      rw [zero_add, zero_add, pow_one, hYZero] at this
      simpa using I.sub_mem (b f) this
    simpa using Ideal.pow_le_pow_right n.le_succ
      (Ideal.sub_mem _ (controlled_approx_of_same_point e pIdeal (n + 1) this (fun j => by rw [b']; exact hσ j n) (t i)) (hYApprox n i)))
  refine ⟨z, ⟨b, k⟩, fun z' h => RingHom.ext fun f => sub_eq_zero.1 (eq_zero_of_mem_all_pow (I := I) fun n => Ideal.pow_le_pow_right n.le_succ ?_)⟩
  induction n generalizing f with
  | zero => simpa using I.sub_mem (h.1 f) (b f)
  | succ n w => exact exists_power_series_correction e dt u (Ideal.pow_mem_pow pIdeal (n + 2)) (sq n w) (fun j => (h.2 j).trans (k j).symm) f
omit e dt u
theorem exists_finite_generators_mod_p (r : EtaleCoordinates3 p t₀) : ∃ (n : ℕ) (g : Fin n → R), ∀ f, ∃ (P : MvPolynomial (Fin n) ℤ) (f' : R),
    f = MvPolynomial.eval₂Hom (Int.castRingHom R) g P + p * f' := by
  obtain ⟨φ, hφ, -⟩ := r.2.2
  letI := φ.toAlgebra
  haveI : Algebra.Etale _ _ := hφ
  letI := (φ.comp MvPolynomial.C).toAlgebra
  haveI : IsScalarTower (ZMod p) (MvPolynomial (Fin m) (ZMod p)) (R ⧸ Ideal.span {(p : R)}) := .of_algebraMap_eq' rfl
  have : Algebra.FiniteType (ZMod p) (R ⧸ Ideal.span {(p : R)}) :=
    .trans (S := MvPolynomial (Fin m) (ZMod p)) inferInstance inferInstance
  obtain ⟨n, ψ, s⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 this
  choose g hg using fun i => Ideal.Quotient.mk_surjective (ψ (.X i))
  refine ⟨n, g, fun f => ?_⟩
  obtain ⟨P, h⟩ := s (Ideal.Quotient.mk _ f)
  obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective (Int.castRingHom (ZMod p)) (ZMod.ringHom_surjective _) P
  have : (Ideal.Quotient.mk _).comp (MvPolynomial.eval₂Hom (Int.castRingHom R) g) =
      ψ.toRingHom.comp (MvPolynomial.map (Int.castRingHom (ZMod p))) :=
    MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => by simpa using hg i
  obtain ⟨f', w⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 ((DFunLike.congr_fun this P).trans h).symm)
  exact ⟨P, f', sub_eq_iff_eq_add'.1 w⟩
theorem etale_chart_unique_lift : etaleChartUniqueLiftInput := fun p m R _ t₀ d _ r dt t u => ⟨intervalProjection2 (etaleIdentityChart_of_boundedStrip r) dt u, fun V _ _ x x' _ nu z => by
  obtain ⟨n, g, hg⟩ := exists_finite_generators_mod_p r
  let J : Ideal V := .span (Set.range fun i => x' (g i) - x (g i))
  have a : ∀ k f, x' f - x f ∈ Ideal.span {(p : V)} ^ k ⊔ J := fun k => by
    induction k with
    | zero => simp
    | succ k h =>
      intro f
      obtain ⟨P, f', rfl⟩ := hg f
      have := Ideal.Quotient.eq.1 (DFunLike.congr_fun (MvPolynomial.ringHom_ext'
        (f := ((Ideal.Quotient.mk J).comp x').comp (MvPolynomial.eval₂Hom (Int.castRingHom R) g))
        (g := ((Ideal.Quotient.mk J).comp x).comp (MvPolynomial.eval₂Hom (Int.castRingHom R) g)) (Subsingleton.elim _ _)
        fun i => Ideal.Quotient.eq.2 (Ideal.subset_span ⟨i, by simp⟩)) P)
      obtain ⟨b, hb, c, hc, w⟩ := Submodule.mem_sup.1 (h f')
      refine Submodule.mem_sup.2 ⟨_, pow_succ (Ideal.span {(p : V)}) k ▸ Ideal.mul_mem_mul hb (Ideal.mem_span_singleton_self _), _,
        J.add_mem this (J.mul_mem_left p hc), ?_⟩
      simp only [map_add, map_mul, map_natCast]
      linear_combination (p : V) * w
  refine RingHom.ext fun f => sub_eq_zero.1 (eq_zero_of_mem_all_pow (I := Ideal.span {(p : V)}) fun k => ?_)
  have : J ≤ Ideal.span {(p : V)} ^ k := Submodule.le_of_le_smul_of_le_jacobson_bot (Submodule.fg_span (Set.finite_range _))
    (IsLocalRing.maximalIdeal_le_jacobson ⊥) (Ideal.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      refine exists_power_series_correction (etaleIdentityChart_of_boundedStrip r) dt u (k := k) (Ideal.mem_sup_left (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) k)) (fun f g => ?_) z _
      obtain ⟨b, hb, c, hc, w⟩ := Submodule.mem_sup.1 (a k g)
      rw [← w, mul_add]
      exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ hb) (Ideal.mul_mem_mul (nu f) hc)))
  exact sup_le le_rfl this (a k f)⟩
theorem exists_symmetric_section : residueEtaleJacobianSelection := fun p m R _ t d _ r dt n f h hh intervalProjection2 => by
  haveI := r.2.1
  obtain ⟨k, _, ⟨q⟩⟩ : ∃ (k : Type) (_ : Field k), Nonempty (R ⧸ Ideal.span {(p : R)} →+* k) :=
    ⟨FractionRing (R ⧸ Ideal.span {(p : R)}), inferInstance, ⟨algebraMap _ _⟩⟩
  let ι : R →+* k := q.comp (Ideal.Quotient.mk _)
  let v : R → Fin m → k := fun a i => ι (d i a)
  have top : Submodule.span k (Set.range fun j => v (f j)) = ⊤ := by_contra fun ne => by
    obtain ⟨φ, hPhiNeZero, le⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 ne)
    have mu : ∀ a b, v (a * b) = ι a • v b + ι b • v a := fun a b => funext fun i => by simp [v]
    let y₁ : (R ⧸ Ideal.span {(p : R)}) →+* DualNumber k := (inlHom _ _).comp q
    obtain ⟨y, hy⟩ : ∃ y : R →+* DualNumber k, ∀ a, y a = inl (ι a) + inr (φ (v a)) :=
      ⟨{ toFun a := inl (ι a) + inr (φ (v a))
         map_one' := by simp [show v 1 = 0 from funext fun i => by simp [v]]
         map_mul' a b := TrivSqZeroExt.ext (by simp) (by simp [mu, mul_comm])
         map_zero' := by simp [show v 0 = 0 from funext fun i => by simp [v]]
         map_add' a b := by
           simp only [map_add, show v (a + b) = v a + v b from funext fun i => by simp [v], inl_add, inr_add]; abel },
        fun _ => rfl⟩
    let y₂ := Ideal.Quotient.lift (Ideal.span {(p : R)}) y fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
      rw [map_mul, map_natCast, ← map_natCast (y₁.comp (Ideal.Quotient.mk _)), RingHom.comp_apply,
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero, zero_mul]
    have s : Set.range (fun j => Ideal.Quotient.mk (Ideal.span {(p : R)}) (f j)) ⊆ (y₁.eqLocus y₂ : Set _) := by
      rintro _ ⟨j, rfl⟩
      show inl (ι (f j)) = y (f j)
      rw [hy, show φ (v (f j)) = 0 from le (Submodule.subset_span ⟨j, rfl⟩), inr_zero, add_zero]
    have s' : Subring.closure (insert h⁻¹.1 (Set.range fun j => Ideal.Quotient.mk _ (f j))) ≤ y₁.eqLocus y₂ :=
      Subring.closure_le.2 (Set.insert_subset (left_inv_eq_right_inv (a := y₁ h.1) (by rw [← map_mul, h.inv_mul, map_one])
        (by rw [show y₁ h.1 = y₂ h.1 from Subring.closure_le.2 s hh, ← map_mul, h.mul_inv, map_one])) s)
    generalize Subring.closure (insert h⁻¹.1 _) = A at intervalProjection2 s'
    letI := A.subtype.toAlgebra
    haveI : Algebra.Etale A (R ⧸ Ideal.span {(p : R)}) := intervalProjection2
    letI := (y₁.comp A.subtype).toAlgebra
    have := Algebra.FormallyUnramified.ext (R := A) (kerIdeal k k) ⟨2, kerIdeal_sq k k⟩ (g₁ := ⟨y₁, fun _ => rfl⟩)
      (g₂ := ⟨y₂, fun a => (s' a.2).symm⟩) fun a => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        refine Ideal.Quotient.eq.2 (show (inl (ι a) - y a : DualNumber k).fst = 0 by simp [hy])
    refine hPhiNeZero ((Pi.basisFun k _).ext fun j => ?_)
    have q : (inl (ι (t j)) : DualNumber k) = y (t j) := DFunLike.congr_fun this (Ideal.Quotient.mk _ (t j))
    have w : v (t j) = Pi.basisFun k _ j := funext fun i => by simp [v, dt, Pi.single_apply, apply_ite ι]
    simpa [hy, w] using (congrArg snd q).symm
  have := Submodule.exists_fun_fin_finrank_span_eq k (Set.range fun j => v (f j))
  rw [top, finrank_top, Module.finrank_fin_fun] at this
  obtain ⟨w, hw, -, li⟩ := this
  choose J hIndexJ using hw
  refine ⟨J, fun hDetZero => ((isUnit_iff_isUnit_det _).1 ((linearIndependent_rows_iff_isUnit (A := of w)).1 li)).ne_zero ?_⟩
  rw [← det_transpose, show (of w)ᵀ = ι.mapMatrix (of fun i j => d i (f (J j))) from Matrix.ext fun i j => (congrFun (hIndexJ j) i).symm,
    ← RingHom.map_det, RingHom.comp_apply, (Ideal.Quotient.eq_zero_iff_dvd _ _).2 hDetZero, map_zero]

end PureShimura2.HeightCountStatement.IsRelated2
