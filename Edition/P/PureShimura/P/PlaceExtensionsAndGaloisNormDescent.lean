/- Reading edition
Relates finite places of a number field extension to those below via ramification indices,
shows the Galois action preserves congruence and unit subgroups, and expresses orders of
norms as sums over conjugate places.
-/

import P.PureShimura.U.UnitGroupDivisorsAndCongruenceSubgroups

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PairingBoxLowerBound
open NumberField IsDedekindDomain HeightOneSpectrum WithZero Module
open scoped Classical

theorem exists_galois_invariant_lift {O L K : Type} [CommRing O] [IsDomain O] [Field L] [Field K] [Algebra O L] [Algebra O K] [Algebra L K] [IsScalarTower O L K]
    [IsTorsionFree O L] [FiniteDimensional L K] [IsGalois L K] {I : Ideal O} (j : I ≤ Ideal.jacobson ⊥) (b : Basis Gal(K/L) L K)
    (e : ∀ g, b g = g (b 1)) (m : ∀ g h, b g * b h ∈ I • Submodule.span O (Set.range b)) : ∃ W : AddSubgroup (AdditiveUnits K),
      (∀ x, x ∈ W ↔ u x - 1 ∈ Submodule.span O (Set.range b)) ∧ (∀ (g : Gal(K/L)) x y, u y = g (u x) → x ∈ W → y ∈ W) ∧
      ∀ x, (∀ (g : Gal(K/L)) y, u y = g (u x) → y - x ∈ W) → ∃ y c, u y = algebraMap L K c ∧ y - x ∈ W := by
  generalize hΛ : Submodule.span O (Set.range b) = Λ at m
  have hBMem : ∀ g, b g ∈ Λ := fun g => hΛ.le (Submodule.subset_span ⟨g, rfl⟩)
  have mu : ∀ x ∈ Λ, ∀ y ∈ Λ, x * y ∈ I • Λ := Submodule.mul_le.1 (by
    nth_rw 1 2 [← hΛ]
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨h, rfl⟩, rfl⟩
    exact m g h)
  have hLambdaLeTwistedSpan : ∀ t : Gal(K/L) → K, (∀ g, t g - 1 ∈ Λ) → Λ ≤ Submodule.span O (Set.range fun g => t g * b g) := fun t h =>
    Submodule.le_of_le_smul_of_le_jacobson_bot (hΛ ▸ Submodule.fg_span (Set.finite_range b)) j (hΛ.ge.trans (Submodule.span_le.2 (by
      rintro _ ⟨g, rfl⟩
      rw [show b g = t g * b g - (t g - 1) * b g by ring]
      exact sub_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨g, rfl⟩)) (Submodule.mem_sup_right (mu _ (h g) _ (hBMem g))))))
  refine ⟨{ carrier := {x | u x - 1 ∈ Λ}
            zero_mem' := show (1 : K) - 1 ∈ Λ from (sub_self (1 : K)).symm ▸ zero_mem Λ
            add_mem' := fun {x y} p q => ?_
            neg_mem' := fun {x} p => ?_ }, fun _ => Iff.rfl, fun g x y q p => ?_, fun x h => ?_⟩
  · rw [Set.mem_setOf, uAdd, show u x * u y - 1 = (u x - 1) * (u y - 1) + (u x - 1) + (u y - 1) by ring]
    exact add_mem (add_mem (Submodule.smul_le_right (mu _ p _ q)) p) q
  · obtain ⟨z, q, r⟩ := (Submodule.span_le (p := Λ.map (LinearMap.mulLeft O (u x)))).2
      (by rintro _ ⟨g, rfl⟩; exact ⟨_, hBMem g, rfl⟩) (hLambdaLeTwistedSpan _ (fun _ => p) p)
    rw [Set.mem_setOf, ← zero_sub, u_sub, div_sub_one (coe_ne_zero3 x), ← neg_sub, show u x - u 0 = u x * z from r.symm, neg_div,
      mul_div_cancel_left₀ _ (coe_ne_zero3 x)]
    exact neg_mem q
  · change u y - 1 ∈ Λ
    rw [q, ← map_one g, ← map_sub]
    exact (Submodule.span_le (p := Λ.comap (g.toLinearMap.restrictScalars O))).2
      (by rintro _ ⟨h, rfl⟩; exact show g (b h) ∈ Λ from ((e (g * h)).trans (congrArg g (e h).symm)) ▸ hBMem (g * h)) (hΛ.ge p)
  have x0 := coe_ne_zero3 x
  have t : ∀ g : Gal(K/L), g (u x) / u x - 1 ∈ Λ := fun g => (u_sub (mk _ ((map_ne_zero g).2 x0)) x) ▸ h g _ rfl
  have le := hLambdaLeTwistedSpan _ t
  obtain ⟨c, hc⟩ : ∃ c : Basis Gal(K/L) L K, ⇑c = fun g => g (u x) / u x * b g := ⟨_, coe_basisOfTopLeSpanOfCardEqFinrank _
    (b.span_eq.ge.trans (Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact Submodule.span_le_restrictScalars O L _ (le (hBMem g)))))
    (finrank_eq_card_basis b).symm⟩
  rw [← hc] at le
  have hMulCEqGalois : ∀ g, u x * c g = g (u x * b 1) := fun g => by rw [hc, map_mul, ← e]; field_simp
  have k : algebraMap L K (c.repr 1 1 * Algebra.trace L K (u x * b 1)) / u x - 1 ∈ Λ := by
    rw [map_mul, trace_eq_sum_automorphisms, ← Finset.sum_congr rfl fun g _ => hMulCEqGalois g, ← Finset.mul_sum, mul_div_assoc,
      mul_div_cancel_left₀ _ x0, ← Algebra.smul_def, Finset.smul_sum]
    nth_rw 2 [← c.sum_repr 1]
    rw [← Finset.sum_sub_distrib]
    refine sum_mem fun g _ => ?_
    obtain ⟨r, q⟩ := (c.mem_span_iff_repr_mem O _).1 (le (t g)) g
    have : g (u x) / u x = ∑ h, c.repr 1 h • c (g * h) := by
      rw [div_eq_iff x0, Finset.sum_mul, ← congrArg g (mul_one (u x)), ← congrArg (fun z => g (u x * z)) (c.sum_repr 1),
        Finset.mul_sum, map_sum]
      exact Finset.sum_congr rfl fun h _ => by rw [mul_smul_comm, map_smul, smul_mul_assoc, mul_comm (c _), hMulCEqGalois, hMulCEqGalois]; rfl
    rw [← sub_smul, show c.repr 1 1 - c.repr 1 g = algebraMap O L r by simp [q, this, Finsupp.single_apply], algebraMap_smul, hc]
    exact Λ.smul_mem r (Set.mem_of_eq_of_mem (by ring) <| add_mem (Submodule.smul_le_right (mu _ (t g) _ (hBMem g))) (hBMem g))
  refine ⟨mk _ fun z => b.ne_zero 1 ?_, _, rfl, (congrArg (· - 1 ∈ Λ) (u_sub _ x)).mpr k⟩
  rw [z, zero_div] at k
  simpa using hLambdaLeTwistedSpan _ (fun _ => k) (hBMem 1)

variable {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K] (φ : L →+* K) (w : Place2 K) {R : Set (Place2 L)} {k : ℕ}
def upper_companion : Place2 L := letI := φ.toAlgebra; w.under (𝓞 L)
omit [NumberField L] [NumberField K] in
def hgZero2 : AdditiveUnits L →+ AdditiveUnits K := (Units.map φ.toMonoidHom).toAdditive
theorem exists_ramification_index4 : ∃ e : ℕ, e ≠ 0 ∧ (∀ x, placeValuation w (φ x) = placeValuation (upper_companion φ w) x ^ e) ∧ ∀ x, ord2 w (hgZero2 φ x) = e * ord2 (upper_companion φ w) x := by
  let _ := φ.toAlgebra
  have : w.asIdeal.LiesOver (upper_companion φ w).asIdeal := ⟨rfl⟩
  have k := fun x : L => (valuation_liesOver K (upper_companion φ w) w x).symm
  exact ⟨_, Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver _ (ne_bot _), k, fun x => valuation_eq_iff2.2 ((k (u x)).trans (by
    rw [show valuation L (upper_companion φ w) (u x) = _ from valuation_eq_exp, ← exp_nsmul, nsmul_eq_mul, mul_neg]))⟩
theorem valuation_lt_one_iff_under2 (x : L) : (placeValuation w (φ x) < 1 ↔ placeValuation (upper_companion φ w) x < 1) ∧ (placeValuation w (φ x) ≤ 1 ↔ placeValuation (upper_companion φ w) x ≤ 1) := by
  obtain ⟨e, z, h, -⟩ := exists_ramification_index4 φ w
  rw [h]
  exact ⟨pow_lt_one_iff_of_nonneg zero_le' z, pow_le_one_iff_of_nonneg zero_le' z⟩
theorem order_map_eq_zero_iff (x : AdditiveUnits L) : ord2 w (hgZero2 φ x) = 0 ↔ ord2 (upper_companion φ w) x = 0 := by
  obtain ⟨e, z, -, h⟩ := exists_ramification_index4 φ w
  rw [h, mul_eq_zero, or_iff_right (Int.natCast_ne_zero.2 z)]
theorem exists_place_above4 (v : Place2 L) : ∃ w, upper_companion φ w = v := by
  let _ := φ.toAlgebra
  have := v.isMaximal
  obtain ⟨Q, p, q⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) v.asIdeal
  exact ⟨⟨Q, p.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩, HeightOneSpectrum.ext q.over.symm⟩
theorem preimage_finite (f : R.Finite) : (upper_companion φ ⁻¹' R).Finite := (exists_prescribed_orders f 1 0).elim fun x h =>
  (coordWeight (hgZero2 φ x)).hasFiniteSupport.subset fun w m z => one_ne_zero ((h _ m).1.symm.trans ((order_map_eq_zero_iff φ w x).1 z))
theorem map_mem_congruence_preimage {x : AdditiveUnits L} (h : x ∈ V R k) : hgZero2 φ x ∈ V (upper_companion φ ⁻¹' R) k := fun w m => by
  obtain ⟨e, z, p, -⟩ := exists_ramification_index4 φ w
  rw [show u (hgZero2 φ x) - 1 = φ (u x - 1) by rw [map_sub, map_one]; rfl, p]
  exact (pow_le_of_le_one zero_le' ((h _ m).le.trans (exp_neg_le_one k)) z).trans_lt (h _ m)
def Compatible4 : Prop := (∀ x, placeValuation w (φ x) = placeValuation (upper_companion φ w) x) ∧ ∀ x, ord2 w (hgZero2 φ x) = ord2 (upper_companion φ w) x
variable {φ w} in
theorem isJacobianMinor {x : AdditiveUnits L} (h : ord2 w (hgZero2 φ x) = 1) : Compatible4 φ w := by
  obtain ⟨e, -, p, q⟩ := exists_ramification_index4 φ w
  obtain rfl : e = 1 := Int.natCast_dvd_natCast.1 ⟨_, h.symm.trans (q x)⟩ |> Nat.dvd_one.1
  exact ⟨fun x => (p x).trans (pow_one _), fun x => (q x).trans (one_mul _)⟩
theorem scaleChain (f : R.Finite) {ι : Type} [Finite ι] (c : ι → L) : ∃ ρ : L, ρ ≠ 0 ∧ ∀ v ∈ R, placeValuation v ρ < 1 ∧ ∀ i, placeValuation v (ρ * c i) ≤ 1 := by
  obtain ⟨d, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 L)) c
  obtain ⟨x, h⟩ := exists_prescribed_orders f 1 0
  refine ⟨u x * hInvJNonneg d.1, mul_ne_zero (coe_ne_zero3 x) (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2), fun v m => ?_⟩
  have : placeValuation v (u x) < 1 := (valuation_eq_iff2.1 (h v m).1).trans_lt (exp_lt_exp.2 (show (-1 : ℤ) < 0 by omega))
  refine ⟨by rw [map_mul]; exact (mul_le_of_le_one_right' (valuation_le_one3 _)).trans_lt this, fun i => (e i).elim fun r q => ?_⟩
  rw [mul_assoc, ← q.trans (Algebra.smul_def _ _), map_mul]
  exact mul_le_one' this.le (valuation_le_one3 r)

variable [Algebra L K] (g : Gal(K/L))
variable (L) in
abbrev down2 : Place2 K → Place2 L := upper_companion (algebraMap L K)
variable (K) in
abbrev up : AdditiveUnits L →+ AdditiveUnits K := hgZero2 (algebraMap L K)
abbrev galoisAct2 : AdditiveUnits K →+ AdditiveUnits K := hgZero2 (g : K →+* K)
abbrev placeAct : Place2 K → Place2 K := upper_companion (g : K →+* K)
variable (L) in
def normHom2 : AdditiveUnits K →+ AdditiveUnits L := (Units.map (Algebra.norm L)).toAdditive
theorem galois_action_unramified : Compatible4 (g : K →+* K) w := (exists_prescribed_orders (Set.finite_singleton w) 1 0).elim fun x h =>
  isJacobianMinor (x := galoisAct2 g⁻¹ x) ((congrArg (ord2 w) (ext_of_u_eq (g.apply_symm_apply _))).trans (h w rfl).1)
theorem under_galois_place_eq : down2 L (placeAct g w) = down2 L w := congrArg (upper_companion · w) g.toAlgHom.comp_algebraMap
theorem act_mul7 (h : Gal(K/L)) : placeAct (g * h) w = placeAct h (placeAct g w) := HeightOneSpectrum.ext (Ideal.ext fun _ => Iff.rfl)
theorem act_one5 : placeAct (1 : Gal(K/L)) w = w := HeightOneSpectrum.ext (Ideal.ext fun _ => Iff.rfl)
variable (L K) in
omit [NumberField L] [NumberField K] in
def galoisAction2 : Gal(K/L) →* AddMonoid.End (AdditiveUnits K) :=
  ⟨⟨fun g => galoisAct2 g, AddMonoidHom.ext fun _ => ext_of_u_eq rfl⟩, fun _ _ => AddMonoidHom.ext fun _ => ext_of_u_eq rfl⟩
theorem galois_preserves_congruence {y : AdditiveUnits K} (h : y ∈ V (down2 L ⁻¹' R) k) : galoisAct2 g y ∈ V (down2 L ⁻¹' R) k :=
  antitone_mono (fun w m => show down2 L (placeAct g w) ∈ R from (under_galois_place_eq w g).symm ▸ m) le_rfl (map_mem_congruence_preimage _ h)
theorem galois_preserves_unit_subgroup {y : AdditiveUnits K} (h : y ∈ U (down2 L ⁻¹' R)) : galoisAct2 g y ∈ U (down2 L ⁻¹' R) := fun w m =>
  ((galois_action_unramified w g).2 y).trans (h _ (show down2 L (placeAct g w) ∈ R from (under_galois_place_eq w g).symm ▸ m))
variable [IsGalois L K]
theorem up_norm_eq_sum_conjugates (y : AdditiveUnits K) : up K (normHom2 L y) = ∑ g : Gal(K/L), galoisAct2 g y := ext_of_u_eq ((Algebra.norm_eq_prod_automorphisms L (u y)).trans
  ((congrArg Units.val (toMul_sum _ fun g => galoisAct2 g y)).trans (Units.coe_prod _ _)).symm)
theorem order_up_norm_eq_sum_conjugates (y : AdditiveUnits K) : ord2 w (up K (normHom2 L y)) = ∑ g : Gal(K/L), ord2 (placeAct g w) y := by
  rw [up_norm_eq_sum_conjugates, map_sum]; exact Finset.sum_congr rfl fun g _ => (galois_action_unramified w g).2 y
theorem eval2 (v : Place2 K) : ∃ y : AdditiveUnits K, ∀ w, down2 L w = down2 L v → ord2 w (up K (normHom2 L y)) = ∑ g : Gal(K/L), if placeAct g w = v then 1 else 0 :=
  (exists_prescribed_orders (preimage_finite _ (Set.finite_singleton (down2 L v))) (fun w => if w = v then 1 else 0) 0).imp fun y h w e =>
    (order_up_norm_eq_sum_conjugates w y).trans (Finset.sum_congr rfl fun g _ => (h _ ((under_galois_place_eq w g).trans e)).1)
variable {w} in
theorem exists_supported_translate_relation {v : Place2 K} (e : down2 L w = down2 L v) : ∃ g : Gal(K/L), placeAct g w = v := by_contra fun n => (eval2 (L := L) v).elim fun y h => by
  have := (order_map_eq_zero_iff _ v _).2 ((congrArg (ord2 · (normHom2 L y)) e).symm.trans
    ((order_map_eq_zero_iff _ w _).1 ((h w e).trans (Finset.sum_eq_zero fun g _ => if_neg fun z => n ⟨g, z⟩))))
  rw [h v rfl, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity] at this
  exact one_ne_zero ((if_pos rfl).symm.trans (this 1 (Finset.mem_univ _)))
variable (K) in
theorem exists_galois_descent_addSubgroup (f : R.Finite) : ∃ (W : AddSubgroup (AdditiveUnits K)) (k : ℕ), V (down2 L ⁻¹' R) k ≤ W ∧ (∀ g : Gal(K/L), ∀ x ∈ W, galoisAct2 g x ∈ W) ∧
    (∀ x, (∀ g : Gal(K/L), galoisAct2 g x - x ∈ W) → ∃ c : AdditiveUnits L, up K c - x ∈ W) ∧ W ≤ U (down2 L ⁻¹' R) := by
  obtain rfl | ⟨v₀, m₀⟩ := R.eq_empty_or_nonempty
  · exact ⟨⊤, 0, le_top, fun _ _ _ => trivial, fun _ _ => ⟨0, trivial⟩, fun _ _ _ => False.elim⟩
  obtain ⟨O, hO⟩ : ∃ O : Subring L, ∀ x, x ∈ O ↔ ∀ v ∈ R, placeValuation v x ≤ 1 := ⟨⨅ v ∈ R, (placeValuation v).integer, fun x => by
    simp only [Subring.mem_iInf]; rfl⟩
  let n := IsGalois.normalBasis L K
  obtain ⟨ρ, z, h⟩ := scaleChain f fun p : Gal(K/L) × Gal(K/L) × Gal(K/L) => n.repr (n p.1 * n p.2.1) p.2.2
  let r : O := ⟨ρ, (hO ρ).2 fun v m => (h v m).1.le⟩
  obtain ⟨b, hb⟩ : ∃ b : Basis Gal(K/L) L K, ∀ g, b g = (ρ * ρ) • n g :=
    ⟨n.isUnitSMul fun _ => (mul_ne_zero z z).isUnit, n.isUnitSMul_apply _⟩
  have mm : ∀ g i, b g * b i ∈ Ideal.span {r} • Submodule.span O (Set.range b) := fun g i => by
      rw [show b g * b i = r • ∑ p, (⟨_, (hO _).2 fun v m => (h v m).2 (g, i, p)⟩ : O) • b p by
        rw [hb, hb, smul_mul_smul_comm, ← n.sum_repr (n g * n i), Finset.smul_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun p _ => by simp only [hb, Subring.smul_def, smul_smul, r, n.sum_repr]; congr 1; ring]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self r)
        (sum_mem fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩))
  obtain ⟨W, hWCondition, hWBound, hWSpan⟩ := exists_galois_invariant_lift (I := Ideal.span {r}) ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_jacobson_bot.2 fun y => by
    have o : ∀ v ∈ R, placeValuation v (ρ * y + 1) = 1 := fun v m => eq_one_of_sub_one_lt _ (by
      rw [add_sub_cancel_right, map_mul]; exact (mul_le_of_le_one_right' ((hO _).1 y.2 v m)).trans_lt (h v m).1)
    exact IsUnit.of_mul_eq_one ⟨(ρ * y + 1)⁻¹, (hO _).2 fun v m => by rw [map_inv₀, o v m, inv_one]⟩ (Subtype.ext (mul_inv_cancel₀
      ((Valuation.ne_zero_iff _).1 ((o v₀ m₀).trans_ne one_ne_zero)))))) b
    (fun g => by rw [hb, hb, Algebra.smul_def, Algebra.smul_def, map_mul g, g.commutes, ← IsGalois.normalBasis_apply]) mm
  obtain ⟨τ, z', h'⟩ := scaleChain (preimage_finite (algebraMap L K) f) b.traceDual
  obtain ⟨k, hk⟩ := dependsOn (preimage_finite (algebraMap L K) f) fun w => evalCoeffs_ne_zero (v := w) z'
  refine ⟨W, k, fun x p => (hWCondition x).2 ((b.mem_span_iff_repr_mem O _).2 fun i => ⟨⟨b.repr (u x - 1) i, (hO _).2 fun v m => ?_⟩, rfl⟩),
    fun g x => hWBound g x _ rfl, fun x p => ?_, fun x p w m => ?_⟩
  · obtain ⟨w, rfl⟩ := exists_place_above4 (algebraMap L K) v
    rw [← (valuation_lt_one_iff_under2 _ w _).2, ← b.traceDual_traceDual, Basis.traceDual_repr_apply, Algebra.traceForm_apply, trace_eq_sum_automorphisms]
    refine Valuation.map_sum_le _ fun g _ => (((galois_action_unramified w g).1 _).trans (map_mul _ _ _)).trans_le ?_
    have q : down2 L (placeAct g w) ∈ R := (under_galois_place_eq w g).symm ▸ m
    exact (mul_le_mul' ((p _ q).le.trans (hk _ q)) le_rfl).trans ((map_mul _ _ _).ge.trans ((h' _ q).2 i))
  · obtain ⟨y, c, e, q⟩ := hWSpan x fun g y e => ext_of_u_eq (y := galoisAct2 g x) e ▸ p g
    exact ⟨mk c fun z => coe_ne_zero3 y (by rw [e, z, map_zero]), (congrArg (· - x ∈ W) (ext_of_u_eq (x := y) (y := up K (mk c _)) e)).mp q⟩
  obtain ⟨g, hg⟩ := Finite.exists_max fun g => placeValuation w (b g)
  have hSpanEvalLe : ∀ z ∈ Submodule.span O (Set.range b), placeValuation w z ≤ placeValuation w (b g) := fun z q => by
    induction q using Submodule.span_induction with
    | mem _ q => exact q.elim fun i e => e ▸ hg i
    | zero => exact (map_zero _).trans_le zero_le'
    | add _ _ _ _ p q => exact Valuation.map_add_le _ p q
    | smul a z _ q =>
      rw [Algebra.smul_def, map_mul]
      exact (mul_le_of_le_one_left' ((valuation_lt_one_iff_under2 (algebraMap L K) w a.1).2.2 ((hO _).1 a.2 _ m))).trans q
  have hNegValueNonpos : ∀ y ∈ W, -ord2 w y ≤ 0 := fun y q => exp_le_exp.1 (valuation_eq_exp.ge.trans (by
    rw [← sub_add_cancel (u y) 1]
    exact Valuation.map_add_le _ ((hSpanEvalLe _ ((hWCondition y).1 q)).trans ((mul_le_iff_le_one_right (zero_lt_iff.2 (evalCoeffs_ne_zero (b.ne_zero g)))).1
      ((map_mul _ _ _).ge.trans (hSpanEvalLe _ (Submodule.smul_le_right (mm g g)))))) (map_one _).le))
  have := hNegValueNonpos _ (neg_mem p)
  rw [map_neg] at this
  linarith [hNegValueNonpos x p]

end PureShimura2.PairingBoxLowerBound
