/- Reading edition
Defines the additive unit group of a number field, its valuation orders at finite places,
congruence and unit subgroups, and the divisor map, proving approximation results, finite
generation and rank formulas for S-units.
-/

import P.PureShimura.L.LatticeEndomorphismIndexAndRankIdentities

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PairingBoxLowerBound
open NumberField IsDedekindDomain HeightOneSpectrum WithZero Module
open scoped Classical

section
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) {x y ζ : F} {l : ℕ}
theorem eq_one_of_sub_one_lt (h : v (x - 1) < 1) : v x = 1 := (v.map_eq_of_sub_lt (by rwa [map_one])).trans v.map_one
theorem geom_sum_sub_le (h : v y ≤ 1) (l : ℕ) : v (∑ j ∈ Finset.range l, y ^ j - l) ≤ v (y - 1) := by
  rw [show ∑ j ∈ Finset.range l, y ^ j - l = ∑ j ∈ Finset.range l, (y ^ j - 1) by simp]
  refine v.map_sum_le fun j _ => ?_
  rw [← geom_sum_mul, map_mul]
  exact mul_le_of_le_one_left' (v.map_sum_le fun i _ => by rw [map_pow]; exact pow_le_one' h i)
theorem eq_one_of_pow_eq_one2 (z : l ≠ 0) (h : v (y ^ l) = 1) : v y = 1 := (pow_eq_one_iff_of_nonneg zero_le' z).1 (by rwa [← map_pow])
theorem le_sub_one_of_root (z : l ≠ 0) (h : ζ ^ l = 1) (n : ζ ≠ 1) : v l ≤ v (ζ - 1) := by
  have := geom_sum_sub_le v (eq_one_of_pow_eq_one2 v z (by rw [h, map_one])).le l
  rwa [(mul_eq_zero.1 ((geom_sum_mul ζ l).trans (sub_eq_zero.2 h))).resolve_right (sub_ne_zero.2 n), zero_sub, v.map_neg] at this
theorem natCast_le_one8 (l : ℕ) : v l ≤ 1 := by simpa using v.map_sum_le (s := Finset.range l) (f := fun _ => 1) fun _ _ => v.map_one.le
theorem exists_root_close (h : IsPrimitiveRoot ζ l) (z : 0 < l) (a : v (x ^ l - 1) < v l ^ l) :
    ∃ i < l, v (x - ζ ^ i) < v l ∧ v l * v (x - ζ ^ i) = v (x ^ l - 1) := by
  have e := congrArg (Polynomial.eval x) (X_pow_sub_C_eq_prod h z (one_pow l))
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod, mul_one] at e
  obtain ⟨i, m, b⟩ : ∃ i ∈ Finset.range l, v (x - ζ ^ i) < v l := by_contra fun n => a.not_ge (by
    rw [e, map_prod]
    exact ((Finset.prod_const _).trans (by rw [Finset.card_range])).ge.trans
      (Finset.prod_le_prod' fun i m => not_lt.1 fun b => n ⟨i, m, b⟩))
  have p : (ζ ^ i) ^ l = 1 := by rw [← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow]
  have u := eq_one_of_pow_eq_one2 v z.ne' (by rw [p, map_one])
  have c : v (x / ζ ^ i - 1) = v (x - ζ ^ i) := by rw [div_sub_one (v.ne_zero_iff.1 (u.trans_ne one_ne_zero)), map_div₀, u, div_one]
  refine ⟨i, Finset.mem_range.1 m, b, ?_⟩
  rw [← c, ← v.map_eq_of_sub_lt ((geom_sum_sub_le v (eq_one_of_sub_one_lt v (c.trans_lt (b.trans_le (natCast_le_one8 v l)))).le l).trans_lt (c.trans_lt b)), ← map_mul,
    geom_sum_mul, div_pow, p, div_one]
end

abbrev AdditiveUnits (F : Type) [Field F] := Additive Fˣ
section
variable {F : Type} [Field F] (x y : AdditiveUnits F)
def u : F := x.toMul.1
def mk (a : F) (h : a ≠ 0) : AdditiveUnits F := .ofMul (Units.mk0 a h)
theorem coe_ne_zero3 : u x ≠ 0 := x.toMul.ne_zero
theorem uAdd : u (x + y) = u x * u y := rfl
theorem u_sub : u (x - y) = u x / u y := Units.val_div_eq_div_val _ _
theorem u_nsmul (n : ℕ) : u (n • x) = u x ^ n := Units.val_pow_eq_pow_val _ _
theorem ext_of_u_eq {x y : AdditiveUnits F} (h : u x = u y) : x = y := Units.ext h
end
variable (F : Type) [Field F] [NumberField F]
abbrev Place2 := HeightOneSpectrum (𝓞 F)
abbrev Divisor4 := Place2 F →₀ ℤ
variable {F} {x y : AdditiveUnits F} {v : Place2 F} {R S : Set (Place2 F)} {k l : ℕ}
abbrev placeValuation (v : Place2 F) := v.valuation F
abbrev hInvJNonneg : 𝓞 F →+* F := algebraMap _ _
theorem evalCoeffs_ne_zero {a : F} (h : a ≠ 0) : placeValuation v a ≠ 0 := (Valuation.ne_zero_iff _).2 h
def ord2 (v : Place2 F) : AdditiveUnits F →+ ℤ := .mk' (fun x => -log (placeValuation v (u x))) fun x y => by
  rw [uAdd, map_mul, log_mul (evalCoeffs_ne_zero (coe_ne_zero3 x)) (evalCoeffs_ne_zero (coe_ne_zero3 y)), neg_add]
theorem valuation_eq_exp : placeValuation v (u x) = exp (-ord2 v x) := ((congrArg exp (neg_neg _)).trans (exp_log (evalCoeffs_ne_zero (coe_ne_zero3 x)))).symm
theorem valuation_eq_iff2 {n : ℤ} : ord2 v x = n ↔ placeValuation v (u x) = exp (-n) := by rw [valuation_eq_exp, exp_inj, neg_inj]
theorem ord_eq_zero_iff : ord2 v x = 0 ↔ placeValuation v (u x) = 1 := valuation_eq_iff2
theorem exp_neg_le_one (k : ℕ) : exp (-(k : ℤ)) ≤ 1 := exp_le_exp.2 (show -(k : ℤ) ≤ 0 by omega)
theorem valuation_le_one3 (a : 𝓞 F) : placeValuation v (hInvJNonneg a) ≤ 1 := valuation_le_one v a
theorem valuation_le_exp_iff_mem_pow {a : 𝓞 F} : placeValuation v (hInvJNonneg a) ≤ exp (-(k : ℤ)) ↔ a ∈ v.asIdeal ^ k :=
  (iff_of_eq (congrArg (· ≤ _) (valuation_of_algebraMap v a))).trans (intValuation_le_pow_iff_mem v a k)
theorem valuation_sub_lt_one_iff {a b : 𝓞 F} : placeValuation v (hInvJNonneg a - hInvJNonneg b) < 1 ↔ Ideal.Quotient.mk v.asIdeal a = Ideal.Quotient.mk v.asIdeal b := by
  rw [Ideal.Quotient.eq, ← map_sub]; exact valuation_lt_one_iff_mem v _
def V (R : Set (Place2 F)) (k : ℕ) : AddSubgroup (AdditiveUnits F) where
  carrier := {x | ∀ v ∈ R, placeValuation v (u x - 1) < exp (-(k : ℤ))}
  zero_mem' v _ := (congrArg (placeValuation v) (sub_self 1)).trans_lt ((map_zero _).trans_lt exp_pos)
  add_mem' {x y} a b v h := by
    rw [uAdd, show u x * u y - 1 = (u x - 1) * u y + (u y - 1) by ring]
    exact Valuation.map_add_lt _ (by rw [map_mul, eq_one_of_sub_one_lt _ ((b v h).trans_le (exp_neg_le_one k)), mul_one]; exact a v h) (b v h)
  neg_mem' {x} a v h := by
    rw [← zero_sub, u_sub, div_sub_one (coe_ne_zero3 x), map_div₀, eq_one_of_sub_one_lt _ ((a v h).trans_le (exp_neg_le_one k)), div_one, Valuation.map_sub_swap]
    exact a v h
def U (R : Set (Place2 F)) : AddSubgroup (AdditiveUnits F) where
  carrier := {x | ∀ v ∈ R, ord2 v x = 0}
  zero_mem' _ _ := map_zero _
  add_mem' a b v h := by rw [map_add, a v h, b v h, add_zero]
  neg_mem' a v h := by rw [map_neg, a v h, neg_zero]
theorem congruence_subgroup_le_unit_subgroup : V R k ≤ U R := fun _ a v h => ord_eq_zero_iff.2 (eq_one_of_sub_one_lt _ ((a v h).trans_le (exp_neg_le_one k)))
theorem antitone_mono (a : R ⊆ S) (b : k ≤ l) : V S l ≤ V R k := fun _ c v h => (c v (a h)).trans_le (exp_le_exp.2 (by omega))
theorem sub_mem_iff : x - y ∈ V R k ↔ ∀ v ∈ R, placeValuation v (u x - u y) < exp (-(k : ℤ)) * placeValuation v (u y) := forall₂_congr fun v _ => by
  rw [u_sub, div_sub_one (coe_ne_zero3 y), map_div₀, div_lt_iff₀ (zero_lt_iff.2 (evalCoeffs_ne_zero (coe_ne_zero3 y)))]
theorem dependsOn (f : R.Finite) {γ : Place2 F → ℤᵐ⁰} (z : ∀ v, γ v ≠ 0) : ∃ k : ℕ, ∀ v ∈ R, exp (-(k : ℤ)) ≤ γ v :=
  (((Filter.eventually_all_finite f).2 fun v _ => (exists_exp_neg_natCast_lt (z v)).elim fun n e =>
    (Filter.eventually_ge_atTop n).mono fun _ a => le_trans (exp_le_exp.2 (by omega)) e.le : ∀ᶠ k : ℕ in Filter.atTop, _)).exists

theorem map_mem2 (f : R.Finite) {t : Place2 F → F} (h : ∀ v ∈ R, placeValuation v (t v) ≤ 1) {γ : Place2 F → ℤᵐ⁰} (z : ∀ v, γ v ≠ 0) :
    ∃ a, ∀ v ∈ R, placeValuation v (hInvJNonneg a - t v) < γ v := by
  have := f.to_subtype
  choose a ha using fun v : R => exists_valuation_sub_lt_of_integer v.1 (h v v.2) (Units.mk0 _ (z v))
  choose n hn using fun v => exists_exp_neg_natCast_lt (z v)
  obtain ⟨r, e⟩ := Ideal.exists_forall_sub_mem_ideal (I := fun v : R => v.1.asIdeal ^ n v)
    (fun v w e => isCoprime_pow_of_ne _ _ (Subtype.coe_ne_coe.2 e) _ _) a
  refine ⟨r, fun v m => ?_⟩
  rw [← sub_add_sub_cancel _ (hInvJNonneg (a ⟨v, m⟩)), ← map_sub]
  exact Valuation.map_add_lt _ ((valuation_le_exp_iff_mem_pow.2 (e ⟨v, m⟩)).trans_lt (hn v)) (ha ⟨v, m⟩)
theorem exists_approx_at_each_place (f : R.Finite) (y : Place2 F → AdditiveUnits F) (k : ℕ) : ∃ x, ∀ v ∈ R, x - y v ∈ V {v} k := by
  obtain ⟨d, e⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 F)) f.toFinset fun v => u (y v)
  have z : hInvJNonneg d.1 ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
  obtain ⟨a, h⟩ := map_mem2 f (t := fun v => hInvJNonneg d.1 * u (y v)) (fun v m => (e v (f.mem_toFinset.2 m)).elim fun r q =>
    (congrArg (placeValuation v) (q.trans (Algebra.smul_def _ _)).symm).trans_le (valuation_le_one3 r)) (γ := fun v => exp (-(k : ℤ)) * placeValuation v (hInvJNonneg d.1 * u (y v)))
    fun v => mul_ne_zero exp_ne_zero (evalCoeffs_ne_zero (mul_ne_zero z (coe_ne_zero3 _)))
  by_cases n : hInvJNonneg a = 0
  · exact ⟨0, fun v m => absurd (h v m) (by rw [n, zero_sub, Valuation.map_neg]; exact (mul_le_of_le_one_left' (exp_neg_le_one k)).not_gt)⟩
  refine ⟨mk _ n - mk _ z, fun v m => ?_⟩
  rw [sub_sub]
  exact sub_mem_iff.2 fun _ q => q ▸ h v m
theorem exists_prescribed_orders (f : R.Finite) (n : Place2 F → ℤ) (k : ℕ) : ∃ x, ∀ v ∈ R, ord2 v x = n v ∧ (n v = 0 → x ∈ V {v} k) := by
  choose π e using fun v : Place2 F => valuation_exists_uniformizer F v
  have z := fun v => (Valuation.ne_zero_iff _).1 ((e v).trans_ne exp_ne_zero)
  refine (exists_approx_at_each_place f (fun v => n v • mk _ (z v)) k).imp fun x h v m => ⟨?_, fun q => by simpa only [q, zero_smul, sub_zero] using h v m⟩
  have := congruence_subgroup_le_unit_subgroup (h v m) v rfl
  rwa [map_sub, map_zsmul, (valuation_eq_iff2 (x := mk _ (z v)) (n := 1)).2 (e v), smul_eq_mul, mul_one, sub_eq_zero] at this

def ofNeZero (a : 𝓞 F) (h : a ≠ 0) : AdditiveUnits F := mk (hInvJNonneg a) (RingOfIntegers.coe_ne_zero_iff.2 h)
theorem rescaleUnit (x : AdditiveUnits F) : ∃ a p b q, x = ofNeZero a p - ofNeZero b q := by
  obtain ⟨a, b, q, e⟩ := IsFractionRing.div_surjective (A := 𝓞 F) (u x)
  exact ⟨a, fun z => coe_ne_zero3 x (by rw [← e, z, map_zero, zero_div]), b, nonZeroDivisors.ne_zero q, ext_of_u_eq ((u_sub _ _).trans e).symm⟩
def idealDivisor (I : Ideal (𝓞 F)) : Divisor4 F := .ofSupportFinite (fun v => FractionalIdeal.count F v I) (FractionalIdeal.finite_factors _)
theorem idealDivisor_mul {I J : Ideal (𝓞 F)} (a : I ≠ 0) (b : J ≠ 0) : idealDivisor (I * J) = idealDivisor I + idealDivisor J := Finsupp.ext fun v =>
  (congrArg _ (FractionalIdeal.coeIdeal_mul I J)).trans (FractionalIdeal.count_mul F v
    (FractionalIdeal.coeIdeal_ne_zero.2 a) (FractionalIdeal.coeIdeal_ne_zero.2 b))
theorem idealDivisor_prime_pow (v : Place2 F) (n : ℕ) : idealDivisor (v.asIdeal ^ n) = .single v n := Finsupp.ext fun w => by
  change FractionalIdeal.count F w _ = _
  rw [FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow, FractionalIdeal.count_maximal, Finsupp.single_apply, mul_boole]
theorem order_principal_eq_idealDivisor {a : 𝓞 F} (h : a ≠ 0) (v : Place2 F) : ord2 v (ofNeZero a h) = idealDivisor (.span {a}) v := valuation_eq_iff2.2 ((valuation_of_algebraMap v a).trans
  ((intValuation_if_neg v h).trans (congrArg (exp <| -·) (FractionalIdeal.count_coe F v (by simpa using h)).symm)))
def coordWeight : AdditiveUnits F →+ Divisor4 F := .mk' (fun x => .ofSupportFinite (ord2 · x) (by
  obtain ⟨a, p, b, q, rfl⟩ := rescaleUnit x
  simp only [map_sub, order_principal_eq_idealDivisor]
  exact (idealDivisor (.span {a}) - idealDivisor (.span {b})).hasFiniteSupport)) fun x y => Finsupp.ext fun v => map_add (ord2 v) x y
theorem divisor_apply3 : coordWeight x v = ord2 v x := rfl
theorem divisor_principal_eq_idealDivisor {a : 𝓞 F} (h : a ≠ 0) : coordWeight (ofNeZero a h) = idealDivisor (.span {a}) := Finsupp.ext (order_principal_eq_idealDivisor h)
theorem gen {H : AddSubgroup (Divisor4 F)} {d : Divisor4 F} (h : ∀ v, d v ≠ 0 → .single v 1 ∈ H) : d ∈ H := by
  rw [← d.sum_single]
  exact sum_mem fun v m => by rw [← Finsupp.smul_single_one]; exact zsmul_mem (h v (Finsupp.mem_support_iff.1 m)) _
variable (F) in
theorem selectCoordinateBlock : ∃ h : ℕ, h ≠ 0 ∧ ∀ d : Divisor4 F, ∃ x, coordWeight x = h • d := by
  obtain ⟨h, z, p⟩ : ∃ h : ℕ, h ≠ 0 ∧ ∀ c : ClassGroup (𝓞 F), c ^ h = 1 := ⟨_, Nat.card_pos.ne', fun _ => pow_card_eq_one'⟩
  refine ⟨h, z, fun d => gen (H := coordWeight.range.comap (nsmulAddMonoidHom h)) fun v _ => ?_⟩
  have m := mem_nonZeroDivisors_of_ne_zero v.ne_bot
  obtain ⟨a, e⟩ := (ClassGroup.mk0_eq_one_iff (pow_mem m h)).1 (by
    rw [← p (ClassGroup.mk0 ⟨_, m⟩), ← map_pow]; exact congrArg _ (Subtype.ext rfl))
  refine ⟨ofNeZero a fun z => pow_ne_zero h v.ne_bot (by rw [e, z]; exact Submodule.span_zero_singleton _), ?_⟩
  rw [divisor_principal_eq_idealDivisor, Ideal.span, ← e, idealDivisor_prime_pow, nsmulAddMonoidHom_apply, Finsupp.smul_single, nsmul_one]
variable (F) in
theorem exists_realizing_divisor : ∃ S : Set (Place2 F), S.Finite ∧ ∀ d : Divisor4 F, ∃ x, ∀ v ∉ S, ord2 v x = d v := by
  let c := fun v : Place2 F => ClassGroup.mk0 ⟨_, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  refine ⟨_, Set.finite_range (Set.rangeSplitting c), fun d => gen (H :=
    { carrier := {d | ∃ x, ∀ v ∉ Set.range (Set.rangeSplitting c), ord2 v x = d v}
      zero_mem' := ⟨0, fun _ _ => map_zero _⟩
      add_mem' := fun ⟨x, a⟩ ⟨y, b⟩ => ⟨x + y, fun v m => by rw [map_add, a v m, b v m]; rfl⟩
      neg_mem' := fun ⟨x, a⟩ => ⟨-x, fun v m => by rw [map_neg, a v m]; rfl⟩ }) fun v _ => ?_⟩
  obtain ⟨a, b, p, q, e⟩ := ClassGroup.mk0_eq_mk0_iff.1 (Set.apply_rangeSplitting c ⟨_, v, rfl⟩)
  refine ⟨ofNeZero a p - ofNeZero b q, fun w m => ?_⟩
  have k := fun v : Place2 F => (congrArg idealDivisor (pow_one v.asIdeal).symm).trans (idealDivisor_prime_pow v 1)
  have := congrArg (idealDivisor · w) e
  simp only [idealDivisor_mul (mt Ideal.span_singleton_eq_bot.1 p) (ne_bot _), idealDivisor_mul (mt Ideal.span_singleton_eq_bot.1 q) (ne_bot _), k,
    Finsupp.add_apply, Finsupp.single_eq_of_ne' fun z => m ⟨_, z⟩, add_zero, Nat.cast_one] at this
  rw [map_sub, order_principal_eq_idealDivisor, order_principal_eq_idealDivisor, this, add_sub_cancel_left]
variable (F) in
theorem unit_group_finite_rank_totally_complex : Module.Finite ℤ (U (F := F) .univ) ∧ (IsTotallyComplex F → 2 * (finrank ℤ (U (F := F) .univ) + 1) = finrank ℚ F) := by
  let f : Additive (𝓞 F)ˣ →+ AdditiveUnits F := (Units.map (hInvJNonneg (F := F)).toMonoidHom).toAdditive
  have e : Additive (𝓞 F)ˣ ≃ₗ[ℤ] f.range := (AddMonoidHom.ofInjective (f := f) (Units.map_injective RingOfIntegers.coe_injective)).toIntLinearEquiv
  rw [show U .univ = f.range from le_antisymm (fun x h => by
    obtain ⟨a, p⟩ := mem_integers_of_valuation_le_one F (u x) fun v => (ord_eq_zero_iff.1 (h v trivial)).le
    obtain ⟨b, q⟩ := mem_integers_of_valuation_le_one F (u (-x)) fun v => (ord_eq_zero_iff.1 (neg_mem h v trivial)).le
    exact ⟨.ofMul (Units.mkOfMulEqOne a b (RingOfIntegers.coe_injective (by
      rw [map_mul, p, q, ← uAdd, add_neg_cancel]; rfl))), ext_of_u_eq p⟩) (by
    rintro _ ⟨a, rfl⟩ v -
    exact ord_eq_zero_iff.2 ((valuation_eq_one_iff_notMem v).2 fun m => v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ m a.toMul.isUnit)))]
  refine ⟨.equiv e, fun h => ?_⟩
  rw [← e.finrank_eq, NumberField.Units.finrank_eq, IsTotallyComplex.finrank, NumberField.Units.rank, Nat.sub_add_cancel Fintype.card_pos,
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero, zero_add]
theorem relIndex_ne_zero5 (f : R.Finite) (k : ℕ) : (V R k).relIndex (U R) ≠ 0 := by
  have := f.to_subtype
  have := fun v : R => Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero (k + 1) v.1.ne_bot)
  choose a h using fun x : U R => map_mem2 f (t := fun _ => u x.1) (fun v m => (ord_eq_zero_iff.1 (x.2 v m)).le) fun _ => exp_ne_zero (a := -(k : ℤ))
  refine (stepIndex (fun x (v : R) => Ideal.Quotient.mk (v.1.asIdeal ^ (k + 1)) (a x)) fun x y e => sub_mem_iff.2 fun v m => ?_).1
  rw [ord_eq_zero_iff.1 (y.2 v m), mul_one, show u x.1 - u y.1 = hInvJNonneg (a x - a y) - (hInvJNonneg (a x) - u x.1) + (hInvJNonneg (a y) - u y.1) by rw [map_sub]; ring]
  exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ ((valuation_le_exp_iff_mem_pow.2 (Ideal.Quotient.eq.1 (congrFun e ⟨v, m⟩))).trans_lt
    (exp_lt_exp.2 (by omega))) (h x v m)) (h y v m)
theorem s_unit_finite_rank_formula (f : S.Finite) : Module.Finite ℤ (U Sᶜ) ∧ finrank ℤ (U Sᶜ) = Nat.card S + finrank ℤ (U (F := F) .univ) ∧
    ∀ k, (U Sᶜ ⊔ V S k).index ≠ 0 ∧ finrank ℤ ↥(U Sᶜ ⊓ V S k) = finrank ℤ (U (F := F) .univ) := by
  have := f.fintype
  have := (unit_group_finite_rank_totally_complex F).1
  let o : AdditiveUnits F →+ S → ℤ := AddMonoidHom.pi fun v => ord2 v.1
  have hKerEq : o.ker = U S := AddSubgroup.ext fun x => funext_iff.trans Subtype.forall
  have hInfEqUniv : U Sᶜ ⊓ U S = U .univ := AddSubgroup.ext fun x => ⟨fun a v _ => (em (v ∈ S)).elim (a.2 v) (a.1 v),
    fun a => ⟨fun v _ => a v trivial, fun v _ => a v trivial⟩⟩
  have e : (⊤ : AddSubgroup (S → ℤ)) ≃ₗ[ℤ] S → ℤ := AddSubgroup.topEquiv.toIntLinearEquiv
  have := Module.Finite.equiv e.symm
  have := (finite_finrank_le (le_top (a := (U Sᶜ).map o))).1
  have : Module.Finite ℤ ↥(U Sᶜ ⊓ o.ker) := by rwa [hKerEq, hInfEqUniv]
  have := finite_of_map_ker (H := U Sᶜ) o
  have z : ((U Sᶜ).map o).relIndex ⊤ ≠ 0 := fun z => by
    obtain ⟨h, p, q⟩ := selectCoordinateBlock F
    refine pow_ne_zero _ p ((AddSubgroup.index_range_nsmul (S → ℤ) h).symm.trans ((AddSubgroup.relIndex_top_right _).symm.trans
      (AddSubgroup.relIndex_eq_zero_of_le_left ?_ z)))
    rintro _ ⟨d, rfl⟩
    obtain ⟨x, a⟩ := q (.ofSupportFinite (fun v => if m : v ∈ S then d ⟨v, m⟩ else 0) (f.subset fun v m => by_contra fun n => m (dif_neg n)))
    exact ⟨x, fun v m => (DFunLike.congr_fun a v).trans ((Finsupp.smul_apply _ _ _).trans (smul_eq_zero_of_right h (dif_neg m))),
      funext fun v => (DFunLike.congr_fun a v.1).trans ((Finsupp.smul_apply _ _ _).trans (congrArg (h • ·) (a₂ := d v) (dif_pos v.2)))⟩
  refine ⟨this, by rw [← (finrank_map_add_ker (H := U Sᶜ) o).2, hKerEq, hInfEqUniv, (finite_finrank_eq_of_relIndex_ne_zero le_top z).2, e.finrank_eq, finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card], fun k => ⟨?_, ?_⟩⟩
  · rw [← AddSubgroup.relIndex_top_right, relIndex_eq_mul_map_ker o le_top, top_inf_eq, hKerEq]
    exact mul_ne_zero (fun a => z (AddSubgroup.relIndex_eq_zero_of_le_left (AddSubgroup.map_mono le_sup_left)
      (AddSubgroup.relIndex_eq_zero_of_le_right le_top a))) fun a => relIndex_ne_zero5 f k
        (AddSubgroup.relIndex_eq_zero_of_le_left (le_inf le_sup_right congruence_subgroup_le_unit_subgroup) a)
  · have le := (inf_le_inf_left (U Sᶜ) (congruence_subgroup_le_unit_subgroup (R := S) (k := k))).trans hInfEqUniv.le
    have := (finite_finrank_le le).1
    refine (finite_finrank_eq_of_relIndex_ne_zero le fun a => relIndex_ne_zero5 f k (AddSubgroup.relIndex_eq_zero_of_le_right (hInfEqUniv.ge.trans inf_le_right) ?_)).2
    rw [← AddSubgroup.inf_relIndex_right]
    exact AddSubgroup.relIndex_eq_zero_of_le_left (le_inf (inf_le_right.trans (hInfEqUniv.ge.trans inf_le_left)) inf_le_left) a
theorem exists_generator_mod (v : Place2 F) : ∃ g ∈ U {v}, (∀ x ∈ U {v}, ∃ m : ℕ, x - m • g ∈ V {v} 0) ∧
    ∀ m : ℕ, m • g ∈ V {v} 0 ↔ v.asIdeal.absNorm - 1 ∣ m := by
  have := v.isMaximal
  let _ := Ideal.Quotient.field v.asIdeal
  have := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  obtain ⟨γ, h⟩ := IsCyclic.exists_monoid_generator (α := (𝓞 F ⧸ v.asIdeal)ˣ)
  obtain ⟨a, e⟩ := Ideal.Quotient.mk_surjective γ.1
  have n : a ∉ v.asIdeal := fun m => γ.ne_zero (e.symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 m))
  have z : a ≠ 0 := fun z => n (z ▸ zero_mem _)
  have g : ofNeZero a z ∈ U {v} := fun _ q => q ▸ ord_eq_zero_iff.2 ((valuation_eq_one_iff_notMem v).2 n)
  have p : ∀ m : ℕ, u (m • ofNeZero a z) = hInvJNonneg (a ^ m) := fun m => (u_nsmul _ _).trans (map_pow hInvJNonneg a m).symm
  refine ⟨_, g, fun x q => ?_, fun m => ?_⟩
  · have q := ord_eq_zero_iff.1 (q v rfl)
    obtain ⟨b, r⟩ := exists_valuation_sub_lt_of_integer v q.le 1
    obtain ⟨m, s⟩ := h (Units.mk0 (Ideal.Quotient.mk _ b) fun c => (valuation_eq_one_iff_notMem v).1
      (((placeValuation v).map_eq_of_sub_lt (r.trans_eq q.symm)).trans q) (Ideal.Quotient.eq_zero_iff_mem.1 c))
    refine ⟨m, sub_mem_iff.2 fun _ t => ?_⟩
    rw [t, ord_eq_zero_iff.1 (nsmul_mem g m v rfl), mul_one, p, ← sub_sub_sub_cancel_left _ _ (hInvJNonneg b)]
    exact Valuation.map_sub_lt _ (valuation_sub_lt_one_iff.2 (by rw [map_pow, e, ← Units.val_pow_eq_pow_val]; exact (congrArg Units.val s).symm)) r
  · rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, ← Nat.card_units, ← orderOf_eq_card_of_forall_mem_powers h,
      orderOf_dvd_iff_pow_eq_one, Units.ext_iff, Units.val_pow_eq_pow_val, ← e, ← map_pow]
    exact forall_eq.trans ((iff_of_eq (by rw [p, map_one]; rfl)).trans (valuation_sub_lt_one_iff (b := 1)))
theorem hElim2 (h : ∀ v ∈ R, placeValuation v l = 1) (a : x ∈ V R 0) (k : ℕ) : ∃ c, x - l • c ∈ V R k := by
  induction k with
  | zero => exact ⟨0, by rwa [smul_zero, sub_zero]⟩
  | succ k ih =>
    obtain ⟨c, b⟩ := ih
    have e : ∀ v ∈ R, placeValuation v (1 + (u (x - l • c) - 1) / l - 1) < exp (-(k : ℤ)) := fun v m => by
      rw [add_sub_cancel_left, map_div₀, h v m, div_one]; exact b v m
    have o := fun v m => eq_one_of_sub_one_lt _ ((e v m).trans_le (exp_neg_le_one k))
    by_cases z : 1 + (u (x - l • c) - 1) / l = 0
    · exact ⟨0, fun v m => absurd (o v m) (by rw [z, map_zero]; exact zero_ne_one)⟩
    refine ⟨c + mk _ z, ?_⟩
    rw [smul_add, ← sub_sub]
    refine sub_mem_iff.2 fun v m => ?_
    have hValArgNeZero := (Valuation.ne_zero_iff _).1 ((h v m).trans_ne one_ne_zero)
    rw [u_nsmul, show u (mk _ z) = 1 + (u (x - l • c) - 1) / l from rfl, map_pow, o v m, one_pow, mul_one, Valuation.map_sub_swap]
    generalize hy : 1 + (u (x - l • c) - 1) / l = y at e o
    rw [show y ^ l - u (x - l • c) = (∑ j ∈ Finset.range l, y ^ j - l) * (y - 1) by
      rw [sub_mul, geom_sum_mul, ← hy]; field_simp; ring, map_mul, Nat.cast_succ, neg_add, exp_add]
    exact (mul_le_mul' (geom_sum_sub_le _ (o v m).le l) ((lt_mul_exp_iff_le (y := exp (-1)) exp_ne_zero).1
      ((e v m).trans_le ((exp_neg_le_one k).trans_eq (by rw [← exp_add]; rfl))))).trans_lt
      (mul_lt_mul_of_pos_right (e v m) exp_pos)

end PureShimura2.PairingBoxLowerBound
