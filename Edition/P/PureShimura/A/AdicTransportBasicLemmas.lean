/- Reading edition
Shows congruence modulo an ideal is an equivalence, transfers adic completeness and
transport matrices between comparable ideals, verifies a divided-power style criterion for
p, and builds Frobenius lifts for charts.
-/

import P.PureShimura.E.EtaleLiftingAcrossAdicQuotients
import P.PureShimura.W.WeightSupportedMatricesAndGoodPrimes

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.Witness
open Matrix TriBits Filter
open Transfer4 (WeightedLieData)
variable {n l m m' p : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R]
  [CommRing R'] {a : LocalAlgebraicChart n m R} {a' : LocalAlgebraicChart n m' R'} {I J : Ideal A} {x x' x'' : R →+* A} {Y Y' : SquareMatrix n A} {π : A}

theorem congMod_refl (x : R →+* A) : AsympMonotone I x x := fun _ => (sub_self (x _)).symm ▸ I.zero_mem
theorem congMod_symm (h : AsympMonotone I x x') : AsympMonotone I x' x := fun f => neg_sub (x' f) _ ▸ I.neg_mem (h f)
theorem congMod_trans (h : AsympMonotone I x x') (k : AsympMonotone I x' x'') : AsympMonotone I x x'' := fun f => sub_add_sub_cancel (x'' f) (x' f) _ ▸ I.add_mem (k f) (h f)
theorem transport_mono_of_ideal_pow_le (h : IsPrimrecBoundedIndex H a I x x' Y) (m : AsympMonotone J x x') {k : ℕ} (e : I ^ k ≤ J) : IsPrimrecBoundedIndex H a J x x' Y :=
  ⟨m, h.2.imp fun _ c => ⟨c.1, fun j => (c.2 (k * j)).mono fun _ c i i' => Ideal.pow_right_mono e j (pow_mul I k j ▸ c i i')⟩⟩
theorem map24 {J : Ideal B} (τ : A →+* B) (h : IsPrimrecBoundedIndex H a I x x' Y) (e : I.map τ ≤ J) : IsPrimrecBoundedIndex H a J (τ.comp x) (τ.comp x') (Y.map τ) := by
  obtain ⟨h, q, c, d⟩ := h
  refine ⟨fun f => e (map_sub τ (x' f) _ ▸ Ideal.mem_map_of_mem τ (h f) :), τ ∘ q, fun K => by simpa using congrArg τ (c K),
    fun k => (d k).mono fun N c i j => ?_⟩
  have := Ideal.pow_right_mono e k (Ideal.map_pow τ I k ▸ Ideal.mem_map_of_mem τ (c i j))
  simpa [Matrix.sum_apply] using this
theorem map_span_p_le (τ : A →+* B) : (Ideal.span {(p : A)}).map τ ≤ Ideal.span {(p : B)} := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]
theorem transport_replace_frobenius_data (h : IsPrimrecBoundedIndex H a I x x' Y) (φ G) : IsPrimrecBoundedIndex H ⟨a.t, a.d, a.A, φ, G⟩ I x x' Y := by
  have : jets H ⟨a.t, a.d, a.A, φ, G⟩ = jets H a := funext fun w => by
    induction w with
    | nil => rfl
    | cons i w ih => simp only [jets, ih]
  unfold IsPrimrecBoundedIndex
  rw [this]
  exact h
theorem isAdicComplete_of_pow_le (h : IsAdicComplete J A) (l : J ≤ I) {k : ℕ} (e : I ^ k ≤ J) : IsAdicComplete I A := by
  have e' : ∀ j, I ^ ((k + 1) * j) ≤ J ^ j := fun j => pow_mul I _ j ▸ Ideal.pow_right_mono
    ((Ideal.pow_le_pow_right k.le_succ).trans e) j
  have : IsHausdorff I A := ⟨fun x c => h.haus x fun j => (c _).mono (Submodule.smul_mono_left (e' j))⟩
  have : IsPrecomplete I A := ⟨fun f c => (h.prec (f := fun j => f ((k + 1) * j)) fun u =>
    (c (Nat.mul_le_mul_left _ u)).mono (Submodule.smul_mono_left (e' _))).imp fun L u j =>
      (c (Nat.le_mul_of_pos_left j k.succ_pos)).trans ((u j).mono (Submodule.smul_mono_left (Ideal.pow_right_mono l j)))⟩
  constructor
theorem eq_zero_of_dvd_all_pow (h : IsAdicComplete I A) {z : A} (e : ∀ k, z ∈ I ^ k) : z = 0 := h.haus z fun k => by simpa [SModEq.zero] using e k
theorem isUnit_of_sub_one_mem (h : IsAdicComplete I A) {z : A} (e : z - 1 ∈ I) : IsUnit z := by
  simpa using Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot I e) 1
theorem dividedPowerCond_of_pow_factor (hp : p.Prime) (r : IsRegular (p : A)) (r' : IsRegular π) (h : IsAdicComplete I A) (m : (p : A) ∈ I) (m' : π ∈ I)
    (e : ∀ j v, (p - 1) * v ≤ j → ∃ c ∈ I ^ ((j + 1) / 2), π ^ j = p ^ v * c) : isChartPlace p I π := by
  have : ∀ j, ∃ q ∈ I ^ ((j + 1) / 2), (j + 1).factorial • q = π ^ j := fun j => by
    have := Fact.mk hp
    obtain ⟨c, c1, c2⟩ := e j _ (Nat.le_of_lt_succ (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p j.succ_ne_zero))
    obtain ⟨s, t, st⟩ := (Nat.isCoprime_iff_coprime.2 (Nat.coprime_ordCompl hp (Nat.factorial_ne_zero (j + 1)))).intCast (R := A)
    obtain ⟨u, hu⟩ := (isUnit_of_mul_isUnit_right (isUnit_of_sub_one_mem h (z := t * _) (by
      rw [← st, sub_add_cancel_right, Int.cast_natCast]; exact I.neg_mem (I.mul_mem_left s m)))).exists_right_inv
    refine ⟨u * c, Ideal.mul_mem_left _ u c1, ?_⟩
    rw [c2, nsmul_eq_mul, ← Nat.factorization_def _ hp]
    nth_rw 1 [← Nat.ordProj_mul_ordCompl_eq_self (j + 1).factorial p]
    rw [Int.cast_natCast] at hu
    rw [Nat.cast_mul, Nat.cast_pow, mul_assoc, ← mul_assoc _ u, hu, one_mul]
  choose q h1 h2 using this
  exact ⟨r, r', h, m, m', q, h2, fun j => Ideal.pow_le_self (by omega) (h1 _), fun k => eventually_atTop.2 ⟨2 * k, fun j e =>
    Ideal.pow_le_pow_right (by omega) (h1 j)⟩⟩
theorem dividedPowerCond_span_prime (hp : p.Prime) (h3 : 3 < p) (h : TorsionApproximation p A) : isChartPlace p (Ideal.span {(p : A)}) p :=
  have m := Ideal.mem_span_singleton_self (p : A)
  dividedPowerCond_of_pow_factor hp h.1 h.1 h.2 m m fun j v e => have : 2 * v ≤ j := (Nat.mul_le_mul_right v (by omega)).trans e
    ⟨p ^ (j - v), Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow m _), by rw [← pow_add, Nat.add_sub_cancel' (by omega)]⟩
theorem frobeniusLift_comp_congr_mod_p {φ : R →+* R} {ψ : A →+* A} (h : Lift p φ) (k : Lift p ψ) : AsympMonotone (Ideal.span {(p : A)}) (x.comp φ) (ψ.comp x) := fun f => by
  have := sub_mem (k (x f)) (map_span_p_le x (Ideal.mem_map_of_mem x (h f)))
  rwa [map_sub, map_pow, sub_sub_sub_cancel_right] at this
theorem sq_dvd_taylor (o : a.withinBounds p H μ Λ) (m : (p : A) ∈ I) (h : AsympMonotone I x x') {k : ℕ} (e : I ^ k ≤ Ideal.span {π ^ 2})
    (d : ∀ i, π ∣ x' (a.t i) - x (a.t i)) (f : R) : π ^ 2 ∣ x' f - (x f + ∑ i, x (a.d i f) * (x' (a.t i) - x (a.t i))) := by
  let q := Ideal.Quotient.mk (Ideal.span {π ^ 2})
  let y : R →+* A ⧸ Ideal.span {π ^ 2} :=
    { toFun f := q (x f + ∑ i, x (a.d i f) * (x' (a.t i) - x (a.t i)))
      map_one' := by simp
      map_zero' := by simp
      map_add' f g := by simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
      map_mul' f g := (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (by
        convert sq π ▸ mul_dvd_mul (Finset.dvd_sum fun i (_ : i ∈ Finset.univ) => (d i).mul_left (x (a.d i f)))
          (Finset.dvd_sum fun i (_ : i ∈ Finset.univ) => (d i).mul_left (x (a.d i g))) using 1
        simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        ring))).symm }
  have c : ∀ z ∈ I, q z ∈ I.map q := fun _ => Ideal.mem_map_of_mem q
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (DFunLike.congr_fun ((o.intervalProjection2 _ (I.map q) (isAdicComplete_of_pow_le (J := ⊥) (k := k)
    inferInstance bot_le (by rw [← Ideal.map_pow]; exact Ideal.map_le_iff_le_comap.2 (e.trans Ideal.mk_ker.ge)))
    (map_natCast q p ▸ c _ m) (q.comp x) (fun i => q (x' (a.t i))) fun i => c _ (h _)).unique (y₁ := q.comp x') (y₂ := y)
      ⟨fun f => c _ (h f), fun _ => rfl⟩ ⟨fun f => c (x f + _ - x f) (by
        rw [add_sub_cancel_left]; exact I.sum_mem fun i _ => I.mul_mem_left _ (h _)), fun j => congrArg q (by simp [o.dt])⟩) f))

variable (p H μ Λ) in
structure KeyAssumptions : Prop where
  hp : p.Prime ∧ 3 < p
  hRelation3 : ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → TaggedIndex H μ A
  ty : ∀ m (R : Type) [CommRing R] (a : LocalAlgebraicChart n m R), a.withinBounds p H μ Λ → ∀ (A : Type) [CommRing A] I (π : A) x x', isChartPlace p I π →
    AsympMonotone (Ideal.span {π}) x x' → (∃! Y, IsPrimrecBoundedIndex H a I x x' Y) ∧ ∀ Y, IsPrimrecBoundedIndex H a I x x' Y → isLatticeAutomorphism H Λ Y ∧ FiniteGrowthAlgebra.EntrywiseCongrMod (Ideal.span {π}) Y 1 ∧
    (π = p → ∃ Y', isLatticeAutomorphism H Λ Y' ∧ Y * hCofWeight p H μ A = hCofWeight p H μ A * Y') ∧
    ∀ x'' Y', AsympMonotone (Ideal.span {π}) x' x'' → IsPrimrecBoundedIndex H a I x' x'' Y' → IsPrimrecBoundedIndex H a I x x'' (Y' * Y)
  nat : ∀ m (R : Type) [CommRing R] (a : LocalAlgebraicChart n m R), a.withinBounds p H μ Λ → ∀ (A : Type) [CommRing A] m' (R' : Type) [CommRing R']
    (a' : LocalAlgebraicChart _ m' R') Λ' (η : R' →+* R) Γ, a'.withinBounds p H μ Λ' → (∀ i, isGaugeCompatible H a a' (a.d i) (RingHom.id R) η Γ) → ∀ I (π : A) x x' Y Y',
    isChartPlace p I π → AsympMonotone (Ideal.span {π}) x x' → IsPrimrecBoundedIndex H a I x x' Y → IsPrimrecBoundedIndex H a' I (x.comp η) (x'.comp η) Y' → Y' * Γ.map x = Γ.map x' * Y
  hgZero2 : ∀ m (R : Type) [CommRing R] (a : LocalAlgebraicChart n m R), a.withinBounds p H μ Λ → ∀ (A : Type) [CommRing A] I (π : A) x, isChartPlace p I π →
    (∀ Z, ActiveKeysBounded H μ Λ Z → ∃! x', AsympMonotone (Ideal.span {π}) x x' ∧ ∃ Y, IsPrimrecBoundedIndex H a I x x' Y ∧ isWeightTriangular H μ (Y * ex H (π • Z))) ∧
    ∀ g : SquareMatrix _ A, isLatticeAutomorphism H Λ g → (∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ g i j) → ∃! Z, ActiveKeysBounded H μ Λ Z ∧ isWeightTriangular H μ (g * ex H (π • Z))
theorem codeBit_closed (ty : UniqueFrobeniusLift) (nat : TransportNaturalUnderChartMaps) (hgZero2 : HasInvariantPlacementSize) : ForAllLargePrimes fun p _ _ H μ Λ _ => KeyAssumptions p H μ Λ := fun n l H s => by
  obtain ⟨c0, p0, h0⟩ := curve_point_gives_solution s
  obtain ⟨c1, -, h1⟩ := ty n l H s
  obtain ⟨c2, -, h2⟩ := nat n l H s
  obtain ⟨finiteness_branch_of_auxiliary_results, -, h3⟩ := hgZero2 n l H s
  exact ⟨c0 + c1 + c2 + finiteness_branch_of_auxiliary_results, by omega, fun Λ p μ hp c w => ⟨⟨hp, (h0 p μ hp (by omega) w).1⟩, (h0 p μ hp (by omega) w).2,
    h1 Λ p μ hp (by omega) w, h2 Λ p μ hp (by omega) w, h3 Λ p μ hp (by omega) w⟩⟩

theorem isWeightTriangular_one : isWeightTriangular H μ (1 : SquareMatrix n A) := fun _ _ h => one_apply_ne fun e => h.ne (by rw [e])
variable (K : KeyAssumptions p H μ Λ) (o : a.withinBounds p H μ Λ) (d : isChartPlace p I π)
include K o d
theorem KeyAssumptions.one2 (x : R →+* A) : IsPrimrecBoundedIndex H a I x x 1 := by
  obtain ⟨⟨Y, h, u⟩, c⟩ := K.ty _ _ a o A I π x x d (congMod_refl x)
  rwa [(c Y h).1.1.1.mul_right_cancel ((u _ ((c Y h).2.2.2 x Y (congMod_refl x) h)).trans (one_mul Y).symm)] at h
theorem KeyAssumptions.torsion_card_eq_of_base_change (m : AsympMonotone (Ideal.span {π}) x x') (h : IsPrimrecBoundedIndex H a I x x' Y) (f : isWeightTriangular H μ Y) : x = x' := by
  have := (K.hgZero2 _ _ a o A I π x d).1 0 fun i e => (e rfl).elim
  rw [smul_zero, show ex H (0 : Vec2 n A) = 1 by simp [ex, L.ad_zero]] at this
  simp only [mul_one] at this
  exact this.unique ⟨congMod_refl x, 1, K.one2 o d x, isWeightTriangular_one⟩ ⟨m, Y, h, f⟩
theorem KeyAssumptions.main_bound_of_auxiliary_inputs {η : R' →+* R} {Γ : SquareMatrix n R} (o' : a'.withinBounds p H μ Λ) (u : isLatticeAutomorphism H Λ Γ) (f : isWeightTriangular H μ Γ)
    (fl : ∀ i, isGaugeCompatible H a a' (a.d i) (RingHom.id R) η Γ) (x : R →+* A) (y : R' →+* A) (m : AsympMonotone (Ideal.span {π}) (x.comp η) y) :
    ∃ x', AsympMonotone (Ideal.span {π}) x x' ∧ x'.comp η = y := by
  obtain ⟨⟨Y, h, -⟩, c⟩ := K.ty _ _ a' o' A I π _ y d m
  obtain ⟨c1, c2, -, finiteness_branch_of_auxiliary_results⟩ := c Y h
  have u' := bounded_mul4 c1 (map_ringHom2 u x)
  obtain ⟨Z, ⟨hZMem, hZSpec⟩, -⟩ := (K.hgZero2 _ _ a o A I π x d).2 _ u' fun i j e => by
    rw [← sub_add_cancel Y 1, add_mul, one_mul, Matrix.add_apply, isWeightTriangular_map f x i j e, add_zero, mul_apply]
    exact Finset.dvd_sum fun k _ => (Ideal.mem_span_singleton.1 (c2 i k)).mul_right _
  obtain ⟨x', ⟨m', Y₁, h₁, f₁⟩, -⟩ := (K.hgZero2 _ _ a o A I π x d).1 Z hZMem
  have hRelComp : AsympMonotone _ y (x'.comp η) := congMod_trans (congMod_symm m) fun f => m' (η f)
  obtain ⟨⟨T, t, -⟩, -⟩ := K.ty _ _ a' o' A I π _ _ d hRelComp
  refine ⟨x', m', (K.torsion_card_eq_of_base_change o' d hRelComp t (weightLowerTriangular_of_mul_right hZSpec (bounded_det2 (bounded_mul4 u' ((K.hRelation3 A I d.2.2.1 d.2.2.2.1).exp_isLatticeAutomorphism fun i e =>
    hZMem i (right_ne_zero_of_mul e)))).isRegular ?_)).symm⟩
  rw [← mul_assoc, ← mul_assoc, K.nat _ _ a o A _ _ a' Λ η Γ o' fl I π x x' _ _ d m' h₁ (finiteness_branch_of_auxiliary_results _ T hRelComp t), mul_assoc]
  exact isWeightTriangular_mul (isWeightTriangular_map f x') f₁
omit K o d in
theorem main_bound_of_auxiliary_inputs : ChartLiftFromTransportInputs := fun _ _ ty nat hgZero2 n l H s => (codeBit_closed ty nat hgZero2 n l H s).imp fun _ h => ⟨h.1,
  fun Λ p μ hp c w _ _ _ _ o _ _ _ _ _ _ _ _ o' u f fl _ _ x y d => (h.2 Λ p μ hp c w).main_bound_of_auxiliary_inputs o d o' u f fl x y⟩

omit K o d
theorem coe_add_le_add2 (s : TaggedSlotIndex) (i) : |s.H.wt i ⬝ᵥ s.μ| ≤ 1 := by
  have := s.hH.2.2 i
  have := (s.s.w i).2
  rw [abs_le]
  omega
theorem hasHomogeneousRep_of_ad_identity (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (r : IsRegular (p : A)) {g : SquareMatrix n A}
    (h : ∀ v, (p : A) • (hCofWeight p H μ A * g * ad H.L A v) = ad H.L A ((hCofWeight p H μ A * g) *ᵥ v) * (hCofWeight p H μ A * g)) : L.harm H.L g := fun v => by
  refine pScaling_mul_left_cancel (H := H) (μ := μ) r (smul_left_cancel_of_isRegular r ?_)
  rw [← mul_assoc, h, ← mulVec_mulVec, ← mul_assoc, hCofWeight, ← intervalGrading (μ := μ) (fun i => (p : A) * p ^ (1 - H.wt i ⬝ᵥ μ).toNat) _ _ fun q i j e => by
    have := abs_le.1 (w q); have := abs_le.1 (w i); have := abs_le.1 (w j)
    rw [← pow_succ', ← pow_add]; congr 1; omega, ← mul_assoc, ← smul_mul_assoc, ← smul_mul_assoc, ← diagonal_smul]
  rfl
variable {D : Datum2} {C : D.ThetaFamilyData} [Fact p.Prime] (e : Environment D C p) {M : ℕ} {c : normProduct.GaussianRayAgreement e.w C e.s M}
theorem selectedChart_withinBounds (h : c ∈ e.𝒜 M) {φ} (f : normProduct.Lift c φ) : (e.selectCoordinateBlock c φ).withinBounds p e.H e.μ ⊤ := by
  obtain ⟨f1, f2, g, hPhiSpec⟩ := (e.approxData.phi M c h).2.2 φ f
  have w := e.hH.2.2
  replace hPhiSpec : e.Φ c φ = hCofWeight p e.H e.μ c.R * g := hPhiSpec.trans (congrArg (diagonal · * _) (funext fun i => congrArg _ (by
    have := w i; omega)))
  refine ⟨⟨⟨c.eq_one_of_pow_eq_one_of_reduction, c.torsion_bound_of_projection_inputs⟩, f⟩, fun B _ I hIrredB m x τ t => (existsUnique_congr fun y => and_congr_left' (show
    (Ideal.Quotient.mk I).comp y = _ ↔ AsympMonotone I x y from DFunLike.ext_iff.trans (forall_congr' fun r => Ideal.Quotient.eq))).1 (EtaleLifting.levelSubgroupEtaleReduction_holds p _ _ c.t ⟨c.eq_one_of_pow_eq_one_of_reduction, c.torsion_bound_of_projection_inputs⟩ c.intervalProjection2 B I hIrredB m ((Ideal.Quotient.mk I).comp x) τ
      fun i => Ideal.Quotient.eq.2 (t i)), c.dt, fun _ _ _ => trivial, e.hH.2.1 ▸ c.hgIntegrable,
    ⟨e.s.low.trans (Equiv.subtypeEquivRight fun i => ?_), c.hsCompat⟩, e.hH.2.1 ▸ f1, g, ⟨⟨g.isUnit, hasHomogeneousRep_of_ad_identity (coe_add_le_add2 e.toTaggedSlotIndex) c.eq_one_of_pow_eq_one_of_reduction ?_⟩,
      fun _ _ _ => trivial⟩, hPhiSpec⟩
  · have := w i
    rw [Fin.ext_iff, and_iff_left (AddSubgroup.mem_top _)]
    change _ = 0 ↔ _
    omega
  · rw [← hPhiSpec, e.hH.2.1]
    exact f2
theorem exists_frobeniusLift (h : c ∈ e.𝒜 M) : ∃ φ, normProduct.Lift c φ := by
  have := (e.approxData.phi M c h).1
  have m := Ideal.mem_span_singleton_self (p : c.R)
  have : CharP (c.R ⧸ Ideal.span {(p : c.R)}) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (Ideal.Quotient.eq_zero_iff_mem.2 m)
  exact (EtaleLifting.levelSubgroupEtaleReduction_holds p _ _ c.t ⟨c.eq_one_of_pow_eq_one_of_reduction, c.torsion_bound_of_projection_inputs⟩ c.intervalProjection2 _ _ c.torsion_bound_of_projection_inputs m ((frobenius _ p).comp (Ideal.Quotient.mk _)) (fun i => c.t i ^ p)
    fun i => rfl).exists.imp fun φ h f => Ideal.Quotient.eq.1 (DFunLike.congr_fun h.1 f)
theorem crystal_condition_indep_of_lift (K : KeyAssumptions p e.H e.μ ⊤) (h : c ∈ e.𝒜 M) {φ φ'} (f : normProduct.Lift c φ) (f' : normProduct.Lift c φ') {ψ : A →+* A} {x G} (d : TorsionApproximation p A)
    (k : Lift p ψ) (b : IsLiftCompatible p e.H (e.selectCoordinateBlock c φ) ψ x G) : IsLiftCompatible p e.H (e.selectCoordinateBlock c φ') ψ x G := by
  obtain ⟨Y, y, rfl⟩ := b
  have o := selectedChart_withinBounds e h f
  obtain ⟨⟨Z, z, -⟩, -⟩ := K.ty _ _ _ o _ _ _ φ φ' (dividedPowerCond_span_prime K.hp.1 K.hp.2 o.pad.1) fun r =>
    sub_sub_sub_cancel_right (φ' r) (φ r) (r ^ p) ▸ sub_mem (f' r) (f r)
  have j : jets e.H (e.selectCoordinateBlock c φ) = normProduct.jets c := funext fun w => by
    induction w with
    | nil => rfl
    | cons i w ih => rw [jets, ih, e.hH.2.1]; rfl
  have z' : e.Φ c φ' = Z * e.Φ c φ := sub_eq_zero.1 (Matrix.ext fun i i' => eq_zero_of_dvd_all_pow c.torsion_bound_of_projection_inputs fun k => by
    obtain ⟨-, q, hQDefinable, hScalarsFormula⟩ := z
    obtain ⟨N, ⟨Q, n1⟩, hNMax⟩ := ((e.approxData.binomialMatrix M c h φ φ' f f' q hQDefinable k).and (hScalarsFormula k)).exists
    rw [j] at hNMax
    rw [← sub_sub_sub_cancel_right _ _ (_ * e.Φ c φ), n1, ← sub_mul, Matrix.sub_apply, Matrix.smul_apply, nsmul_eq_mul, Nat.cast_pow,
      mul_apply]
    exact sub_mem (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) k))
      (Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (hNMax i l)))
  have d' := dividedPowerCond_span_prime K.hp.1 K.hp.2 d
  have m := frobeniusLift_comp_congr_mod_p (x := x) f' k
  obtain ⟨⟨T, t, -⟩, -⟩ := K.ty _ _ _ o _ _ _ _ _ d' m
  have hRelAux := map24 x z (map_span_p_le x)
  exact ⟨T, transport_replace_frobenius_data t _ _, by
    rw [(K.ty _ _ _ o _ _ _ _ _ d' y.1).1.unique y (((K.ty _ _ _ o _ _ _ _ _ d' hRelAux.1).2 _ hRelAux).2.2.2 _ T m t), mul_assoc,
      ← Matrix.map_mul]
    exact congrArg (T * Matrix.map · x) z'.symm⟩
omit e in
theorem frobeniusLift_package_of_inputs (ty : UniqueFrobeniusLift) (nat : TransportNaturalUnderChartMaps) (hgZero2 : HasInvariantPlacementSize) : frobeniusLiftsExist := fun D C g _ => (codeBit_closed ty nat hgZero2 _ _ g.H g.hH.1).imp fun _ h => ⟨h.1, by
  rintro p _ e rfl c M a m
  exact ⟨exists_frobeniusLift e m, fun φ f => ⟨selectedChart_withinBounds e m f, fun φ' f' A _ ψ x G => crystal_condition_indep_of_lift e (h.2 ⊤ p _ Fact.out c (coe_add_le_add2 e.toTaggedSlotIndex)) m f f'⟩⟩⟩

end PureShimura2.LatticeModel.Witness
