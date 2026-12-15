/- Reading edition
Defines a compatibility relation transporting divisor and congruence data between number
fields, shows it composes and is reflexive on enlarged sets, and derives residue-degree
divisibility and splitting-polynomial facts for primes.
-/

import P.PureShimura.K.KummerResidueAndCongruenceIndexBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PairingBoxLowerBound
open NumberField IsDedekindDomain HeightOneSpectrum WithZero Module Polynomial
open scoped Classical
variable {L K M : Type} [Field L] [NumberField L] [Field K] [NumberField K] [Field M] [NumberField M] {S S₁ : Set (Place2 L)}
  {T : Set (Place2 K)} {Y : Set (Place2 M)} {k i j e e' l : ℕ} {φ : Divisor4 K →+ Divisor4 L} {ψ : Divisor4 M →+ Divisor4 K}

variable (S k e T i φ) in
structure polynomialGrowthLiftSubring : Prop where
  a : ∀ z ∈ V T i, ∃ z' ∈ V S k, φ (coordWeight z) = coordWeight z'
  b : ∀ d ∈ IsAdapted T, DecomposesAs S k e (φ d)
  c : ∀ v : Place2 L, ∃ w : Place2 K, (∀ n : ℕ, (n : 𝓞 L) ∈ v.asIdeal → (n : 𝓞 K) ∈ w.asIdeal) ∧
    (w.asIdeal.absNorm.Prime → v.asIdeal.absNorm.Prime ∧ φ (.single w 1) = .single v 1)
theorem polynomialGrowthLiftSubring.comp (p : polynomialGrowthLiftSubring S T k i e φ) (q : polynomialGrowthLiftSubring T Y i j e' ψ) : polynomialGrowthLiftSubring S Y k j (e' * e) (φ.comp ψ) :=
  ⟨fun z m => (q.a z m).elim fun y r => (p.a y r.1).imp fun _ s => ⟨s.1, (congrArg φ r.2).trans s.2⟩, fun d m => by
    obtain ⟨z, a, c, b, r⟩ := q.b d m
    obtain ⟨y, a', s⟩ := p.a z a
    obtain ⟨x, a'', c', b', t⟩ := p.b c b
    exact ⟨y + e' • x, add_mem a' (nsmul_mem a'' _), c', b', by
      rw [AddMonoidHom.comp_apply, r, map_add, map_nsmul, s, t, map_add, map_nsmul, smul_add, mul_smul, add_assoc]⟩,
  fun v => (p.c v).elim fun w r => (q.c w).imp fun _ s => ⟨fun n m => s.1 n (r.1 n m), fun m =>
    (r.2 (s.2 m).1).imp_right (congrArg φ (s.2 m).2).trans⟩⟩
theorem reduction_refl_of_subset (h : S ⊆ S₁) : polynomialGrowthLiftSubring S S₁ k k 1 (.id _) := ⟨fun z m => ⟨z, antitone_mono h le_rfl m, rfl⟩, fun d m =>
  ⟨0, zero_mem _, d, mem_adapted_iff.2 fun v q => mem_adapted_iff.1 m v (h q), by simp⟩, fun v => ⟨v, fun _ => id, fun m => ⟨m, rfl⟩⟩⟩

theorem exists_reduction_galois_extension [Algebra L K] [IsGalois L K] (f : S.Finite) (h : ∀ (w : Place2 K) (n : ℕ), down2 L w ∉ S →
    w.asIdeal.absNorm = (down2 L w).asIdeal.absNorm ^ n → DecomposesAs S k e (.single (down2 L w) n)) : ∃ i φ, polynomialGrowthLiftSubring (K := K) S (down2 L ⁻¹' S) k i e φ := by
  obtain ⟨φ, e1⟩ : ∃ φ : Divisor4 K →+ Divisor4 L, ∀ w, φ (.single w 1) = idealDivisor (w.asIdeal.relNorm (𝓞 L)) :=
    ⟨Finsupp.liftAddHom fun w => zmultiplesHom _ (idealDivisor (w.asIdeal.relNorm (𝓞 L))), by simp⟩
  have e2 : ∀ w : Place2 K, ∃ n : ℕ, w.asIdeal.absNorm = (down2 L w).asIdeal.absNorm ^ n ∧ φ (.single w 1) = .single (down2 L w) n := fun w => by
    have := w.isMaximal
    have := (down2 L w).isMaximal
    have : w.asIdeal.LiesOver (down2 L w).asIdeal := ⟨rfl⟩
    have q := Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal (down2 L w).asIdeal
    exact ⟨_, by rw [← map_pow, ← q, Ideal.absNorm_relNorm], by rw [e1, q, idealDivisor_prime_pow]⟩
  have hPhiRelNorm : ∀ I : Ideal (𝓞 K), I ≠ 0 → φ (idealDivisor I) = idealDivisor (I.relNorm (𝓞 L)) := fun I =>
    UniqueFactorizationMonoid.induction_on_prime I (absurd rfl) (fun x u _ => by
      have o : ∀ (F : Type) [Field F] [NumberField F], idealDivisor (1 : Ideal (𝓞 F)) = 0 := fun F _ _ =>
        left_eq_add.1 ((congrArg idealDivisor (mul_one 1)).symm.trans (idealDivisor_mul one_ne_zero one_ne_zero))
      rw [isUnit_iff_eq_one.1 u, map_one, o, o, map_zero]) fun a p z q r _ => by
      rw [map_mul, idealDivisor_mul q.ne_zero z, idealDivisor_mul (mt Ideal.relNorm_eq_bot_iff.1 q.ne_zero) (mt Ideal.relNorm_eq_bot_iff.1 z), map_add, r z,
        ← e1 ⟨p, Ideal.isPrime_of_prime q, q.ne_zero⟩, ← Nat.cast_one, ← idealDivisor_prime_pow, pow_one]
  have hPhiAtPrime : ∀ a p, φ (coordWeight (ofNeZero a p)) = coordWeight (normHom2 L (ofNeZero a p)) := fun a p => by
    rw [divisor_principal_eq_idealDivisor, hPhiRelNorm _ (mt Ideal.span_singleton_eq_bot.1 p), Ideal.relNorm_singleton, ← divisor_principal_eq_idealDivisor (mt Algebra.intNorm_eq_zero.1 p)]
    exact congrArg coordWeight (ext_of_u_eq (Algebra.algebraMap_intNorm (K := L) (L := K) a))
  obtain ⟨ρ, o⟩ := exists_prescribed_orders f (fun _ => k) 0
  obtain ⟨i, q⟩ := dependsOn (preimage_finite (algebraMap L K) f) fun w => evalCoeffs_ne_zero (v := w) (coe_ne_zero3 (up K ρ))
  refine ⟨i, φ, fun z m => ⟨normHom2 L z, fun v t => ?_, ?_⟩, fun d m => gen (H := AddSubgroup.comap φ
    { carrier := {d | DecomposesAs S k e d}
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
      add_mem' := fun ⟨x, a, c, b, r⟩ ⟨y, a', c', b', r'⟩ => ⟨x + y, add_mem a a', c + c', add_mem b b', by
        rw [r, r', map_add, smul_add, add_add_add_comm]⟩
      neg_mem' := fun ⟨x, a, c, b, r⟩ => ⟨-x, neg_mem a, -c, neg_mem b, by rw [r, map_neg, smul_neg, neg_add]⟩ })
    fun w t => (e2 w).elim fun n r => (congrArg (DecomposesAs S k e) r.2).mpr (h w n (mt (mem_adapted_iff.1 m w) t) r.1), fun v => ?_⟩
  · obtain ⟨w, rfl⟩ := exists_place_above4 (algebraMap L K) v
    have : up K (normHom2 L z) ∈ V (down2 L ⁻¹' S) i := by rw [up_norm_eq_sum_conjugates]; exact sum_mem fun g _ => galois_preserves_congruence g m
    rw [← valuation_eq_iff2.1 (o _ t).1, ← div_lt_one₀ (zero_lt_iff.2 (evalCoeffs_ne_zero (coe_ne_zero3 ρ))), ← map_div₀, ← (valuation_lt_one_iff_under2 _ w _).1, map_div₀, map_div₀,
      map_sub, map_one]
    exact (div_lt_one₀ (zero_lt_iff.2 (evalCoeffs_ne_zero (coe_ne_zero3 (up K ρ))))).2 ((this w t).trans_le (q w t))
  · obtain ⟨a, p, b, q, rfl⟩ := rescaleUnit z
    simp only [map_sub, hPhiAtPrime]
  · obtain ⟨w, rfl⟩ := exists_place_above4 (algebraMap L K) v
    obtain ⟨n, r, s⟩ := e2 w
    refine ⟨w, fun n m => Set.mem_of_eq_of_mem (map_natCast (algebraMap (𝓞 L) (𝓞 K)) n).symm m, fun m => ?_⟩
    obtain rfl := (r ▸ m).eq_one_of_pow
    exact ⟨(r.trans (pow_one _)) ▸ m, s⟩

theorem norm_sub_one_smul_mem_congruence (v : Place2 L) {x : AdditiveUnits L} (m : x ∈ U {v}) : (v.asIdeal.absNorm - 1) • x ∈ V {v} 0 := by
  obtain ⟨g, -, a, b⟩ := exists_generator_mod v
  obtain ⟨n, c⟩ := a x m
  exact mem_of_eq_mem (by rw [smul_sub, mul_smul, sub_add_cancel])
    (add_mem (nsmul_mem c (v.asIdeal.absNorm - 1)) ((b ((v.asIdeal.absNorm - 1) * n)).2 (dvd_mul_right _ n)))
theorem prime_dvd_degree (p : l.Prime) {ζ : L} (z : IsPrimitiveRoot ζ l) (ι : L →+* K) (w : Place2 K) (h : placeValuation (upper_companion ι w) l = 1) {a : AdditiveUnits L}
    (m : a ∈ U {upper_companion ι w}) (n : a ∉ V {upper_companion ι w} 0 ⊔ multiples2 l) {α : AdditiveUnits K} (e : l • α = hgZero2 ι a) {f : ℕ}
    (r : w.asIdeal.absNorm = (upper_companion ι w).asIdeal.absNorm ^ f) : l ∣ f := by
  obtain ⟨t, q⟩ : l ∣ (upper_companion ι w).asIdeal.absNorm - 1 := z.dvd_of_pow_eq_one _ (by_contra fun c =>
    (norm_sub_one_smul_mem_congruence _ (x := mk ζ (z.ne_zero p.ne_zero)) (fun v _ => ord_eq_zero_iff.2 (eq_one_of_pow_eq_one2 _ p.ne_zero ((congrArg _ z.1).trans (map_one _)))) _ rfl).not_ge
      (h.ge.trans ((le_sub_one_of_root _ p.ne_zero (by rw [pow_right_comm, z.1, one_pow]) c).trans_eq (by rw [u_nsmul]; rfl))))
  have q0 := mt Ideal.absNorm_eq_zero_iff.1 (upper_companion ι w).ne_bot
  have hAbsNormNeOne := mt Ideal.absNorm_eq_one_iff.1 (upper_companion ι w).isPrime.ne_top
  obtain ⟨g, -, a1, a2⟩ := exists_generator_mod (upper_companion ι w)
  obtain ⟨s, c⟩ := a1 a m
  have y := norm_sub_one_smul_mem_congruence w (x := α) (fun v i => i ▸ (smul_eq_zero.1 ((map_nsmul _ _ _).symm.trans
    (e ▸ (order_map_eq_zero_iff ι w a).2 (m _ rfl)))).resolve_left p.ne_zero) w rfl
  rw [r, show (upper_companion ι w).asIdeal.absNorm = l * t + 1 by omega, ← geom_sum_mul_add, Nat.add_sub_cancel, mul_comm l, ← mul_assoc,
    mul_smul, e, ← map_nsmul] at y
  generalize hs : ∑ i ∈ Finset.range f, (t * l + 1) ^ i = σ at y
  have y : (σ * t) • a ∈ V {upper_companion ι w} 0 := fun v i => i ▸ (valuation_lt_one_iff_under2 ι w _).1.1 (by rw [map_sub, map_one]; exact y)
  have d := (a2 (σ * t * s)).1 (mem_of_eq_mem (by rw [smul_sub, mul_smul _ s, sub_sub_cancel]) (sub_mem y (nsmul_mem c (σ * t))))
  rw [q, mul_right_comm, Nat.mul_dvd_mul_iff_right (Nat.pos_of_ne_zero (by rintro rfl; omega)), p.dvd_mul] at d
  have d := d.resolve_right fun ⟨b, i⟩ => n (mem_sup_multiples_iff.2 ⟨b • g, by rwa [← mul_smul, ← i]⟩)
  simpa [← hs, ← ZMod.natCast_eq_zero_iff] using d
theorem exists_iterated_contraction (s : Finset L[X]) (h : ∀ f ∈ s, 0 < f.degree) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra L K)
    (_ : IsGalois L K), ∀ f ∈ s, ∃ x, (f.map (algebraMap L K)).eval x = 0 :=
  ⟨(∏ f ∈ s, f).SplittingField, _, .of_module_finite L _, _, ⟨⟩, fun f m => ((SplittingField.splits _).of_dvd (map_ne_zero
    (Finset.prod_ne_zero_iff.2 fun f m => ne_zero_of_degree_gt (h f m))) (Polynomial.map_dvd _ (Finset.dvd_prod_of_mem _ m))).exists_eval_eq_zero
      (by rw [degree_map]; exact (h f m).ne')⟩

theorem map_filter_compl (e : ℕ) : e ≠ 0 → ∀ (L : Type) [Field L] [NumberField L] [IsTotallyComplex L] (S : Set (Place2 L)) (k : ℕ), S.Finite →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (T : Set (Place2 K)) (i : ℕ) (φ : Divisor4 K →+ Divisor4 L), T.Finite ∧ polynomialGrowthLiftSubring S T k i e φ := by
  induction e using induction_on_primes with
  | zero => exact absurd rfl
  | one => exact fun _ L _ _ _ S k f => ⟨L, _, _, S, k, _, f, reduction_refl_of_subset subset_rfl⟩
  | prime_mul l e p ih =>
    intro z L _ _ _ S k f
    obtain ⟨F, _, _, _, _, r⟩ := exists_iterated_contraction {cyclotomic l L} (by simpa using degree_cyclotomic_pos l L p.pos)
    obtain ⟨ζ, r⟩ := r _ (Finset.mem_singleton_self _)
    rw [map_cyclotomic] at r
    have r := (isRoot_cyclotomic_iff_charZero p.pos).1 r
    have := isTotallyComplex_of_algebra L F
    obtain ⟨i, φ, m1⟩ := exists_reduction_galois_extension (K := F) (k := k) (e := 1) f fun w n q _ => ⟨0, zero_mem _, _,
      mem_adapted_iff.2 fun v t => Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem t q), by rw [map_zero, zero_add, one_smul]⟩
    obtain ⟨B, hBFinite, hExistsPi⟩ := exists_realizing_divisor F
    choose π hExistsPi using fun P => hExistsPi (.single P 1)
    obtain ⟨S₁, s1, s2, hBSubset, hEvalEqOneOutside⟩ : ∃ S₁ : Set (Place2 F), S₁.Finite ∧ down2 L ⁻¹' S ⊆ S₁ ∧ B ⊆ S₁ ∧ ∀ v ∉ S₁, placeValuation v l = 1 :=
      ⟨_, ((preimage_finite _ f).union hBFinite).union (coordWeight (mk (l : F) (Nat.cast_ne_zero.2 p.ne_zero))).hasFiniteSupport, fun _ m => .inl (.inl m),
        fun _ m => .inl (.inr m), fun v m => (ord_eq_zero_iff (x := mk _ _)).1 (by_contra fun q => m (.inr q))⟩
    obtain ⟨A, a1, a2, a3⟩ := change_support_weight_bound p r s1 hEvalEqOneOutside π (fun P v m => hExistsPi P v fun q => m (hBSubset q)) i
    obtain ⟨K, _, _, _, _, t⟩ := exists_iterated_contraction (a1.toFinset.image fun a => X ^ l - C (u a)) (Finset.forall_mem_image.2 fun a _ => by
      rw [degree_X_pow_sub_C p.pos]; exact Nat.cast_pos.2 p.pos)
    have := isTotallyComplex_of_algebra F K
    obtain ⟨j, ψ, hPsiSpec⟩ := exists_reduction_galois_extension (K := K) (k := i) (e := l) s1 fun w n q y => by
      by_cases c : ∀ a ∈ A, a ∈ V {down2 F w} 0 ⊔ multiples2 l
      · obtain ⟨x, c1, d, c2, finiteness_branch_of_auxiliary_results⟩ := a3 _ q c
        exact ⟨n • x, nsmul_mem c1 n, n • d, nsmul_mem c2 n, by
          rw [map_nsmul, smul_comm, ← smul_add, ← finiteness_branch_of_auxiliary_results, Finsupp.smul_single, nsmul_one]⟩
      obtain ⟨a, c⟩ := not_forall.1 c
      obtain ⟨c1, c2⟩ := Classical.not_imp.1 c
      obtain ⟨α, finiteness_branch_of_auxiliary_results⟩ := t _ (Finset.mem_image_of_mem _ (a1.mem_toFinset.2 c1))
      rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at finiteness_branch_of_auxiliary_results
      obtain ⟨b, rfl⟩ := prime_dvd_degree p r _ w (hEvalEqOneOutside _ q) (fun _ g => g ▸ a2 c1 _ q) c2 (α := mk α fun g => coe_ne_zero3 (up K a)
        (finiteness_branch_of_auxiliary_results.symm.trans (by rw [g, zero_pow p.ne_zero]))) (ext_of_u_eq ((u_nsmul _ _).trans finiteness_branch_of_auxiliary_results)) y
      exact ⟨0, zero_mem _, .single (down2 F w) b, mem_adapted_iff.2 fun v t => Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem t q), by simp⟩
    obtain ⟨M, _, _, Y, n, χ, hyMem14, hChiSpec⟩ := ih (right_ne_zero_of_mul z) K _ j (preimage_finite _ s1)
    exact ⟨M, _, _, Y, n, _, hyMem14, by simpa only [mul_one, mul_comm e] using ((m1.comp (reduction_refl_of_subset s2)).comp hPsiSpec).comp hChiSpec⟩

variable (K) in
theorem indexWeight : ∃ f : ℤ[X], f.Monic ∧ ∀ p : ℕ, p.Prime → (f.map (Int.castRingHom (ZMod p))).Splits → ∀ w : Place2 K,
    (p : 𝓞 K) ∈ w.asIdeal → w.asIdeal.absNorm = p := by
  let b := RingOfIntegers.basis K
  have m := monic_prod_of_monic Finset.univ _ fun i _ => minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℤ) (b i))
  refine ⟨_, m, fun p q s w h => ?_⟩
  have := Fact.mk q
  have := w.isPrime
  have := (CharP.charP_iff_prime_eq_zero q).2 ((map_natCast _ p).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 h))
  let ι := ZMod.castHom dvd_rfl (𝓞 K ⧸ w.asIdeal) (n := p)
  refine (Nat.card_eq_of_bijective ι ⟨ι.injective, fun y => ?_⟩).symm.trans (Nat.card_zmod p)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← b.sum_repr y, map_sum]
  refine sum_mem (S := ι.range) fun i _ => ?_
  rw [map_zsmul]
  refine zsmul_mem (s.mem_range_of_isRoot (m.map _).ne_zero ?_) _
  rw [Polynomial.map_map, IsRoot, eval_map, RingHom.ext_int (ι.comp _) ((Ideal.Quotient.mk _).comp (algebraMap ℤ _)), ← hom_eval₂,
    ← aeval_def, map_prod, Finset.prod_eq_zero (Finset.mem_univ i) (minpoly.aeval _ _), map_zero]

variable (L) in
theorem exists_split_prime_generator [IsTotallyComplex L] {m : ℕ} (z : 0 < m) : ∃ (N : ℕ) (f : ℤ[X]), 0 < N ∧ f.Monic ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N →
    (f.map (Int.castRingHom (ZMod p))).Splits → ∀ v : Place2 L, (p : 𝓞 L) ∈ v.asIdeal →
      ∃ a, Ideal.span {a} = v.asIdeal ∧ (m : 𝓞 L) ∣ a - 1 := by
  have m0 : (m : L) ≠ 0 := Nat.cast_ne_zero.2 z.ne'
  have s := (coordWeight (mk _ m0)).hasFiniteSupport
  obtain ⟨k, d⟩ := dependsOn s fun v => evalCoeffs_ne_zero (v := v) m0
  obtain ⟨h, h0, c⟩ := selectCoordinateBlock L
  obtain ⟨K, _, _, T, i, φ, t, o⟩ := map_filter_compl _ (mul_ne_zero (relIndex_ne_zero5 s k) h0) L _ k s
  obtain ⟨f, f1, f2⟩ := indexWeight K
  refine ⟨∏ w ∈ t.toFinset, w.asIdeal.absNorm, f, Finset.prod_pos fun w _ => Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.1 w.ne_bot), f1, fun p q n r v a => ?_⟩
  obtain ⟨w, hWLeft, hWRight⟩ := o.c v
  have e := f2 p q r w (hWLeft p a)
  obtain ⟨y, hyMem14, g, g1, b⟩ := o.b (.single w 1) (mem_adapted_iff.2 fun x j => Finsupp.single_eq_of_ne fun i =>
    n (e ▸ Finset.dvd_prod_of_mem _ (t.mem_toFinset.2 (i ▸ j))))
  obtain ⟨x, j⟩ := c g
  rw [(hWRight (e ▸ q)).2, mul_smul, ← j, ← map_nsmul, ← map_add] at b
  have y2 := add_mem hyMem14 (AddSubgroup.nsmul_relIndex_mem _ (show x ∈ U _ from fun v i => (DFunLike.congr_fun j v).trans
    ((Finsupp.smul_apply _ _ _).trans (smul_eq_zero_of_right h (mem_adapted_iff.1 g1 v i)))))
  generalize y + (_ : ℕ) • x = y at b y2
  have b : ∀ t, placeValuation t (u y) = if v = t then exp (-1) else 1 := fun t => by
    rw [valuation_eq_exp, ← divisor_apply3, ← b, Finsupp.single_apply]; split_ifs <;> rfl
  obtain ⟨α, i⟩ := mem_integers_of_valuation_le_one L (u y) fun t => (b t).trans_le (by split_ifs; exacts [exp_neg_le_one 1, le_rfl])
  have hDvdOfEvalLe : ∀ β γ : 𝓞 L, hInvJNonneg β ≠ 0 → (∀ t, placeValuation t (hInvJNonneg γ) ≤ placeValuation t (hInvJNonneg β)) → β ∣ γ := fun β γ n q =>
    (mem_integers_of_valuation_le_one L (hInvJNonneg γ / hInvJNonneg β) fun t => (map_div₀ _ _ _).trans_le
      ((div_le_one₀ (zero_lt_iff.2 (evalCoeffs_ne_zero n))).2 (q t))).imp fun δ r => RingOfIntegers.coe_injective (by
        rw [map_mul, r, mul_div_cancel₀ _ n])
  refine ⟨α, le_antisymm ((Ideal.span_singleton_le_iff_mem _).2 (pow_one v.asIdeal ▸ valuation_le_exp_iff_mem_pow.1 (i ▸ ((b v).trans (if_pos rfl)).le)))
    fun γ g => Ideal.mem_span_singleton.2 (hDvdOfEvalLe _ _ (i ▸ coe_ne_zero3 y) fun t => ?_), hDvdOfEvalLe _ _ m0 fun t => ?_⟩
  · rw [i, b]
    split_ifs with q
    exacts [(valuation_le_exp_iff_mem_pow (k := 1)).2 (by rwa [pow_one, ← q]), valuation_le_one3 γ]
  · by_cases q : ord2 t (mk _ m0) = 0
    · exact (valuation_le_one3 _).trans (ord_eq_zero_iff.1 q).ge
    · rw [map_sub, map_one, i]; exact (y2 t q).le.trans (d t q)

end PureShimura2.PairingBoxLowerBound
