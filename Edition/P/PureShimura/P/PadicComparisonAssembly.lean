/- Reading edition
Collects lemmas on p-adic integer matrices, field automorphisms and admissible finite
sets, then combines Sen operator existence, naturality and Galois inputs to prove the
p-adic comparison statement.
-/

import P.PureShimura.S.SenOperatorFrameworkStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.MainAssembly2.J
open Matrix Filter Topology AdicBranch
variable {p n : ℕ} [Fact p.Prime] {u u' : Upper p} {S : GaloisBanachAlgebraData p} {ι : ℂ ≃+* S.Λ} {k : S.G →* IsIntegralAutomorph} {b : Finset ℂ} {ρ : IsIntegralAutomorph → SquareMatrix n ℤ_[p]}
theorem padicIntCast_matrix_mul (A B : SquareMatrix n ℤ_[p]) : cartan_form_lie_y (A * B) = cartan_form_lie_y A * cartan_form_lie_y B := Matrix.map_mul (f := PadicInt.Coe.ringHom)
theorem coe_matrix_one : cartan_form_lie_y (1 : SquareMatrix n ℤ_[p]) = 1 := map_one (PadicInt.Coe.ringHom (p := p)).mapMatrix
theorem isAlgebraic_map_of_maps_into2 {R : Subring ℂ} {K : Subfield ℂ} (s : ℂ →+* ℂ) (h : ∀ x ∈ R, s x ∈ K) {a : ℂ} (i : IsAlgebraic R a) :
    IsAlgebraic K (s a) := i.ringHom_of_comp_eq ((s.comp R.subtype).codRestrict K fun x => h x x.2) s
  (fun _ _ e => Subtype.ext (s.injective (congrArg Subtype.val e))) rfl
theorem exists_root_of_pow_eq {R : Subring ℂ} {φ ψ : ℂ →+* ℂ} (h : ∀ x ∈ R, φ x = ψ x) {a : ℂ} (i : IsAlgebraic R a) : φ a ∈ Set.range ψ := by
  obtain ⟨f, hFNeZero, e⟩ := i
  have z : f.map R.subtype ≠ 0 := (Polynomial.map_ne_zero_iff R.subtype_injective).2 hFNeZero
  have : φ a ∈ ((f.map R.subtype).map ψ).roots := (Polynomial.mem_roots (Polynomial.map_ne_zero z)).2 (by
    rw [Polynomial.map_map, show ψ.comp R.subtype = φ.comp R.subtype from RingHom.ext fun x => (h x x.2).symm,
      Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.hom_eval₂]
    exact (congrArg φ e).trans (map_zero φ))
  rw [(IsAlgClosed.splits _).roots_map] at this
  exact (Multiset.mem_map.1 this).imp fun _ h => h.2
theorem pull (s : ℂ →+* ℂ) (τ : IsIntegralAutomorph) (h : ∀ a, τ (s a) ∈ Set.range s) (h' : ∀ a, τ⁻¹ (s a) ∈ Set.range s) :
    ∃ σ : IsIntegralAutomorph, ∀ a, s (σ a) = τ (s a) := by
  choose F e using h
  choose F' e' using h'
  exact ⟨⟨⟨F, F', fun a => s.injective (by rw [e', e]; exact τ.symm_apply_apply _),
    fun a => s.injective (by rw [e, e']; exact τ.apply_symm_apply _)⟩, fun a b => s.injective (by simp only [e, map_mul]),
    fun a b => s.injective (by simp only [e, map_add])⟩, e⟩
theorem inv_mem_base_group {τ : IsIntegralAutomorph} (h : τ ∈ u.G ∅) : τ⁻¹ ∈ u.G ∅ := ⟨fun a => (h.1 _).symm.trans (congrArg _ (τ.apply_symm_apply a)),
  fun a m => (τ.symm_apply_eq).2 (h.2.1 a m).symm, nofun⟩
theorem cyclotomicCharacter_unique {σ τ : IsIntegralAutomorph} {z z' : ℤ_[p]ˣ} (h : IsCyclotomicCharacter2 σ z) (h' : IsCyclotomicCharacter2 τ z') (R : Subring ℂ) (s : R →+* ℂ)
    (m : ∀ (i : ℕ) ζ, ζ ^ p ^ i = 1 → ζ ∈ R) (q : (p : R)  ∉ RingHom.ker s → ∀ a a' : R, σ a = a' → τ (s a) = s a') : z' = z := by
  have hp : p.Prime := Fact.out
  refine Units.ext (PadicInt.ext_of_toZModPow.1 fun i => congrArg (Nat.cast : ℕ → ZMod (p ^ i)) (?_ : z'.1.appr i = z.1.appr i))
  have r := Complex.isPrimitiveRoot_exp _ (pow_pos hp.pos i).ne'
  let a : R := ⟨_, m i _ r.pow_eq_one⟩
  haveI : NeZero ((p ^ i : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.2 (pow_pos hp.pos i).ne'⟩
  have r' : IsPrimitiveRoot (s a) (p ^ i) := Polynomial.isRoot_cyclotomic_iff.1 (by
    rw [← Polynomial.map_cyclotomic _ s]
    exact ((IsPrimitiveRoot.of_map_of_injective (f := R.subtype) r R.subtype_injective).isRoot_cyclotomic (pow_pos hp.pos i)).map)
  refine r'.pow_inj (PadicInt.appr_lt _ _) (PadicInt.appr_lt _ _) ?_
  rw [← h' i _ r'.pow_eq_one, ← map_pow]
  exact q (by simp [hp.ne_zero]) a _ (h i _ r.pow_eq_one)
theorem eq_j_of_norm_le (φ : ℚ_[p] →+* ℂ) (h : ∀ c, u.v.ν (φ c) ≤ ‖c‖) (c : ℚ_[p]) : φ c = u.j c :=
  sub_eq_zero.1 (u.v.ν.eq_zero.1 ((le_of_forall_pos_le_add fun ε e => by
    obtain ⟨r, d⟩ := Padic.rat_dense p c (half_pos e)
    have a := h (c - r)
    have a' := (u.hj (r - c)).2
    rw [map_sub, map_ratCast] at a a'
    rw [norm_sub_rev] at a'
    linarith [u.v.ν.sub_le (φ c) r (u.j c)]).antisymm (u.v.ν.nonneg _)))
theorem admissible_union {b' : Finset ℂ} [DecidableEq ℂ] (h : u.AllAlgebraic b) (h' : u.AllAlgebraic b') : u.AllAlgebraic (b ∪ b') := fun a m =>
  (Finset.mem_union.1 m).elim (h a) (h' a)
theorem mem_stabilizer_antitone {b' : Finset ℂ} (h : b ⊆ b') {σ : IsIntegralAutomorph} (m : σ ∈ u.G b') : σ ∈ u.G b := ⟨m.1, m.2.1, fun a v => m.2.2 a (h v)⟩
theorem rep (M : ComplexRealization u S ι k) (h : u.DegreeCompatible b ρ) : (S.IsContinuousRep fun g => cartan_form_lie_y (ρ (k g))) ∧
    ∀ N, (∀ g ∈ N, k g ∈ u.G b) → S.rowProfile N fun g => cartan_form_lie_y (ρ (k g)) := by
  classical
  refine ⟨fun ε e => ?_, fun N m => ⟨by beta_reduce; rw [map_one, h.2.1, coe_matrix_one], fun g v g' v' => by
    beta_reduce
    rw [map_mul, h.2.2.1 _ (m g v) _ (m g' v'), padicIntCast_matrix_mul]⟩⟩
  obtain ⟨b', a, q⟩ := h.2.2.2 ε e
  refine (M.exists_finite_valuation_conditions.2 _ (admissible_union h.1 a)).imp fun N m => ⟨m.1, fun g v i j => ?_⟩
  rw [← coe_matrix_one]
  exact (q _ (mem_stabilizer_antitone Finset.subset_union_left (m.2 g v)) (mem_stabilizer_antitone Finset.subset_union_right (m.2 g v)).2.2 i j).le
theorem exists_solution (ex : BoundedSolutionExists) {ζ A} (c : CompleteSpace S.Λ) (T : S.ThetaSpecialSetSpecification ζ A) {ρ : S.G → SquareMatrix n ℚ_[p]} (h : S.IsContinuousRep ρ) {N} (m : N ∈ S.𝒪)
    (h' : S.rowProfile N ρ) : ∃ Θ, S.MainAssembly2 ρ Θ := by
  obtain ⟨N₁, m₁, q⟩ := h _ (pow_pos (inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)) 20)
  obtain ⟨N₂, m₂, l⟩ := (T.normal_of_mem N m).2.2.1 N₁ m₁
  obtain ⟨_, e⟩ := ex p S ζ A c T N₂ m₂
  exact (e _ ρ h ⟨h'.1, fun g v g' v' => h'.2 g (l v).1 g' (l v').1⟩ fun g v => q g (l v).2).imp fun _ => And.left
theorem embedding_eval_eq_aeval (M : ComplexRealization u S ι k) (Q : ArithmeticCompatibleForms n ℚ_[p]) (B : SquareMatrix n ℂ) :
    ι (ev u.j Q B) = MvPolynomial.aeval (fun i : Fin n × Fin n => B.map ι i.1 i.2) Q :=
  (MvPolynomial.eval₂_comp_left ι.toRingHom _ _ Q).trans (congrArg (MvPolynomial.eval₂ · _ Q) (RingHom.ext fun c => (M.cp.2.2 c).symm))

theorem padic_comparison_from_inputs : PadicComparisonFromInputs := fun ex hExistenceAux _ co hAuxCondition hConstructionInput lo _ fl ga ar p n _ h2 => by
  classical
  choose S ι k ζ A M T _ using fun u => fl p u h2
  have : ∀ u (ρ : IsIntegralAutomorph → SquareMatrix n ℤ_[p]), ∃ Θ : SquareMatrix n ℂ, ∀ b, u.DegreeCompatible b ρ → (S u).MainAssembly2 (fun g => cartan_form_lie_y (ρ (k u g))) (Θ.map (ι u)) := fun u ρ => by
    by_cases h : ∃ b, u.DegreeCompatible b ρ
    · obtain ⟨b, h⟩ := h
      obtain ⟨N, m, q⟩ := (M u).exists_finite_valuation_conditions.2 b h.1
      obtain ⟨Θ, s⟩ := exists_solution ex (M u).cp.1 (T u) (rep (M u) h).1 m ((rep (M u) h).2 N q)
      exact ⟨Θ.map (ι u).symm, fun _ _ => by simpa [Matrix.map_map, Function.comp_def] using s⟩
    · exact ⟨0, fun b v => absurd ⟨b, v⟩ h⟩
  choose Θ hBoundAt using this
  have inj : ∀ u, Function.Injective fun B : SquareMatrix n ℂ => B.map (ι u) := fun u => Matrix.map_injective (ι u).injective
  have un : ∀ u b ρ formMatrix, u.DegreeCompatible b ρ → (S u).MainAssembly2 (fun g => cartan_form_lie_y (ρ (k u g))) formMatrix → (Θ u ρ).map (ι u) = formMatrix := fun u b ρ formMatrix h s => by
    have := hExistenceAux p _ _ _ (M u).cp.1 (T u) _ _ _ _ 1 _ _ (hBoundAt u ρ b h) s
      (((M u).exists_finite_valuation_conditions.2 b h.1).imp fun N m => ⟨m.1, fun g _ => by rw [one_mul, mul_one]⟩)
    rwa [GaloisBanachAlgebraData.up, Matrix.map_one _ (map_zero _) (map_one _), one_mul, mul_one] at this
  have hKMemGroup : ∀ u g, k u g ∈ u.G ∅ := fun u g => (M u).is_galois_of_algebraic_alg_closed.2.1 ▸ ⟨g, rfl⟩
  refine ⟨Θ, fun u b ρ ρ' h r r' e => inj u ?_, fun u u' s b b' ρ ρ' s1 s2 r r' t => inj u' ?_, fun u b ρ r ε e => ?_,
    fun u b ρ Q r q N => ?_, fun u b ρ w r q => inj u ?_, fun u e O s₀ ρ ρ₀ Q a r hSCondition s1 r₀ t₀ q => ?_⟩
  · have := hExistenceAux p _ _ _ (M u).cp.1 (T u) _ _ _ _ h _ _ (hBoundAt u ρ b r) (hBoundAt u ρ' b r')
      (((M u).exists_finite_valuation_conditions.2 b r.1).imp fun N m => ⟨m.1, fun g v => e _ (m.2 g v)⟩)
    rw [show (S u).up h = (h.map u.j).map (ι u) from Matrix.ext fun i j => (M u).cp.2.2 _] at this
    exact (Matrix.map_mul (f := ι u)).trans (this.trans (Matrix.map_mul (f := ι u)).symm)
  · let f : (S u).Λ →ₐ[ℚ_[p]] (S u').Λ := ⟨(ι u').toRingHom.comp (s.comp (ι u).symm.toRingHom), fun c => by
      change ι u' (s ((ι u).symm _)) = _
      rw [(M u).cp.2.2, (M u').cp.2.2, RingEquiv.symm_apply_apply]
      exact congrArg _ (eq_j_of_norm_le (s.comp u.j) (fun c => ((s1 _).trans (u.hj c).2).le) c)⟩
    have hFOnIota : ∀ a, f (ι u a) = ι u' (s a) := fun a => congrArg (fun x => ι u' (s x)) ((ι u).symm_apply_apply a)
    have st : ∀ τ ∈ u'.G ∅, ∀ a, τ (s a) ∈ Set.range s := fun τ m a => by
      have z := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
      choose c c1 c2 using fun i : ℕ => u.den a (2⁻¹ ^ i) (by positivity)
      choose d hd using fun i => exists_root_of_pow_eq (R := u.K.toSubring) (φ := τ.toRingHom.comp s) (ψ := s) (fun x v => m.2.1 _ (s2 x v)) (c1 i)
      have t1 : Tendsto (fun i => u'.v.ν (τ (s a) - s (d i))) atTop (𝓝 0) := squeeze_zero (fun _ => u'.v.ν.nonneg _) (fun i => by
        rw [show s (d i) = τ (s (c i)) from hd i, ← map_sub, ← map_sub, m.1, s1]; exact (c2 i).le) z
      have t2 := ((tendsto_add_atTop_iff_nat 1).2 t1).add t1
      rw [add_zero] at t2
      obtain ⟨x, hx, -⟩ := u.torsion_bound_of_projection_inputs d (squeeze_zero (fun _ => u.v.ν.nonneg _) (fun i => by
        rw [← s1, map_sub]; exact (u'.v.ν.sub_le _ (τ (s a)) _).trans_eq (by rw [u'.v.ν.map_sub])) t2)
      have hAddZero := t1.add hx
      rw [add_zero] at hAddZero
      exact ⟨x, (sub_eq_zero.1 (u'.v.ν.eq_zero.1 ((ge_of_tendsto' hAddZero fun i =>
        (u'.v.ν.sub_le _ (s (d i)) _).trans_eq (by rw [← map_sub s, s1])).antisymm (u'.v.ν.nonneg _)))).symm⟩
    refine (un u' b' ρ' _ r' (hAuxCondition p _ _ f _ _ _ _ ((ι u).surjective.forall.2 fun a => by
      rw [hFOnIota, (M u).cp.2.1, (M u').cp.2.1, s1]) (fun N m => ?_) (hBoundAt u ρ b r))).trans (Matrix.ext fun i j => hFOnIota _)
    obtain ⟨b₁, a₁, q⟩ := (M u).exists_finite_valuation_conditions.1 N m
    refine ((M u').exists_finite_valuation_conditions.2 (b' ∪ (b ∪ b₁).image s) (admissible_union r'.1 (Finset.forall_mem_image.2 fun a v =>
      isAlgebraic_map_of_maps_into2 (R := u.K.toSubring) s s2 (admissible_union r.1 a₁ a v)))).imp fun N' m' => ⟨m'.1, fun σ v => ?_⟩
    obtain ⟨τ, e⟩ := pull s _ (st _ (hKMemGroup u' σ)) (st _ (inv_mem_base_group (hKMemGroup u' σ)))
    have w : τ ∈ u.G (b ∪ b₁) := ⟨fun a => by rw [← s1, e, (hKMemGroup u' σ).1, s1], fun a y => s.injective ((e a).trans
      ((hKMemGroup u' σ).2.1 _ (s2 a y))), fun a y => s.injective ((e a).trans ((m'.2 σ v).2.2 _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ y))))⟩
    obtain ⟨g, rfl⟩ := (M u).is_galois_of_algebraic_alg_closed.2.1.ge (mem_stabilizer_antitone (Finset.empty_subset _) w)
    have e' : ∀ a a' : (⊤ : Subring ℂ), k u g a = a' → k u' σ (s a) = s a' := fun a a' y => by rw [← e, y]
    exact ⟨g, (q g).2 (mem_stabilizer_antitone Finset.subset_union_right w), congrArg cartan_form_lie_y (t _ (mem_stabilizer_antitone Finset.subset_union_left w) _
      (mem_stabilizer_antitone Finset.subset_union_left (m'.2 σ v)) e'), cyclotomicCharacter_unique ((M u).is_galois_of_algebraic_alg_closed.2.2 g).1 ((M u').is_galois_of_algebraic_alg_closed.2.2 σ).1 ⊤ (s.comp (Subring.subtype ⊤))
      (fun _ _ _ => trivial) fun _ => e', (ι u).surjective.forall.2 fun a => by
        rw [((M u).is_galois_of_algebraic_alg_closed.2.2 g).2, hFOnIota, hFOnIota, ((M u').is_galois_of_algebraic_alg_closed.2.2 σ).2, e]⟩
  · obtain ⟨N, m, q⟩ := (M u).exists_finite_valuation_conditions.2 b r.1
    obtain ⟨δ, d0, c⟩ := co p _ _ _ (M u).cp.1 (T u) _ _ N m _ _ (rep (M u) r).1 ((rep (M u) r).2 N q) (hBoundAt u ρ b r) (half_pos e)
    refine ⟨δ, d0, fun ρ' r' h i j => lt_of_le_of_lt ?_ (half_lt_self e)⟩
    rw [← (M u).cp.2.1, Matrix.sub_apply, map_sub]
    exact c _ _ (rep (M u) r').1 ((rep (M u) r').2 N q) (hBoundAt u ρ' b r') (fun g v i j => (h _ (q g v) i j).le) i j
  · obtain ⟨N', m, q'⟩ := (M u).exists_finite_valuation_conditions.2 b r.1
    have := map_dvd (Polynomial.mapRingHom (ι u).symm.toRingHom) (lo p _ _ _ (M u).cp.1 (T u) _ _ N' m _ Q (rep (M u) r).1
      ((rep (M u) r).2 N' q') (hBoundAt u ρ b r) (fun g v => q _ (q' g v)) N)
    rw [map_pow, Polynomial.coe_mapRingHom, Polynomial.map_X, ← Polynomial.coe_mapRingHom, MvPolynomial.aeval_def,
      MvPolynomial.eval₂_comp_left] at this
    refine this.trans (dvd_of_eq (congrArg₂ (MvPolynomial.eval₂ · · Q) (RingHom.ext fun c => by simp [(M u).cp.2.2]) (funext fun i => ?_)))
    have e : ∀ l : ℕ, (Θ u ρ).map (ι u) ^ l = (Θ u ρ ^ l).map (ι u) := fun l => (map_pow (ι u).toRingHom.mapMatrix _ l).symm
    simp only [Function.comp_apply, Matrix.sum_apply, map_sum, Matrix.smul_apply, map_apply, e, smul_eq_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, (M u).cp.2.2, ← map_mul (ι u), map_inv₀, map_natCast, map_mul, map_pow, Polynomial.coe_mapRingHom,
      Polynomial.map_X, Polynomial.map_C]
    exact congrArg (_ * Polynomial.C ·) ((ι u).symm_apply_apply _)
  · refine (un u b ρ _ r (hConstructionInput p _ _ _ (M u).cp.1 (T u) _ _ w (((M u).exists_finite_valuation_conditions.2 b r.1).imp fun N m => ⟨m.1, fun g v => ?_⟩))).trans ?_
    · rw [q _ (m.2 g v) _ ((M u).is_galois_of_algebraic_alg_closed.2.2 g).1, GaloisBanachAlgebraData.z, sub_add_cancel]
      exact (diagonal_map (map_zero (PadicInt.Coe.ringHom (p := p)))).trans <| congrArg diagonal (funext fun i => (congrArg Units.val (map_zpow (Units.map (PadicInt.Coe.ringHom (p := p)).toMonoidHom)
        _ _)).trans (Units.val_zpow_eq_zpow_val _ _))
    · simp [diagonal_map]
  choose mem_roots_map_of_eval_eq_zero hRootPow5 using fun x : ℂ => IsAlgClosed.exists_pow_nat_eq x (Fact.out : p.Prime).pos
  have ht : firstRadius u e fun j => mem_roots_map_of_eval_eq_zero^[j] (e .X) := ⟨rfl, fun j => by beta_reduce; rw [Function.iterate_succ_apply', hRootPow5]⟩
  generalize (fun j => mem_roots_map_of_eval_eq_zero^[j] (e .X)) = t at ht
  have hTPowEqX : ∀ j, t j ^ p ^ j = e .X := fun j => j.rec (by rw [pow_zero, pow_one, ht.1]) fun j ih => by rw [pow_succ', pow_mul, ht.2, ih]
  obtain ⟨u', s, g1, g2⟩ := ga p u e t O h2 a ht
  obtain ⟨R, l, ⟨ζ', A', T'⟩, cp, hRangeEq, hLiftCondition, pt⟩ := ar p u e t O h2 a ht n ρ u' s ⟨r, hSCondition⟩ g1 g2
  have hLiftMem : ∀ g, l g ∈ fixingTowerSet u e t := fun g => hRangeEq ▸ ⟨g, rfl⟩
  obtain ⟨N₀, m₀, -⟩ := hLiftCondition 1 one_pos
  obtain ⟨Ψ, hPsiSpec⟩ := exists_solution ex cp T' hLiftCondition m₀ ⟨by beta_reduce; rw [map_one, r.1, coe_matrix_one], fun g _ g' _ => by
    beta_reduce; rw [map_mul, r.2.1 _ (hLiftMem g).1 _ (hLiftMem g').1, padicIntCast_matrix_mul]⟩
  obtain ⟨f₀, n₀, b₀, -⟩ := pt u _ _ _ s₀ (M u) fun x v => v.elim (fun ⟨f, y⟩ => s1 f x y.symm ▸ Subtype.prop _) fun ⟨j, y⟩ => by
    rw [pow_eq_zero_iff (pow_pos (Fact.out : p.Prime).pos j).ne' |>.1 ((map_pow s₀ x _).symm.trans
      ((s1 .X (x ^ p ^ j) (by rw [SubmonoidClass.coe_pow, ← y, hTPowEqX])).trans (by simp)))]
    exact zero_mem _
  obtain ⟨f₁, n₁, b₁, z⟩ := pt u' _ _ _ (s.comp O.subtype) (M u') fun x v => v.elim (fun ⟨f, y⟩ => (congrArg s y ▸ (g1 f).1 : s x ∈ _))
    fun ⟨j, y⟩ => (congrArg s y ▸ (u'.hW _).2 ⟨g2 j, (pow_le_one_iff_of_nonneg (u'.v.ν.nonneg _)
      (pow_pos (Fact.out : p.Prime).pos j).ne').1 (by rw [← map_pow, ← map_pow, hTPowEqX]; exact ((u'.hW _).1 (g1 _).1).2)⟩ : s x ∈ _)
  refine (ι u).injective ?_
  rw [embedding_eval_eq_aeval (M u), map_zero, un u _ _ _ r₀ (hAuxCondition p _ _ f₀ _ _ _ _ n₀ (fun N m => (b₀ N m).imp fun N' m' => ⟨m'.1, fun σ v =>
    (m'.2 σ v).imp fun g c => ⟨c.1, congrArg cartan_form_lie_y (t₀ _ (hLiftMem g).1 _ (hKMemGroup u σ) c.2.2.1), c.2.1, c.2.2.2⟩⟩) hPsiSpec)]
  refine (MvPolynomial.comp_aeval_apply (fun i : Fin n × Fin n => Ψ i.1 i.2) f₀ Q).symm.trans ?_
  refine (congrArg f₀ (z rfl (fun _ => rfl) _ fun g₀ => ?_)).trans (map_zero f₀)
  let s' := s.comp (l g₀).toRingHom
  have hAgreeOnE : ∀ f, s' (e f) = s (e f) := fun f => congrArg s ((hLiftMem g₀).1 f)
  have sk : ∀ x ∈ e.range, s' x ∈ u'.K := fun _ ⟨f, y⟩ => y ▸ hAgreeOnE f ▸ ((u'.hW _).1 (g1 f).1).1
  have st : ∀ τ ∈ u'.G ∅, ∀ x, τ (s' x) ∈ Set.range s' := fun τ m x =>
    exists_root_of_pow_eq (φ := τ.toRingHom.comp s') (fun y v => m.2.1 _ (sk y v)) (a.alg x)
  choose! F hF using fun τ m => pull s' τ (st τ m) (st _ (inv_mem_base_group m))
  have ComplexFunction2 : ∀ τ ∈ u'.G ∅, ∀ σ : IsIntegralAutomorph, (∀ x, s' (σ x) = τ (s' x)) → F τ = σ := fun τ m σ y =>
    RingEquiv.ext fun x => s'.injective ((hF τ m x).trans (y x).symm)
  have hFMem : ∀ τ ∈ u'.G ∅, F τ ∈ fixingAutomorphisms e := fun τ m f => s'.injective ((hF τ m _).trans (m.2.1 _ (sk _ ⟨f, rfl⟩)))
  have r' : u'.DegreeCompatible ∅ fun τ => ρ (F τ) := ⟨nofun, by beta_reduce; rw [ComplexFunction2 1 (map_one (k u') ▸ hKMemGroup u' 1) 1 fun _ => rfl, r.1], fun σ v τ w => by
    beta_reduce
    rw [← r.2.1 _ (hFMem σ v) _ (hFMem τ w), ComplexFunction2 (σ * τ) ⟨fun x => (v.1 _).trans (w.1 x), fun x y => (congrArg σ (w.2.1 x y)).trans (v.2.1 x y),
      nofun⟩ (F σ * F τ) fun x => (hF σ v _).trans (congrArg σ (hF τ w x))], fun ε y => by
    obtain ⟨b, -, c⟩ := r.2.2 ε y
    exact ⟨b.image s', Finset.forall_mem_image.2 fun x _ => isAlgebraic_map_of_maps_into2 s' sk (a.alg x), fun σ v w => c _ (hFMem σ v) fun x y =>
      s'.injective ((hF σ v x).trans (w _ (Finset.mem_image_of_mem _ y)))⟩⟩
  have := congrArg (ι u') (q u' s' _ (fun f => (hAgreeOnE f).symm ▸ g1 f) r' fun σ _ τ w y =>
    congrArg ρ (ComplexFunction2 τ w σ fun x => (y ⟨x, trivial⟩ ⟨_, trivial⟩ rfl).symm))
  rw [embedding_eval_eq_aeval (M u'), map_zero, un u' _ _ _ r' (hAuxCondition p _ _ (f₁.comp (R.a g₀).toAlgHom) _ _ _ _ (fun x => (n₁ _).trans_eq (T'.iso g₀ x))
    (fun N m => (b₁ N m).imp fun N' m' => ⟨m'.1, fun σ v => ?_⟩) hPsiSpec)] at this
  · exact (MvPolynomial.comp_aeval_apply (fun i : Fin n × Fin n => Ψ i.1 i.2) (f₁.comp (R.a g₀).toAlgHom) Q).trans this
  obtain ⟨g, c1, c2, hGCondition, hGCompatibility⟩ := m'.2 σ v
  have hIntertwine : ∀ x, s (l g x) = k u' σ (s x) := fun x => by
    obtain ⟨⟨_, d, rfl⟩, d0, i⟩ := (a.alg x).exists_integral_multiple
    have := hGCondition ⟨e d * x, (a.int _).2 i⟩ ⟨_, (a.int _).2 (i.map (⟨(l g).toRingHom, fun ⟨_, f, y⟩ => y ▸ (hLiftMem g).1 f⟩ : ℂ →ₐ[e.range] ℂ))⟩ rfl
    change k u' σ (s (e d * x)) = s (l g (e d * x)) at this
    rw [map_mul, map_mul, map_mul, map_mul, (hLiftMem g).1, (hKMemGroup u' σ).2.1 _ ((u'.hW _).1 (g1 d).1).1] at this
    exact (mul_left_cancel₀ ((map_ne_zero s).2 fun y => d0 (Subtype.ext y)) this).symm
  refine ⟨g₀⁻¹ * g * g₀, (T'.normal_of_mem N m).1.conj_mem' _ c1 _, congrArg (fun σ => cartan_form_lie_y (ρ σ)) (ComplexFunction2 _ (hKMemGroup u' σ) _ fun x => ?_),
    by rw [c2, map_mul, map_mul, map_inv, inv_mul_cancel_comm], fun x => ?_⟩
  · change s ((l g₀ * l _) x) = _
    rw [← map_mul, mul_assoc, mul_inv_cancel_left, map_mul]
    exact hIntertwine _
  · change f₁ ((R.a g₀ * R.a _) x) = _
    rw [← map_mul, mul_assoc, mul_inv_cancel_left, map_mul]
    exact hGCompatibility _

end PureShimura2.MainAssembly2.J
