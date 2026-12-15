/- Reading edition
Combines finite sets of polarized period representatives and suitably restricted Galois
representations to bound the number of classes of abelian varieties with prescribed good
reduction.
-/

import P.Periods.P.PeriodHeightAndTorsionValueBounds

namespace PeriodLatticeRealization.Witnesses

open AbelianVarietyGalois NumberField Module Height FieldOfDefinitionBounds in
theorem computable_galois_rep_count_bound : ∀ (n : ℕ) (K : ComplexSubfield) [NumberField K] (G : Type) [Monoid G]
    [Fintype G], Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → Fintype.card G ≤ n →
    ∃ S : Finset (absoluteGaloisGroup K →* G), S.card ≤ supportPowerCountBound n ∧ ∀ ρ : absoluteGaloisGroup K →* G,
      (∃ Z : Finset AlgNumbers, ∀ s : absoluteGaloisGroup K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1) →
      (∀ (w : FinitePlace6 K) (E : CoordinateRankEmbedding w) (s : absoluteGaloisGroup K), n < E.p → ActsByResiduePower E.e 1 s.1 → ρ s = 1) → ρ ∈ S := by
  classical
  unfold supportPowerCountBound
  intro n K _ G _ _ hK hG
  obtain ⟨Z, c, m⟩ := exists_finset_roots (boundedIntLists ((factorialExponentialBound n * factorialExponentialBound n) ^ factorialExponentialBound n *
    2 ^ factorialExponentialBound n * factorialExponentialBound n ^ factorialExponentialBound n) (factorialExponentialBound n + 1))
  rw [← boundedListsTotalLength] at c
  let ι : AlgNumbers →+* ℂ := (IsAlgClosed.lift : AlgNumbers →ₐ[ℚ] ℂ)
  let P (x : ℂ × (Z → G)) (ρ : absoluteGaloisGroup K →* G) : Prop :=
    ∃ a, ι a = x.1 ∧ ∀ s : absoluteGaloisGroup K, ∃ z : Z, ι (s.1 a) = z ∧ ρ s = x.2 z
  refine ⟨(Z ×ˢ Finset.univ).image fun x => if h : ∃ ρ, P x ρ then h.choose else 1,
    Finset.card_image_le.trans ?_, fun ρ h u => ?_⟩
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
    exact Nat.mul_le_mul c ((Nat.pow_le_pow_left hG _).trans (Nat.pow_le_pow_right (finrank_pos.trans_le hK.1) c))
  obtain ⟨L, _, a, d, l, k⟩ := exists_primitive_element_bounded_height hK hG h u
  have mem (s : absoluteGaloisGroup K) : ι (s.1 a) ∈ Z := by
    obtain ⟨q, p, o, r⟩ := exists_bounded_annihilating_list (ι.comp (s.1.toRingHom.comp (algebraMap L AlgNumbers))) d l
    exact m _ q p o r
  have p : P (ι a, fun z => if h : ∃ s : absoluteGaloisGroup K, ι (s.1 a) = z then ρ h.choose else 1) ρ :=
    ⟨a, rfl, fun s => ⟨⟨_, mem s⟩, rfl, by
      have h : ∃ t : absoluteGaloisGroup K, ι (t.1 a) = ι (s.1 a) := ⟨s, rfl⟩
      dsimp only
      rw [dite_eq_left h]
      exact k _ _ (ι.injective h.choose_spec).symm⟩⟩
  refine Finset.mem_image.2 ⟨_, Finset.mem_product.2 ⟨mem 1, Finset.mem_univ _⟩,
    (dite_eq_left ⟨ρ, p⟩).trans (MonoidHom.ext fun s => ?_)⟩
  obtain ⟨b, hb, q⟩ := (⟨ρ, p⟩ : ∃ ρ, P _ ρ).choose_spec
  obtain ⟨b', hb', q'⟩ := p
  obtain ⟨z, z₁, z₂⟩ := q s
  obtain ⟨z', z₃, hZEq⟩ := q' s
  rw [z₂, hZEq, Subtype.ext (z₁.symm.trans ((ι.injective (hb.trans hb'.symm) ▸ rfl : ι (s.1 b) = ι (s.1 b')).trans z₃))]

open Matrix

variable {β n S : ℕ}

theorem GeneratedByShort.exists_bounded_polarized_reps (s : GeneratedByShort β n S) (k : ℕ) :
    ∃ R : ∀ g, Finset (Matrix (symplecticIndex g) (symplecticIndex g) ℝ × Matrix (symplecticIndex g) (symplecticIndex g) ℤ),
      (∀ g, (R g).card ≤ thetaPigeonholeSumBound β S k) ∧ HoldsForBoundedFields β n fun {_ _ _ g} F =>
        ∀ E, IsPolarizationForm F.complex E k.factorial → ∃ x ∈ R g, ∃ a, IsUnit a ∧ IntertwinesComplex F.complex x.1 a ∧
          aᵀ * x.2 * a = E := by
  classical
  obtain ⟨low, q⟩ := And.intro (s.auxiliary_bound_of_effective_height k) exists_computable_log_height_bound
  obtain ⟨M, e, M₀, hMDvd, level⟩ : ∃ M : ℕ → ℕ, (∀ g, 8 * twiceFactorialPeriodBound g = M g) ∧ (∀ g, M g ≠ 0) ∧ (∀ g, 8 ∣ M g) ∧
      ∀ g, twiceFactorialPeriodBound g ∣ M g :=
    ⟨_, fun _ => rfl, fun g => by unfold twiceFactorialPeriodBound; positivity, fun _ => dvd_mul_right _ _,
      fun _ => dvd_mul_left _ _⟩
  obtain ⟨Y, y⟩ : ∃ Y : ℕ → ℕ, ∀ g,
    degreeDiscriminantBound (β + M g + k.factorial) + compositeThetaBound β S k + (g + g + 1 + M g) = Y g := ⟨_, fun _ => rfl⟩
  have sum : ∀ g ≤ β, thetaHeightPigeonholeBound g (M g) (3 ^ (heightBound15 (Y g) + Y g)) * 2 ^ k.factorial ^ (g + g) ≤
      thetaPigeonholeSumBound β S k := fun g o => by
    simp only [thetaPigeonholeSumBound, e, y]
    exact Finset.single_le_sum (f := fun g => thetaHeightPigeonholeBound g (M g) (3 ^ (heightBound15 (Y g) + Y g)) *
      2 ^ k.factorial ^ (g + g)) (fun _ _ => Nat.zero_le _) (Finset.mem_range_succ_iff.2 o)
  generalize thetaPigeonholeSumBound β S k = B, compositeThetaBound β S k = G, heightBound15 = Q at low q y sum ⊢
  clear s
  have k₀ := k.factorial_ne_zero
  have := NeZero.mk k₀
  choose R c m using fun g =>
    exists_bounded_period_representatives (M₀ g) (hMDvd g) (level g) (3 ^ (Q (Y g) + Y g))
  choose S' c' m' using fun g => exists_small_cover (R g ×ˢ Finset.univ)
    fun x y t => EncodesPolarizedStructure.uniqueness2 (g := g) (x := x) (y := y) (t := t) k₀
  refine ⟨fun g => if g ≤ β then S' g else ∅, fun g => ?_, fun K _ A σ g F hb hg hK good E hE => ?_⟩
  · beta_reduce
    split_ifs with hg
    · refine (c' g).trans (le_trans ?_ (sum g hg))
      rw [Finset.card_product]
      exact Nat.mul_le_mul (c g) (by simp)
    · exact Nat.zero_le _
  obtain rfl := F.dim_eq
  obtain ⟨Ω, N, X, s, d, hX, f⟩ := exists_polarized_period_normal_form F.periodLattice4 hE.alternating hE.positive
  obtain ⟨E', hExp⟩ := hE.exponent
  have i : E' * (Xᵀ * -J _ ℤ) * X = k.factorial • 1 := by rw [Matrix.mul_assoc, f, hExp]
  have cast (m : symplecticIndex _ → ℤ) :
      (F.period *ᵥ fun i => (m i : ℂ)) = N *ᵥ periodMatrix Ω *ᵥ fun i => ((X *ᵥ m) i : ℂ) := by
    rw [← hX, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 2
    ext i
    simp [mulVec, dotProduct]
  have cover : IsPeriodLatticeCommensurable F.exp.ker Ω k.factorial := by
    refine ⟨s, N, d, fun v q => ((F.kernel _).1 q).elim fun m q => ⟨X *ᵥ m, Eq.symm
      (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) (q.trans (cast m)))⟩, ?_⟩
    rintro _ ⟨v, rfl⟩
    refine (F.kernel _).2 ⟨(E' * (Xᵀ * -J _ ℤ)) *ᵥ v, ?_⟩
    rw [cast, mulVec_mulVec v, mul_eq_smul_one_of_reverse_mul k₀ i, smul_mulVec, one_mulVec, ← mulVec_smul]
    exact congrArg _ (map_nsmul ((periodMatrix Ω).mulVecLin.toAddMonoidHom.comp
      ((Int.castAddHom ℂ).compLeft _)) _ v).symm
  have small := low K A _ _ _ _ hb hg hK good F.uniformization2 Ω cover
  obtain ⟨L, _, z, rfl, deg⟩ := cover.exists_numberField_of_algebraic_data k₀ (M₀ (AbelianVarietyGalois.dim A)) (hMDvd _) hb hg good F.uniformization2
  replace deg := y _ ▸ le_add_right (le_add_right deg)
  obtain ⟨Ω, mem, T, U, t, u⟩ := m _ L z ((le_add_left deg).trans (Nat.lt_pow_self (by decide)).le)
    (mul_height_le_three_pow_of_log_height ((q _ _ 1 _ _ L z _ (y _ ▸ le_add_left le_rfl) one_ne_zero (M₀ _) deg z.siegelProof
      (small.mono (y _ ▸ le_add_right le_add_self)) (period_comparison_refl _)).trans (Nat.cast_le.2 le_self_add)))
  simp only [hg, ite_true]
  exact m' _ (F.complex, E) _ (Finset.mem_product.2 ⟨mem, Finset.mem_univ _⟩)
    (encode_of_symplectic_period_change d (hX ▸ F.periodLattice4) f i t u)

open AbelianVarietyGalois
open private conjReductionHom conjugated_residue_eq_one UniformizationData.law_mod_eq_one_of_good_reduction IntertwinesComplex.mul IntertwinesComplex.symm8 eq_of_conjugacy_and_mod_intertwining
  intertwine_of_conjugated_residue_eq from P.Periods.T.TorsionRepresentationsAndFiniteness

theorem GeneratedByShort.bound_of_le2 (s : GeneratedByShort β n S) : ∀ g ≤ β, GoodReductionFinitenessBound g (min β n) n (combinedEncodingCountBound β n S) := by
  classical
  unfold combinedEncodingCountBound
  intro g hg K _ A hd hD hA good
  obtain ⟨hdLe, hd⟩ := le_min_iff.1 hd
  obtain ⟨⟨χ, hχ⟩, f⟩ := exists_period_data_and_finite_fixers K
  let e : AlgNumbers →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := AlgNumbers) (M := ℂ)).toRingHom
  have F : ∀ i, UniformizationData (A i) e g := fun i => hA i ▸ (f (A i) e).1.some
  obtain ⟨R, hS, p⟩ := s.exists_bounded_polarized_reps (dimensionAdjustedFactorialBound β S)
  have hn : n + 3 ≤ 3 ^ (2 * β * (2 * β)) + n + 3 := Nat.add_le_add_right (Nat.le_add_left _ _) _
  obtain ⟨U, hU, t⟩ := computable_galois_rep_count_bound (3 ^ (2 * β * (2 * β)) + n + 3) K (Matrix (symplecticIndex g) (symplecticIndex g) (ZMod (3 : ℕ+)))
    ⟨hd.trans (le_of_add_le_left hn), hD.trans (le_of_add_le_left hn)⟩ (by
      have : Fintype.card (Matrix (symplecticIndex g) (symplecticIndex g) (ZMod (3 : ℕ+))) = 3 ^ ((g + g) * (g + g)) := by
        rw [← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_zmod]
        simp
      rw [this, add_assoc]
      exact (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul (by omega) (by omega))).trans (Nat.le_add_right _ _))
  choose E hE hinv using fun i => s.exists_polarization2 K (A i) e g (F i) hdLe hg ⟨hd, hD⟩ (good i) χ hχ
  choose x hx a ha hIntertwines hCancels using fun i => p K (A i) e g (F i) hdLe hg ⟨hd, hD⟩ (good i) (E i) (hE i)
  choose b hb using fun i => (ha i).exists_right_inv
  have hmem : ∀ i, conjReductionHom (F i).law 3 (hb i) ∈ U := fun i => t _
    (((f (A i) e).2 g (F i) 3).imp fun Z hZ s hs => conjugated_residue_eq_one (hb i) (hZ s hs))
    fun w E s hp hs => conjugated_residue_eq_one (hb i) (UniformizationData.law_mod_eq_one_of_good_reduction (F i) E
      (good i w E ((le_of_add_le_left hn).trans_lt hp)) (N := 3) ((le_of_add_le_right hn).trans_lt hp) hs)
  obtain ⟨i, -, i', -, hNe, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.univ) (t := R g ×ˢ U)
    (f := fun i => (x i, conjReductionHom (F i).law 3 (hb i)))
    (by rw [Finset.card_product, Finset.card_fin]; exact Nat.lt_succ_of_le (Nat.mul_le_mul (hS g) hU))
    fun i _ => Finset.mem_coe.2 (Finset.mem_product.2 ⟨hx i, hmem i⟩)
  obtain ⟨hxx, hEqSnd⟩ := Prod.mk.inj heq
  have lin : IntertwinesComplex (F i).complex (F i').complex (b i' * a i) :=
    IntertwinesComplex.mul (IntertwinesComplex.symm8 (hIntertwines i') (hb i')) (hxx ▸ hIntertwines i)
  have inv : b i * a i' * (b i' * a i) = 1 := by
    rw [mul_assoc, ← mul_assoc (a i'), hb i', one_mul, mul_eq_one_comm.1 (hb i)]
  have keep : (b i' * a i)ᵀ * E i' * (b i' * a i) = E i := by
    calc _ = (a i)ᵀ * ((a i' * b i')ᵀ * (x i').2 * (a i' * b i')) * a i := by
          simp only [← hCancels i', transpose_mul, mul_assoc]
      _ = E i := by rw [hb i', transpose_one, one_mul, mul_one, ← hxx, hCancels i]
  obtain ⟨conj, iso⟩ := galois_descent_of_period_matrices K (A i) (A i') e g (F i) (F i') _ lin
  obtain ⟨u, φ, hφ, -⟩ := iso (IsUnit.of_mul_eq_one_right _ inv) fun s => by
    obtain ⟨f', hConj, cf'⟩ := conj s
    rwa [eq_of_conjugacy_and_mod_intertwining (hE i) (Nat.factorial_ne_zero _) inv lin hConj keep ((Group.isUnit s).map (F i).law)
      (hinv i s) (hinv i' s) cf' (N := 3) le_rfl (intertwine_of_conjugated_residue_eq (hb i) (hb i') hEqSnd s)] at cf'
  exact ⟨i, i', hNe, u, φ, hφ⟩

end PeriodLatticeRealization.Witnesses
