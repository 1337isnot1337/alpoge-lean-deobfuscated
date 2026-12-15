/- Reading edition
Constructs a family of (d + 1)n global generators realizing prescribed local integral
spans that agree with a fixed independent family outside finitely many primes.
-/

module
public import P.Arithmetic.S.SmallHeightLatticeGenerators
public import P.Arithmetic.L.LocalIntegralSpanAndBasisBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open NumberField IsDedekindDomain Module

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {l : HeightOneSpectrum (𝓞 F)}
  {α : Type} [Fintype α]

theorem mem_local_integral_span (u : α → K) (a : α) : u a ∈ localIntegralSpan (F := F) l u := by
  classical
  refine ⟨Pi.single a 1, fun b => ?_, ?_⟩
  · rcases eq_or_ne b a with rfl | h
    · simp
    · simp [h]
  · simp [Pi.single_apply]

theorem smul_mem_local_integral_span {u : α → K} {c : F} (hc : l.valuation F c ≤ 1) {h : K} (hh : h ∈ localIntegralSpan l u) :
    c • h ∈ localIntegralSpan l u := by
  obtain ⟨d, hd, rfl⟩ := hh
  refine ⟨fun a => c * d a, fun a => ?_, ?_⟩
  · rw [map_mul]
    exact mul_le_one' hc (hd a)
  · simp [Finset.smul_sum, mul_smul]

theorem local_integral_span_le {u : α → K} {A : Submodule (𝓞 F) K} (hu : ∀ a, u a ∈ A)
    (hA : ∀ c : F, l.valuation F c ≤ 1 → ∀ h ∈ A, c • h ∈ A) : localIntegralSpan l u ≤ A := by
  rintro _ ⟨c, hc, rfl⟩
  exact Submodule.sum_mem _ fun a _ => hA _ (hc a) _ (hu a)

omit [NumberField F] in
private lemma integer_smul_eq_field_smul (a : 𝓞 F) (x : K) : a • x = algebraMap (𝓞 F) F a • x :=
  (algebraMap_smul F a x).symm

theorem local_integral_span_eq_of_clearing {e : α → K} {Λ A : Submodule (𝓞 F) K}
    (he : Submodule.span (𝓞 F) (Set.range e) = Λ) (hle : Λ ≤ A)
    (hA : ∀ c : F, l.valuation F c ≤ 1 → ∀ h ∈ A, c • h ∈ A)
    (hloc : ∀ s ∈ A, ∃ a : 𝓞 F, a ∉ l.asIdeal ∧ a • s ∈ Λ) : localIntegralSpan l e = A := by
  refine le_antisymm (local_integral_span_le (fun a => hle (he ▸ Submodule.subset_span ⟨a, rfl⟩)) hA) fun s hs => ?_
  obtain ⟨a, ha, hMemSpan⟩ := hloc s hs
  rw [← he, Submodule.mem_span_range_iff_exists_fun] at hMemSpan
  obtain ⟨c, hc⟩ := hMemSpan
  simp only [integer_smul_eq_field_smul] at hc
  have hva : l.valuation F (algebraMap (𝓞 F) F a) = 1 := l.valuation_eq_one_iff_notMem.2 ha
  have ha0 : algebraMap (𝓞 F) F a ≠ 0 := fun h => by simp [h] at hva
  refine ⟨fun i => algebraMap (𝓞 F) F (c i) / algebraMap (𝓞 F) F a, fun i => ?_, ?_⟩
  · rw [map_div₀, hva, div_one]
    exact l.valuation_le_one _
  · calc s = (algebraMap (𝓞 F) F a)⁻¹ • (algebraMap (𝓞 F) F a • s) := by
          rw [smul_smul, inv_mul_cancel₀ ha0, one_smul]
      _ = _ := by rw [← hc, Finset.smul_sum]; simp only [smul_smul, div_eq_inv_mul]

private lemma exists_common_nat_denominator {ι : Type} [Fintype ι] (x : ι → F) :
    ∃ N : ℕ, 0 < N ∧ ∀ i, ∃ z : 𝓞 F, algebraMap (𝓞 F) F z = N * x i := by
  obtain ⟨⟨b, hb⟩, hbx⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 F)) Finset.univ x
  have hbNe : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {b}))
  refine ⟨Ideal.absNorm (Ideal.span {b}), Nat.pos_of_ne_zero ?_, fun i => ?_⟩
  · rwa [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
  · obtain ⟨z, hz⟩ := hbx i (Finset.mem_univ _)
    refine ⟨q * z, ?_⟩
    rw [← map_natCast (algebraMap (𝓞 F) F), ← hq, map_mul, map_mul, hz, Algebra.smul_def, mul_assoc]

private lemma exists_away_prime_valuation_bound (l : HeightOneSpectrum (𝓞 F)) {g : 𝓞 F} (hg : g ≠ 0) :
    ∃ a : 𝓞 F, a ∉ l.asIdeal ∧ ∀ w ≠ l, w.intValuation a ≤ w.intValuation g := by
  classical
  have hfin := Ideal.finite_factors (I := Ideal.span {g}) (by simpa using hg)
  let k : HeightOneSpectrum (𝓞 F) → ℕ := fun w =>
    if w = l then 1 else (Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {g})).factors
  obtain ⟨a, ha⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := insert l hfin.toFinset)
    (fun w => w.asIdeal) k (fun w _ => w.prime) (fun w _ v _ h h' => h (HeightOneSpectrum.ext h'))
    (fun w => if (w : HeightOneSpectrum (𝓞 F)) = l then 1 else 0)
  refine ⟨a, fun haSpec16 => ?_, fun w hw => ?_⟩
  · have h1 := ha l (Finset.mem_insert_self _ _)
    simp only [↓reduceIte, k, pow_one] at h1
    exact l.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using l.asIdeal.sub_mem haSpec16 h1))
  · by_cases hws : w ∈ insert l hfin.toFinset
    · have h1 := ha w hws
      simp only [hw, ↓reduceIte, k, sub_zero] at h1
      rw [w.intValuation_if_neg hg]
      exact (w.intValuation_le_pow_iff_mem _ _).2 h1
    · have hgNotMem : g ∉ w.asIdeal := fun h => hws (Finset.mem_insert_of_mem
        (hfin.mem_toFinset.2 (Ideal.dvd_span_singleton.2 h)))
      rw [HeightOneSpectrum.intValuation_eq_one_iff.2 hgNotMem]
      exact w.intValuation_le_one a

theorem exists_global_local_span_generators {d n : ℕ} (hd : finrank ℚ F = d) (b : Fin n → K) (hb : LinearIndependent F b)
    (u : HeightOneSpectrum (𝓞 F) → Fin n → K)
    (hu : ∀ l, Submodule.span F (Set.range (u l)) = Submodule.span F (Set.range b))
    (T : Finset (HeightOneSpectrum (𝓞 F))) (hT : ∀ l ∉ T, localIntegralSpan l (u l) = localIntegralSpan l b) :
    ∃ e : Fin ((d + 1) * n) → K, Submodule.span F (Set.range e) = Submodule.span F (Set.range b) ∧
      ∀ l, localIntegralSpan l e = localIntegralSpan l (u l) := by
  classical
  obtain ⟨C, -, hC⟩ := exists_small_height_lattice_generators d
  obtain ⟨p, hp0, hp⟩ := Ring.not_isField_iff_exists_prime.1 (RingOfIntegers.not_isField F)
  let l₀ : HeightOneSpectrum (𝓞 F) := ⟨p, hp, hp0⟩
  have huMemSpan : ∀ l i, u l i ∈ Submodule.span F (Set.range b) := fun l i =>
    hu l ▸ Submodule.subset_span ⟨i, rfl⟩
  have hbu : ∀ l a, b a ∈ Submodule.span F (Set.range (u l)) := fun l a =>
    (hu l).symm ▸ Submodule.subset_span ⟨a, rfl⟩
  choose P hP using fun l i => (Submodule.mem_span_range_iff_exists_fun F).1 (huMemSpan l i)
  choose Q hQ using fun l a => (Submodule.mem_span_range_iff_exists_fun F).1 (hbu l a)
  obtain ⟨N, hN, hClearDenominators5⟩ := exists_common_nat_denominator (F := F) fun p : T × Fin n × Fin n × Bool =>
    if p.2.2.2 then P p.1 p.2.1 p.2.2.1 else Q p.1 p.2.1 p.2.2.1
  have hValPLe : ∀ l ∈ T, ∀ i a, l.valuation F (N * P l i a) ≤ 1 := fun l hl i a => by
    obtain ⟨z, hz⟩ := hClearDenominators5 (⟨l, hl⟩, i, a, true)
    rw [← show algebraMap (𝓞 F) F z = N * P l i a by simpa using hz]
    exact l.valuation_le_one z
  have hValQLe : ∀ l ∈ T, ∀ a i, l.valuation F (N * Q l a i) ≤ 1 := fun l hl a i => by
    obtain ⟨z, hz⟩ := hClearDenominators5 (⟨l, hl⟩, a, i, false)
    rw [← show algebraMap (𝓞 F) F z = N * Q l a i by simpa using hz]
    exact l.valuation_le_one z
  have hValNLe : ∀ l : HeightOneSpectrum (𝓞 F), l.valuation F (N : F) ≤ 1 := fun l => by
    simpa using l.valuation_le_one (K := F) (N : 𝓞 F)
  have hN' : (N : F) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  let Λ : Submodule (𝓞 F) K := ⨅ l, localIntegralSpan l (u l)
  have hf1 : ∀ l a, (N : F) • b a ∈ localIntegralSpan l (u l) := by
    intro l a
    by_cases hl : l ∈ T
    · rw [← hQ l a, Finset.smul_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [smul_smul]
      exact smul_mem_local_integral_span (hValQLe l hl a i) (mem_local_integral_span _ _)
    · rw [hT l hl]
      exact smul_mem_local_integral_span (hValNLe l) (mem_local_integral_span _ _)
  have hfu : ∀ l (x : Fin n → F), (∀ a, l.valuation F (x a) ≤ 1) →
      ∑ a, x a • ((N : F) • b a) ∈ localIntegralSpan l (u l) := fun l x hx =>
    Submodule.sum_mem _ fun a _ => smul_mem_local_integral_span (hx a) (hf1 l a)
  have huniq : ∀ x y : Fin n → F, ∑ a, x a • b a = ∑ a, y a • b a → x = y := fun x y h => funext fun a =>
    sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hb (x - y) (by simp [sub_smul, Finset.sum_sub_distrib, h]) a)
  have hSpanRep : ∀ l s, s ∈ localIntegralSpan l (u l) → ∃ x : Fin n → F, s = ∑ a, x a • b a := by
    rintro l _ ⟨c, -, rfl⟩
    refine ((Submodule.mem_span_range_iff_exists_fun F).1 ?_).imp fun x hx => hx.symm
    rw [← hu l]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hCombMem : ∀ l (x : Fin n → F), ∑ a, x a • b a ∈ localIntegralSpan l (u l) →
      ∀ a, l.valuation F (N * x a) ≤ 1 := by
    intro l x hx a
    by_cases hl : l ∈ T
    · obtain ⟨y, hy, hxy⟩ := hx
      have hx' : x = fun a => ∑ i, y i * P l i a := huniq _ _ (by
        rw [hxy]
        simp only [← hP l, Finset.smul_sum, smul_smul, Finset.sum_smul]
        exact Finset.sum_comm)
      rw [hx', Finset.mul_sum]
      exact Valuation.map_sum_le _ fun i _ => by
        rw [mul_left_comm, map_mul]
        exact mul_le_one' (hy i) (hValPLe l hl i a)
    · rw [hT l hl] at hx
      obtain ⟨y, hy, hxy⟩ := hx
      rw [huniq _ _ hxy, map_mul]
      exact mul_le_one' (hValNLe l) (hy a)
  have hScaledRep : ∀ s ∈ Λ, ∃ c : Fin n → 𝓞 F, ((N ^ 2 : ℕ) : F) • s = ∑ a, (c a : F) • ((N : F) • b a) := by
    intro s hs
    have hs' : ∀ l, s ∈ localIntegralSpan l (u l) := fun l => Submodule.mem_iInf _ |>.1 hs l
    obtain ⟨x, rfl⟩ := hSpanRep l₀ s (hs' l₀)
    choose c hc using fun a => HeightOneSpectrum.mem_integers_of_valuation_le_one F ((N : F) * x a)
      fun l => hCombMem l x (hs' l) a
    refine ⟨c, ?_⟩
    simp only [Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (c a : F) = N * x a from hc a]
    push_cast
    ring_nf
  have hloc : ∀ l, ∀ s ∈ localIntegralSpan l (u l), ∃ a : 𝓞 F, a ∉ l.asIdeal ∧ a • s ∈ Λ := by
    intro l s hs
    obtain ⟨x, rfl⟩ := hSpanRep l s hs
    obtain ⟨⟨m, hm⟩, hIntMul⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 F)) Finset.univ x
    have hm0 : m ≠ 0 := nonZeroDivisors.ne_zero hm
    have hNNe : (N : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    obtain ⟨a, haSpec16, haw⟩ := exists_away_prime_valuation_bound l (mul_ne_zero hNNe hm0)
    refine ⟨a, haSpec16, Submodule.mem_iInf _ |>.2 fun w => ?_⟩
    by_cases hw : w = l
    · subst hw
      exact Submodule.smul_mem _ _ hs
    · have hmNe : algebraMap (𝓞 F) F m ≠ 0 := by simpa using hm0
      rw [integer_smul_eq_field_smul, Finset.smul_sum]
      have key : ∀ j, algebraMap (𝓞 F) F a • (x j • b j) =
          (algebraMap (𝓞 F) F a * x j / N) • ((N : F) • b j) := fun j => by
        rw [smul_smul, smul_smul]
        congr 1
        field_simp
      simp only [key]
      refine hfu w _ fun j => ?_
      obtain ⟨z, hz⟩ := hIntMul j (Finset.mem_univ _)
      have h1 : algebraMap (𝓞 F) F a * x j / N =
          algebraMap (𝓞 F) F a / algebraMap (𝓞 F) F (N * m) * algebraMap (𝓞 F) F z := by
        rw [hz, Algebra.smul_def, map_mul, map_natCast]
        field_simp
      rw [h1, map_mul, map_div₀, w.valuation_of_algebraMap, w.valuation_of_algebraMap,
        w.valuation_of_algebraMap]
      refine mul_le_one' ?_ (w.intValuation_le_one z)
      exact div_le_one_of_le₀ (haw w hw) zero_le
  have hli : LinearIndependent F fun a => (N : F) • b a := by
    exact hb.units_smul fun _ => Units.mk0 (N : F) hN'
  have hSpanSmul : Submodule.span F (Set.range fun a => (N : F) • b a) = Submodule.span F (Set.range b) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;> rintro _ ⟨a, rfl⟩
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    · have h1 : b a = (N : F)⁻¹ • ((N : F) • b a) := by rw [smul_smul, inv_mul_cancel₀ hN', one_smul]
      rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  obtain ⟨P', -, hInfLe8, hPProp⟩ := hC F K hd n (fun a => (N : F) • b a) Λ (N ^ 2) hli
    (fun a => Submodule.mem_iInf _ |>.2 fun l => hf1 l a) (by positivity) hScaledRep
  exact ⟨_, hPProp.trans hSpanSmul, fun l => local_integral_span_eq_of_clearing hInfLe8 (iInf_le _ l)
    (fun c hc h hh => smul_mem_local_integral_span hc hh) (hloc l)⟩

end ArithmeticCore.FrobeniusProjectiveFiltration
