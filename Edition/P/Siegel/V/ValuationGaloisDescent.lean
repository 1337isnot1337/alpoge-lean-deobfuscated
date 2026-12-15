/- Reading edition
Relates valuations under field maps and Galois extensions, computes valuation scaling
through inertia groups, and shows countable algebraic subfields allow compatible complex
automorphisms that conjugate valuation subrings over a base field.
-/

import P.Siegel.V.ValuationBoundsForThetaSchemes

set_option autoImplicit false

noncomputable section
namespace Siegel2.ValuationGaloisDescent
open NumberField IsDedekindDomain WithZero
open scoped Pointwise

lemma valuation_comap_lt_one_iff {K L : Type} [Field K] [Field L] (O : ValuationSubring L) (f : K →+* L) (a : K) :
    (O.comap f).valuation a < 1 ↔ O.valuation (f a) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_comap,
    map_inv₀, map_eq_zero]
lemma comap_valuation_isEquiv {K L : Type} [Field K] [Field L] (O : ValuationSubring L) (f : K →+* L) :
    (O.comap f).valuation.IsEquiv (O.valuation.comap f) :=
  Valuation.isEquiv_iff_val_lt_one.2 fun {a} => valuation_comap_lt_one_iff O f a
lemma comap_valuation_le_iff14 {K L : Type} [Field K] [Field L] (O : ValuationSubring L) (f : K →+* L) (a b : K) :
    (O.comap f).valuation a ≤ (O.comap f).valuation b ↔ O.valuation (f a) ≤ O.valuation (f b) := comap_valuation_isEquiv O f a b
lemma comap_valuation_eq_iff2 {K L : Type} [Field K] [Field L] (O : ValuationSubring L) (f : K →+* L) (a b : K) :
    (O.comap f).valuation a = (O.comap f).valuation b ↔ O.valuation (f a) = O.valuation (f b) := by
  rw [le_antisymm_iff, le_antisymm_iff, comap_valuation_le_iff14, comap_valuation_le_iff14]
lemma integers_mem_valuationSubring {L : Type} [Field L] (O : ValuationSubring L) {a : L} (h : IsIntegral ℤ a) : a ∈ O := by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O) (h.tower_top (A := O))
  exact y.2

section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

lemma valuation_algebraMap_pow_inertia [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (u : HeightOneSpectrum (𝓞 L))
    [u.asIdeal.LiesOver v.asIdeal] (x : K) :
    u.valuation L (algebraMap K L x) = v.valuation K x ^ Nat.card (u.asIdeal.inertia (L ≃ₐ[K] L)) := by
  have := v.isPrime
  have := u.isPrime
  rw [Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[K] L) v.asIdeal u.asIdeal,
    Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal u.asIdeal (L ≃ₐ[K] L),
    ← HeightOneSpectrum.valuation_liesOver (K := K) (L := L) v u x,
    Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal u.asIdeal v.ne_bot]
lemma transcendence_degree_adjoin [IsGalois K L] (u : HeightOneSpectrum (𝓞 L)) (H : Subgroup (L ≃ₐ[K] L))
    (hH : H ≤ u.asIdeal.inertia (L ≃ₐ[K] L)) (m : L) (hm : ∀ h ∈ H, h • m = m) (h0 : m ≠ 0) :
    ∃ n : ℤ, u.valuation L m = exp ((Nat.card H : ℤ) * n) := by
  let M := IntermediateField.fixedField H
  let v : HeightOneSpectrum (𝓞 M) := u.under (𝓞 M)
  have : u.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have hmem : m ∈ M := fun h => hm h.1 h.2
  have h1 := valuation_algebraMap_pow_inertia (K := M) v u ⟨m, hmem⟩
  have htop : u.asIdeal.inertia (L ≃ₐ[M] L) = ⊤ := by
    rw [eq_top_iff]
    intro s _ x
    have hs : (s.restrictScalars K) ∈ H := by
      rw [← IntermediateField.fixingSubgroup_fixedField H]
      intro y; exact s.commutes y
    exact hH hs x
  rw [htop, Subgroup.card_top, IsGalois.card_aut_eq_finrank,
    IntermediateField.finrank_fixedField_eq_card] at h1
  have h2 : v.valuation M ⟨m, hmem⟩ ≠ 0 := by simpa [Subtype.ext_iff] using h0
  refine ⟨log (v.valuation M ⟨m, hmem⟩), ?_⟩
  rw [← nsmul_eq_mul, exp_nsmul, exp_log h2]
  exact h1

lemma exists_heightOneSpectrum_valuation_isEquiv (O : ValuationSubring L) {p : ℕ} (p0 : p ≠ 0) (hp : O.valuation (p : L) < 1) :
    ∃ u : HeightOneSpectrum (𝓞 L), O.valuation.IsEquiv (u.valuation L) := by
  let f : 𝓞 L →+* O := (algebraMap (𝓞 L) L).codRestrict O fun x => integers_mem_valuationSubring O x.isIntegral_coe
  have hm : ∀ x : 𝓞 L, x ∈ (IsLocalRing.maximalIdeal O).comap f ↔ O.valuation (algebraMap _ L x) < 1 := fun x =>
    O.valuation_lt_one_iff (f x)
  let u : HeightOneSpectrum (𝓞 L) := ⟨(IsLocalRing.maximalIdeal O).comap f, inferInstance, fun e => by
    have := (hm p).2 (by simpa using hp)
    rw [e, Ideal.mem_bot] at this
    exact p0 (by exact_mod_cast this)⟩
  have le : ∀ x : 𝓞 L, O.valuation (algebraMap _ L x) ≤ 1 := fun x => O.valuation_le_one (f x)
  have fr : ∀ a : L, u.valuation L a ≤ 1 → ∃ n : 𝓞 L, O.valuation a = O.valuation (algebraMap _ L n) ∧
      u.valuation L a = u.valuation L (algebraMap _ L n) := fun a ha => by
    obtain ⟨n, d, e⟩ := u.exists_primeCompl_mul_eq_of_integer a ha
    have d1 : O.valuation (algebraMap _ L d.1) = 1 := le_antisymm (le _) (not_lt.1 fun h => d.2 ((hm _).2 h))
    have d2 : u.valuation L (algebraMap _ L d.1) = 1 := (u.valuation_eq_one_iff_notMem (K := L)).2 d.2
    exact ⟨n, by rw [← e, map_mul, d1, mul_one], by rw [← e, map_mul, d2, mul_one]⟩
  refine ⟨u, Valuation.isEquiv_iff_val_le_one.2 fun {a} => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra! c
    have a0 : a ≠ 0 := by rintro rfl; simp at c
    have c' : u.valuation L a⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ c
    obtain ⟨n, h1, h2⟩ := fr _ c'.le
    rw [h2] at c'
    have := (hm n).1 ((u.valuation_lt_one_iff_mem n).1 c')
    rw [← h1, map_inv₀, inv_lt_one₀ (by simpa [zero_lt_iff] using a0)] at this
    exact this.not_ge h
  · obtain ⟨n, h1, -⟩ := fr _ h
    exact h1 ▸ le n

lemma exists_numerator_denominator_unit (ρ : L ≃ₐ[K] L) (u u' : HeightOneSpectrum (𝓞 L)) (h : ∀ x : 𝓞 L, ρ • x ∈ u'.asIdeal → x ∈ u.asIdeal)
    (a : L) (ha : u.valuation L a ≤ 1) : ∃ n d : 𝓞 L, a * algebraMap _ L d = algebraMap _ L n ∧
      u.valuation L (algebraMap _ L d) = 1 ∧ u'.valuation L (algebraMap _ L (ρ • d)) = 1 ∧
      ρ a * algebraMap _ L (ρ • d) = algebraMap _ L (ρ • n) := by
  obtain ⟨n, d, e⟩ := u.exists_primeCompl_mul_eq_of_integer a ha
  refine ⟨n, d.1, e, (u.valuation_eq_one_iff_notMem (K := L)).2 d.2,
    (u'.valuation_eq_one_iff_notMem (K := L)).2 fun c => d.2 (h _ c), ?_⟩
  have := congrArg ρ e
  rw [map_mul] at this
  exact this

lemma exists_base_of_inertia_fixed [IsGalois K L] (O : ValuationSubring L) {p : ℕ} (p0 : p ≠ 0) (hp : O.valuation (p : L) < 1) (a : L)
    (h : ∀ σ : L ≃ₐ[K] L, (∀ b ∈ O, O.valuation (σ b - b) < 1) → σ a = a) :
    ∃ b : K, O.valuation (algebraMap K L b) = O.valuation a := by
  by_cases a0 : a = 0
  · exact ⟨0, by simp [a0]⟩
  obtain ⟨u, E⟩ := exists_heightOneSpectrum_valuation_isEquiv O p0 hp
  obtain ⟨n, hn⟩ := transcendence_degree_adjoin (K := K) u _ le_rfl a (fun σ hσ => h σ fun b hb => by
    rw [Ideal.mem_inertia] at hσ
    obtain ⟨n, d, e, d1, d2, e'⟩ := exists_numerator_denominator_unit σ u u (fun x c => by simpa using sub_mem c (hσ x)) b
      (E.le_one_iff_le_one.1 ((O.valuation_le_one_iff b).2 hb))
    rw [E.lt_one_iff_lt_one]
    have : (σ b - b) * algebraMap _ L d * algebraMap _ L (σ • d) =
        algebraMap (𝓞 L) L ((σ • n - n) * d - n * (σ • d - d)) := by
      simp only [map_sub, map_mul]
      linear_combination algebraMap _ L d * e' - algebraMap _ L (σ • d) * e
    have t := congrArg (u.valuation L) this
    rw [map_mul, map_mul, d1, d2, mul_one, mul_one] at t
    rw [t]
    exact (u.valuation_lt_one_iff_mem _).2
      (sub_mem (Ideal.mul_mem_right _ _ (hσ n)) (Ideal.mul_mem_left _ _ (hσ d)))) a0
  let v : HeightOneSpectrum (𝓞 K) := u.under (𝓞 K)
  have : u.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  obtain ⟨b, hb⟩ := v.valuation_surjective K (exp n)
  refine ⟨b, E.eq_iff.2 ?_⟩
  rw [valuation_algebraMap_pow_inertia v u b, hb, hn, ← nsmul_eq_mul, exp_nsmul]

lemma exists_conj_valuation [IsGalois K L] (O O' : ValuationSubring L) {p : ℕ} (p0 : p ≠ 0) (hp : O.valuation (p : L) < 1)
    (h : O.comap (algebraMap K L) = O'.comap (algebraMap K L)) : ∃ ρ : L ≃ₐ[K] L, ∀ a, a ∈ O ↔ ρ a ∈ O' := by
  have hl : ∀ x : K, O.valuation (algebraMap K L x) < 1 ↔ O'.valuation (algebraMap K L x) < 1 := fun x => by
    rw [← valuation_comap_lt_one_iff, ← valuation_comap_lt_one_iff, h]
  obtain ⟨u, E⟩ := exists_heightOneSpectrum_valuation_isEquiv O p0 hp
  obtain ⟨u', E'⟩ := exists_heightOneSpectrum_valuation_isEquiv O' p0 (by simpa using (hl p).1 (by simpa using hp))
  have := u.isPrime
  have := u'.isPrime
  have : u.asIdeal.LiesOver (u.asIdeal.under (𝓞 K)) := ⟨rfl⟩
  have : u'.asIdeal.LiesOver (u.asIdeal.under (𝓞 K)) := ⟨by
    ext x
    rw [Ideal.under, Ideal.under, Ideal.mem_comap, Ideal.mem_comap, ← u.valuation_lt_one_iff_mem (K := L),
      ← u'.valuation_lt_one_iff_mem (K := L), ← E.lt_one_iff_lt_one, ← E'.lt_one_iff_lt_one]
    exact hl x⟩
  obtain ⟨ρ, hρ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (u.asIdeal.under (𝓞 K)) u.asIdeal u'.asIdeal (L ≃ₐ[K] L)
  have m : ∀ x : 𝓞 L, ρ • x ∈ u'.asIdeal ↔ x ∈ u.asIdeal := fun x => by
    rw [← hρ, Ideal.smul_mem_pointwise_smul_iff]
  refine ⟨ρ, fun a => ?_⟩
  rw [← O.valuation_le_one_iff, ← O'.valuation_le_one_iff, E.le_one_iff_le_one, E'.le_one_iff_le_one]
  have k : ∀ (ρ : L ≃ₐ[K] L) (u u' : HeightOneSpectrum (𝓞 L)), (∀ x : 𝓞 L, ρ • x ∈ u'.asIdeal → x ∈ u.asIdeal) →
      ∀ a, u.valuation L a ≤ 1 → u'.valuation L (ρ a) ≤ 1 := fun ρ u u' h a ha => by
    obtain ⟨n, d, -, -, d2, e'⟩ := exists_numerator_denominator_unit ρ u u' h a ha
    have t := congrArg (u'.valuation L) e'
    rw [map_mul, d2, mul_one] at t
    exact t ▸ u'.valuation_le_one _
  refine ⟨k ρ u u' (fun x => (m x).1) a, fun ha => ?_⟩
  simpa using k ρ⁻¹ u' u (fun x c => by simpa using (m _).2 c) _ ha
end

def isAutomorphismMatrix : Prop := ∀ L : Subfield ℂ, Countable L → ∀ ι : L →+* ℂ, ∃ σ : ℂ ≃+* ℂ, ∀ y : L, σ y = ι y

lemma countable_of_algebraic2 (L : Subfield ℂ) (h : ∀ a ∈ L, IsAlgebraic ℚ a) : Countable L :=
  ((Algebraic.countable ℚ ℂ).mono h).to_subtype
lemma isAlgebraic_ringHom_apply (σ : ℂ →+* ℂ) {a : ℂ} (h : IsAlgebraic ℚ a) : IsAlgebraic ℚ (σ a) := h.algHom σ.toRatAlgHom

open Filter Classical in
lemma exists_compatible_aut_limit (A : isAutomorphismMatrix) (σ : Finset ℂ → ℂ ≃+* ℂ) : ∃ ρ : ℂ ≃+* ℂ, ∀ t : Finset ℂ, ∃ s, t ⊆ s ∧
    ∀ b ∈ t, IsAlgebraic ℚ b → ρ b = σ s b := by
  let U : Ultrafilter (Finset ℂ) := Ultrafilter.of atTop
  let Ω := (algebraicClosure ℚ ℂ).toSubfield
  have hMemAlgClosure : ∀ b, b ∈ Ω ↔ IsAlgebraic ℚ b := fun b => mem_algebraicClosure_iff
  have : ∀ b : Ω, ∃ c, ∀ᶠ s in (U : Filter (Finset ℂ)), σ s b = c := fun b => by
    obtain ⟨f, hAtZero3, hf⟩ := (hMemAlgClosure b).1 b.2
    obtain ⟨c, -, hc⟩ := (Ultrafilter.eventually_exists_mem_iff (f := U) (f.rootSet_finite ℂ)
      (P := fun c s => σ s b = c)).1 (Eventually.of_forall fun s => ⟨σ s b, by
        rw [Polynomial.mem_rootSet_of_ne hAtZero3]
        have := Polynomial.aeval_algHom_apply (σ s).toRingHom.toRatAlgHom (b : ℂ) f
        rw [hf, map_zero] at this
        exact this, rfl⟩)
    exact ⟨c, hc⟩
  choose φ hφ using this
  let ι : Ω →+* ℂ :=
    { toFun := φ
      map_one' := by obtain ⟨s, h⟩ := (hφ 1).exists; simpa using h.symm
      map_zero' := by obtain ⟨s, h⟩ := (hφ 0).exists; simpa using h.symm
      map_mul' := fun a b => by
        obtain ⟨s, h1, h2, h3⟩ := ((hφ a).and ((hφ b).and (hφ (a * b)))).exists
        rw [← h1, ← h2, ← h3, ← map_mul]; rfl
      map_add' := fun a b => by
        obtain ⟨s, h1, h2, h3⟩ := ((hφ a).and ((hφ b).and (hφ (a + b)))).exists
        rw [← h1, ← h2, ← h3, ← map_add]; rfl }
  obtain ⟨ρ, hρ⟩ := A Ω (countable_of_algebraic2 Ω fun a => (hMemAlgClosure a).1) ι
  refine ⟨ρ, fun t => ?_⟩
  have e1 : ∀ᶠ s in (U : Filter (Finset ℂ)), t ⊆ s := Ultrafilter.of_le _ (eventually_ge_atTop t)
  have e2 : ∀ᶠ s in (U : Filter (Finset ℂ)), ∀ b ∈ t, IsAlgebraic ℚ b → ρ b = σ s b :=
    (eventually_all_finset t).2 fun b _ => by
      by_cases hb : IsAlgebraic ℚ b
      · exact (hφ ⟨b, (hMemAlgClosure b).2 hb⟩).mono fun s h _ => (hρ ⟨b, (hMemAlgClosure b).2 hb⟩).trans h.symm
      · exact Eventually.of_forall fun s h => (hb h).elim
  exact (e1.and e2).exists

section
variable (k : IntermediateField ℚ ℂ) [NumberField k]
open Classical in
lemma exists_finite_galois_containing (t : Finset ℂ) : ∃ E : IntermediateField k ℂ, FiniteDimensional k E ∧ IsGalois k E ∧
    ∀ b ∈ t, IsAlgebraic ℚ b → b ∈ E := by
  let s := t.filter (IsAlgebraic ℚ)
  have i : ∀ b ∈ s, IsIntegral k b := fun b hb => ((Finset.mem_filter.1 hb).2.tower_top k).isIntegral
  let f := ∏ b ∈ s, minpoly k b
  have hAtZero3 : f ≠ 0 := Finset.prod_ne_zero_iff.2 fun b hb => minpoly.ne_zero (i b hb)
  have := IntermediateField.adjoin_rootSet_isSplittingField (p := f) (L := ℂ) (IsAlgClosed.splits _)
  have fd := Polynomial.IsSplittingField.finiteDimensional (IntermediateField.adjoin k (f.rootSet ℂ)) f
  have := Normal.of_isSplittingField (E := IntermediateField.adjoin k (f.rootSet ℂ)) f
  refine ⟨_, fd, ⟨⟩, fun b hb h => IntermediateField.subset_adjoin _ _ ?_⟩
  rw [Polynomial.mem_rootSet_of_ne hAtZero3, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨hb, h⟩) (minpoly.aeval k b)
lemma isAlgebraic_of_mem_base {a : ℂ} (h : a ∈ k) : IsAlgebraic ℚ a :=
  (Algebra.IsAlgebraic.isAlgebraic (⟨a, h⟩ : k)).algHom k.val
lemma exists_complex_automorphism_extending (A : isAutomorphismMatrix) (E : IntermediateField k ℂ) [FiniteDimensional k E] (ι : E →+* ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ y : E, σ y = ι y :=
  A E.toSubfield (countable_of_algebraic2 _ fun a h =>
    ((Algebra.IsAlgebraic.isAlgebraic (⟨a, h⟩ : E)).algHom E.val).restrictScalars ℚ) ι

lemma exists_poly_derivation_extends (A : isAutomorphismMatrix) (O : ValuationSubring ℂ) {p : ℕ} (p0 : p ≠ 0) (hp : O.valuation (p : ℂ) < 1) {a : ℂ}
    (ha : IsAlgebraic ℚ a) (h : ∀ b ∈ k, O.valuation b ≠ O.valuation a) : ∃ σ : ℂ ≃+* ℂ, (∀ b ∈ k, σ b = b) ∧
      (∀ b, IsAlgebraic ℚ b → b ∈ O → O.valuation (σ b - b) < 1) ∧ σ a ≠ a := by
  classical
  have : ∀ s : Finset ℂ, ∃ σ : ℂ ≃+* ℂ, (∀ b ∈ k, σ b = b) ∧
      (∀ b ∈ s, IsAlgebraic ℚ b → b ∈ O → O.valuation (σ b - b) < 1) ∧ σ a ≠ a := fun s => by
    obtain ⟨E, _, _, hE⟩ := exists_finite_galois_containing k (insert a s)
    have : NumberField E := NumberField.of_module_finite k E
    have hEa := hE a (Finset.mem_insert_self _ _) ha
    by_contra! c
    obtain ⟨b, hb⟩ := exists_base_of_inertia_fixed (K := k) (O.comap (algebraMap E ℂ)) p0 (by rw [valuation_comap_lt_one_iff]; simpa using hp) ⟨a, hEa⟩
      fun σ hσ => by
        obtain ⟨ρ, hρ⟩ := exists_complex_automorphism_extending k A E ((algebraMap E ℂ).comp σ)
        refine Subtype.ext ((hρ ⟨a, hEa⟩).symm.trans (c ρ (fun b hb => ?_) fun b hb h1 h2 => ?_))
        · exact (hρ (algebraMap k E ⟨b, hb⟩)).trans (congrArg (algebraMap E ℂ) (σ.commutes ⟨b, hb⟩))
        · have hEb := hE b (Finset.mem_insert_of_mem hb) h1
          have := hσ ⟨b, hEb⟩ h2
          rw [valuation_comap_lt_one_iff, map_sub] at this
          have e : ρ b = _ := hρ ⟨b, hEb⟩
          rw [e]; exact this
    rw [comap_valuation_eq_iff2] at hb
    exact h b b.2 hb
  choose σ h1 h2 h3 using this
  obtain ⟨ρ, hρ⟩ := exists_compatible_aut_limit A σ
  refine ⟨ρ, fun b hb => ?_, fun b hb hO => ?_, ?_⟩
  · obtain ⟨s, -, hs⟩ := hρ {b}
    rw [hs b (Finset.mem_singleton_self b) (isAlgebraic_of_mem_base k hb), h1 s b hb]
  · obtain ⟨s, hs', hs⟩ := hρ {b}
    rw [hs b (Finset.mem_singleton_self b) hb]
    exact h2 s b (hs' (Finset.mem_singleton_self b)) hb hO
  · obtain ⟨s, -, hs⟩ := hρ {a}
    rw [hs a (Finset.mem_singleton_self a) ha]; exact h3 s

lemma translateWitt (A : isAutomorphismMatrix) (O O' : ValuationSubring ℂ) {p : ℕ} (p0 : p ≠ 0) (hp : O.valuation (p : ℂ) < 1)
    (h : O.comap (algebraMap k ℂ) = O'.comap (algebraMap k ℂ)) : ∃ ρ : ℂ ≃+* ℂ, (∀ b ∈ k, ρ b = b) ∧
      ∀ b, IsAlgebraic ℚ b → (b ∈ O ↔ ρ b ∈ O') := by
  have : ∀ s : Finset ℂ, ∃ σ : ℂ ≃+* ℂ, (∀ b ∈ k, σ b = b) ∧
      ∀ b ∈ s, IsAlgebraic ℚ b → (b ∈ O ↔ σ b ∈ O') := fun s => by
    obtain ⟨E, _, _, hE⟩ := exists_finite_galois_containing k s
    have : NumberField E := NumberField.of_module_finite k E
    obtain ⟨σ, hσ⟩ := exists_conj_valuation (K := k) (O.comap (algebraMap E ℂ)) (O'.comap (algebraMap E ℂ)) p0
      (by rw [valuation_comap_lt_one_iff]; simpa using hp) (by rw [ValuationSubring.comap_comap, ValuationSubring.comap_comap]; exact h)
    obtain ⟨ρ, hρ⟩ := exists_complex_automorphism_extending k A E ((algebraMap E ℂ).comp σ)
    refine ⟨ρ, fun b hb => ?_, fun b hb h1 => ?_⟩
    · exact (hρ (algebraMap k E ⟨b, hb⟩)).trans (congrArg (algebraMap E ℂ) (σ.commutes ⟨b, hb⟩))
    · have e : ρ b = _ := hρ ⟨b, hE b hb h1⟩
      rw [e]; exact hσ ⟨b, hE b hb h1⟩
  choose σ h1 h2 using this
  obtain ⟨ρ, hρ⟩ := exists_compatible_aut_limit A σ
  refine ⟨ρ, fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨s, -, hs⟩ := hρ {b}
    rw [hs b (Finset.mem_singleton_self b) (isAlgebraic_of_mem_base k hb), h1 s b hb]
  · obtain ⟨s, hs', hs⟩ := hρ {b}
    rw [hs b (Finset.mem_singleton_self b) hb]
    exact h2 s b (hs' (Finset.mem_singleton_self b)) hb
end

end Siegel2.ValuationGaloisDescent
