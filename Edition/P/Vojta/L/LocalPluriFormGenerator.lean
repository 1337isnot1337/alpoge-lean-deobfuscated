/- Reading edition
Shows localizations of a subalgebra at primes form subrings, and that when differentials
of a local basis span, every regular pluricanonical form is a local multiple of the basis
tensor power. The section name `importedCharts` imports no charts. In the
alternating map proof, `hNonzero` is an index disequality, not a nonvanishing
statement.
-/

module
public import P.Vojta.G.GeneralTypeDegeneracyStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem alternatingMap_matrix_det {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {n : ℕ} (f : M [⋀^Fin n]→ₗ[R] N)
    (E : Matrix (Fin n) (Fin n) R) (v : Fin n → M) :
    f (fun i => ∑ j, E i j • v j) = E.det • f v := by
  classical
  have h1 : f (fun i => ∑ j, E i j • v j) =
      ∑ r : Fin n → Fin n, (∏ i, E i (r i)) • f (fun i => v (r i)) := by
    have := f.toMultilinearMap.map_sum (fun i j => E i j • v j)
    rw [AlternatingMap.coe_multilinearMap] at this
    rw [this]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact f.toMultilinearMap.map_smul_univ (fun i => E i (r i)) (fun i => v (r i))
  have h0 : ∀ r : Fin n → Fin n, ¬ Function.Injective r → f (fun i => v (r i)) = 0 := by
    intro r hr
    simp only [Function.Injective, not_forall] at hr
    obtain ⟨i, j, hij, hNonzero⟩ := hr
    exact f.map_eq_zero_of_eq _ (by simp only [hij]) hNonzero
  have h2 : ∑ r : Fin n → Fin n, (∏ i, E i (r i)) • f (fun i => v (r i)) =
      ∑ σ : Equiv.Perm (Fin n), (∏ i, E i (σ i)) • f (fun i => v (σ i)) := by
    symm
    refine Eq.trans (Finset.sum_map Finset.univ
      ⟨fun σ : Equiv.Perm (Fin n) => (σ : Fin n → Fin n), DFunLike.coe_injective⟩
      (fun r => (∏ i, E i (r i)) • f (fun i => v (r i)))).symm ?_
    refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
    have hni : ¬ Function.Injective r := by
      intro hinj
      exact hr (Finset.mem_map.2 ⟨Equiv.ofBijective r (Finite.injective_iff_bijective.1 hinj),
        Finset.mem_univ _, rfl⟩)
    rw [h0 r hni, smul_zero]
  rw [h1, h2, ← Matrix.det_transpose, Matrix.det_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hp := f.map_perm v σ
  rw [show (fun i => v (σ i)) = v ∘ σ from rfl, hp]
  simp only [Matrix.transpose_apply]
  rw [smul_assoc, smul_comm]

section importedCharts

variable (A : Subalgebra k K)

private theorem one_not_mem_prime (p : PrimeSpectrum A) : (1 : A) ∉ p.asIdeal :=
  fun h => p.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)

private def localizationSubring (p : PrimeSpectrum A) : Subring K where
  carrier := localizationSet A p
  zero_mem' := ⟨1, one_not_mem_prime A p, by simp⟩
  one_mem' := ⟨1, one_not_mem_prime A p, by simp⟩
  mul_mem' := by
    rintro a c ⟨s, hs, ha⟩ ⟨t, ht, hc⟩
    refine ⟨s * t, fun h => (p.isPrime.mem_or_mem h).elim hs ht, ?_⟩
    have e : ((s * t : A) : K) * (a * c) = ((s : K) * a) * ((t : K) * c) := by
      push_cast; ring
    rw [e]
    exact mul_mem ha hc
  add_mem' := by
    rintro a c ⟨s, hs, ha⟩ ⟨t, ht, hc⟩
    refine ⟨s * t, fun h => (p.isPrime.mem_or_mem h).elim hs ht, ?_⟩
    have e : ((s * t : A) : K) * (a + c) =
        (t : K) * ((s : K) * a) + (s : K) * ((t : K) * c) := by
      push_cast; ring
    rw [e]
    exact add_mem (mul_mem t.2 ha) (mul_mem s.2 hc)
  neg_mem' := by
    rintro a ⟨s, hs, ha⟩
    exact ⟨s, hs, by rw [mul_neg]; exact neg_mem ha⟩

private theorem mem_localization_of_mem (p : PrimeSpectrum A) {a : K}
    (ha : a ∈ A) : a ∈ localizationSet A p :=
  ⟨1, one_not_mem_prime A p, by simpa using ha⟩

private theorem localization_antitone {p q : PrimeSpectrum A} (hpq : p ≤ q) :
    localizationSet A q ⊆ localizationSet A p :=
  fun _ ⟨s, hs, h⟩ => ⟨s, fun h' => hs ((PrimeSpectrum.asIdeal_le_asIdeal p q).2 hpq h'), h⟩

private theorem coe_ne_zero_of_not_mem {p : PrimeSpectrum A} {s : A}
    (hs : s ∉ p.asIdeal) : (s : K) ≠ 0 := by
  intro h
  apply hs
  have : s = 0 := Subtype.ext (by simpa using h)
  rw [this]
  exact zero_mem _

private theorem inv_mem_localization {p : PrimeSpectrum A} {s : A}
    (hs : s ∉ p.asIdeal) : (s : K)⁻¹ ∈ localizationSet A p :=
  ⟨s, hs, by rw [mul_inv_cancel₀ (coe_ne_zero_of_not_mem A hs)]; exact one_mem _⟩

variable {A} {n : ℕ} {q : PrimeSpectrum A} {y : Fin n → K}

private theorem differential_expansion_at_prime
    (hD : ∀ z ∈ localizationSet A q, ∃ c : Fin n → K, (∀ i, c i ∈ localizationSet A q) ∧
      KaehlerDifferential.D k K z = ∑ i, c i • KaehlerDifferential.D k K (y i))
    {p : PrimeSpectrum A} (hpq : p ≤ q) {z : K} (hz : z ∈ localizationSet A p) :
    ∃ e : Fin n → localizationSubring A p,
      KaehlerDifferential.D k K z = ∑ i, (e i : K) • KaehlerDifferential.D k K (y i) := by
  obtain ⟨s, hs, ha⟩ := hz
  obtain ⟨c, hc, hca⟩ := hD _ (mem_localization_of_mem A q ha)
  obtain ⟨c', hc', hcs⟩ := hD _ (mem_localization_of_mem A q s.2)
  have hNonzero := coe_ne_zero_of_not_mem A hs
  have hZMem : z ∈ localizationSubring A p := ⟨s, hs, ha⟩
  refine ⟨fun i => ⟨(s : K)⁻¹ * (c i - z * c' i), ?_⟩, ?_⟩
  · exact (localizationSubring A p).mul_mem (inv_mem_localization A hs)
      ((localizationSubring A p).sub_mem (localization_antitone A hpq (hc i))
        ((localizationSubring A p).mul_mem hZMem (localization_antitone A hpq (hc' i))))
  · have hl := (KaehlerDifferential.D k K).leibniz (s : K) z
    rw [hca, hcs] at hl
    have hDifferentialZ : KaehlerDifferential.D k K z = (s : K)⁻¹ •
        (∑ i, c i • KaehlerDifferential.D k K (y i) -
          z • ∑ i, c' i • KaehlerDifferential.D k K (y i)) := by
      rw [hl, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hNonzero, one_smul]
    rw [hDifferentialZ, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only
    module

private theorem wedge_eq_smul_basis
    (hD : ∀ z ∈ localizationSet A q, ∃ c : Fin n → K, (∀ i, c i ∈ localizationSet A q) ∧
      KaehlerDifferential.D k K z = ∑ i, c i • KaehlerDifferential.D k K (y i))
    {p : PrimeSpectrum A} (hpq : p ≤ q) {z : Fin n → K}
    (hz : ∀ i, z i ∈ localizationSet A p) :
    ∃ d : localizationSubring A p, wedgeD2 k n z = (d : K) • wedgeD2 k n y := by
  choose E hE using fun i => differential_expansion_at_prime hD hpq (hz i)
  refine ⟨(Matrix.of E).det, ?_⟩
  change _ = (localizationSubring A p).subtype (Matrix.of E).det • _
  rw [RingHom.map_det]
  unfold wedgeD2
  rw [← alternatingMap_matrix_det]
  congr 1
  funext i
  rw [hE i]
  rfl

private theorem tprod_eq_smul_basis {m : ℕ}
    (hD : ∀ z ∈ localizationSet A q, ∃ c : Fin n → K, (∀ i, c i ∈ localizationSet A q) ∧
      KaehlerDifferential.D k K z = ∑ i, c i • KaehlerDifferential.D k K (y i))
    {p : PrimeSpectrum A} (hpq : p ≤ q) {z : Fin m → Fin n → K}
    (hz : ∀ e i, z e i ∈ localizationSet A p) :
    ∃ d : localizationSubring A p,
      (PiTensorProduct.tprod K fun e => wedgeD2 k n (z e) : PluriForm2 k K n m) =
        (d : K) • (PiTensorProduct.tprod K fun _ => wedgeD2 k n y : PluriForm2 k K n m) := by
  choose d hd using fun e => wedge_eq_smul_basis hD hpq (hz e)
  refine ⟨∏ e, d e, ?_⟩
  simp_rw [hd]
  rw [MultilinearMap.map_smul_univ]
  push_cast
  rfl

end importedCharts

theorem local_form_generator : LocalFormGenerator := by
  intro k K _ _ _ n m A q y _hy hD p hpq ω hω
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  choose d hd using fun a => tprod_eq_smul_basis hD hpq (hz a)
  refine ⟨∑ a, c a * d a, (localizationSubring A p).sum_mem fun a _ =>
    (localizationSubring A p).mul_mem (hc a) (d a).2, ?_⟩
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hd a, smul_smul]

end ArithmeticCore.V.SchemeSetting2
