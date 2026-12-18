/- Reading edition
Uses weighted homogeneity of the resultant of a dehomogenized binary form and its
derivative to produce a nonzero integer of controlled log height outside whose primes the
form stays squarefree with unit leading coefficient. Five names state false mathematics
and stay unchanged. hqNeZero3 also binds q = 0. hDerivNeZero4 also binds d ≠ 0 and
0 < d, with no derivative. hIndexWeightEq binds a positive degree, a degree bound, and
vanishing above the degree, never an index weight equality. hLPos4 also binds
0 ≤ binaryCoeffNorm F, nonnegativity rather than positivity.
abs_coeff_le_paddedTensor bounds a coefficient by binaryCoeffNorm F. No padded tensor
occurs.
-/

module
public import P.Roth.B.BinaryWittAuxiliaryConstructionCriteria

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
namespace SquarefreeHomogeneousForm
open Polynomial

theorem cons_apply_one (k : ℕ) (m : Fin 1 →₀ ℕ) : Finsupp.cons k m 1 = m 0 := Finsupp.cons_succ 0 k m

theorem weight_one_fin_two3 (μ : Fin 2 →₀ ℕ) : Finsupp.weight (1 : Fin 2 → ℕ) μ = μ 0 + μ 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

theorem weight_one_cons (k : ℕ) (m : Fin 1 →₀ ℕ) :
    Finsupp.weight (1 : Fin 2 → ℕ) (Finsupp.cons k m) = k + m 0 := by
  rw [weight_one_fin_two3, Finsupp.cons_zero, cons_apply_one]

theorem weight_one_fin_one (m : Fin 1 →₀ ℕ) : Finsupp.weight (fun _ : Fin 1 => (1 : ℤ)) m = (m 0 : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp

theorem isWeightedHomogeneous_finSuccEquiv_coeff {R : Type*} [CommRing R] {d : ℕ} {F : MvPolynomial (Fin 2) R}
    (hF : F.IsHomogeneous d) (k : ℕ) :
    ((MvPolynomial.finSuccEquiv R 1 F).coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ))
      ((d : ℤ) - k) := by
  intro m hm
  rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hm
  have h : Finsupp.weight (1 : Fin 2 → ℕ) (Finsupp.cons k m) = d := hF hm
  rw [weight_one_cons] at h
  rw [weight_one_fin_one]
  omega

theorem finSuccEquiv_coeff_eq_zero_of_degree_lt {R : Type*} [CommRing R] {d : ℕ} {F : MvPolynomial (Fin 2) R}
    (hF : F.IsHomogeneous d) {k : ℕ} (hk : d < k) : (MvPolynomial.finSuccEquiv R 1 F).coeff k = 0 := by
  by_contra hNonzero
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hNonzero
  rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hm
  have h : Finsupp.weight (1 : Fin 2 → ℕ) (Finsupp.cons k m) = d := hF hm
  rw [weight_one_cons] at h
  omega

theorem finSuccEquiv_coeff_degree_of_isHomogeneous {R : Type*} [CommRing R] {d : ℕ} {F : MvPolynomial (Fin 2) R}
    (hF : F.IsHomogeneous d) :
    (MvPolynomial.finSuccEquiv R 1 F).coeff d = MvPolynomial.C (F.coeff (Finsupp.cons d 0)) := by
  ext m
  rw [MvPolynomial.finSuccEquiv_coeff_coeff, MvPolynomial.coeff_C]
  split_ifs with h
  · subst h; rfl
  · by_contra hm
    have hw : Finsupp.weight (1 : Fin 2 → ℕ) (Finsupp.cons d m) = d := hF hm
    rw [weight_one_cons] at hw
    apply h
    refine Finsupp.ext fun i => ?_
    rw [Subsingleton.elim i 0]
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega

theorem eval_one_zero_eq_coeff_of_isHomogeneous {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) :
    evalBinary F 1 0 = F.coeff (Finsupp.cons d 0) := by
  have h0 : Finsupp.cons d (0 : Fin 1 →₀ ℕ) 0 = d := Finsupp.cons_zero d 0
  have h1 : Finsupp.cons d (0 : Fin 1 →₀ ℕ) 1 = 0 := cons_apply_one d 0
  unfold evalBinary
  rw [MvPolynomial.eval_eq', Finset.sum_eq_single (Finsupp.cons d 0)]
  · simp [Fin.prod_univ_two, h0, h1]
  · intro μ hμ hNonzero
    have hw : μ 0 + μ 1 = d := by
      have h := hF (MvPolynomial.mem_support_iff.mp hμ)
      rwa [weight_one_fin_two3] at h
    have hμ1 : μ 1 ≠ 0 := by
      intro hμ1
      apply hNonzero
      refine Finsupp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · rw [h0]; omega
      · rw [h1]; exact hμ1
    simp [Fin.prod_univ_two, hμ1]
  · intro h
    rw [MvPolynomial.mem_support_iff, not_not] at h
    simp [h]

theorem exists_eval_one_eq_unique_coeff {R : Type*} [CommRing R] (q : MvPolynomial (Fin 1) R) (W : ℤ)
    (hq : q.IsWeightedHomogeneous (fun _ => (1 : ℤ)) W) :
    ∃ m, MvPolynomial.eval (fun _ => (1 : R)) q = q.coeff m ∧ ∀ m', q.coeff m' ≠ 0 → m' = m := by
  have huniq : ∀ m m', q.coeff m ≠ 0 → q.coeff m' ≠ 0 → m' = m := by
    intro m m' h h'
    have e1 := hq h
    have e2 := hq h'
    rw [weight_one_fin_one] at e1 e2
    have hEqAtZero : m' 0 = m 0 := by omega
    refine Finsupp.ext fun i => ?_
    rw [Subsingleton.elim i 0]
    exact hEqAtZero
  by_cases hqNeZero3 : q = 0
  · exact ⟨0, by simp [hqNeZero3], fun m' h => by simp [hqNeZero3] at h⟩
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hqNeZero3
  refine ⟨m, ?_, fun m' h' => huniq m m' hm h'⟩
  rw [MvPolynomial.eval_eq]
  simp only [one_pow, Finset.prod_const_one, mul_one]
  refine Finset.sum_eq_single m (fun m' hm' hNonzero => ?_) (fun hm' => ?_)
  · exact absurd (huniq m m' hm (MvPolynomial.mem_support_iff.mp hm')) hNonzero
  · exact absurd (MvPolynomial.mem_support_iff.mpr hm) hm'

theorem isWeightedHomogeneous_derivative_coeff {R : Type*} [CommRing R] {D : ℤ}
    {P : (MvPolynomial (Fin 1) R)[X]}
    (hP : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) (D - k)) (k : ℕ) :
    ((derivative P).coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) (D - 1 - k) := by
  have e : (derivative P).coeff k = (k + 1) • P.coeff (k + 1) := by
    rw [coeff_derivative, nsmul_eq_mul]; push_cast; ring
  have h := hP (k + 1)
  have hw : D - ((k + 1 : ℕ) : ℤ) = D - 1 - k := by push_cast; ring
  rw [hw] at h
  have hm : P.coeff (k + 1) ∈
      MvPolynomial.weightedHomogeneousSubmodule R (fun _ : Fin 1 => (1 : ℤ)) (D - 1 - k) := h
  rw [e]
  exact nsmul_mem hm (k + 1)

theorem isWeightedHomogeneous_sylvester_entry {R : Type*} [CommRing R] {D₁ D₂ : ℤ}
    {f g : (MvPolynomial (Fin 1) R)[X]} (m n : ℕ)
    (hf : ∀ k : ℕ, (f.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) (D₁ - k))
    (hg : ∀ k : ℕ, (g.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) (D₂ - k))
    (i j : Fin (m + n)) :
    (sylvester f g m n i j).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ))
      (Fin.addCases (fun j : Fin m => D₂ + ((j : ℕ) : ℤ)) (fun j : Fin n => D₁ + ((j : ℕ) : ℤ)) j -
        ((i : ℕ) : ℤ)) := by
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs with h
    · have h1 : (j : ℕ) ≤ i := h.1
      convert hg ((i : ℕ) - j) using 1
      omega
    · exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs with h
    · have h1 : (j : ℕ) ≤ i := h.1
      convert hf ((i : ℕ) - j) using 1
      omega
    · exact MvPolynomial.isWeightedHomogeneous_zero _ _ _

theorem isWeightedHomogeneous_det_of_entry_weights {R σ : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ R)) (w : σ → ℤ) (c : Fin n → ℤ)
    (h : ∀ i j, (M i j).IsWeightedHomogeneous w (c j - ((i : ℕ) : ℤ))) :
    M.det.IsWeightedHomogeneous w (∑ j, c j - ∑ i : Fin n, ((i : ℕ) : ℤ)) := by
  have hmem : ∀ τ : Equiv.Perm (Fin n), (∏ i, M (τ i) i).IsWeightedHomogeneous w
      (∑ j, c j - ∑ i : Fin n, ((i : ℕ) : ℤ)) := by
    intro τ
    have hp := MvPolynomial.IsWeightedHomogeneous.prod Finset.univ (fun i => M (τ i) i)
      (fun i => c i - ((τ i : ℕ) : ℤ)) (fun i _ => h (τ i) i)
    have hs : ∑ i : Fin n, (c i - ((τ i : ℕ) : ℤ)) = ∑ j, c j - ∑ i : Fin n, ((i : ℕ) : ℤ) := by
      rw [Finset.sum_sub_distrib]
      congr 1
      exact Equiv.sum_comp τ (fun i : Fin n => ((i : ℕ) : ℤ))
    rw [hs] at hp
    exact hp
  rw [Matrix.det_apply]
  have hsum : (∑ τ : Equiv.Perm (Fin n), Equiv.Perm.sign τ • ∏ i, M (τ i) i) ∈
      MvPolynomial.weightedHomogeneousSubmodule R w (∑ j, c j - ∑ i : Fin n, ((i : ℕ) : ℤ)) := by
    refine Submodule.sum_mem _ fun τ _ => ?_
    rw [Units.smul_def]
    exact zsmul_mem (hmem τ) _
  exact hsum

theorem natDegree_derivative_eq_sub_one {B : Type*} [CommRing B] [IsDomain B] [CharZero B] (f : B[X]) :
    (derivative f).natDegree = f.natDegree - 1 := by
  refine le_antisymm (natDegree_derivative_le f) ?_
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  have hf : f ≠ 0 := by rintro rfl; simp at hpos
  apply le_natDegree_of_ne_zero
  rw [coeff_derivative, Nat.sub_add_cancel hpos]
  refine mul_ne_zero (leadingCoeff_ne_zero.mpr hf) ?_
  exact Nat.cast_add_one_ne_zero _

theorem natDegree_le_of_mul_eq_no_common_prime {B : Type*} [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B]
    (f : B[X]) : ∀ g A C' : B[X], g * A = f * C' → A ≠ 0 → f ≠ 0 →
      (∀ h : B[X], Prime h → 0 < h.natDegree → h ∣ f → h ∣ g → False) → f.natDegree ≤ A.natDegree := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro g A C' _ _ hf; exact absurd rfl hf
  | h₂ u hu => intro g A C' _ _ _ _; rw [natDegree_eq_zero_of_isUnit hu]; exact Nat.zero_le _
  | h₃ a q ha hq ih =>
    intro g A C' hgA hA hf hpr
    have hqNeZero3 : q ≠ 0 := hq.ne_zero
    have hdvd : q ∣ g * A := ⟨a * C', by rw [hgA]; ring⟩
    rcases hq.dvd_or_dvd hdvd with ⟨g1, rfl⟩ | ⟨A1, rfl⟩
    · rcases Nat.eq_zero_or_pos q.natDegree with hQDegreeCase | hQDegreeCase
      · have e : g1 * A = a * C' := by
          apply mul_left_cancel₀ hqNeZero3
          calc q * (g1 * A) = q * g1 * A := by ring
            _ = q * a * C' := hgA
            _ = q * (a * C') := by ring
        have := ih g1 A C' e hA ha (fun h hh h1 ha' hg => hpr h hh h1 (dvd_mul_of_dvd_right ha' q)
          (dvd_mul_of_dvd_right hg q))
        rw [natDegree_mul hqNeZero3 ha, hQDegreeCase, zero_add]
        exact this
      · exact (hpr q hq hQDegreeCase (dvd_mul_right q a) (dvd_mul_right q g1)).elim
    · have hA1 : A1 ≠ 0 := by rintro rfl; simp at hA
      have e : g * A1 = a * C' := by
        apply mul_left_cancel₀ hqNeZero3
        calc q * (g * A1) = g * (q * A1) := by ring
          _ = q * a * C' := hgA
          _ = q * (a * C') := by ring
      have := ih g A1 C' e hA1 ha (fun h hh h1 ha' hg => hpr h hh h1 (dvd_mul_of_dvd_right ha' q) hg)
      rw [natDegree_mul hqNeZero3 ha, natDegree_mul hqNeZero3 hA1]
      omega

theorem not_prime_dvd_self_derivative_of_squarefree {B : Type*} [CommRing B] [IsDomain B] [CharZero B] (f : B[X])
    (hf : Squarefree f) (h : B[X]) (hh : Prime h) (h1 : 0 < h.natDegree) (hDvdF : h ∣ f)
    (hDvdDeriv : h ∣ derivative f) : False := by
  obtain ⟨q, rfl⟩ := hDvdF
  rw [derivative_mul] at hDvdDeriv
  have h2 : h ∣ derivative h * q := (dvd_add_left (dvd_mul_right h (derivative q))).mp hDvdDeriv
  rcases hh.dvd_or_dvd h2 with h3 | h3
  · have hDerivNeZero4 : derivative h ≠ 0 := by
      intro h0
      have hc := congrArg (fun t => t.coeff (h.natDegree - 1)) h0
      simp only [coeff_derivative, coeff_zero, Nat.sub_add_cancel h1] at hc
      rcases mul_eq_zero.mp hc with hc | hc
      · exact hh.ne_zero (leadingCoeff_eq_zero.mp hc)
      · exact Nat.cast_add_one_ne_zero _ hc
    have := natDegree_le_of_dvd h3 hDerivNeZero4
    rw [natDegree_derivative_eq_sub_one] at this
    omega
  · obtain ⟨s, rfl⟩ := h3
    exact hh.not_isUnit (hf h ⟨s, by ring⟩)

theorem resultant_ne_zero_of_no_common_prime_pos_deg {B : Type*} [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B]
    {f g : B[X]} (hf : f ≠ 0) (hfg : ∀ h : B[X], Prime h → 0 < h.natDegree → h ∣ f → h ∣ g → False) :
    resultant f g ≠ 0 := by
  classical
  intro h0
  set K := FractionRing B
  set ι := algebraMap B K
  have inj : Function.Injective ι := IsFractionRing.injective B K
  have e1 : (f.map ι).natDegree = f.natDegree := natDegree_map_eq_of_injective inj f
  have e2 : (g.map ι).natDegree = g.natDegree := natDegree_map_eq_of_injective inj g
  have h1 : resultant (f.map ι) (g.map ι) = 0 := by
    have := congrArg ι h0
    rw [map_zero, ← resultant_map_map, ← e1, ← e2] at this
    exact this
  rw [resultant_eq_zero_iff, ← isRelPrime_iff_isCoprime] at h1
  obtain ⟨-, h1⟩ := h1
  simp only [IsRelPrime, not_forall] at h1
  obtain ⟨d, ⟨a', ha'⟩, ⟨b', hb'⟩, hdu⟩ := h1
  have hfK : f.map ι ≠ 0 := (Polynomial.map_ne_zero_iff inj).mpr hf
  have hDerivNeZero4 : d ≠ 0 := by rintro rfl; simp at ha'; exact hfK ha'
  have ha0 : a' ≠ 0 := by rintro rfl; simp at ha'; exact hfK ha'
  have hIndexWeightEq : 0 < d.natDegree := by
    by_contra hc
    apply hdu
    rw [eq_C_of_natDegree_eq_zero (by omega : d.natDegree = 0)]
    apply isUnit_C.mpr
    apply Ne.isUnit
    intro hc0
    apply hDerivNeZero4
    rw [eq_C_of_natDegree_eq_zero (by omega : d.natDegree = 0), hc0, map_zero]
  have hADegreeLtF : a'.natDegree < f.natDegree := by
    rw [← e1, ha', natDegree_mul hDerivNeZero4 ha0]; omega
  have hrel : g.map ι * a' = f.map ι * b' := by rw [ha', hb']; ring
  obtain ⟨c1, hc1, hANormalization⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors B) a'
  obtain ⟨c2, hBScaleNonZeroDivisor, hBNormalization⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors B) b'
  set a0 := IsLocalization.integerNormalization (nonZeroDivisors B) a'
  set normalizedB := IsLocalization.integerNormalization (nonZeroDivisors B) b'
  have hAScaleNeZero : c1 ≠ 0 := nonZeroDivisors.ne_zero hc1
  have hBScaleNeZero : c2 ≠ 0 := nonZeroDivisors.ne_zero hBScaleNonZeroDivisor
  have ea' : map ι a0 = C (ι c1) * a' := by
    rw [hANormalization]; simp [Algebra.smul_def, Polynomial.algebraMap_apply, ι]
  have eb' : map ι normalizedB = C (ι c2) * b' := by
    rw [hBNormalization]; simp [Algebra.smul_def, Polynomial.algebraMap_apply, ι]
  have key : g * (C c2 * a0) = f * (C c1 * normalizedB) := by
    apply map_injective ι inj
    simp only [Polynomial.map_mul, map_C, ea', eb']
    linear_combination (C (ι c1) * C (ι c2)) * hrel
  have hMappedAScaleNeZero : ι c1 ≠ 0 := fun h => hAScaleNeZero (inj (h.trans (map_zero ι).symm))
  have hNormalizedANeZero : a0 ≠ 0 := by
    intro h; rw [h, Polynomial.map_zero] at ea'
    exact mul_ne_zero (C_ne_zero.mpr hMappedAScaleNeZero) ha0 ea'.symm
  have hα : C c2 * a0 ≠ 0 := mul_ne_zero (C_ne_zero.mpr hBScaleNeZero) hNormalizedANeZero
  have hle := natDegree_le_of_mul_eq_no_common_prime f g (C c2 * a0) (C c1 * normalizedB) key hα hf hfg
  rw [natDegree_C_mul hBScaleNeZero, ← natDegree_map_eq_of_injective inj a0, ea',
    natDegree_C_mul hMappedAScaleNeZero] at hle
  omega

theorem finSuccEquiv_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : MvPolynomial (Fin 2) R) :
    MvPolynomial.finSuccEquiv S 1 (MvPolynomial.map φ f) =
      (MvPolynomial.finSuccEquiv R 1 f).map (MvPolynomial.map φ) := by
  ext i d
  simp only [MvPolynomial.finSuccEquiv_coeff_coeff, Polynomial.coeff_map, MvPolynomial.coeff_map]

theorem squarefree_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) {x : A}
    (hx : Squarefree x) : Squarefree (e x) := by
  intro y hy
  have h1 : e.symm y * e.symm y ∣ x := by
    have := map_dvd e.symm hy
    simpa only [map_mul, RingEquiv.symm_apply_apply] using this
  have h2 := (hx _ h1).map e
  simpa using h2

theorem resultant_derivative_ne_zero_of_squarefree2 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    (hsq : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)) (ha : evalBinary F 1 0 ≠ 0) :
    resultant (MvPolynomial.finSuccEquiv ℤ 1 F) (derivative (MvPolynomial.finSuccEquiv ℤ 1 F)) d (d - 1) ≠ 0 := by
  have hQ : MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.map (Int.castRingHom ℚ) F) =
      (MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ)) := finSuccEquiv_map _ F
  have hSquarefree : Squarefree ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))) := by
    rw [← hQ]; exact squarefree_ringEquiv (MvPolynomial.finSuccEquiv ℚ 1).toRingEquiv hsq
  have hlead : ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))).coeff d =
      MvPolynomial.C ((evalBinary F 1 0 : ℤ) : ℚ) := by
    rw [coeff_map, finSuccEquiv_coeff_degree_of_isHomogeneous hF, eval_one_zero_eq_coeff_of_isHomogeneous hF, MvPolynomial.map_C]
    rfl
  have hIndexWeightEq : ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))).natDegree ≤ d :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by rw [coeff_map, finSuccEquiv_coeff_eq_zero_of_degree_lt hF hk, map_zero]
  have hMappedCoeffNeZero : ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))).coeff d ≠ 0 := by
    rw [hlead, Ne, map_eq_zero_iff _ (MvPolynomial.C_injective _ _)]
    exact_mod_cast ha
  have hMappedDegreeEq : ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))).natDegree = d :=
    le_antisymm hIndexWeightEq (le_natDegree_of_ne_zero hMappedCoeffNeZero)
  have hDerivEq : (derivative ((MvPolynomial.finSuccEquiv ℤ 1 F).map
      (MvPolynomial.map (Int.castRingHom ℚ)))).natDegree = d - 1 := by
    rw [natDegree_derivative_eq_sub_one, hMappedDegreeEq]
  intro h0
  apply resultant_ne_zero_of_no_common_prime_pos_deg (fun h => hMappedCoeffNeZero (by rw [h, coeff_zero]))
    (not_prime_dvd_self_derivative_of_squarefree _ hSquarefree)
  have := congrArg (MvPolynomial.map (Int.castRingHom ℚ)) h0
  rw [map_zero, ← resultant_map_map, ← derivative_map, ← hDerivEq, ← hMappedDegreeEq] at this
  exact this

theorem intCast_residueClosure_ne_zero_of_not_dvd (p : ℕ) [Fact p.Prime] {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) :
    Int.castRingHom (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) c ≠ 0 := by
  have : CharP (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)).injective p
  rw [eq_intCast, Ne, CharP.intCast_eq_zero_iff (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) p]
  exact hc

theorem squarefree_map_of_resultant_ne_zero {K : Type*} [Field K] (ψ : ℤ →+* K) {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    {P : (MvPolynomial (Fin 1) ℤ)[X]} (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd : 1 ≤ d)
    (hIndexWeightEq : ∀ k, d < k → P.coeff k = 0) (hlead : P.coeff d = MvPolynomial.C (evalBinary F 1 0))
    (ha : ψ (evalBinary F 1 0) ≠ 0) (hr : MvPolynomial.map ψ (resultant P (derivative P) d (d - 1)) ≠ 0) :
    Squarefree (MvPolynomial.map ψ F) := by
  have hFinSucc : MvPolynomial.finSuccEquiv K 1 (MvPolynomial.map ψ F) = P.map (MvPolynomial.map ψ) := by
    rw [finSuccEquiv_map, hP]
  have hres : MvPolynomial.map ψ (resultant P (derivative P) d (d - 1)) =
      resultant (P.map (MvPolynomial.map ψ)) (derivative (P.map (MvPolynomial.map ψ))) d (d - 1) := by
    rw [derivative_map, resultant_map_map]
  have hLeadCoeff : (P.map (MvPolynomial.map ψ)).coeff d = MvPolynomial.C (ψ (evalBinary F 1 0)) := by
    rw [coeff_map, hlead, MvPolynomial.map_C]
  have hDegLe : (P.map (MvPolynomial.map ψ)).natDegree ≤ d :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by rw [coeff_map, hIndexWeightEq k hk, map_zero]
  generalize P.map (MvPolynomial.map ψ) = Q at hFinSucc hres hLeadCoeff hDegLe
  have hDerivDeg : (derivative Q).natDegree ≤ d - 1 :=
    (natDegree_derivative_le Q).trans (Nat.sub_le_sub_right hDegLe 1)
  obtain ⟨A, B, -, -, hAB⟩ := exists_mul_add_mul_eq_C_resultant Q (derivative Q) hDegLe hDerivDeg
    (Or.inl (by omega))
  have hr' : resultant Q (derivative Q) d (d - 1) ≠ 0 := hres ▸ hr
  intro x hx
  have hSqDvd : MvPolynomial.finSuccEquiv K 1 x * MvPolynomial.finSuccEquiv K 1 x ∣ Q := by
    rw [← hFinSucc, ← map_mul]; exact map_dvd _ hx
  obtain ⟨h, hh⟩ := hSqDvd
  have h1 : MvPolynomial.finSuccEquiv K 1 x ∣ Q := ⟨MvPolynomial.finSuccEquiv K 1 x * h, by rw [hh]; ring⟩
  have h2 : MvPolynomial.finSuccEquiv K 1 x ∣ derivative Q :=
    ⟨2 * derivative (MvPolynomial.finSuccEquiv K 1 x) * h + MvPolynomial.finSuccEquiv K 1 x * derivative h,
      by rw [hh, derivative_mul, derivative_mul]; ring⟩
  have h3 : MvPolynomial.finSuccEquiv K 1 x ∣ Polynomial.C (resultant Q (derivative Q) d (d - 1)) := by
    rw [← hAB]; exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
  have h4 : (MvPolynomial.finSuccEquiv K 1 x).natDegree = 0 := by
    have := natDegree_le_of_dvd h3 (Polynomial.C_ne_zero.mpr hr')
    rwa [natDegree_C, Nat.le_zero] at this
  have h5 := eq_C_of_natDegree_eq_zero h4
  have hCoeffDvd : (MvPolynomial.finSuccEquiv K 1 x).coeff 0 ∣ MvPolynomial.C (ψ (evalBinary F 1 0)) := by
    rw [← hLeadCoeff]
    have hConstCoeffDvd : Polynomial.C ((MvPolynomial.finSuccEquiv K 1 x).coeff 0) ∣ Q := by rw [← h5]; exact h1
    exact (Polynomial.C_dvd_iff_dvd_coeff _ _).mp hConstCoeffDvd d
  have h7 : IsUnit ((MvPolynomial.finSuccEquiv K 1 x).coeff 0) :=
    isUnit_of_dvd_unit hCoeffDvd ((Ne.isUnit ha).map MvPolynomial.C)
  have hUnit : IsUnit (MvPolynomial.finSuccEquiv K 1 x) := by rw [h5]; exact h7.map Polynomial.C
  have hMapSymm := hUnit.map (MvPolynomial.finSuccEquiv K 1).symm
  simpa using hMapSymm

theorem resultant_eq_det_sylvester {R : Type*} [CommRing R] (f g : R[X]) (m n : ℕ) :
    resultant f g m n = (sylvester f g m n).det := rfl

theorem exists_resultant_eval_one_eq_unique_coeff {R : Type*} [CommRing R] {D : ℤ} {P : (MvPolynomial (Fin 1) R)[X]}
    (hP : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) (D - k)) (m n : ℕ) :
    ∃ m0, MvPolynomial.eval (fun _ => (1 : R)) (resultant P (derivative P) m n) =
        (resultant P (derivative P) m n).coeff m0 ∧
      ∀ m', (resultant P (derivative P) m n).coeff m' ≠ 0 → m' = m0 := by
  have hW := isWeightedHomogeneous_det_of_entry_weights (sylvester P (derivative P) m n) (fun _ => (1 : ℤ)) _
    (isWeightedHomogeneous_sylvester_entry m n hP (isWeightedHomogeneous_derivative_coeff hP))
  rw [← resultant_eq_det_sylvester] at hW
  exact exists_eval_one_eq_unique_coeff _ _ hW

theorem abs_coeff_le_paddedTensor (F : MvPolynomial (Fin 2) ℤ) (μ : Fin 2 →₀ ℕ) : |(F.coeff μ : ℝ)| ≤ binaryCoeffNorm F := by
  by_cases h : μ ∈ F.support
  · exact Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun m _ => abs_nonneg _) h
  · rw [MvPolynomial.mem_support_iff, not_not] at h
    rw [h, Int.cast_zero, abs_zero]
    unfold binaryCoeffNorm
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_sylvester_entry_le (f g : ℤ[X]) (m n : ℕ) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ k, |(f.coeff k : ℝ)| ≤ B)
    (hg : ∀ k, |(g.coeff k : ℝ)| ≤ B) (i j : Fin (m + n)) : |((sylvester f g m n i j : ℤ) : ℝ)| ≤ B := by
  induction j using Fin.addCases <;>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;> split_ifs <;>
    first | exact hf _ | exact hg _ | simpa using hB

theorem abs_resultant_le_factorial_mul_pow (f g : ℤ[X]) (m n : ℕ) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ k, |(f.coeff k : ℝ)| ≤ B)
    (hg : ∀ k, |(g.coeff k : ℝ)| ≤ B) :
    |((resultant f g m n : ℤ) : ℝ)| ≤ ((m + n).factorial : ℝ) * B ^ (m + n) := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs)
    (A := (Int.castRingHom ℝ).mapMatrix (sylvester f g m n)) (x := B)
    (fun i j => by simpa using abs_sylvester_entry_le f g m n hB hf hg i j)
  rw [← RingHom.map_det] at h
  simpa [resultant] using h

theorem log_mul_le_of_factorial_bound2 {d N : ℕ} {A bound L : ℝ} (hd : 1 ≤ d) (hN : N ≤ 2 * d) (hA1 : 1 ≤ A) (hALeL : A ≤ L)
    (hOneLe : 1 ≤ bound) (hC : bound ≤ (N.factorial : ℝ) * ((d : ℝ) * L) ^ N) :
    Real.log (A * bound) ≤ (2 * (d : ℝ)) ^ 3 * (1 + Real.log L) := by
  have hOneLeL : 1 ≤ L := hA1.trans hALeL
  have hdOne : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hNLe : (N : ℝ) ≤ 2 * d := by exact_mod_cast hN
  have hLogLNonneg : 0 ≤ Real.log L := Real.log_nonneg hOneLeL
  have hLogDLe : Real.log d ≤ d := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hLogDNonneg : 0 ≤ Real.log d := Real.log_nonneg hdOne
  have hfac : Real.log (N.factorial : ℝ) ≤ N * (2 * d) := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · simp [h0]
    · have hNPos : (0 : ℝ) < N := by exact_mod_cast hpos
      have h1 : (N.factorial : ℝ) ≤ (N  : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      have h2 : Real.log (N.factorial   : ℝ) ≤ N * Real.log N := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h1
      have h3 : Real.log N ≤ 2 * d :=   (Real.log_le_sub_one_of_pos hNPos).trans (by linarith)
      exact h2.trans (mul_le_mul_of_nonneg_left h3 hNPos.le)
  have hFactPos : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hLPos4 : (0 : ℝ) < L := by linarith
  have hDerivNeZero4 : (0 : ℝ) < d := by linarith
  have hLogGateBound : Real.log bound ≤ Real.log (N.factorial : ℝ) + N * (Real.log d + Real.log L) := by
    have := Real.log_le_log (by linarith) hC
    rw [Real.log_mul hFactPos.ne' (by positivity), Real.log_pow, Real.log_mul hDerivNeZero4.ne' hLPos4.ne'] at this
    exact this
  have hLogALe : Real.log A ≤ Real.log L := Real.log_le_log (by linarith) hALeL
  rw [Real.log_mul (by linarith : (0 : ℝ) < A).ne' (by linarith : (0 : ℝ) < bound).ne']
  have e1 : (N : ℝ) * (Real.log d + Real.log L) ≤ 2 * d * (d + Real.log L) :=
    mul_le_mul hNLe (by linarith) (by positivity) (by positivity)
  have e2 : (N : ℝ) * (2 * d) ≤ 2 * d * (2 * d) := mul_le_mul_of_nonneg_right hNLe (by positivity)
  have hDLeSq : (d : ℝ) ≤ d ^ 2 := by nlinarith
  have hSqLeCube : (d : ℝ) ^ 2 ≤ d ^ 3 := by nlinarith
  have hLinLeCube : 2 * (d : ℝ) + 1 ≤ 8 * d ^ 3 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hLinLeCube hLogLNonneg]

theorem integerLogHeight_lead_mul_resultant_coeff_le {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} {P : (MvPolynomial (Fin 1) ℤ)[X]}
    (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd : 1 ≤ d) (hhom : F.IsHomogeneous d) (ha : evalBinary F 1 0 ≠ 0)
    (m0 : Fin 1 →₀ ℕ)
    (homogeneousEvaluation : MvPolynomial.eval (fun _ => (1 : ℤ)) (resultant P (derivative P) d (d - 1)) =
      (resultant P (derivative P) d (d - 1)).coeff m0)
    (hc : (resultant P (derivative P) d (d - 1)).coeff m0 ≠ 0) :
    integerLogHeight (evalBinary F 1 0 * (resultant P (derivative P) d (d - 1)).coeff m0) ≤
      (2 * (d : ℝ)) ^ 3 * (1 + Real.log (binaryCoeffNorm F)) := by
  have hCoeffHomog : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) ((d : ℤ) - k) := by
    intro k; rw [← hP]; exact isWeightedHomogeneous_finSuccEquiv_coeff hhom k
  generalize hf : P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ)) = f
  have hcf : (resultant P (derivative P) d (d - 1)).coeff m0 = resultant f (derivative f) d (d - 1) := by
    rw [← homogeneousEvaluation, ← hf, derivative_map, resultant_map_map]
  generalize (resultant P (derivative P) d (d - 1)).coeff m0 = c at hcf hc
  have hLPos4 : 0 ≤ binaryCoeffNorm F := by unfold binaryCoeffNorm; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hdOne : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hfB : ∀ k, |((f.coeff k : ℤ) : ℝ)| ≤ binaryCoeffNorm F := by
    intro k
    obtain ⟨m, hm, -⟩ := exists_eval_one_eq_unique_coeff (P.coeff k) _ (hCoeffHomog k)
    rw [← hf, coeff_map, hm, ← hP, MvPolynomial.finSuccEquiv_coeff_coeff]
    exact abs_coeff_le_paddedTensor F _
  have hCoeffZero : ∀ k, d < k → f.coeff k = 0 := by
    intro k hk
    rw [← hf, coeff_map, ← hP, finSuccEquiv_coeff_eq_zero_of_degree_lt hhom hk, map_zero]
  have hDerivBound : ∀ k, |(((derivative f).coeff k : ℤ) : ℝ)| ≤ d * binaryCoeffNorm F := by
    intro k
    rw [coeff_derivative, Int.cast_mul, abs_mul]
    by_cases hk : k + 1 ≤ d
    · have hk' : |(((k : ℤ) + 1 : ℤ) : ℝ)| ≤ d := by
        push_cast
        rw [abs_of_nonneg (by positivity)]; exact_mod_cast hk
      calc _ ≤ binaryCoeffNorm F * d := mul_le_mul (hfB _) hk' (abs_nonneg _) hLPos4
        _ = d * binaryCoeffNorm F := mul_comm _ _
    · rw [hCoeffZero (k + 1) (by omega), Int.cast_zero, abs_zero, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) hLPos4
  have hres := abs_resultant_le_factorial_mul_pow f (derivative f) d (d - 1) (mul_nonneg (Nat.cast_nonneg _) hLPos4)
    (fun k => (hfB k).trans (le_mul_of_one_le_left hLPos4 hdOne)) hDerivBound
  rw [← hcf] at hres
  have hA1 : (1 : ℝ) ≤ |((evalBinary F 1 0 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs ha
  have hALeL : |((evalBinary F 1 0 : ℤ) : ℝ)| ≤ binaryCoeffNorm F := by rw [eval_one_zero_eq_coeff_of_isHomogeneous hhom]; exact abs_coeff_le_paddedTensor F _
  have hOneLe : (1 : ℝ) ≤ |((c : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hc
  unfold integerLogHeight
  rw [Int.cast_mul, abs_mul, max_eq_right (one_le_mul_of_one_le_of_one_le hA1 hOneLe)]
  exact log_mul_le_of_factorial_bound2 hd (by omega) hA1 hALeL hOneLe hres

theorem squarefree_mod_of_not_dvd_resultant_coeff (p : ℕ) [Fact p.Prime] {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    {P : (MvPolynomial (Fin 1) ℤ)[X]} (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd : 1 ≤ d)
    (hhom : F.IsHomogeneous d) (m0 : Fin 1 →₀ ℕ) (hpa : ¬ (p : ℤ) ∣ evalBinary F 1 0)
    (hpc : ¬ (p : ℤ) ∣ (resultant P (derivative P) d (d - 1)).coeff m0) :
    Squarefree (MvPolynomial.map (Int.castRingHom (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)) F) := by
  refine squarefree_map_of_resultant_ne_zero (K := AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (Int.castRingHom _) hP hd
    (fun k hk => by rw [← hP]; exact finSuccEquiv_coeff_eq_zero_of_degree_lt hhom hk)
    (by rw [← hP, finSuccEquiv_coeff_degree_of_isHomogeneous hhom, eval_one_zero_eq_coeff_of_isHomogeneous hhom]) (intCast_residueClosure_ne_zero_of_not_dvd p hpa) ?_
  intro h
  apply intCast_residueClosure_ne_zero_of_not_dvd p hpc
  rw [← MvPolynomial.coeff_map, h]
  simp

end SquarefreeHomogeneousForm

open Polynomial SquarefreeHomogeneousForm in
theorem good_reduction_discriminant_exists : SquarefreeReductionBound := by
  intro d F hd hF ha
  obtain ⟨hhom, hsq⟩ := hF
  obtain ⟨P, hP⟩ : ∃ P, MvPolynomial.finSuccEquiv ℤ 1 F = P := ⟨_, rfl⟩
  have hCoeffHomog : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) ((d : ℤ) - k) := by
    intro k; rw [← hP]; exact isWeightedHomogeneous_finSuccEquiv_coeff hhom k
  have hr0 := resultant_derivative_ne_zero_of_squarefree2 hhom hsq ha
  rw [hP] at hr0
  obtain ⟨m0, homogeneousEvaluation, huniq⟩ := exists_resultant_eval_one_eq_unique_coeff hCoeffHomog d (d - 1)
  have hc : (resultant P (derivative P) d (d - 1)).coeff m0 ≠ 0 := by
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hr0
    rw [← huniq m hm]
    exact hm
  refine ⟨evalBinary F 1 0 * (resultant P (derivative P) d (d - 1)).coeff m0, mul_ne_zero ha hc,
    integerLogHeight_lead_mul_resultant_coeff_le hP hd hhom ha m0 homogeneousEvaluation hc, ?_⟩
  intro p _ hNotDvd
  have hpa : ¬ (p : ℤ) ∣ evalBinary F 1 0 := fun h => hNotDvd (dvd_mul_of_dvd_left h _)
  have hpc : ¬ (p : ℤ) ∣ (resultant P (derivative P) d (d - 1)).coeff m0 :=
    fun h => hNotDvd (dvd_mul_of_dvd_right h _)
  exact ⟨hpa, squarefree_mod_of_not_dvd_resultant_coeff p hP hd hhom m0 hpa hpc⟩

end ArithmeticCore.Roth2
