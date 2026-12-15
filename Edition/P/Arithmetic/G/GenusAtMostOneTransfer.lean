/- Reading edition
Transfers the conclusion for sums of N-th powers with N ≥ 7 from complex function fields
of genus at most one to arbitrary characteristic zero fields via subfield descent and
double cover evaluation.
-/

import P.Arithmetic.E.ExceptionalQuadrupleFiniteness
import P.Arithmetic.P.PlaneOcticReductionStatements

noncomputable section

namespace ArithmeticCore.PlaneOctic2

open NumberField IsDedekindDomain Height Module ArithmeticCore.DiophantineExamples ArithmeticCore.DiophantineExamples.Field ArithmeticCore.PadicCubicGrowth ArithmeticCore.GaussNorm

namespace genus_le_one_case

theorem countable_subfield_embeds_complex {k : Type} [Field k] [CharZero k] (S : Set k) (hS : S.Countable) :
    Nonempty (Subfield.closure S →+* ℂ) := by
  set hK6 := Subfield.closure S
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℤ hK6
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℤ ℂ
  have hkReal : Cardinal.mk hK6 ≤ Cardinal.aleph0 :=
    (Subfield.cardinalMk_closure_le_max S).trans (max_le hS.le_aleph0 le_rfl)
  have hC : Cardinal.mk ℂ = Cardinal.mk t :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht (by simp)
      (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)
  have hst : Cardinal.mk s ≤ Cardinal.mk t := by
    rw [← hC, Cardinal.mk_complex]
    exact ((Cardinal.mk_set_le s).trans hkReal).trans Cardinal.aleph0_lt_continuum.le
  obtain ⟨j⟩ := hst
  have hind : AlgebraicIndependent ℤ (fun x : s => (j x : ℂ)) := ht.1.comp _ j.injective
  let R := Algebra.adjoin ℤ (Set.range (Subtype.val : s → hK6))
  let g : R →+* ℂ := ((MvPolynomial.aeval fun x : s => (j x : ℂ)).comp
    hs.1.aevalEquiv.symm.toAlgHom).toRingHom
  have hg : Function.Injective g :=
    Function.Injective.comp (f := hs.1.aevalEquiv.symm) hind hs.1.aevalEquiv.symm.injective
  let _ : Algebra R ℂ := g.toAlgebra
  have : Module.IsTorsionFree R ℂ := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun r m h => ?_
    rw [Algebra.smul_def, mul_eq_zero] at h
    rcases h with h | h
    · exact Or.inl (hg (by rw [map_zero]; exact h))
    · exact Or.inr h
  have : Module.IsTorsionFree R hK6 := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun r m h => ?_
    rw [Algebra.smul_def, mul_eq_zero] at h
    rcases h with h | h
    · exact Or.inl (Subtype.ext (by simpa using h))
    · exact Or.inr h
  have : Algebra.IsAlgebraic R hK6 := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift (R := R) (S := hK6) (M := ℂ)).toRingHom⟩

open Polynomial IntermediateField

def ev {hK6 K : Type} [Field hK6] [Field K] (σ : hK6 →+* K) (t y : K) : hK6[X][X] →+* K :=
  eval₂RingHom (eval₂RingHom σ t) y

def Good {hK6 K : Type} [Field hK6] [Field K] (σ : hK6 →+* K) (t y : K) (hAtZero3 : hK6[X]) : Prop :=
  y ^ 2 = hAtZero3.eval₂ σ t ∧ ∀ A B : hK6[X], A.eval₂ σ t + B.eval₂ σ t * y = 0 → A = 0 ∧ B = 0

theorem modByMonic_sq_natDegree_le {hK6 : Type} [Field hK6] (hAtZero3 : hK6[X]) (G : hK6[X][X]) :
    (G %ₘ (X ^ 2 - C hAtZero3)).natDegree ≤ 1 := by
  have hm : (X ^ 2 - C hAtZero3 : hK6[X][X]).Monic := monic_X_pow_sub_C _ two_ne_zero
  have h1 : (X ^ 2 - C hAtZero3 : hK6[X][X]) ≠ 1 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_X_pow_sub_C, natDegree_one] at this
    exact two_ne_zero this
  have := natDegree_modByMonic_lt G hm h1
  rw [natDegree_X_pow_sub_C] at this
  omega

theorem ev_eq_modByMonic {hK6 K : Type} [Field hK6] [Field K] {σ : hK6 →+* K} {t y : K} {hAtZero3 : hK6[X]}
    (hy : y ^ 2 = hAtZero3.eval₂ σ t) (G : hK6[X][X]) :
    ev σ t y G = ((G %ₘ (X ^ 2 - C hAtZero3)).coeff 0).eval₂ σ t +
      ((G %ₘ (X ^ 2 - C hAtZero3)).coeff 1).eval₂ σ t * y := by
  have hm : (X ^ 2 - C hAtZero3 : hK6[X][X]).Monic := monic_X_pow_sub_C _ two_ne_zero
  have hq : ev σ t y (X ^ 2 - C hAtZero3) = 0 := by simp [ev, hy]
  have hG : ev σ t y G = ev σ t y (G %ₘ (X ^ 2 - C hAtZero3)) := by
    conv_lhs => rw [← modByMonic_add_div G (X ^ 2 - C hAtZero3)]
    rw [map_add, map_mul, hq, zero_mul, add_zero]
  rw [hG]
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one (modByMonic_sq_natDegree_le hAtZero3 G)]
  simp only [ev, map_add, map_mul, coe_eval₂RingHom, eval₂_C, eval₂_X]
  ring

theorem ev_eq_zero_iff {hK6 K : Type} [Field hK6] [Field K] {σ : hK6 →+* K} {t y : K} {hAtZero3 : hK6[X]}
    (h : Good σ t y hAtZero3) (G : hK6[X][X]) : ev σ t y G = 0 ↔ G %ₘ (X ^ 2 - C hAtZero3) = 0 := by
  rw [ev_eq_modByMonic h.1]
  constructor
  · intro h0
    obtain ⟨hA, hB⟩ := h.2 _ _ h0
    rw [eq_X_add_C_of_natDegree_le_one (modByMonic_sq_natDegree_le hAtZero3 G), hA, hB]
    simp
  · intro h0
    simp [h0]

theorem target_matches {hK6 K K' : Type} [Field hK6] [Field K] [Field K'] {σ : hK6 →+* K} {t y : K}
    {σ' : hK6 →+* K'} {t' y' : K'} {hAtZero3 : hK6[X]} (h : Good σ t y hAtZero3) (h' : Good σ' t' y' hAtZero3)
    (G : hK6[X][X]) : ev σ t y G = 0 ↔ ev σ' t' y' G = 0 := by
  rw [ev_eq_zero_iff h, ev_eq_zero_iff h']

theorem linear_independent_of_cover {k K : Type} [Field k] [Field K] [Algebra k K] {f : k[X]} {t y : K}
    (h : PadicCubicGrowth.QuadraticPolynomialModel f t y) (A B : k[X]) (hAB : aeval t A + aeval t B * y = 0) :
    A = 0 ∧ B = 0 := by
  obtain ⟨ht, hScaledY, -, h2⟩ := h
  have hB : B = 0 := by
    by_contra hB
    have hb : aeval t B ≠ 0 := fun h0 => ht ⟨B, hB, h0⟩
    have hmem : ∀ P : k[X], aeval t P ∈ k⟮t⟯ := fun P =>
      IntermediateField.algebra_adjoin_le_adjoin k {t} (aeval_mem_adjoin_singleton k t)
    have hy : y ∈ k⟮t⟯ := by
      have : y = -(aeval t A) / aeval t B := by
        field_simp
        linear_combination hAB
      rw [this]
      exact div_mem (neg_mem (hmem A)) (hmem B)
    have htop : k⟮t⟯ = ⊤ := by
      rw [← hScaledY]
      refine le_antisymm (IntermediateField.adjoin_simple_le_iff.2
        (IntermediateField.mem_adjoin_pair_left k t y)) ?_
      refine IntermediateField.adjoin_le_iff.2 ?_
      intro z hz
      rcases hz with rfl | hz
      · exact IntermediateField.mem_adjoin_simple_self k z
      · rw [Set.mem_singleton_iff.1 hz]; exact hy
    have := IntermediateField.finrank_eq_one_iff_eq_top.2 htop
    omega
  subst hB
  refine ⟨?_, rfl⟩
  by_contra hA
  exact ht ⟨A, hA, by simpa using hAB⟩

theorem isGeneric_of_cover {hK6 k K : Type} [Field hK6] [Field k] [Field K] [Algebra k K] {f : k[X]} {t y : K}
    (h : PadicCubicGrowth.QuadraticPolynomialModel f t y) (φ : hK6 →+* k) (hAtZero3 : hK6[X]) (hf : hAtZero3.map φ = f) :
    Good ((algebraMap k K).comp φ) t y hAtZero3 := by
  refine ⟨?_, fun A B hAB => ?_⟩
  · rw [h.2.2.1, ← hf, aeval_def, eval₂_map]
  · rw [← eval₂_map, ← eval₂_map, ← aeval_def, ← aeval_def] at hAB
    obtain ⟨hA, hB⟩ := linear_independent_of_cover h _ _ hAB
    exact ⟨(Polynomial.map_eq_zero_iff φ.injective).1 hA,
      (Polynomial.map_eq_zero_iff φ.injective).1 hB⟩

theorem ev_map_eq_ev_comp {hK6 k K : Type} [Field hK6] [Field k] [Field K] (τ : k →+* K) (φ : hK6 →+* k)
    (t y : K) (G : hK6[X][X]) : ev τ t y (G.map (mapRingHom φ)) = ev (τ.comp φ) t y G := by
  simp only [ev, coe_eval₂RingHom, eval₂_map]
  congr 1
  ext P
  · simp
  · simp

theorem quartic_form_map2 {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) (u : Fin 4 → R) :
    planeOcticForm (fun i => g (u i)) = g (planeOcticForm u) := by
  simp only [planeOcticForm, octicAuxiliaryPolynomial, map_sub, map_add, map_mul, map_pow, map_ofNat]

theorem quartic_form_mul {R : Type} [CommRing R] (c : R) (u : Fin 4 → R) :
    planeOcticForm (fun i => c * u i) = c ^ 8 * planeOcticForm u := by
  simp only [planeOcticForm, octicAuxiliaryPolynomial]
  ring

theorem scale_transfer_props {k L : Type} [Field k] [Field L] [Algebra k L] (N : ℕ) (a b : Fin 4 → L) (lam : L)
    (hl : lam ≠ 0) (hab : ∀ i, a i = lam * b i) :
    (HasTranscendentalRatio k a → HasTranscendentalRatio k b) ∧ ((NondegenerateZeroSum fun i => a i ^ N) → NondegenerateZeroSum fun i => b i ^ N) ∧
      ((OnPermutedOctic fun i => b i ^ N) → OnPermutedOctic fun i => a i ^ N) := by
  have hN : lam ^ N ≠ 0 := pow_ne_zero _ hl
  have hp : ∀ i, a i ^ N = lam ^ N * b i ^ N := fun i => by rw [hab, mul_pow]
  refine ⟨fun ⟨i, j, h⟩ => ⟨i, j, ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨?_, ?_, ?_⟩, fun ⟨j, h⟩ => ⟨j, ?_⟩⟩
  · by_cases hb : b j = 0
    · exfalso
      apply h
      rw [hab j, hb, mul_zero, div_zero]
      exact isAlgebraic_zero
    · rwa [hab i, hab j, mul_div_mul_left _ _ hl] at h
  · have : ∑ i, a i ^ N = lam ^ N * ∑ i, b i ^ N := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hp i
    rw [this] at h1
    exact (mul_eq_zero.1 h1).resolve_left hN
  · intro i hi
    apply h2 i
    beta_reduce at hi ⊢
    rw [hp, hi, mul_zero]
  · intro i j hij hs
    apply h3 i j hij
    beta_reduce at hs ⊢
    rw [hp, hp, ← mul_add, hs, mul_zero]
  · have : (fun i => a i ^ N) ∘ swapOneSucc j =
        fun i => lam ^ N * ((fun i => b i ^ N) ∘ swapOneSucc j) i := by
      ext i
      simp [hp]
    rw [this, quartic_form_mul, h, mul_zero]

theorem transfer {hK6 k L L' R : Type} [Field hK6] [Field k] [Field L] [Algebra k L] [Field L']
    [Algebra ℂ L'] [CommRing R] [Algebra hK6 R] (φ : R →+* L) (ψ : R →+* L') (σ : hK6 →+* k)
    (e : hK6 →+* ℂ) (hφ : ∀ c, φ (algebraMap hK6 R c) = algebraMap k L (σ c))
    (hψ : ∀ c, ψ (algebraMap hK6 R c) = algebraMap ℂ L' (e c))
    (hKer : ∀ r, φ r = 0 ↔ ψ r = 0)
    (hLin2 : ∀ r s (c : ℂ), ψ s ≠ 0 → ψ r = algebraMap ℂ L' c * ψ s → ∃ c0, c = e c0)
    (hC : IsCurveFunctionField ℂ L') (hg : genus2 ℂ L' ≤ 1) (hP : LowGenusPowerOcticOver ℂ) (N : ℕ) (hN : 7 ≤ N)
    (α : Fin 4 → R) (hm : HasTranscendentalRatio k fun i => φ (α i)) (hp : NondegenerateZeroSum fun i => φ (α i) ^ N) :
    OnPermutedOctic fun i => φ (α i) ^ N := by
  have hk : ∀ r r', φ r = φ r' ↔ ψ r = ψ r' := fun r r' => by
    rw [← sub_eq_zero, ← map_sub, hKer, map_sub, sub_eq_zero]
  obtain ⟨h1, h2, h3⟩ := hp
  have hp' : NondegenerateZeroSum fun i => ψ (α i) ^ N := by
    refine ⟨?_, fun i hi => h2 i ?_, fun i j hij hs => h3 i j hij ?_⟩
    · have : φ (∑ i, α i ^ N) = 0 := by simpa using h1
      simpa using (hKer _).1 this
    · have : ψ (α i ^ N) = 0 := by simpa using hi
      simpa using (hKer _).2 this
    · have : ψ (α i ^ N + α j ^ N) = 0 := by simpa using hs
      simpa using (hKer _).2 this
  have hm' : HasTranscendentalRatio ℂ fun i => ψ (α i) := by
    obtain ⟨i, j, hij⟩ := hm
    refine ⟨i, j, fun halg => hij ?_⟩
    obtain ⟨c, hc⟩ := hC.2 _ halg
    have hj : ψ (α j) ≠ 0 := fun h0 =>
      hp'.2.1 j (by beta_reduce; rw [h0]; exact zero_pow (by omega))
    have hr : ψ (α i) = algebraMap ℂ L' c * ψ (α j) := by rw [hc, div_mul_cancel₀ _ hj]
    obtain ⟨c0, rfl⟩ := hLin2 _ _ _ hj hr
    have : ψ (α i) = ψ (algebraMap hK6 R c0 * α j) := by rw [map_mul, hψ, hr]
    rw [← hk, map_mul, hφ] at this
    have hj' : φ (α j) ≠ 0 := fun h0 => h2 j (by beta_reduce; rw [h0]; exact zero_pow (by omega))
    beta_reduce
    rw [this, mul_div_cancel_right₀ _ hj']
    exact isAlgebraic_algebraMap _
  obtain ⟨j, hj⟩ := hP L' N (fun i => ψ (α i)) hN hC hg hm' hp'
  refine ⟨j, ?_⟩
  have key : ∀ {S : Type} [CommRing S] (g : R →+* S), planeOcticForm ((fun i => g (α i) ^ N) ∘ swapOneSucc j) =
      g (planeOcticForm ((fun i => α i ^ N) ∘ swapOneSucc j)) := by
    intro S _ g
    rw [← quartic_form_map2]
    congr 1
    ext i
    simp
  rw [key] at hj ⊢
  exact (hKer _).2 hj

theorem scalar_descends {hK6 : Type} [Field hK6] (e : hK6 →+* ℂ) (P Q : hK6[X]) (c : ℂ) (hQ : Q ≠ 0)
    (h : P.map e = C c * Q.map e) : ∃ c0, c = e c0 := by
  obtain ⟨n, hn⟩ : ∃ n, Q.coeff n ≠ 0 := by
    by_contra h'
    exact hQ (Polynomial.ext fun n => by simpa using not_exists_not.1 h' n)
  refine ⟨P.coeff n / Q.coeff n, ?_⟩
  have := congrArg (fun p => p.coeff n) h
  simp only [coeff_map, coeff_C_mul] at this
  rw [map_div₀, this, mul_div_cancel_right₀ _ ((map_ne_zero e).2 hn)]

theorem ratio_scalar_descends {hK6 L' : Type} [Field hK6] [Field L'] [Algebra ℂ L'] (e : hK6 →+* ℂ) (hAtZero3 : hK6[X])
    {t' y' : L'} (hD : PadicCubicGrowth.QuadraticPolynomialModel (hAtZero3.map e) t' y') (r s : hK6[X][X]) (c : ℂ)
    (hs : ev ((algebraMap ℂ L').comp e) t' y' s ≠ 0)
    (h : ev ((algebraMap ℂ L').comp e) t' y' r =
      algebraMap ℂ L' c * ev ((algebraMap ℂ L').comp e) t' y' s) : ∃ c0, c = e c0 := by
  have hy : y' ^ 2 = hAtZero3.eval₂ ((algebraMap ℂ L').comp e) t' := (isGeneric_of_cover hD e hAtZero3 rfl).1
  rw [ev_eq_modByMonic hy] at h hs
  rw [ev_eq_modByMonic hy] at h
  generalize (r %ₘ (X ^ 2 - C hAtZero3)).coeff 0 = A1 at h
  generalize (r %ₘ (X ^ 2 - C hAtZero3)).coeff 1 = hBOne at h
  generalize (s %ₘ (X ^ 2 - C hAtZero3)).coeff 0 = A2 at h hs
  generalize (s %ₘ (X ^ 2 - C hAtZero3)).coeff 1 = hMonoParams at h hs
  simp only [← eval₂_map, ← aeval_def] at h hs
  have := linear_independent_of_cover hD (A1.map e - C c * A2.map e) (hBOne.map e - C c * hMonoParams.map e) (by
    simp only [map_sub, map_mul, aeval_C]
    linear_combination h)
  by_cases hA : A2 = 0
  · have hB : hMonoParams ≠ 0 := by
      rintro rfl
      apply hs
      simp [hA]
    exact scalar_descends e hBOne hMonoParams c hB (sub_eq_zero.1 this.2)
  · exact scalar_descends e A1 A2 c hA (sub_eq_zero.1 this.1)

theorem exists_complex_cover {hK6 : Type} [Field hK6] (e : hK6 →+* ℂ) (hAtZero3 : hK6[X]) (hsq : Squarefree (hAtZero3.map e))
    (hdeg : (hAtZero3.map e).natDegree = 3) (hHeightEq3 : QuadraticModelGenusFormula) (hCAux7 : CurveFunctionFieldLift) :
    ∃ (L' : Type) (_ : Field L') (_ : Algebra ℂ L') (t' y' : L'), IsCurveFunctionField ℂ L' ∧
      genus2 ℂ L' ≤ 1 ∧ PadicCubicGrowth.QuadraticPolynomialModel (hAtZero3.map e) t' y' := by
  obtain ⟨L', _, _, t', y', hC, hD⟩ := hCAux7 ℂ (hAtZero3.map e) hsq (by omega)
  refine ⟨L', _, _, t', y', hC, ?_, hD⟩
  rw [hHeightEq3 ℂ L' (hAtZero3.map e) t' y' hsq (by omega) hD, hdeg]

theorem adjoin_eq_ev {k L : Type} [Field k] [Field L] [Algebra k L] (t y : L) (z : L)
    (hz : z ∈ Algebra.adjoin k {t, y}) : ∃ G : k[X][X], z = ev (algebraMap k L) t y G := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact ⟨C X, by simp [ev]⟩
    · rw [Set.mem_singleton_iff.1 hx]
      exact ⟨X, by simp [ev]⟩
  | algebraMap r => exact ⟨C (C r), by simp [ev]⟩
  | add x y' _ _ hx hy =>
    obtain ⟨G, rfl⟩ := hx
    obtain ⟨H, rfl⟩ := hy
    exact ⟨G + H, by rw [map_add]⟩
  | mul x y' _ _ hx hy =>
    obtain ⟨G, rfl⟩ := hx
    obtain ⟨H, rfl⟩ := hy
    exact ⟨G * H, by rw [map_mul]⟩

theorem exists_quotient_repr {k L : Type} [Field k] [Field L] [Algebra k L] {f : k[X]} {t y : L}
    (hD : PadicCubicGrowth.QuadraticPolynomialModel f t y) (x : L) : ∃ G D : k[X][X],
      x = ev (algebraMap k L) t y G / ev (algebraMap k L) t y D := by
  have hx : x ∈ k⟮t, y⟯ := by rw [hD.2.1]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  obtain ⟨G, rfl⟩ := adjoin_eq_ev t y r hr
  obtain ⟨D, rfl⟩ := adjoin_eq_ev t y s hs
  exact ⟨G, D, rfl⟩

theorem common_denominator {A L : Type} [CommRing A] [Field L] (g : A →+* L) (a : Fin 4 → L)
    (h0 : ∀ i, a i ≠ 0) (hr : ∀ i, ∃ r s, a i = g r / g s) :
    ∃ (lam : L) (G : Fin 4 → A), lam ≠ 0 ∧ ∀ i, a i = lam * g (G i) := by
  choose r s hrs using hr
  have hs : ∀ i, g (s i) ≠ 0 := fun i h => h0 i (by rw [hrs i, h, div_zero])
  have hP : ∀ i, ∏ j ∈ Finset.univ.erase i, g (s j) ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.2 fun j _ => hs j
  refine ⟨(∏ j, g (s j))⁻¹, fun i => r i * ∏ j ∈ Finset.univ.erase i, s j,
    inv_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => hs j), fun i => ?_⟩
  rw [hrs i, map_mul, map_prod, ← Finset.mul_prod_erase Finset.univ (fun j => g (s j))
    (Finset.mem_univ i)]
  have := hs i
  have := hP i
  field_simp

theorem poly_descends_subfield {k : Type} [Field k] (hK6 : Subfield k) (P : k[X]) (h : ∀ n, P.coeff n ∈ hK6) :
    ∃ P0 : hK6[X], P0.map hK6.subtype = P := by
  have : P ∈ lifts hK6.subtype := (lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, h n⟩, rfl⟩
  exact (mem_lifts _).1 this

theorem bipoly_descends_subfield {k : Type} [Field k] (hK6 : Subfield k) (G : k[X][X])
    (h : ∀ n m, (G.coeff n).coeff m ∈ hK6) :
    ∃ hG7 : hK6[X][X], hG7.map (mapRingHom hK6.subtype) = G := by
  have : G ∈ lifts (mapRingHom hK6.subtype) := (lifts_iff_coeff_lifts _).2 fun n => by
    obtain ⟨P, hP⟩ := poly_descends_subfield hK6 (G.coeff n) (h n)
    exact ⟨P, hP⟩
  exact (mem_lifts _).1 this

theorem trivial_of_elliptic_cover (hHeightEq3 : QuadraticModelGenusFormula) (hCAux7 : CurveFunctionFieldLift) (hTrans : LowGenusPowerOcticOver ℂ) {k L : Type} [Field k]
    [CharZero k] [Field L] [Algebra k L] (N : ℕ) (a : Fin 4 → L) (hN : 7 ≤ N) (f : k[X])
    (t y : L) (hsq : Squarefree f) (hdeg : f.natDegree = 3) (hD : PadicCubicGrowth.QuadraticPolynomialModel f t y)
    (hm : HasTranscendentalRatio k a) (hp : NondegenerateZeroSum fun i => a i ^ N) : OnPermutedOctic fun i => a i ^ N := by
  have h0 : ∀ i, a i ≠ 0 := fun i hi =>
    hp.2.1 i (by beta_reduce; rw [hi]; exact zero_pow (by omega))
  obtain ⟨lam, G, hl, hG⟩ := common_denominator (ev (algebraMap k L) t y) a h0 (fun i => exists_quotient_repr hD (a i))
  set S : Set k := Set.range (fun p : Fin 4 × ℕ × ℕ => ((G p.1).coeff p.2.1).coeff p.2.2) ∪
    Set.range f.coeff
  have hS : S.Countable := (Set.countable_range _).union (Set.countable_range _)
  set hK6 := Subfield.closure S
  obtain ⟨e⟩ := countable_subfield_embeds_complex S hS
  have hmem : ∀ x ∈ S, x ∈ hK6 := fun x hx => Subfield.subset_closure hx
  choose hG7 hGNonneg using fun i =>
    bipoly_descends_subfield hK6 (G i) fun n m => hmem _ (Set.mem_union_left _ ⟨(i, n, m), rfl⟩)
  obtain ⟨hAtZero3, hfNeZero2⟩ := poly_descends_subfield hK6 f fun n => hmem _ (Set.mem_union_right _ ⟨n, rfl⟩)
  have hsep : hAtZero3.Separable := (separable_map hK6.subtype).1
    (hfNeZero2 ▸ PerfectField.separable_iff_squarefree.2 hsq)
  have hPolyProp : Squarefree (hAtZero3.map e) := ((separable_map e).2 hsep).squarefree
  have hMapDegree3 : (hAtZero3.map e).natDegree = 3 := by
    rw [natDegree_map, ← natDegree_map hK6.subtype, hfNeZero2, hdeg]
  obtain ⟨L', _, _, t', y', hC, hg, hD'⟩ := exists_complex_cover e hAtZero3 hPolyProp hMapDegree3 hHeightEq3 hCAux7
  have hGood := isGeneric_of_cover hD hK6.subtype hAtZero3 hfNeZero2
  have hGenericAux3 := isGeneric_of_cover hD' e hAtZero3 rfl
  have hb : ∀ i, a i = lam * ev ((algebraMap k L).comp hK6.subtype) t y (hG7 i) := fun i => by
    rw [hG i, ← hGNonneg i, ev_map_eq_ev_comp]
  obtain ⟨s1, s2, hSumEstimate3⟩ := scale_transfer_props (k := k) N a _ lam hl hb
  refine hSumEstimate3 (transfer (ev ((algebraMap k L).comp hK6.subtype) t y)
    (ev ((algebraMap ℂ L').comp e) t' y') hK6.subtype e ?_ ?_ (target_matches hGood hGenericAux3) (ratio_scalar_descends e hAtZero3 hD')
    hC hg hTrans N hN hG7 (s1 hm) (s2 hp))
  · intro c
    simp [ev, Polynomial.algebraMap_apply]
  · intro c
    simp [ev, Polynomial.algebraMap_apply]

theorem trivial_of_rational (hHeightEq3 : QuadraticModelGenusFormula) (hCAux7 : CurveFunctionFieldLift) (hTrans : LowGenusPowerOcticOver ℂ) {k L : Type} [Field k]
    [CharZero k] [Field L] [Algebra k L] (N : ℕ) (a : Fin 4 → L) (hN : 7 ≤ N) (t : L)
    (ht : k⟮t⟯ = ⊤) (hm : HasTranscendentalRatio k a) (hp : NondegenerateZeroSum fun i => a i ^ N) :
    OnPermutedOctic fun i => a i ^ N := by
  have h0 : ∀ i, a i ≠ 0 := fun i hi =>
    hp.2.1 i (by beta_reduce; rw [hi]; exact zero_pow (by omega))
  have hBounds2 : ∀ x : L, x ∈ k⟮t⟯ := fun x => by rw [ht]; trivial
  have hStepError : Transcendental k t := by
    intro halg
    have := IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
    obtain ⟨i, j, hij⟩ := hm
    apply hij
    exact IntermediateField.isAlgebraic_iff.1
      (Algebra.IsAlgebraic.isAlgebraic (⟨_, hBounds2 (a i / a j)⟩ : k⟮t⟯))
  have hrep : ∀ i, ∃ r s : k[X], a i = eval₂RingHom (algebraMap k L) t r /
      eval₂RingHom (algebraMap k L) t s := fun i => by
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k _).1 (hBounds2 (a i))
    exact ⟨r, s, by rw [hrs, aeval_def, aeval_def]; rfl⟩
  obtain ⟨lam, G, hl, hG⟩ := common_denominator (eval₂RingHom (algebraMap k L) t) a h0 hrep
  set S : Set k := Set.range (fun p : Fin 4 × ℕ => (G p.1).coeff p.2)
  have hS : S.Countable := Set.countable_range _
  set hK6 := Subfield.closure S
  obtain ⟨e⟩ := countable_subfield_embeds_complex S hS
  choose hG7 hGNonneg using fun i => poly_descends_subfield hK6 (G i) fun n => Subfield.subset_closure ⟨(i, n), rfl⟩
  set hAtZero3 : hK6[X] := X ^ 3 - C 1
  have hfC : hAtZero3.map e = X ^ 3 - C 1 := by simp [hAtZero3]
  have hPolyProp : Squarefree (hAtZero3.map e) := by
    rw [hfC]
    exact (separable_X_pow_sub_C (1 : ℂ) (by norm_num) one_ne_zero).squarefree
  have hMapDegree3 : (hAtZero3.map e).natDegree = 3 := by rw [hfC, natDegree_X_pow_sub_C]
  obtain ⟨L', _, _, t', y', hC, hg, hD'⟩ := exists_complex_cover e hAtZero3 hPolyProp hMapDegree3 hHeightEq3 hCAux7
  have hGenericAux3 := isGeneric_of_cover hD' e hAtZero3 rfl
  let φ : hK6[X] →+* L := eval₂RingHom ((algebraMap k L).comp hK6.subtype) t
  let ψ : hK6[X] →+* L' := eval₂RingHom ((algebraMap ℂ L').comp e) t'
  have hb : ∀ i, a i = lam * φ (hG7 i) := fun i => by
    rw [hG i, ← hGNonneg i]
    simp [φ, eval₂_map]
  have hKer : ∀ r, φ r = 0 ↔ ψ r = 0 := by
    intro r
    have h1 : φ r = 0 ↔ r = 0 := by
      constructor
      · intro h
        by_contra hr
        apply hStepError
        refine ⟨r.map hK6.subtype, (Polynomial.map_ne_zero_iff hK6.subtype.injective).2 hr, ?_⟩
        rw [aeval_def, eval₂_map]
        exact h
      · rintro rfl
        simp
    have h2 : ψ r = 0 ↔ r = 0 := by
      constructor
      · intro h
        exact (hGenericAux3.2 r 0 (by simpa [ψ] using h)).1
      · rintro rfl
        simp
    rw [h1, h2]
  have hLin2 : ∀ r s (c : ℂ), ψ s ≠ 0 → ψ r = algebraMap ℂ L' c * ψ s → ∃ c0, c = e c0 :=
    fun r s c hs h => ratio_scalar_descends e hAtZero3 hD' (C r) (C s) c (by simpa [ev, ψ] using hs)
      (by simpa [ev, ψ] using h)
  obtain ⟨s1, s2, hSumEstimate3⟩ := scale_transfer_props (k := k) N a _ lam hl hb
  exact hSumEstimate3 (transfer φ ψ hK6.subtype e (fun c => by simp [φ]) (fun c => by simp [ψ]) hKer hLin2
    hC hg hTrans N hN hG7 (s1 hm) (s2 hp))

end genus_le_one_case

theorem genus_le_one_case : LowGenusOcticFromComplexCase := by
  intro hSetAux hHeightEq3 hCAux7 hTrans k _ _ _ L _ _ N a hN hReduction hgen hm hp
  rcases hSetAux k L hReduction hgen with ⟨t, ht⟩ | ⟨f, t, y, hsq, hdeg, hD⟩
  · exact genus_le_one_case.trivial_of_rational hHeightEq3 hCAux7 hTrans N a hN t ht hm hp
  · exact genus_le_one_case.trivial_of_elliptic_cover hHeightEq3 hCAux7 hTrans N a hN f t y hsq hdeg hD hm hp

end ArithmeticCore.PlaneOctic2
