/- Reading edition
Constructs a homogeneous scheme from a valuation scaling law, proves that positive
iterates preserve its defining properties, and transfers quotients of iterates to the
original scheme.
-/

import Mathlib
import P.AdditionalResults.V.ValuationBoundsAndJoinCorrespondence
import P.AdditionalResults.V.ValuationBoundedGradedSubspaces

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext
open MvPolynomial IntermediateField Filter ArithmeticBackground
noncomputable section

section exists_veronese_generators
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem exists_homogeneous_section_generators [IsAlgClosed k] [CharZero k] {ι : Type} [Fintype ι] (a : ι → Ω) (ha : a ≠ 0)
    [FiniteDimensional (adjoin k (embed2 a)) Ω] :
    ∃ r : ℕ, 0 < r ∧ ∃ (n M : ℕ) (q : Fin n ⊕ Fin M → Ω), 0 < n ∧
      (∀ s, s ∈ Submodule.span k (Set.range q) ↔ s ∈ valuationBoundedElements k a r) ∧ adjoin k (embed2 q) = ⊤ ∧
      (∀ (m : ℕ) (P : MvPolynomial (Fin n) k), P.IsHomogeneous m → aeval (q ∘ Sum.inl) P = 0 → P = 0) ∧
      (∀ O : ValuationSubring Ω, Over k O → maxValuation2 O (q ∘ Sum.inl) = maxValuation2 O q) ∧
      ∀ (j : ℕ) (s : Ω), s ∈ valuationBoundedElements k a (r * j) →
        ∃ P : MvPolynomial (Fin n ⊕ Fin M) k, P.IsHomogeneous j ∧ aeval q P = s :=
  BoundContext.Generation2.exists_veronese_generators a ha

theorem comap_valuation_le_iff8 (f : Ω →+* Ω) (O : ValuationSubring Ω) (a b : Ω) :
    (O.comap f).valuation a ≤ (O.comap f).valuation b ↔ O.valuation (f a) ≤ O.valuation (f b) := by
  by_cases hb : b = 0
  · subst hb
    simp only [map_zero, le_zero_iff, Valuation.zero_iff]
    exact (map_eq_zero f).symm
  · have hfb : f b ≠ 0 := (map_ne_zero f).2 hb
    have h1 : ∀ (A : ValuationSubring Ω) (x y : Ω), y ≠ 0 →
        (A.valuation x ≤ A.valuation y ↔ x / y ∈ A) := by
      intro A x y hy
      rw [← ValuationSubring.valuation_le_one_iff, Valuation.map_div]
      have hValNe : A.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
      have hpos : 0 < A.valuation y := by
        first
          | exact zero_lt_iff.2 hValNe
          | exact pos_iff_ne_zero.2 hValNe
          | exact lt_of_le_of_ne zero_le' (Ne.symm hValNe)
      exact (div_le_one₀ hpos).symm
    rw [h1 _ a b hb, h1 O (f a) (f b) hfb, ValuationSubring.mem_comap, map_div₀]

theorem over_comap_algHom (φ : Ω →ₐ[k] Ω) (O : ValuationSubring Ω) (hO : Over k O) :
    Over k (O.comap (φ : Ω →+* Ω)) := by
  intro c
  rw [ValuationSubring.mem_comap]
  show φ (algebraMap k Ω c) ∈ O
  rw [φ.commutes]
  exact hO c

theorem exists_simultaneous_valuation_max {ι : Type} [Fintype ι] (f : Ω →+* Ω) (O : ValuationSubring Ω) (x : ι → Ω) :
    ∃ e : Ω, (O.comap f).valuation e = maxValuation2 (O.comap f) x ∧ O.valuation (f e) = maxValuation2 O (f ∘ x) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨0, ?_, ?_⟩
    · show _ = Finset.univ.sup _
      rw [Finset.univ_eq_empty, Finset.sup_empty, map_zero]
      exact le_antisymm zero_le' bot_le
    · show _ = Finset.univ.sup _
      rw [Finset.univ_eq_empty, Finset.sup_empty, map_zero, map_zero]
      exact le_antisymm zero_le' bot_le
  · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset ι) Finset.univ_nonempty
        (fun i => (O.comap f).valuation (x i))
    refine ⟨x j, hj.symm, ?_⟩
    apply le_antisymm
    · exact Finset.le_sup (f := fun i => O.valuation ((f ∘ x) i)) (Finset.mem_univ j)
    · apply Finset.sup_le
      intro i _
      have hle : (O.comap f).valuation (x i) ≤ (O.comap f).valuation (x j) := by
        rw [← hj]
        exact Finset.le_sup (f := fun i => (O.comap f).valuation (x i)) (Finset.mem_univ i)
      exact (comap_valuation_le_iff8 f O _ _).1 hle

theorem valuation_map_le_sup_pow_of_comap {ι : Type} [Fintype ι] (f : Ω →+* Ω) (O : ValuationSubring Ω) (a : ι → Ω) (r : ℕ) (x : Ω)
    (hx : (O.comap f).valuation x ≤ maxValuation2 (O.comap f) a ^ r) : O.valuation (f x) ≤ maxValuation2 O (f ∘ a) ^ r := by
  obtain ⟨e, he, hOneLeE4⟩ := exists_simultaneous_valuation_max f O a
  rw [← he, ← map_pow (O.comap f).valuation] at hx
  rw [← hOneLeE4, ← map_pow O.valuation, ← map_pow f]
  exact (comap_valuation_le_iff8 f O _ _).1 hx

theorem valuation_sup_map_eq_pow_of_comap {ι σ : Type} [Fintype ι] [Fintype σ] (f : Ω →+* Ω) (O : ValuationSubring Ω) (a : ι → Ω)
    (q : σ → Ω) (r : ℕ) (h : maxValuation2 (O.comap f) q = maxValuation2 (O.comap f) a ^ r) :
    maxValuation2 O (f ∘ q) = maxValuation2 O (f ∘ a) ^ r := by
  obtain ⟨e, he, hOneLeE4⟩ := exists_simultaneous_valuation_max f O a
  obtain ⟨e2, hE2Val, hE2Rest⟩ := exists_simultaneous_valuation_max f O q
  rw [← he, ← hE2Val, ← map_pow (O.comap f).valuation] at h
  rw [← hOneLeE4, ← hE2Rest, ← map_pow O.valuation, ← map_pow f]
  exact le_antisymm ((comap_valuation_le_iff8 f O _ _).1 h.le) ((comap_valuation_le_iff8 f O _ _).1 h.ge)

theorem valuation_sup_mul_right {σ : Type} [Fintype σ] (O : ValuationSubring Ω) (x : σ → Ω) (c : Ω) :
    maxValuation2 O (fun i => x i * c) = maxValuation2 O x * O.valuation c := by
  unfold maxValuation2
  simp only [Valuation.map_mul]
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · rw [Finset.univ_eq_empty, Finset.sup_empty, Finset.sup_empty]
    have hb : (⊥ : O.ValueGroup) = 0 := le_antisymm bot_le zero_le'
    rw [hb, zero_mul]
  · apply le_antisymm
    · apply Finset.sup_le
      intro i _
      have hle := Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ i)
      first
        | exact mul_le_mul' hle (le_refl _)
        | exact mul_le_mul_of_nonneg_right hle zero_le'
        | exact mul_le_mul_right hle _
    · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset σ) Finset.univ_nonempty
        (fun i => O.valuation (x i))
      rw [hj]
      exact Finset.le_sup (f := fun i => O.valuation (x i) * O.valuation c) (Finset.mem_univ j)

theorem normalized_image_mem_section_space {ι σ : Type} [Fintype ι] [Fintype σ] (φ : Ω →ₐ[k] Ω) {a : ι → Ω} {g : Ω} (hg : g ≠ 0) {d r : ℕ}
    {q : σ → Ω} (h : ∀ O : ValuationSubring Ω, Over k O → maxValuation2 O (φ ∘ a) = maxValuation2 O a ^ d * O.valuation g)
    (hq : ∀ s, s ∈ Submodule.span k (Set.range q) ↔ s ∈ valuationBoundedElements k a r) (i : σ) :
    φ (q i) * (g ^ r)⁻¹ ∈ valuationBoundedElements k a (r * d) := by
  intro O hO
  have hOver11 := over_comap_algHom φ O hO
  have hqMem : q i ∈ valuationBoundedElements k a r := (hq (q i)).1 (Submodule.subset_span ⟨i, rfl⟩)
  have h1 : O.valuation (φ (q i)) ≤ maxValuation2 O (φ ∘ a) ^ r :=
    valuation_map_le_sup_pow_of_comap (φ : Ω →+* Ω) O a r (q i) (hqMem _ hOver11)
  rw [h O hO] at h1
  have hg0 : O.valuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  calc O.valuation (φ (q i) * (g ^ r)⁻¹) = O.valuation (φ (q i)) * (O.valuation g ^ r)⁻¹ := by
        rw [Valuation.map_mul, map_inv₀, map_pow]
    _ ≤ (maxValuation2 O a ^ d * O.valuation g) ^ r * (O.valuation g ^ r)⁻¹ := by
        first
          | exact mul_le_mul' h1 (le_refl _)
          | exact mul_le_mul_of_nonneg_right h1 zero_le'
          | exact mul_le_mul_right h1 _
    _ = maxValuation2 O a ^ (r * d) := by
        rw [mul_pow, ← pow_mul, mul_assoc, mul_inv_cancel₀ (pow_ne_zero r hg0), mul_one, mul_comm d r]

theorem valuation_sup_normalized_image {ι σ : Type} [Fintype ι] [Fintype σ] (φ : Ω →ₐ[k] Ω) {a : ι → Ω} {g : Ω} (hg : g ≠ 0) {d r : ℕ}
    {q : σ → Ω} (h : ∀ O : ValuationSubring Ω, Over k O → maxValuation2 O (φ ∘ a) = maxValuation2 O a ^ d * O.valuation g)
    (hq : ∀ s, s ∈ Submodule.span k (Set.range q) ↔ s ∈ valuationBoundedElements k a r) (O : ValuationSubring Ω) (hO : Over k O) :
    maxValuation2 O (fun i => φ (q i) * (g ^ r)⁻¹) = maxValuation2 O q ^ d := by
  have hOver11 := over_comap_algHom φ O hO
  have hv' : maxValuation2 (O.comap (φ : Ω →+* Ω)) q = maxValuation2 (O.comap (φ : Ω →+* Ω)) a ^ r := max_valuation_eq_pow_of_span_eq hq _ hOver11
  have hφ : maxValuation2 O (φ ∘ q) = maxValuation2 O (φ ∘ a) ^ r := valuation_sup_map_eq_pow_of_comap (φ : Ω →+* Ω) O a q r hv'
  have hWitness : maxValuation2 O q = maxValuation2 O a ^ r := max_valuation_eq_pow_of_span_eq hq O hO
  have hg0 : O.valuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hmul : maxValuation2 O (fun i => φ (q i) * (g ^ r)⁻¹) = maxValuation2 O (φ ∘ q) * O.valuation ((g ^ r)⁻¹) :=
    valuation_sup_mul_right O (φ ∘ q) _
  rw [hmul, hφ, h O hO, hWitness, map_inv₀, map_pow, mul_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero r hg0), mul_one,
    ← pow_mul, ← pow_mul, mul_comm d r]

theorem exists_scheme_of_valuation_scaling [IsAlgClosed k] [CharZero k] {ι : Type} [Fintype ι] (φ : Ω →ₐ[k] Ω) (a : ι → Ω) (ha : a ≠ 0)
    (g : Ω) (hg : g ≠ 0) (d : ℕ) (hd : 2 ≤ d) [FiniteDimensional (adjoin k (embed2 a)) Ω]
    (h : ∀ O : ValuationSubring Ω, Over k O → maxValuation2 O (φ ∘ a) = maxValuation2 O a ^ d * O.valuation g) :
    ∃ (T : Scheme2 k) (q : T.ι → Ω) (r : ℕ), T.d = d ∧ 0 < r ∧ adjoin k (embed2 q) = ⊤ ∧
      (∀ (m : ℕ) (P : T.R), P.IsHomogeneous m → (P ∈ T.I ↔ aeval q P = 0)) ∧ φ ∘ q = g ^ r • T.map_mem2 q ∧
      ∀ s : Ω, s ∈ Submodule.span k (Set.range q) ↔
        ∀ O : ValuationSubring Ω, Over k O → O.valuation s ≤ maxValuation2 O a ^ r := by
  obtain ⟨r, hr, n, M, q, hn, hq, htop, hind, hint, hgen⟩ := exists_homogeneous_section_generators (k := k) a ha
  have hWitness : ∀ O : ValuationSubring Ω, Over k O → maxValuation2 O q = maxValuation2 O a ^ r := fun O hO => max_valuation_eq_pow_of_span_eq hq O hO
  have hF : ∀ i, ∃ P : MvPolynomial (Fin n ⊕ Fin M) k, P.IsHomogeneous d ∧ aeval q P = φ (q i) * (g ^ r)⁻¹ :=
    fun i => hgen d _ (normalized_image_mem_section_space φ hg h hq i)
  choose F hDiff hLeFloor using hF
  have hnorm : ∀ (j : ℕ) (s : Ω), (∀ O : ValuationSubring Ω, Over k O → O.valuation s ≤ maxValuation2 O q ^ j) →
      ∃ P : MvPolynomial (Fin n ⊕ Fin M) k, P.IsHomogeneous j ∧ aeval q P = s := by
    intro j s hs
    apply hgen j s
    intro O hO
    have hs' := hs O hO
    rwa [hWitness O hO, ← pow_mul] at hs'
  have hbase : ∀ O : ValuationSubring Ω, Over k O → maxValuation2 O (fun i => aeval q (F i)) = maxValuation2 O q ^ d := by
    intro O hO
    simp only [hLeFloor]
    exact valuation_sup_normalized_image φ hg h hq O hO
  have hmaps : ∀ (m : ℕ) (P : MvPolynomial (Fin n ⊕ Fin M) k), P.IsHomogeneous m → aeval q P = 0 →
      aeval (fun i => aeval q (F i)) P = 0 := by
    intro m P hP h0
    have e : (fun i => aeval q (F i)) = fun i => (g ^ r)⁻¹ * φ (q i) := by
      funext i
      rw [hLeFloor, mul_comm]
    have hAevalComp : aeval (fun i => φ (q i)) P = φ (aeval q P) := by
      rw [← MvPolynomial.comp_aeval]
      rfl
    rw [e, aeval_smul_of_homogeneous11 hP, hAevalComp, h0, map_zero, mul_zero]
  refine ⟨schemeOfPoint q d hd hn F hDiff hind hint hnorm hbase hmaps, q, r, rfl, hr, htop, ?_, ?_, ?_⟩
  · intro m P hP
    exact mem_vanishing_ideal_iff_of_homogeneous q hP
  · funext i
    have e : g ^ r * aeval q (F i) = φ (q i) := by
      rw [hLeFloor i, mul_comm, mul_assoc, inv_mul_cancel₀ (pow_ne_zero r hg), mul_one]
    exact e.symm
  · intro s
    exact hq s

end exists_veronese_generators

section SpecializationSetup
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

def iterateCoordinates (S : Scheme2 k) (b : ℕ) (i : S.ι) : S.R := (bind₁ S.F)^[b] (X i)


theorem aeval_iterate_bind (S : Scheme2 k) (b : ℕ) {Ω' : Type} [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') (P : S.R) :
    aeval y ((bind₁ S.F)^[b] P) = aeval (S.map_mem2^[b] y) P := by
  induction b generalizing y with
  | zero => rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply', aeval_bind₁, Function.iterate_succ_apply]
    exact ih (S.map_mem2 y)

theorem isHomogeneous_bind {σ : Type} (F : σ → MvPolynomial σ k) {d m : ℕ} (hF : ∀ i, (F i).IsHomogeneous d)
    (P : MvPolynomial σ k) (hP : P.IsHomogeneous m) : (bind₁ F P).IsHomogeneous (d * m) := by
  have h := hP.eval₂ (algebraMap k (MvPolynomial σ k)) F
    (fun r => by rw [MvPolynomial.algebraMap_eq]; exact isHomogeneous_C σ r) hF
  show (aeval F P).IsHomogeneous (d * m)
  rw [aeval_def]
  exact h

theorem bind_iterateCoordinates (S : Scheme2 k) (b : ℕ) (P : S.R) : bind₁ (iterateCoordinates S b) P = (bind₁ S.F)^[b] P := by
  induction b generalizing P with
  | zero =>
    show bind₁ (fun i => (X i : S.R)) P = P
    rw [bind₁_X_left]
    rfl
  | succ b ih =>
    have e : iterateCoordinates S (b + 1) = fun i => bind₁ S.F (iterateCoordinates S b i) := by
      funext i
      exact Function.iterate_succ_apply' _ _ _
    rw [e, ← bind₁_bind₁, ih, ← Function.iterate_succ_apply' (bind₁ S.F) b P]

theorem iterate_bind_mem_ideal (S : Scheme2 k) (b : ℕ) (P : S.R) (hP : P ∈ S.I) : (bind₁ S.F)^[b] P ∈ S.I := by
  induction b with
  | zero => exact hP
  | succ b ih =>
    rw [Function.iterate_succ_apply']
    exact S.maps _ ih

theorem ideal_le_defectIdeal_map (S : Scheme2 k) {Ω' : Type} [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') (hy : S.I ≤ defectIdeal k y) :
    S.I ≤ defectIdeal k (S.map_mem2 y) := by
  intro P hP
  have h1 : bind₁ S.F P ∈ defectIdeal k y := hy (S.maps P hP)
  rw [defectIdeal, RingHom.mem_ker] at h1 ⊢
  rw [aeval_bind₁] at h1
  exact h1

theorem aeval_iterateCoordinates (S : Scheme2 k) (b : ℕ) {Ω' : Type} [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') :
    (fun i => aeval y (iterateCoordinates S b i)) = S.map_mem2^[b] y := by
  funext i
  show aeval y ((bind₁ S.F)^[b] (X i)) = _
  rw [aeval_iterate_bind, aeval_X]

theorem iterateCoordinates_isHomogeneous (S : Scheme2 k) (b : ℕ) (i : S.ι) : (iterateCoordinates S b i).IsHomogeneous (S.d ^ b) := by
  induction b with
  | zero => exact isHomogeneous_X k i
  | succ b ih =>
    show ((bind₁ S.F)^[b + 1] (X i)).IsHomogeneous (S.d ^ (b + 1))
    rw [Function.iterate_succ_apply', pow_succ, mul_comm]
    exact isHomogeneous_bind S.F S.mapFilt _ ih

theorem bind_iterateCoordinates_mem_ideal (S : Scheme2 k) (b : ℕ) (P : S.R) (hP : P ∈ S.I) : bind₁ (iterateCoordinates S b) P ∈ S.I := by
  rw [bind_iterateCoordinates]
  exact iterate_bind_mem_ideal S b P hP

theorem iterateCoordinates_pole_scaling (S : Scheme2 k) (b : ℕ) (Ω' : Type) [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') (O : ValuationSubring Ω')
    (hO : Over k O) (hy : S.I ≤ defectIdeal k y) :
    max 1 (maxValuation2 O fun i => aeval y (iterateCoordinates S b (.inl i))) = max 1 (maxValuation2 O fun i => y (.inl i)) ^ (S.d ^ b) := by
  have h1 : (fun i => aeval y (iterateCoordinates S b (.inl i))) = fun i => (S.map_mem2^[b] y) (.inl i) := by
    funext i
    exact congrFun (aeval_iterateCoordinates S b y) (.inl i)
  rw [h1]
  clear h1
  induction b generalizing y with
  | zero =>
    rw [pow_zero, pow_one]
    rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply, ih (S.map_mem2 y) (ideal_le_defectIdeal_map S y hy)]
    have hp := S.pole Ω' y O hO hy
    have e : (maxValuation2 O fun i => S.map_mem2 y (.inl i)) = maxValuation2 O fun i => aeval y (S.F (.inl i)) := rfl
    rw [e, hp, ← pow_mul, pow_succ']

def iterateScheme (S : Scheme2 k) (b : ℕ) (hb : 0 < b) : Scheme2 k :=
  { S with
    d := S.d ^ b
    two_le := le_trans S.two_le (Nat.le_self_pow hb.ne' _)
    F := iterateCoordinates S b
    maps := bind_iterateCoordinates_mem_ideal S b
    pole := iterateCoordinates_pole_scaling S b
    mapFilt := iterateCoordinates_isHomogeneous S b }

theorem iterateScheme_map_iterate (S : Scheme2 k) (b : ℕ) (hb : 0 < b) (j : ℕ) {Ω' : Type} [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') :
    (iterateScheme S b hb).map_mem2^[j] y = S.map_mem2^[b * j] y := by
  have happ : ∀ z : S.ι → Ω', (iterateScheme S b hb).map_mem2 z = S.map_mem2^[b] z := fun z => aeval_iterateCoordinates S b z
  induction j generalizing y with
  | zero => rfl
  | succ j ih =>
    show (iterateScheme S b hb).map_mem2^[j] ((iterateScheme S b hb).map_mem2 y) = _
    rw [ih ((iterateScheme S b hb).map_mem2 y), happ, ← Function.iterate_add_apply, show b * (j + 1) = b * j + b by ring]

def quotOfIterate (S : Scheme2 k) (b : ℕ) (hb : 0 < b) (Q : Quot (iterateScheme S b hb)) : Quot S where
  T := Q.T
  b := b * Q.b
  m := Q.m
  b_pos := Nat.mul_pos hb Q.b_pos
  deg := by rw [Q.deg, pow_mul]; rfl
  dim := Q.dim
  D := Q.D
  prime := Q.prime
  left := Q.left
  right := Q.right
  scale := Q.scale
  trdeg := Q.trdeg
  step := fun Ω' _ _ y q h => by
    rw [← iterateScheme_map_iterate S b hb]
    exact Q.step Ω' y q h
  jet_block_map_eq_top := fun Ω' _ _ _ y q hy h => by
    rw [← iterateScheme_map_iterate S b hb] at h
    exact Q.jet_block_map_eq_top Ω' y q hy h
  fibre := Q.fibre

end SpecializationSetup

end
end BoundContext
