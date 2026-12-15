/- Reading edition
Studies the field obtained by adjoining an ε-th root of p to a nonarchimedean subfield,
proving its valuation ring is a complete principal DVR with algebraically closed residue
field, and establishing Galois fixed-field descent.
-/

import Mathlib
import P.PureShimura.R.RamifiedTowersAndGaloisTwisting
set_option autoImplicit false

noncomputable section
namespace PureShimura2.LatticeModel
open Polynomial
section
variable {p : ℕ} (e : Loc p)

theorem valuation_sub_le_max5 (x y : ℂ) : e.v.ν (x - y) ≤ max (e.v.ν x) (e.v.ν y) := by
  have h := e.v.add7 x (-y)
  rwa [← sub_eq_add_neg, AbsoluteValue.map_neg] at h

theorem valuation_add_eq_of_lt2 {x y : ℂ} (h : e.v.ν y < e.v.ν x) : e.v.ν (x + y) = e.v.ν x := by
  apply le_antisymm
  · exact (e.v.add7 x y).trans (max_le le_rfl h.le)
  · have h2 : e.v.ν x ≤ max (e.v.ν (x + y)) (e.v.ν y) := by
      have := valuation_sub_le_max5 e (x + y) y
      rwa [add_sub_cancel_right] at this
    rcases le_max_iff.1 h2 with h3 | h3
    · exact h3
    · exact absurd h3 (not_le.2 h)

theorem valuation_add_eq_max_of_ne {x y : ℂ} (h : e.v.ν x ≠ e.v.ν y) :
    e.v.ν (x + y) = max (e.v.ν x) (e.v.ν y) := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · rw [add_comm, valuation_add_eq_of_lt2 e h1, max_eq_right h1.le]
  · rw [valuation_add_eq_of_lt2 e h1, max_eq_left h1.le]

theorem valuation_sum_le_of_forall_le3 {ι : Type} [DecidableEq ι] (t : ι → ℂ) (B : ℝ) (hB : 0 ≤ B) :
    ∀ s : Finset ι, (∀ i ∈ s, e.v.ν (t i) ≤ B) → e.v.ν (∑ i ∈ s, t i) ≤ B := by
  intro s
  refine Finset.induction_on s ?_ ?_
  · intro _; simpa using hB
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    exact (e.v.add7 _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem valuation_natCast_le_one21 (n : ℕ) : e.v.ν (n : ℂ) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (e.v.add7 _ _).trans (max_le ih (by simp))

theorem valuation_intCast_le_one12 (n : ℤ) : e.v.ν (n : ℂ) ≤ 1 := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact_mod_cast valuation_natCast_le_one21 e m
  · push_cast; rw [AbsoluteValue.map_neg]; exact valuation_natCast_le_one21 e m

theorem valuation_p_eq_inv : e.v.ν (p : ℂ) = (p : ℝ)⁻¹ := e.v.hp.2

theorem valuation_p_pos : 0 < e.v.ν (p : ℂ) := by
  rw [valuation_p_eq_inv e]; exact inv_pos.2 (by exact_mod_cast e.v.hp.1.pos)

theorem valuation_p_lt_one2 : e.v.ν (p : ℂ) < 1 := by
  rw [valuation_p_eq_inv e]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast e.v.hp.1.one_lt)

theorem valuation_natCast_eq_one_of_coprime5 (n : ℕ) (h : n.Coprime p) : e.v.ν (n : ℂ) = 1 := by
  obtain ⟨u, w, huw⟩ := Nat.isCoprime_iff_coprime.2 h
  have h1 : ((u : ℂ) * n + (w : ℂ) * p) = 1 := by exact_mod_cast huw
  apply le_antisymm (valuation_natCast_le_one21 e n)
  have h2 := e.v.add7 ((u : ℂ) * n) ((w : ℂ) * p)
  rw [h1, AbsoluteValue.map_one, AbsoluteValue.map_mul, AbsoluteValue.map_mul] at h2
  have h3 : e.v.ν (w : ℂ) * e.v.ν (p : ℂ) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left (e.v.ν.nonneg _) (valuation_intCast_le_one12 e w)) (valuation_p_lt_one2 e)
  rcases le_max_iff.1 h2 with h4 | h4
  · exact le_trans h4 (mul_le_of_le_one_left (e.v.ν.nonneg _) (valuation_intCast_le_one12 e u))
  · exact absurd h4 (not_le.2 h3)

theorem mem_W_iff_valuation_le_one2 (a : e.K) : a ∈ e.W ↔ e.v.ν (a : ℂ) ≤ 1 := by
  unfold Loc.W; rw [ValuationSubring.mem_comap]; exact e.hMemIff14 _

theorem valuation_eq_one_of_isUnit (b : e.W) (hb : IsUnit b) : e.v.ν ((b : e.K) : ℂ) = 1 := by
  obtain ⟨c, hc⟩ := hb.exists_right_inv
  have h0 : ((b : e.K) : ℂ) * ((c : e.K) : ℂ) = 1 := by
    have := congrArg (fun x : e.W => ((x : e.K) : ℂ)) hc
    simpa using this
  have h1 : e.v.ν ((b : e.K) : ℂ) * e.v.ν ((c : e.K) : ℂ) = 1 := by
    rw [← AbsoluteValue.map_mul, h0, AbsoluteValue.map_one]
  have hb1 := (mem_W_iff_valuation_le_one2 e b).1 b.2
  have hc1 := (mem_W_iff_valuation_le_one2 e c).1 c.2
  have hNonneg6 := e.v.ν.nonneg ((b : e.K) : ℂ)
  have hc0 := e.v.ν.nonneg ((c : e.K) : ℂ)
  apply le_antisymm hb1
  nlinarith

theorem coe_natCast_W : ((p : e.W) : e.K) = (p : e.K) := by simp

theorem exists_valuation_eq_p_pow_of_mem_W (hW : boundedFiberWitnesses) (a : e.W) (ha : a ≠ 0) :
    ∃ n : ℕ, e.v.ν ((a : e.K) : ℂ) = e.v.ν (p : ℂ) ^ n := by
  classical
  obtain ⟨⟨_, hϖ, hmax⟩, ⟨_, hc⟩, -⟩ := hW.2 p e
  have hVarpi2 : (⟨e.ϖ.1, hϖ⟩ : e.W) = (p : e.W) := by
    apply Subtype.ext; rw [coe_natCast_W e]; exact e.hϖ
  rw [hVarpi2] at hmax
  have hmem : ∀ n : ℕ, ∀ x : e.W, x ∈ ((Ideal.span {(p : e.W)}) ^ n • ⊤ : Submodule e.W e.W) ↔
      ∃ b : e.W, b * (p : e.W) ^ n = x := by
    intro n x
    rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  have hex : ∃ n : ℕ, ¬ ∃ b : e.W, b * (p : e.W) ^ n = a := by
    by_contra hNonzero
    push Not at hNonzero
    apply ha
    apply hc.toIsHausdorff.haus'
    intro n
    rw [SModEq.zero, hmem]
    exact hNonzero n
  have hMaxPow : ∃ m, (∃ b : e.W, b * (p : e.W) ^ m = a) ∧ ¬ ∃ b : e.W, b * (p : e.W) ^ (m + 1) = a := by
    by_contra hNonzero
    push Not at hNonzero
    obtain ⟨n, hn⟩ := hex
    have hDivAllPow : ∀ n : ℕ, ∃ b : e.W, b * (p : e.W) ^ n = a := by
      intro n
      induction n with
      | zero => exact ⟨a, by simp⟩
      | succ n ih => exact hNonzero n ih
    exact hn (hDivAllPow n)
  obtain ⟨m, ⟨b, hb⟩, hnot⟩ := hMaxPow
  have hbu : IsUnit b := by
    rw [← IsLocalRing.notMem_maximalIdeal, hmax, Ideal.mem_span_singleton']
    rintro ⟨c, hc'⟩
    apply hnot
    refine ⟨c, ?_⟩
    rw [← hb, ← hc', mul_assoc, ← pow_succ']
  subst hb
  refine ⟨m, ?_⟩
  have := valuation_eq_one_of_isUnit e b hbu
  push_cast
  rw [AbsoluteValue.map_mul, this, one_mul, AbsoluteValue.map_pow]

theorem exists_valuation_eq_p_zpow (hW : boundedFiberWitnesses) (a : e.K) (ha : a ≠ 0) :
    ∃ k : ℤ, e.v.ν (a : ℂ) = e.v.ν (p : ℂ) ^ k := by
  rcases e.W.mem_or_inv_mem a with h | h
  · have h0 : (⟨a, h⟩ : e.W) ≠ 0 := fun h0 => ha (by simpa using congrArg Subtype.val h0)
    obtain ⟨n, hn⟩ := exists_valuation_eq_p_pow_of_mem_W e hW ⟨a, h⟩ h0
    exact ⟨n, by rw [zpow_natCast]; exact hn⟩
  · have h0 : (⟨a⁻¹, h⟩ : e.W) ≠ 0 := fun h0 => inv_ne_zero ha (by simpa using congrArg Subtype.val h0)
    obtain ⟨n, hn⟩ := exists_valuation_eq_p_pow_of_mem_W e hW ⟨a⁻¹, h⟩ h0
    refine ⟨-(n : ℤ), ?_⟩
    have h1 : e.v.ν ((a⁻¹ : e.K) : ℂ) = (e.v.ν (a : ℂ))⁻¹ := by
      rw [Subfield.coe_inv, map_inv₀]
    rw [zpow_neg, zpow_natCast, ← hn]
    change _ = (e.v.ν ((a⁻¹ : e.K) : ℂ))⁻¹
    rw [h1, inv_inv]

theorem valuation_root_pos_lt_one (ε : ℕ) (hε : 0 < ε) (w : ℂ) (hw : e.v.ν w ^ ε = e.v.ν (p : ℂ)) :
    0 < e.v.ν w ∧ e.v.ν w < 1 := by
  have hp1 := valuation_p_lt_one2 e
  have hp0 := valuation_p_pos e
  refine ⟨?_, ?_⟩
  · rcases (e.v.ν.nonneg w).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_pow hε.ne'] at hw; linarith
  · by_contra h
    push Not at h
    have : 1 ≤ e.v.ν w ^ ε := one_le_pow₀ h
    linarith

theorem eq_of_valuation_eq_root_pow (hW : boundedFiberWitnesses) (ε : ℕ) (hε : 0 < ε) (w : ℂ) (hw : e.v.ν w ^ ε = e.v.ν (p : ℂ))
    (a b : ℂ) (ha : a ∈ e.K) (hb : b ∈ e.K) (ha0 : a ≠ 0) (hNonneg6 : b ≠ 0) (i j : ℕ) (hi : i < ε)
    (hj : j < ε) (h : e.v.ν (a * w ^ i) = e.v.ν (b * w ^ j)) : i = j := by
  obtain ⟨k, hk⟩ := exists_valuation_eq_p_zpow e hW ⟨a, ha⟩ (fun h0 => ha0 (by simpa using congrArg Subtype.val h0))
  obtain ⟨l, hl⟩ := exists_valuation_eq_p_zpow e hW ⟨b, hb⟩ (fun h0 => hNonneg6 (by simpa using congrArg Subtype.val h0))
  obtain ⟨h0, h1⟩ := valuation_root_pos_lt_one e ε hε w hw
  change e.v.ν a = _ at hk
  change e.v.ν b = _ at hl
  rw [AbsoluteValue.map_mul, AbsoluteValue.map_mul, AbsoluteValue.map_pow, AbsoluteValue.map_pow,
    hk, hl, ← hw] at h
  have key : ∀ (m : ℤ) (n : ℕ), (e.v.ν w ^ ε) ^ m * e.v.ν w ^ n = e.v.ν w ^ ((ε : ℤ) * m + n) := by
    intro m n
    rw [zpow_add₀ h0.ne', zpow_mul, zpow_natCast, zpow_natCast]
  rw [key, key] at h
  have h2 := zpow_right_injective₀ h0 h1.ne h
  have hi' : (i : ℤ) < ε := by exact_mod_cast hi
  have hj' : (j : ℤ) < ε := by exact_mod_cast hj
  have hINonneg : (0 : ℤ) ≤ i := by positivity
  have hj0 : (0 : ℤ) ≤ j := by positivity
  have hKEqL : k = l := by
    rcases lt_trichotomy k l with hlt | heq | hgt
    · exfalso
      have : (ε : ℤ) * k ≤ ε * l - ε := by nlinarith
      linarith
    · exact heq
    · exfalso
      have : (ε : ℤ) * l ≤ ε * k - ε := by nlinarith
      linarith
  subst hKEqL
  have : (i : ℤ) = j := by linarith
  exact_mod_cast this

theorem valuation_sum_of_distinct_valuations {ι : Type} [DecidableEq ι] (t : ι → ℂ) :
    ∀ s : Finset ι, (∀ i ∈ s, ∀ j ∈ s, i ≠ j → t i ≠ 0 → t j ≠ 0 → e.v.ν (t i) ≠ e.v.ν (t j)) →
      (∀ j ∈ s, e.v.ν (t j) ≤ e.v.ν (∑ i ∈ s, t i)) ∧
        ((∑ i ∈ s, t i) = 0 ∨ ∃ j ∈ s, e.v.ν (∑ i ∈ s, t i) = e.v.ν (t j)) := by
  intro s
  refine Finset.induction_on s ?_ ?_
  · intro _; simp
  · intro a s ha ih hd
    have ih' := ih (fun i hi j hj => hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert ha]
    by_cases htZero5 : t a = 0
    · rw [htZero5, zero_add]
      refine ⟨?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj
        · rw [htZero5, AbsoluteValue.map_zero]; exact e.v.ν.nonneg _
        · exact ih'.1 j hj
      · rcases ih'.2 with h | ⟨j, hj, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨j, Finset.mem_insert_of_mem hj, h⟩
    · by_cases hS : (∑ i ∈ s, t i) = 0
      · rw [hS, add_zero]
        refine ⟨?_, Or.inr ⟨a, Finset.mem_insert_self a s, rfl⟩⟩
        intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact le_rfl
        · have := ih'.1 j hj
          rw [hS, AbsoluteValue.map_zero] at this
          exact this.trans (e.v.ν.nonneg _)
      · obtain ⟨j, hj, hValJ⟩ := ih'.2.resolve_left hS
        have hj0 : t j ≠ 0 := by
          intro h0
          apply hS
          have : e.v.ν (∑ i ∈ s, t i) = 0 := by rw [hValJ, h0, AbsoluteValue.map_zero]
          exact e.v.ν.eq_zero.1 this
        have hANeJ : a ≠ j := fun h => ha (h ▸ hj)
        have hNonzero : e.v.ν (t a) ≠ e.v.ν (∑ i ∈ s, t i) := by
          rw [hValJ]
          exact hd a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj) hANeJ htZero5 hj0
        have hmax := valuation_add_eq_max_of_ne e hNonzero
        refine ⟨?_, Or.inr ?_⟩
        · intro i hi
          rw [hmax]
          rcases Finset.mem_insert.1 hi with rfl | hi
          · exact le_max_left _ _
          · exact (ih'.1 i hi).trans (le_max_right _ _)
        · rcases le_total (e.v.ν (t a)) (e.v.ν (∑ i ∈ s, t i)) with h | h
          · exact ⟨j, Finset.mem_insert_of_mem hj, by rw [hmax, max_eq_right h, hValJ]⟩
          · exact ⟨a, Finset.mem_insert_self a s, by rw [hmax, max_eq_left h]⟩

theorem valuation_sum_root_pow_expansion (hW : boundedFiberWitnesses) (ε : ℕ) (hε : 0 < ε) (w : ℂ) (hw : e.v.ν w ^ ε = e.v.ν (p : ℂ))
    {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) (c : ι → ℂ)
    (hf : ∀ i ∈ s, ∀ j ∈ s, f i = f j → i = j) (hfl : ∀ i ∈ s, f i < ε) (hc : ∀ i ∈ s, c i ∈ e.K) :
    (∀ j ∈ s, e.v.ν (c j * w ^ f j) ≤ e.v.ν (∑ i ∈ s, c i * w ^ f i)) ∧
      ((∑ i ∈ s, c i * w ^ f i) = 0 ∨
        ∃ j ∈ s, e.v.ν (∑ i ∈ s, c i * w ^ f i) = e.v.ν (c j * w ^ f j)) := by
  apply valuation_sum_of_distinct_valuations e (fun i => c i * w ^ f i) s
  intro i hi j hj hij hti htj heq
  have hci : c i ≠ 0 := fun h0 => hti (by simp [h0])
  have hcj : c j ≠ 0 := fun h0 => htj (by simp [h0])
  exact hij (hf i hi j hj (eq_of_valuation_eq_root_pow e hW ε hε w hw (c i) (c j) (hc i hi) (hc j hj) hci hcj (f i) (f j)
    (hfl i hi) (hfl j hj) heq))

theorem minpoly_root_of_p_eq (hW : boundedFiberWitnesses) (ε : ℕ) (hε : 0 < ε) (A : Type) [Field A] [Algebra A ℂ]
    (hA : ∀ a : A, algebraMap A ℂ a ∈ e.K) (w : ℂ) (hw : w ^ ε = p) :
    minpoly A w = X ^ ε - C (p : A) := by
  have hNormPow : e.v.ν w ^ ε = e.v.ν (p : ℂ) := by rw [← AbsoluteValue.map_pow, hw]
  have hAevalZero : aeval w (X ^ ε - C (p : A)) = 0 := by simp [hw]
  have hmo : (X ^ ε - C (p : A)).Monic := monic_X_pow_sub_C _ hε.ne'
  have hint : IsIntegral A w := ⟨_, hmo, by rw [← aeval_def]; exact hAevalZero⟩
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmo (minpoly.dvd A w hAevalZero) ?_).symm
  rw [natDegree_X_pow_sub_C]
  by_contra hlt
  push Not at hlt
  have h0 : aeval w (minpoly A w) = 0 := minpoly.aeval A w
  rw [aeval_eq_sum_range] at h0
  simp_rw [Algebra.smul_def] at h0
  have h3 := (valuation_sum_root_pow_expansion e hW ε hε w hNormPow (Finset.range ((minpoly A w).natDegree + 1)) id
    (fun i => algebraMap A ℂ ((minpoly A w).coeff i)) (fun i _ j _ h => h)
    (fun i hi => by rw [Finset.mem_range] at hi; show i < ε; omega) (fun i _ => hA _)).1
    (minpoly A w).natDegree (by simp)
  simp only [id_eq] at h3
  rw [h0] at h3
  have hc : (minpoly A w).coeff (minpoly A w).natDegree = 1 := minpoly.monic hint
  rw [hc, map_one, one_mul, AbsoluteValue.map_zero, AbsoluteValue.map_pow] at h3
  exact absurd h3 (not_le.2 (pow_pos (valuation_root_pos_lt_one e ε hε w hNormPow).1 _))

theorem root_of_unity_mem_K (ε : ℕ) (hε : 0 < ε) (hεp : ε < p) {ζ : ℂ} (hζ : ζ ^ ε = 1) : ζ ∈ e.K := by
  rw [e.hK.2]
  intro δ hδ
  refine ⟨ζ, Subfield.subset_closure ⟨ε, ?_, hζ⟩, by simpa using hδ⟩
  exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd e.v.hp.1).2 (Nat.not_dvd_of_pos_of_lt hε hεp))

end

theorem exists_root_eq_zeta_pow_mul (ε : ℕ) (hε : 0 < ε) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ ε) {v0 c : ℂ}
    (hPowEq18 : v0 ^ ε = c) (hp0 : c ≠ 0) (y : ℂ) (hy : y ^ ε = c) : ∃ i < ε, y = ζ ^ i * v0 := by
  have hWitness : v0 ≠ 0 := by rintro rfl; rw [zero_pow hε.ne'] at hPowEq18; exact hp0 hPowEq18.symm
  have : NeZero ε := ⟨hε.ne'⟩
  obtain ⟨i, hi, h⟩ := hζ.eq_pow_of_pow_eq_one (ξ := y / v0) (by rw [div_pow, hy, hPowEq18, div_self hp0])
  exact ⟨i, hi, by rw [h, div_mul_cancel₀ _ hWitness]⟩


section
variable {p : ℕ} (e : Loc p)

theorem mem_of_fixed_by_isometries (hG : GaloisActionOnDomainPoints) (F' : IntermediateField e.K ℂ) [Algebra.IsAlgebraic e.K F'] (x : ℂ)
    (hx : IsAlgebraic F' x) (h : ∀ τ : ℂ ≃+* ℂ, e.EquivariantBasisChanges τ → (∀ a ∈ F', τ a = a) → τ x = x) : x ∈ F' := by
  classical
  by_contra hn
  have hi : IsIntegral F' x := hx.isIntegral
  have hsep : (minpoly F' x).Separable := (minpoly.irreducible hi).separable
  have hDegNeOne : (minpoly F' x).natDegree ≠ 1 := by
    intro h1
    obtain ⟨a, ha⟩ := minpoly.natDegree_eq_one_iff.1 h1
    apply hn
    rw [← ha]
    exact a.2
  have hpos := minpoly.natDegree_pos hi
  have hcard : Fintype.card ((minpoly F' x).rootSet ℂ) = (minpoly F' x).natDegree :=
    card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)
  have hx' : x ∈ (minpoly F' x).rootSet ℂ := by
    rw [mem_rootSet]
    exact ⟨minpoly.ne_zero hi, minpoly.aeval F' x⟩
  obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (α := (minpoly F' x).rootSet ℂ) (by omega) ⟨x, hx'⟩
  have hy' := y.2
  rw [mem_rootSet] at hy'
  obtain ⟨τ, hτ, hTau14, hFix15⟩ := hG p e F' x y.1 inferInstance hx hy'.2
  apply hy
  apply Subtype.ext
  show y.1 = x
  rw [← hFix15]
  exact h τ hτ hTau14

theorem mem_K_of_fixed_by_isometries (hG : GaloisActionOnDomainPoints) (x : ℂ) (hx : IsAlgebraic e.K x)
    (h : ∀ τ : ℂ ≃+* ℂ, e.EquivariantBasisChanges τ → (∀ a : e.K, τ a = a) → τ x = x) : x ∈ e.K := by
  have := mem_of_fixed_by_isometries e hG ⊥ x (hx.tower_top (L := (⊥ : IntermediateField e.K ℂ)))
    (fun τ hτ hF => h τ hτ (fun a => hF _ (IntermediateField.algebraMap_mem _ a)))
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 this
  rw [← ha]
  exact a.2

theorem bot_algebraMap_mem_K (a : (⊥ : IntermediateField e.K ℂ)) :
    algebraMap (⊥ : IntermediateField e.K ℂ) ℂ a ∈ e.K := by
  obtain ⟨b, hb⟩ := IntermediateField.mem_bot.1 a.2
  show (a : ℂ) ∈ e.K
  rw [← hb]
  exact b.2

theorem exists_isometry_map_root (hW : boundedFiberWitnesses) (hG : GaloisActionOnDomainPoints) (ε : ℕ) (hε : 0 < ε) (x y : ℂ) (hx : x ^ ε = p)
    (hy : y ^ ε = p) : ∃ τ : ℂ ≃+* ℂ, e.EquivariantBasisChanges τ ∧ (∀ a : e.K, τ a = a) ∧ τ x = y := by
  have hm := minpoly_root_of_p_eq e hW ε hε (⊥ : IntermediateField e.K ℂ) (bot_algebraMap_mem_K e) x hx
  have hxi : IsAlgebraic (⊥ : IntermediateField e.K ℂ) x := by
    refine ⟨X ^ ε - C (p : (⊥ : IntermediateField e.K ℂ)), (monic_X_pow_sub_C _ hε.ne').ne_zero, ?_⟩
    simp [hx]
  obtain ⟨τ, hτ, hTau14, hFix15⟩ := hG p e ⊥ x y inferInstance hxi (by rw [hm]; simp [hy])
  exact ⟨τ, hτ, fun a => hTau14 _ (IntermediateField.algebraMap_mem _ a), hFix15⟩

theorem isIntegral_root_of_p (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (hPowEq18 : v0 ^ ε = p) : IsIntegral e.K v0 := by
  refine ⟨X ^ ε - C (p : e.K), monic_X_pow_sub_C _ hε.ne', ?_⟩
  rw [← aeval_def]
  simp [hPowEq18]

theorem adjoin_root_dim_eq (hW : boundedFiberWitnesses) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (hPowEq18 : v0 ^ ε = p) :
    (IntermediateField.adjoin.powerBasis (isIntegral_root_of_p e ε hε v0 hPowEq18)).dim = ε := by
  show (minpoly e.K v0).natDegree = ε
  rw [minpoly_root_of_p_eq e hW ε hε e.K (fun a => a.2) v0 hPowEq18, natDegree_X_pow_sub_C]

theorem coe_eq_sum_powerBasis {v0 : ℂ} (hx : IsIntegral e.K v0) (y : IntermediateField.adjoin e.K {v0}) :
    (y : ℂ) = ∑ i : Fin (IntermediateField.adjoin.powerBasis hx).dim,
      (((IntermediateField.adjoin.powerBasis hx).basis.repr y i : e.K) : ℂ) * v0 ^ (i : ℕ) := by
  conv_lhs => rw [← (IntermediateField.adjoin.powerBasis hx).basis.sum_repr y]
  rw [IntermediateField.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [IntermediateField.coe_smul, PowerBasis.coe_basis, IntermediateField.adjoin.powerBasis_gen,
    IntermediateField.coe_pow, IntermediateField.AdjoinSimple.coe_gen, Algebra.smul_def]
  rfl

theorem mem_adjoin_of_mem_K (v0 b : ℂ) (hb : b ∈ e.K) : b ∈ IntermediateField.adjoin e.K {v0} :=
  IntermediateField.algebraMap_mem _ (⟨b, hb⟩ : e.K)

theorem root_mem_adjoin (v0 : ℂ) : v0 ∈ IntermediateField.adjoin e.K {v0} :=
  IntermediateField.mem_adjoin_simple_self (F := e.K) (α := v0)

theorem valuation_powerBasis_expansion (hW : boundedFiberWitnesses) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (hDeg14 : e.v.ν v0 ^ ε = e.v.ν (p : ℂ))
    (hx : IsIntegral e.K v0) (hdim : (IntermediateField.adjoin.powerBasis hx).dim = ε)
    (y : IntermediateField.adjoin e.K {v0}) :
    (∀ i, e.v.ν ((((IntermediateField.adjoin.powerBasis hx).basis.repr y i : e.K) : ℂ) * v0 ^ (i : ℕ))
        ≤ e.v.ν (y : ℂ)) ∧
      ((y : ℂ) = 0 ∨ ∃ i, e.v.ν (y : ℂ) =
        e.v.ν ((((IntermediateField.adjoin.powerBasis hx).basis.repr y i : e.K) : ℂ) * v0 ^ (i : ℕ))) := by
  classical
  have h := valuation_sum_root_pow_expansion e hW ε hε v0 hDeg14 Finset.univ
    (fun i : Fin (IntermediateField.adjoin.powerBasis hx).dim => (i : ℕ))
    (fun i => (((IntermediateField.adjoin.powerBasis hx).basis.repr y i : e.K) : ℂ))
    (fun i _ j _ h => Fin.ext h) (fun i _ => by rw [← hdim]; exact i.2)
    (fun i _ => ((IntermediateField.adjoin.powerBasis hx).basis.repr y i).2)
  rw [coe_eq_sum_powerBasis e hx y]
  refine ⟨fun i => h.1 i (Finset.mem_univ i), ?_⟩
  rcases h.2 with h0 | ⟨j, -, hj⟩
  · exact Or.inl h0
  · exact Or.inr ⟨j, hj⟩

theorem exists_valuation_eq_root_zpow (hW : boundedFiberWitnesses) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (hDeg14 : e.v.ν v0 ^ ε = e.v.ν (p : ℂ))
    (hx : IsIntegral e.K v0) (hdim : (IntermediateField.adjoin.powerBasis hx).dim = ε)
    (y : ℂ) (hy : y ∈ IntermediateField.adjoin e.K {v0}) (hy0 : y ≠ 0) :
    ∃ k : ℤ, e.v.ν y = e.v.ν v0 ^ k := by
  obtain ⟨-, h2⟩ := valuation_powerBasis_expansion e hW ε hε v0 hDeg14 hx hdim ⟨y, hy⟩
  rcases h2 with h0 | ⟨i, hi⟩
  · exact absurd h0 hy0
  · have hc0 : ((IntermediateField.adjoin.powerBasis hx).basis.repr ⟨y, hy⟩ i : e.K) ≠ 0 := by
      intro h0
      apply hy0
      have : e.v.ν y = 0 := by
        change e.v.ν ((⟨y, hy⟩ : IntermediateField.adjoin e.K {v0}) : ℂ) = 0
        rw [hi, h0]
        simp
      exact e.v.ν.eq_zero.1 this
    obtain ⟨k, hk⟩ := exists_valuation_eq_p_zpow e hW _ hc0
    refine ⟨(ε : ℤ) * k + ((i : ℕ) : ℤ), ?_⟩
    have h0 := (valuation_root_pos_lt_one e ε hε v0 hDeg14).1
    change e.v.ν ((⟨y, hy⟩ : IntermediateField.adjoin e.K {v0}) : ℂ) = _
    rw [hi, AbsoluteValue.map_mul, AbsoluteValue.map_pow, hk, ← hDeg14, zpow_add₀ h0.ne', zpow_mul,
      zpow_natCast, zpow_natCast]

theorem valuation_le_root_of_lt_one (hW : boundedFiberWitnesses) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (hDeg14 : e.v.ν v0 ^ ε = e.v.ν (p : ℂ))
    (hx : IsIntegral e.K v0) (hdim : (IntermediateField.adjoin.powerBasis hx).dim = ε)
    (y : ℂ) (hy : y ∈ IntermediateField.adjoin e.K {v0}) (h1 : e.v.ν y < 1) : e.v.ν y ≤ e.v.ν v0 := by
  by_cases hy0 : y = 0
  · rw [hy0, AbsoluteValue.map_zero]
    exact e.v.ν.nonneg _
  obtain ⟨k, hk⟩ := exists_valuation_eq_root_zpow e hW ε hε v0 hDeg14 hx hdim y hy hy0
  obtain ⟨h0, hRootVal2⟩ := valuation_root_pos_lt_one e ε hε v0 hDeg14
  rw [hk] at h1 ⊢
  have hOneLeK : 1 ≤ k := by
    by_contra hlt
    push Not at hlt
    have : (1 : ℝ) ≤ e.v.ν v0 ^ k := one_le_zpow_of_nonpos₀ h0 hRootVal2.le (by omega)
    linarith
  calc e.v.ν v0 ^ k ≤ e.v.ν v0 ^ (1 : ℤ) := zpow_le_zpow_right_of_le_one₀ h0 hRootVal2.le hOneLeK
    _ = e.v.ν v0 := zpow_one _

theorem valuation_isometry_sub_lt_one (hW : boundedFiberWitnesses) (τ : ℂ ≃+* ℂ) (hτ : e.EquivariantBasisChanges τ) (hTauFix6 : ∀ a : e.K, τ a = a) (y : ℂ)
    (hy : e.v.ν y ≤ 1) : e.v.ν (τ y - y) < 1 := by
  obtain ⟨a, ha⟩ := (hW.2 p e).2.2.2.2.2.2.1 ⟨y, (e.hMemIff14 y).2 hy⟩
  have h1 : e.v.ν (y - ((a : e.K) : ℂ)) < 1 := ha
  have h2 : τ y - y = τ (y - ((a : e.K) : ℂ)) - (y - ((a : e.K) : ℂ)) := by
    rw [map_sub, hTauFix6]
    ring
  rw [h2]
  calc e.v.ν (τ (y - ((a : e.K) : ℂ)) - (y - ((a : e.K) : ℂ)))
      ≤ max (e.v.ν (τ (y - ((a : e.K) : ℂ)))) (e.v.ν (y - ((a : e.K) : ℂ))) := valuation_sub_le_max5 e _ _
    _ < 1 := by rw [hτ]; simpa using h1

theorem map_mem_adjoin_root (ε : ℕ) (hε : 0 < ε) (hεp : ε < p) (v0 : ℂ) (hPowEq18 : v0 ^ ε = p)
    (hx : IsIntegral e.K v0) (g : ℂ →+* ℂ) (hg : ∀ a : e.K, g a ∈ e.K) (y : ℂ)
    (hy : y ∈ IntermediateField.adjoin e.K {v0}) : g y ∈ IntermediateField.adjoin e.K {v0} := by
  have hζ := Complex.isPrimitiveRoot_exp ε hε.ne'
  have hPowEq : (g v0) ^ ε = p := by rw [← map_pow, hPowEq18, map_natCast]
  obtain ⟨i, -, hi⟩ := exists_root_eq_zeta_pow_mul ε hε hζ hPowEq18 (by exact_mod_cast e.v.hp.1.ne_zero) (g v0) hPowEq
  have hRootSum2 := root_of_unity_mem_K e ε hε hεp hζ.pow_eq_one
  have hy' := coe_eq_sum_powerBasis e hx ⟨y, hy⟩
  change y = _ at hy'
  rw [hy', map_sum]
  refine sum_mem fun j _ => ?_
  rw [map_mul, map_pow, hi]
  exact mul_mem (mem_adjoin_of_mem_K e v0 _ (hg _))
    (pow_mem (mul_mem (pow_mem (mem_adjoin_of_mem_K e v0 _ hRootSum2) _) (root_mem_adjoin e v0)) _)

theorem eq_on_adjoin_of_eq_root {v0 : ℂ} (hx : IsIntegral e.K v0) (g1 g2 : ℂ →+* ℂ) (h1 : ∀ a : e.K, g1 a = a)
    (h2 : ∀ a : e.K, g2 a = a) (hWitness : g1 v0 = g2 v0) (y : ℂ) (hy : y ∈ IntermediateField.adjoin e.K {v0}) :
    g1 y = g2 y := by
  have hy' := coe_eq_sum_powerBasis e hx ⟨y, hy⟩
  change y = _ at hy'
  rw [hy', map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, h1, h2, hWitness]

theorem mem_K_of_fixed_by_kummer (hW : boundedFiberWitnesses) (ε : ℕ) (hε : 0 < ε) (hεp : ε < p) (v0 : ℂ)
    (hDeg14 : e.v.ν v0 ^ ε = e.v.ν (p : ℂ)) (hx : IsIntegral e.K v0)
    (hdim : (IntermediateField.adjoin.powerBasis hx).dim = ε) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ ε)
    (τ : ℂ →+* ℂ) (hTauFix6 : ∀ a : e.K, τ a = a) (hTauV : τ v0 = ζ * v0) (y : ℂ)
    (hy : y ∈ IntermediateField.adjoin e.K {v0}) (hTau2 : τ y = y) : y ∈ e.K := by
  classical
  have hy' := coe_eq_sum_powerBasis e hx ⟨y, hy⟩
  change y = _ at hy'
  set pb := IntermediateField.adjoin.powerBasis hx with hpb
  set c : Fin pb.dim → e.K := fun i => pb.basis.repr ⟨y, hy⟩ i with hc
  have hRootSum2 := root_of_unity_mem_K e ε hε hεp hζ.pow_eq_one
  have hTauExpansion : τ y = ∑ i : Fin pb.dim, (c i : ℂ) * ζ ^ (i : ℕ) * v0 ^ (i : ℕ) := by
    conv_lhs => rw [hy']
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, hTauFix6, hTauV, mul_pow]
    ring
  have hdiff : ∑ i : Fin pb.dim, (c i : ℂ) * (ζ ^ (i : ℕ) - 1) * v0 ^ (i : ℕ) = 0 := by
    have e1 : ∑ i : Fin pb.dim, (c i : ℂ) * (ζ ^ (i : ℕ) - 1) * v0 ^ (i : ℕ) = τ y - y := by
      rw [hTauExpansion]
      conv_rhs => rw [hy']
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, hTau2, sub_self]
  have hPowEq18 : v0 ≠ 0 := by
    intro h0
    have := (valuation_root_pos_lt_one e ε hε v0 hDeg14).1
    rw [h0, AbsoluteValue.map_zero] at this
    exact lt_irrefl _ this
  have hCoeffZero : ∀ j : Fin pb.dim, (j : ℕ) ≠ 0 → (c j : ℂ) = 0 := by
    intro j hj
    have hm := (valuation_sum_root_pow_expansion e hW ε hε v0 hDeg14 Finset.univ (fun i : Fin pb.dim => (i : ℕ))
      (fun i => (c i : ℂ) * (ζ ^ (i : ℕ) - 1)) (fun i _ j _ h => Fin.ext h)
      (fun i _ => by rw [← hdim]; exact i.2)
      (fun i _ => mul_mem (c i).2 (sub_mem (pow_mem hRootSum2 _) (one_mem _)))).1 j (Finset.mem_univ _)
    beta_reduce at hm
    rw [hdiff, AbsoluteValue.map_zero] at hm
    have h0 : (c j : ℂ) * (ζ ^ (j : ℕ) - 1) * v0 ^ (j : ℕ) = 0 :=
      e.v.ν.eq_zero.1 (le_antisymm hm (e.v.ν.nonneg _))
    have hz : ζ ^ (j : ℕ) - 1 ≠ 0 :=
      sub_ne_zero.2 (hζ.pow_ne_one_of_pos_of_lt hj (by rw [← hdim]; exact j.2))
    rcases mul_eq_zero.1 h0 with h | h
    · exact (mul_eq_zero.1 h).resolve_right hz
    · exact absurd h (pow_ne_zero _ hPowEq18)
  have h0d : 0 < pb.dim := by rw [hdim]; exact hε
  rw [hy', Finset.sum_eq_single ⟨0, h0d⟩]
  · simp only [pow_zero, mul_one]
    exact (c _).2
  · intro j _ hj
    rw [hCoeffZero j (fun h => hj (Fin.ext h)), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end

section
variable {p : ℕ} (e : Loc p)

theorem valuation_root_pow_eq (ε : ℕ) (v0 : ℂ) (hPowEq18 : v0 ^ ε = p) : e.v.ν v0 ^ ε = e.v.ν (p : ℂ) := by
  rw [← AbsoluteValue.map_pow, hPowEq18]

include e in
theorem root_ne_zero3 (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (hPowEq18 : v0 ^ ε = p) : v0 ≠ 0 := by
  rintro rfl
  rw [zero_pow hε.ne'] at hPowEq18
  exact (by exact_mod_cast e.v.hp.1.ne_zero : (p : ℂ) ≠ 0) hPowEq18.symm

theorem valuation_le_root_of_pow_eq (hW : boundedFiberWitnesses) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (hPowEq18 : v0 ^ ε = p) (y : ℂ)
    (hy : y ∈ IntermediateField.adjoin e.K {v0}) (h1 : e.v.ν y < 1) : e.v.ν y ≤ e.v.ν v0 :=
  valuation_le_root_of_lt_one e hW ε hε v0 (valuation_root_pow_eq e ε v0 hPowEq18) (isIntegral_root_of_p e ε hε v0 hPowEq18)
    (adjoin_root_dim_eq e hW ε hε v0 hPowEq18) y hy h1

abbrev rootField2 (v0 : ℂ) : Subfield ℂ := (IntermediateField.adjoin e.K {v0}).toSubfield

abbrev rootValuationRing (v0 : ℂ) : ValuationSubring (rootField2 e v0) := e.w.V.comap (rootField2 e v0).subtype

theorem mem_rootValuationRing_iff (v0 : ℂ) (x : rootField2 e v0) : x ∈ rootValuationRing e v0 ↔ e.v.ν (x : ℂ) ≤ 1 := by
  rw [ValuationSubring.mem_comap]
  exact e.hMemIff14 _

theorem dvd_iff_valuation_le2 (v0 : ℂ) (x z : rootValuationRing e v0) (hz : ((z : rootField2 e v0) : ℂ) ≠ 0) :
    (∃ a : rootValuationRing e v0, a * z = x) ↔
      e.v.ν ((x : rootField2 e v0) : ℂ) ≤ e.v.ν ((z : rootField2 e v0) : ℂ) := by
  constructor
  · rintro ⟨a, rfl⟩
    have ha := (mem_rootValuationRing_iff e v0 a).1 a.2
    show e.v.ν (((a : rootField2 e v0) : ℂ) * ((z : rootField2 e v0) : ℂ)) ≤ _
    rw [AbsoluteValue.map_mul]
    exact mul_le_of_le_one_left (e.v.ν.nonneg _) ha
  · intro h
    have hz' : (z : rootField2 e v0) ≠ 0 := fun h0 => hz (by rw [h0]; rfl)
    refine ⟨⟨(x : rootField2 e v0) / z, ?_⟩, ?_⟩
    · rw [mem_rootValuationRing_iff]
      show e.v.ν (((x : rootField2 e v0) : ℂ) / ((z : rootField2 e v0) : ℂ)) ≤ 1
      rw [map_div₀]
      exact div_le_one_of_le₀ h (e.v.ν.nonneg _)
    · apply Subtype.ext
      show (x : rootField2 e v0) / z * z = x
      exact div_mul_cancel₀ _ hz'

theorem mem_maximalIdeal_iff_lt_one (v0 : ℂ) (x : rootValuationRing e v0) :
    x ∈ IsLocalRing.maximalIdeal (rootValuationRing e v0) ↔ e.v.ν ((x : rootField2 e v0) : ℂ) < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hx1 := (mem_rootValuationRing_iff e v0 x).1 x.2
  constructor
  · intro hxCase
    rcases hx1.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hxCase
      have hx0 : (x : rootField2 e v0) ≠ 0 := by
        intro h0
        rw [h0] at h
        simp at h
      have hinv : (x : rootField2 e v0)⁻¹ ∈ rootValuationRing e v0 := by
        rw [mem_rootValuationRing_iff]
        show e.v.ν (((x : rootField2 e v0) : ℂ))⁻¹ ≤ 1
        rw [map_inv₀, h, inv_one]
      exact IsUnit.of_mul_eq_one (a := x) ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ hx0))
  · intro h hu
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    have h2 : ((x : rootField2 e v0) : ℂ) * ((y : rootField2 e v0) : ℂ) = 1 :=
      congrArg (fun t : rootValuationRing e v0 => ((t : rootField2 e v0) : ℂ)) hy
    have h3 := congrArg e.v.ν h2
    rw [AbsoluteValue.map_mul, AbsoluteValue.map_one] at h3
    have hy1 := (mem_rootValuationRing_iff e v0 y).1 y.2
    have := mul_le_of_le_one_right (e.v.ν.nonneg ((x : rootField2 e v0) : ℂ)) hy1
    linarith

theorem mem_maximalIdeal_iff_le_root (hW : boundedFiberWitnesses) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (hPowEq18 : v0 ^ ε = p)
    (x : rootValuationRing e v0) :
    x ∈ IsLocalRing.maximalIdeal (rootValuationRing e v0) ↔ e.v.ν ((x : rootField2 e v0) : ℂ) ≤ e.v.ν v0 := by
  rw [mem_maximalIdeal_iff_lt_one]
  constructor
  · intro h
    exact valuation_le_root_of_pow_eq e hW ε hε v0 hPowEq18 _ (x : rootField2 e v0).2 h
  · intro h
    exact lt_of_le_of_lt h (valuation_root_pos_lt_one e ε hε v0 (valuation_root_pow_eq e ε v0 hPowEq18)).2

theorem maximalIdeal_eq_span_root (hW : boundedFiberWitnesses) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (hPowEq18 : v0 ^ ε = p)
    (uniformizer8 : rootValuationRing e v0) (hVal8 : ((uniformizer8 : rootField2 e v0) : ℂ) = v0) :
    IsLocalRing.maximalIdeal (rootValuationRing e v0) = Ideal.span {uniformizer8} := by
  ext x
  rw [mem_maximalIdeal_iff_le_root e hW ε hε v0 hPowEq18, Ideal.mem_span_singleton',
    dvd_iff_valuation_le2 e v0 x uniformizer8 (by rw [hVal8]; exact root_ne_zero3 e ε hε v0 hPowEq18), hVal8]

theorem mem_span_root_pow_iff (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (hPowEq18 : v0 ^ ε = p) (uniformizer8 : rootValuationRing e v0)
    (hVal8 : ((uniformizer8 : rootField2 e v0) : ℂ) = v0) (n : ℕ) (x : rootValuationRing e v0) :
    x ∈ (Ideal.span {uniformizer8} ^ n • ⊤ : Submodule (rootValuationRing e v0) (rootValuationRing e v0)) ↔
      e.v.ν ((x : rootField2 e v0) : ℂ) ≤ e.v.ν v0 ^ n := by
  have hc : (((uniformizer8 ^ n : rootValuationRing e v0) : rootField2 e v0) : ℂ) = v0 ^ n := by
    rw [show (((uniformizer8 ^ n : rootValuationRing e v0) : rootField2 e v0) : ℂ) = (((uniformizer8 : rootValuationRing e v0) : rootField2 e v0) : ℂ) ^ n from rfl, hVal8]
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton',
    dvd_iff_valuation_le2 e v0 x (uniformizer8 ^ n) (by rw [hc]; exact pow_ne_zero _ (root_ne_zero3 e ε hε v0 hPowEq18)), hc,
    AbsoluteValue.map_pow]

theorem rootValuationRing_isPrincipal (hW : boundedFiberWitnesses) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (hPowEq18 : v0 ^ ε = p) :
    IsPrincipalIdealRing (rootValuationRing e v0) := by
  classical
  have hDeg14 := valuation_root_pow_eq e ε v0 hPowEq18
  obtain ⟨h0, h1⟩ := valuation_root_pos_lt_one e ε hε v0 hDeg14
  have hNonzeroProp : ∀ x : rootValuationRing e v0, ((x : rootField2 e v0) : ℂ) ≠ 0 →
      ∃ n : ℕ, e.v.ν ((x : rootField2 e v0) : ℂ) = e.v.ν v0 ^ n := by
    intro x hx0
    obtain ⟨k, hk⟩ := exists_valuation_eq_root_zpow e hW ε hε v0 hDeg14 (isIntegral_root_of_p e ε hε v0 hPowEq18)
      (adjoin_root_dim_eq e hW ε hε v0 hPowEq18) _ (x : rootField2 e v0).2 hx0
    have hKNonneg : 0 ≤ k := by
      by_contra hlt
      push Not at hlt
      have hx1 := (mem_rootValuationRing_iff e v0 x).1 x.2
      rw [hk] at hx1
      have := one_lt_zpow_of_neg₀ h0 h1 hlt
      linarith
    exact ⟨k.toNat, by rw [hk, ← zpow_natCast, Int.toNat_of_nonneg hKNonneg]⟩
  refine ⟨fun I => ?_⟩
  by_cases hI : ∃ x ∈ I, ((x : rootField2 e v0) : ℂ) ≠ 0
  · have hex : ∃ n : ℕ, ∃ x ∈ I, ((x : rootField2 e v0) : ℂ) ≠ 0 ∧
        e.v.ν ((x : rootField2 e v0) : ℂ) = e.v.ν v0 ^ n := by
      obtain ⟨x, hxI, hx0⟩ := hI
      obtain ⟨n, hn⟩ := hNonzeroProp x hx0
      exact ⟨n, x, hxI, hx0, hn⟩
    obtain ⟨x, hxI, hx0, hxn⟩ := Nat.find_spec hex
    refine ⟨⟨x, ?_⟩⟩
    apply le_antisymm
    · intro y hyI
      show y ∈ Ideal.span {x}
      rw [Ideal.mem_span_singleton', dvd_iff_valuation_le2 e v0 y x hx0, hxn]
      by_cases hy0 : ((y : rootField2 e v0) : ℂ) = 0
      · rw [hy0, AbsoluteValue.map_zero]
        exact pow_nonneg h0.le _
      · obtain ⟨m, hm⟩ := hNonzeroProp y hy0
        rw [hm]
        exact pow_le_pow_of_le_one h0.le h1.le (Nat.find_min' hex ⟨y, hyI, hy0, hm⟩)
    · show Ideal.span {x} ≤ I
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact hxI
  · push Not at hI
    refine ⟨⟨0, ?_⟩⟩
    show I = Ideal.span {0}
    rw [Ideal.span_singleton_eq_bot.2 rfl, eq_bot_iff]
    intro y hy
    rw [Ideal.mem_bot]
    exact Subtype.ext (Subtype.ext (hI y hy))

theorem rootValuationRing_isNoetherian (hW : boundedFiberWitnesses) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (hPowEq18 : v0 ^ ε = p) :
    IsNoetherianRing (rootValuationRing e v0) := by
  have := rootValuationRing_isPrincipal e hW ε hε v0 hPowEq18
  infer_instance

theorem W_isAdicComplete (hW : boundedFiberWitnesses) : IsAdicComplete (IsLocalRing.maximalIdeal e.W) e.W := by
  obtain ⟨⟨_, hϖ, hmax⟩, ⟨_, hc⟩, -⟩ := hW.2 p e
  have hVarpi2 : (⟨e.ϖ.1, hϖ⟩ : e.W) = (p : e.W) := by
    apply Subtype.ext
    rw [coe_natCast_W e]
    exact e.hϖ
  rw [hmax, hVarpi2]
  exact hc

def kToRootField (v0 : ℂ) : e.K →+* rootField2 e v0 :=
  e.K.subtype.codRestrict (rootField2 e v0) (fun a => mem_adjoin_of_mem_K e v0 _ a.2)

def wToRootValuationRing (v0 : ℂ) : e.W →+* rootValuationRing e v0 :=
  ((kToRootField e v0).comp e.W.subtype).codRestrict (rootValuationRing e v0)
    (fun a => (mem_rootValuationRing_iff e v0 _).2 ((mem_W_iff_valuation_le_one2 e a).1 a.2))

theorem valuation_eq_one_of_isUnit_root (v0 : ℂ) (x : rootValuationRing e v0) (hx : IsUnit x) :
    e.v.ν ((x : rootField2 e v0) : ℂ) = 1 := by
  have h1 := (mem_rootValuationRing_iff e v0 x).1 x.2
  have h2 : ¬ e.v.ν ((x : rootField2 e v0) : ℂ) < 1 := by
    rw [← mem_maximalIdeal_iff_lt_one]
    exact IsLocalRing.notMem_maximalIdeal.2 hx
  linarith [not_lt.1 h2]

instance isLocalHom_wToRootValuationRing (v0 : ℂ) : IsLocalHom (wToRootValuationRing e v0) := by
  refine ⟨fun a ha => ?_⟩
  have h1 : e.v.ν ((a : e.K) : ℂ) = 1 := valuation_eq_one_of_isUnit_root e v0 _ ha
  have ha0 : (a : e.K) ≠ 0 := by
    intro h0
    rw [h0] at h1
    simp at h1
  have hinv : (a : e.K)⁻¹ ∈ e.W := by
    rw [mem_W_iff_valuation_le_one2]
    show e.v.ν (((a : e.K) : ℂ))⁻¹ ≤ 1
    rw [map_inv₀, h1, inv_one]
  exact IsUnit.of_mul_eq_one (a := a) ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ ha0))

theorem rootResidueField_isAlgClosed (hW : boundedFiberWitnesses) (v0 : ℂ) : IsAlgClosed (IsLocalRing.ResidueField (rootValuationRing e v0)) := by
  have := (hW.2 p e).2.2.2.2.2.1
  have hsurj : Function.Surjective (IsLocalRing.ResidueField.map (wToRootValuationRing e v0)) := by
    intro r
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
    have hx1 := (mem_rootValuationRing_iff e v0 x).1 x.2
    obtain ⟨a, ha⟩ := (hW.2 p e).2.2.2.2.2.2.1 ⟨((x : rootField2 e v0) : ℂ), (e.hMemIff14 _).2 hx1⟩
    refine ⟨IsLocalRing.residue e.W a, ?_⟩
    rw [IsLocalRing.ResidueField.map_residue]
    apply Ideal.Quotient.eq.2
    rw [mem_maximalIdeal_iff_lt_one]
    have h : e.v.ν (((x : rootField2 e v0) : ℂ) - ((a : e.K) : ℂ)) < 1 := ha
    have h' : e.v.ν ((((wToRootValuationRing e v0 a - x : rootValuationRing e v0)) : rootField2 e v0) : ℂ) =
        e.v.ν (((x : rootField2 e v0) : ℂ) - ((a : e.K) : ℂ)) := by
      rw [← AbsoluteValue.map_neg]
      congr 1
      show -(((a : e.K) : ℂ) - ((x : rootField2 e v0) : ℂ)) = ((x : rootField2 e v0) : ℂ) - ((a : e.K) : ℂ)
      ring
    rw [h']
    exact h
  exact IsAlgClosed.of_ringEquiv _ _ (RingEquiv.ofBijective _ ⟨RingHom.injective _, hsurj⟩)

end

section
variable {p : ℕ} (e : Loc p)

theorem valuation_coeff_le_of_mul_le (hW : boundedFiberWitnesses) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (hDeg14 : e.v.ν v0 ^ ε = e.v.ν (p : ℂ))
    (c : ℂ) (hc : c ∈ e.K) (i : ℕ) (hi : i < ε) (k : ℤ)
    (h : e.v.ν c * e.v.ν v0 ^ i ≤ e.v.ν (p : ℂ) ^ k) : e.v.ν c ≤ e.v.ν (p : ℂ) ^ k := by
  by_cases hc0 : c = 0
  · rw [hc0, AbsoluteValue.map_zero]
    exact (zpow_pos (valuation_p_pos e) _).le
  obtain ⟨j, hj⟩ := exists_valuation_eq_p_zpow e hW ⟨c, hc⟩ (fun h0 => hc0 (by simpa using congrArg Subtype.val h0))
  change e.v.ν c = _ at hj
  obtain ⟨h0, h1⟩ := valuation_root_pos_lt_one e ε hε v0 hDeg14
  rw [hj] at h ⊢
  have key : ∀ m : ℤ, e.v.ν (p : ℂ) ^ m = e.v.ν v0 ^ ((ε : ℤ) * m) := by
    intro m
    rw [← hDeg14, zpow_mul, zpow_natCast]
  rw [key j, key k, ← zpow_natCast (e.v.ν v0) i, ← zpow_add₀ h0.ne'] at h
  rw [key j, key k]
  have h2 := (zpow_le_zpow_iff_right_of_lt_one₀ h0 h1).1 h
  apply zpow_le_zpow_right_of_le_one₀ h0 h1.le
  have hi' : (i : ℤ) < ε := by exact_mod_cast hi
  have hkj : k ≤ j := by
    by_contra hlt
    push Not at hlt
    have : (ε : ℤ) * (j + 1) ≤ ε * k := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    linarith
  exact mul_le_mul_of_nonneg_left hkj (by positivity)

abbrev rootPowerBasis2 (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (hPowEq18 : v0 ^ ε = p) :=
  IntermediateField.adjoin.powerBasis (isIntegral_root_of_p e ε hε v0 hPowEq18)

theorem valuation_coord_le_of_le (hW : boundedFiberWitnesses) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (hPowEq18 : v0 ^ ε = p)
    (y : IntermediateField.adjoin e.K {v0}) (k : ℤ) (hy : e.v.ν (y : ℂ) ≤ e.v.ν (p : ℂ) ^ k)
    (i : Fin (rootPowerBasis2 e ε hε v0 hPowEq18).dim) :
    e.v.ν (((rootPowerBasis2 e ε hε v0 hPowEq18).basis.repr y i : e.K) : ℂ) ≤ e.v.ν (p : ℂ) ^ k := by
  have hDeg14 := valuation_root_pow_eq e ε v0 hPowEq18
  have hdim := adjoin_root_dim_eq e hW ε hε v0 hPowEq18
  have h := (valuation_powerBasis_expansion e hW ε hε v0 hDeg14 (isIntegral_root_of_p e ε hε v0 hPowEq18) hdim y).1 i
  rw [AbsoluteValue.map_mul, AbsoluteValue.map_pow] at h
  exact valuation_coeff_le_of_mul_le e hW ε hε v0 hDeg14 _ (Subtype.prop _) i (lt_of_lt_of_eq i.2 hdim) k (h.trans hy)

theorem mem_maximalIdeal_pow_iff (hW : boundedFiberWitnesses) (n : ℕ) (a : e.W) :
    a ∈ (IsLocalRing.maximalIdeal e.W ^ n • ⊤ : Submodule e.W e.W) ↔
      e.v.ν ((a : e.K) : ℂ) ≤ e.v.ν (p : ℂ) ^ n := by
  obtain ⟨⟨_, hϖ, hmax⟩, -⟩ := hW.2 p e
  have hVarpi2 : (⟨e.ϖ.1, hϖ⟩ : e.W) = (p : e.W) := by
    apply Subtype.ext
    rw [coe_natCast_W e]
    exact e.hϖ
  rw [hmax, hVarpi2, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  have hPNeZero : (p : e.K) ≠ 0 := by exact_mod_cast e.v.hp.1.ne_zero
  constructor
  · rintro ⟨b, rfl⟩
    have hb := (mem_W_iff_valuation_le_one2 e b).1 b.2
    have hc : (((b * (p : e.W) ^ n : e.W) : e.K) : ℂ) = ((b : e.K) : ℂ) * (p : ℂ) ^ n := by
      push_cast
      rfl
    rw [hc, AbsoluteValue.map_mul, AbsoluteValue.map_pow]
    exact mul_le_of_le_one_left (pow_nonneg (e.v.ν.nonneg _) _) hb
  · intro h
    refine ⟨⟨(a : e.K) / (p : e.K) ^ n, ?_⟩, ?_⟩
    · rw [mem_W_iff_valuation_le_one2]
      have hc : (((a : e.K) / (p : e.K) ^ n : e.K) : ℂ) = ((a : e.K) : ℂ) / (p : ℂ) ^ n := by
        push_cast
        rfl
      rw [hc, map_div₀, AbsoluteValue.map_pow]
      exact div_le_one_of_le₀ h (pow_nonneg (e.v.ν.nonneg _) _)
    · apply Subtype.ext
      show (a : e.K) / (p : e.K) ^ n * (((p : e.W) ^ n : e.W) : e.K) = a
      rw [show (((p : e.W) ^ n : e.W) : e.K) = (p : e.K) ^ n by push_cast; rfl]
      exact div_mul_cancel₀ _ (pow_ne_zero _ hPNeZero)

theorem rootValuationRing_isAdicComplete (hW : boundedFiberWitnesses) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (hPowEq18 : v0 ^ ε = p)
    (uniformizer8 : rootValuationRing e v0) (hVal8 : ((uniformizer8 : rootField2 e v0) : ℂ) = v0) :
    IsAdicComplete (IsLocalRing.maximalIdeal (rootValuationRing e v0)) (rootValuationRing e v0) := by
  classical
  have hDeg14 := valuation_root_pow_eq e ε v0 hPowEq18
  obtain ⟨h0, h1⟩ := valuation_root_pos_lt_one e ε hε v0 hDeg14
  have hmem := mem_span_root_pow_iff e ε hε v0 hPowEq18 uniformizer8 hVal8
  rw [maximalIdeal_eq_span_root e hW ε hε v0 hPowEq18 uniformizer8 hVal8]
  have hH : IsHausdorff (Ideal.span {uniformizer8}) (rootValuationRing e v0) := by
    refine ⟨fun x hx => ?_⟩
    have hx' : ∀ n : ℕ, e.v.ν ((x : rootField2 e v0) : ℂ) ≤ e.v.ν v0 ^ n := fun n =>
      (hmem n x).1 (SModEq.zero.1 (hx n))
    by_contra hx0
    have hpos : 0 < e.v.ν ((x : rootField2 e v0) : ℂ) := by
      rcases (e.v.ν.nonneg ((x : rootField2 e v0) : ℂ)).lt_or_eq with h | h
      · exact h
      · exfalso
        apply hx0
        exact Subtype.ext (Subtype.ext (e.v.ν.eq_zero.1 h.symm))
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos h1
    exact absurd (hx' n) (not_le.2 hn)
  have hPrecomplete : IsPrecomplete (Ideal.span {uniformizer8}) (rootValuationRing e v0) := by
    refine ⟨fun f hf => ?_⟩
    have hf' : ∀ m n : ℕ, m ≤ n →
        e.v.ν (((f m : rootField2 e v0) : ℂ) - ((f n : rootField2 e v0) : ℂ)) ≤ e.v.ν v0 ^ m :=
      fun m n hmn => (hmem m _).1 (SModEq.sub_mem.1 (hf hmn))
    have hValPow : ∀ m : ℕ, e.v.ν v0 ^ (ε * m) = e.v.ν (p : ℂ) ^ (m : ℤ) := by
      intro m
      rw [pow_mul, hDeg14, zpow_natCast]
    let pb := rootPowerBasis2 e ε hε v0 hPowEq18
    let y : rootValuationRing e v0 → IntermediateField.adjoin e.K {v0} :=
      fun x => ⟨((x : rootField2 e v0) : ℂ), (x : rootField2 e v0).2⟩
    have hCoeffMem31 : ∀ (x : rootValuationRing e v0) (i : Fin pb.dim), (pb.basis.repr (y x) i : e.K) ∈ e.W := by
      intro x i
      rw [mem_W_iff_valuation_le_one2]
      have := valuation_coord_le_of_le e hW ε hε v0 hPowEq18 (y x) 0
        (by rw [zpow_zero]; exact (mem_rootValuationRing_iff e v0 x).1 x.2) i
      rwa [zpow_zero] at this
    let g : Fin pb.dim → ℕ → e.W := fun i k => ⟨pb.basis.repr (y (f (ε * k))) i, hCoeffMem31 _ i⟩
    have hCauchyMod : ∀ (i : Fin pb.dim) {m n : ℕ}, m ≤ n →
        g i m ≡ g i n [SMOD (IsLocalRing.maximalIdeal e.W ^ m • ⊤ : Submodule e.W e.W)] := by
      intro i m n hmn
      rw [SModEq.sub_mem, mem_maximalIdeal_pow_iff e hW]
      have hsub : (((g i m - g i n : e.W) : e.K) : ℂ) =
          ((pb.basis.repr (y (f (ε * m)) - y (f (ε * n))) i : e.K) : ℂ) := by
        rw [map_sub, Finsupp.sub_apply]
        rfl
      rw [hsub]
      have hb := valuation_coord_le_of_le e hW ε hε v0 hPowEq18 (y (f (ε * m)) - y (f (ε * n))) m ?_ i
      · rwa [zpow_natCast] at hb
      · rw [← hValPow]
        exact hf' _ _ (Nat.mul_le_mul_left ε hmn)
    choose L hL using fun i => (W_isAdicComplete e hW).toIsPrecomplete.prec' (g i) (fun {m n} hmn => hCauchyMod i hmn)
    have hL' : ∀ i n, e.v.ν (((g i n : e.K) : ℂ) - ((L i : e.K) : ℂ)) ≤ e.v.ν (p : ℂ) ^ n := by
      intro i n
      exact (mem_maximalIdeal_pow_iff e hW n _).1 (SModEq.sub_mem.1 (hL i n))
    set linComb : ℂ := ∑ i : Fin pb.dim, ((L i : e.K) : ℂ) * v0 ^ (i : ℕ) with hLc
    have hTensorMemAdjoin : linComb ∈ IntermediateField.adjoin e.K {v0} :=
      sum_mem fun i _ => mul_mem (mem_adjoin_of_mem_K e v0 _ (L i : e.K).2) (pow_mem (root_mem_adjoin e v0) _)
    have hTensorValLe : e.v.ν linComb ≤ 1 := by
      apply valuation_sum_le_of_forall_le3 e _ 1 zero_le_one
      intro i _
      rw [AbsoluteValue.map_mul, AbsoluteValue.map_pow]
      exact mul_le_one₀ ((mem_W_iff_valuation_le_one2 e _).1 (L i).2) (pow_nonneg (e.v.ν.nonneg _) _)
        (pow_le_one₀ (e.v.ν.nonneg _) h1.le)
    refine ⟨⟨⟨linComb, hTensorMemAdjoin⟩, (mem_rootValuationRing_iff e v0 _).2 hTensorValLe⟩, fun n => ?_⟩
    rw [SModEq.sub_mem, hmem]
    show e.v.ν (((f n : rootField2 e v0) : ℂ) - linComb) ≤ e.v.ν v0 ^ n
    have hExpand12 : ((f (ε * n) : rootField2 e v0) : ℂ) = ∑ i : Fin pb.dim, ((g i n : e.K) : ℂ) * v0 ^ (i : ℕ) :=
      coe_eq_sum_powerBasis e (isIntegral_root_of_p e ε hε v0 hPowEq18) (y (f (ε * n)))
    have hsplit : ((f n : rootField2 e v0) : ℂ) - linComb =
        (((f n : rootField2 e v0) : ℂ) - ((f (ε * n) : rootField2 e v0) : ℂ)) +
          ∑ i : Fin pb.dim, (((g i n : e.K) : ℂ) - ((L i : e.K) : ℂ)) * v0 ^ (i : ℕ) := by
      rw [hLc]
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, ← hExpand12]
      ring
    rw [hsplit]
    refine (e.v.add7 _ _).trans (max_le (hf' _ _ (Nat.le_mul_of_pos_left n hε)) ?_)
    apply valuation_sum_le_of_forall_le3 e _ _ (pow_nonneg h0.le _)
    intro i _
    rw [AbsoluteValue.map_mul, AbsoluteValue.map_pow]
    calc e.v.ν (((g i n : e.K) : ℂ) - ((L i : e.K) : ℂ)) * e.v.ν v0 ^ (i : ℕ)
        ≤ e.v.ν (p : ℂ) ^ n * 1 :=
          mul_le_mul (hL' i n) (pow_le_one₀ h0.le h1.le) (pow_nonneg h0.le _)
            (pow_nonneg (valuation_p_pos e).le _)
      _ = e.v.ν v0 ^ (ε * n) := by rw [mul_one, pow_mul, hDeg14]
      _ ≤ e.v.ν v0 ^ n := pow_le_pow_of_le_one h0.le h1.le (Nat.le_mul_of_pos_left n hε)
  exact IsAdicComplete.mk

theorem exists_poly_eval_root_eq (hW : boundedFiberWitnesses) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (hPowEq18 : v0 ^ ε = p)
    (x : rootField2 e v0) (hxMem7 : x ∈ rootValuationRing e v0) :
    ∃ P : Polynomial e.W, P.eval₂ ((kToRootField e v0).comp e.W.subtype)
      (⟨v0, root_mem_adjoin e v0⟩ : rootField2 e v0) = x := by
  classical
  let pb := rootPowerBasis2 e ε hε v0 hPowEq18
  let y : IntermediateField.adjoin e.K {v0} := ⟨(x : ℂ), x.2⟩
  have hCoeffMem31 : ∀ i : Fin pb.dim, (pb.basis.repr y i : e.K) ∈ e.W := by
    intro i
    rw [mem_W_iff_valuation_le_one2]
    have := valuation_coord_le_of_le e hW ε hε v0 hPowEq18 y 0
      (by rw [zpow_zero]; exact (mem_rootValuationRing_iff e v0 x).1 hxMem7) i
    rwa [zpow_zero] at this
  refine ⟨∑ i : Fin pb.dim, C (⟨pb.basis.repr y i, hCoeffMem31 i⟩ : e.W) * X ^ (i : ℕ), ?_⟩
  apply Subtype.ext
  simp only [eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow]
  have hExpand12 := coe_eq_sum_powerBasis e (isIntegral_root_of_p e ε hε v0 hPowEq18) y
  change _ = (y : ℂ)
  rw [hExpand12]
  push_cast
  rfl

end

section
variable {p : ℕ} (e : Loc p)

theorem valuation_prod {ι : Type} [DecidableEq ι] (t : ι → ℂ) :
    ∀ s : Finset ι, e.v.ν (∏ i ∈ s, t i) = ∏ i ∈ s, e.v.ν (t i) := by
  intro s
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha, AbsoluteValue.map_mul, ih]

theorem valuation_sum_lt_of_forall_lt {ι : Type} [DecidableEq ι] (t : ι → ℂ) (B : ℝ) (hB : 0 < B) :
    ∀ s : Finset ι, (∀ i ∈ s, e.v.ν (t i) < B) → e.v.ν (∑ i ∈ s, t i) < B := by
  intro s
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using hB
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (e.v.add7 _ _) (max_lt (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

def fixingAlgHom (τ : ℂ ≃+* ℂ) (hτ : ∀ a : e.K, τ a = a) : ℂ →ₐ[e.K] ℂ :=
  { τ.toRingHom with commutes' := fun a => hτ a }

theorem isAlgebraic_map_of_fixing (τ : ℂ ≃+* ℂ) (hτ : ∀ a : e.K, τ a = a) (z : ℂ) (hz : IsAlgebraic e.K z) :
    IsAlgebraic e.K (τ z) := by
  have h := (hz.isIntegral.map (fixingAlgHom e τ hτ)).isAlgebraic
  exact h

theorem valuation_pow_card_eq_p_zpow (hW : boundedFiberWitnesses) (hG : GaloisActionOnDomainPoints) (Γ : Subgroup (ℂ ≃+* ℂ))
    (hΓ : ∀ τ, τ ∈ Γ ↔ e.EquivariantBasisChanges τ ∧ ∀ a ∈ e.K, τ a = a) (Q : Type) [Group Q] [Finite Q] (φ : Γ →* Q)
    (z : ℂ) (hz : IsAlgebraic e.K z) (hfix : ∀ κ : Γ, φ κ = 1 → κ.1 z = z) (hzNe4 : z ≠ 0) :
    ∃ k : ℤ, e.v.ν z ^ Nat.card φ.range = e.v.ν (p : ℂ) ^ k := by
  classical
  have : Fintype φ.range := Fintype.ofFinite _
  choose g hg using fun q : φ.range => MonoidHom.mem_range.1 q.2
  have hFixK : ∀ q, ∀ a : e.K, (g q).1 a = a := fun q a => ((hΓ _).1 (g q).2).2 a a.2
  have hValInvariant : ∀ q a, e.v.ν ((g q).1 a) = e.v.ν a := fun q => ((hΓ _).1 (g q).2).1
  set P := ∏ q : φ.range, (g q).1 z with hP
  have hPK : P ∈ e.K := by
    apply mem_K_of_fixed_by_isometries e hG
    · have hint : IsIntegral e.K P := by
        rw [hP]
        exact Finset.prod_induction _ (IsIntegral e.K) (fun a b ha hb => ha.mul hb) isIntegral_one
          (fun q _ => (isAlgebraic_map_of_fixing e _ (hFixK q) z hz).isIntegral)
      exact hint.isAlgebraic
    · intro τ hτ hTauFix6
      let t : Γ := ⟨τ, (hΓ τ).2 ⟨hτ, fun a ha => hTauFix6 ⟨a, ha⟩⟩⟩
      have ht : ∀ q : φ.range, τ ((g q).1 z) =
          (g (⟨φ t, MonoidHom.mem_range.2 ⟨t, rfl⟩⟩ * q)).1 z := by
        intro q
        set q' : φ.range := ⟨φ t, MonoidHom.mem_range.2 ⟨t, rfl⟩⟩ * q with hq'
        have hκ : φ ((g q')⁻¹ * (t * g q)) = 1 := by
          rw [map_mul, map_inv, map_mul, hg, hg]
          show (φ t * (q : Q))⁻¹ * (φ t * q) = 1
          exact inv_mul_cancel _
        have h1 := hfix _ hκ
        have h2 : t * g q = g q' * ((g q')⁻¹ * (t * g q)) := (mul_inv_cancel_left _ _).symm
        calc τ ((g q).1 z) = (t * g q).1 z := rfl
          _ = (g q' * ((g q')⁻¹ * (t * g q))).1 z := by rw [← h2]
          _ = (g q').1 (((g q')⁻¹ * (t * g q)).1 z) := rfl
          _ = (g q').1 z := by rw [h1]
      rw [hP, map_prod]
      simp_rw [ht]
      exact Fintype.prod_equiv (Equiv.mulLeft _) _ _ (fun q => rfl)
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun q _ h =>
    hzNe4 ((g q).1.injective (h.trans (map_zero _).symm))
  obtain ⟨k, hk⟩ := exists_valuation_eq_p_zpow e hW ⟨P, hPK⟩ (fun h0 => hP0 (by simpa using congrArg Subtype.val h0))
  refine ⟨k, ?_⟩
  change e.v.ν P = _ at hk
  rw [← hk, hP, valuation_prod]
  simp only [hValInvariant]
  rw [Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]

theorem mem_adjoin_of_fixed_by_kernel (hW : boundedFiberWitnesses) (hG : GaloisActionOnDomainPoints) (ε : ℕ) (hε : 0 < ε) (hεp : ε < p) (v0 : ℂ)
    (hPowEq18 : v0 ^ ε = p) (d : ℕ) (hd : d ∣ ε) (Γ : Subgroup (ℂ ≃+* ℂ)) (Q : Type) [Group Q] (φ : Γ →* Q)
    (hΓ : ∀ τ, τ ∈ Γ ↔ e.EquivariantBasisChanges τ ∧ ∀ a ∈ e.K, τ a = a) (hQ : Nat.card Q ∣ d) (x : ℂ)
    (hx : IsAlgebraic e.K x) (hxf : ∀ τ, φ τ = 1 → τ.1 x = x) :
    x ∈ IntermediateField.adjoin e.K {v0} ∧
      (x ≠ 0 → ∃ r : ℤ, e.v.ν x = e.v.ν v0 ^ ((ε / d : ℕ) * r)) := by
  classical
  have hDeg14 := valuation_root_pow_eq e ε v0 hPowEq18
  obtain ⟨h0, h1⟩ := valuation_root_pos_lt_one e ε hε v0 hDeg14
  have hDPos : 0 < d := Nat.pos_of_dvd_of_pos hd hε
  have hCardNeZero : Nat.card Q ≠ 0 := by
    intro h
    rw [h] at hQ
    exact hDPos.ne' (Nat.eq_zero_of_zero_dvd hQ)
  have : Finite Q := Nat.finite_of_card_ne_zero hCardNeZero
  have hRangeDvd : Nat.card φ.range ∣ Nat.card Q := Subgroup.card_subgroup_dvd_card _
  have hcd : Nat.card φ.range ∣ d := hRangeDvd.trans hQ
  have hRangeDvdEps : Nat.card φ.range ∣ ε := hcd.trans hd
  have hc0 : 0 < Nat.card φ.range := Nat.pos_of_dvd_of_pos hRangeDvdEps hε
  have key : ∀ m : ℤ, e.v.ν (p : ℂ) ^ m = e.v.ν v0 ^ ((ε : ℤ) * m) := by
    intro m
    rw [← hDeg14, zpow_mul, zpow_natCast]
  have hFixedNonzero : ∀ z, IsAlgebraic e.K z → (∀ κ : Γ, φ κ = 1 → κ.1 z = z) → z ≠ 0 →
      ∃ m : ℤ, e.v.ν z = e.v.ν v0 ^ (m * (ε / Nat.card φ.range : ℕ)) := by
    intro z hz hzf hzNe4
    obtain ⟨k, hk⟩ := valuation_pow_card_eq_p_zpow e hW hG Γ hΓ Q φ z hz hzf hzNe4
    refine ⟨k, ?_⟩
    apply (pow_left_inj₀ (e.v.ν.nonneg _) (zpow_pos h0 _).le hc0.ne').1
    rw [hk, key, ← zpow_natCast (e.v.ν v0 ^ (k * (ε / Nat.card φ.range : ℕ) : ℤ)), ← zpow_mul]
    congr 1
    have hε' : (ε : ℤ) = (Nat.card φ.range : ℤ) * ((ε / Nat.card φ.range : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hRangeDvdEps).symm
    rw [hε']
    ring
  have hres : ∀ τ : ℂ ≃+* ℂ, e.EquivariantBasisChanges τ → (∀ a ∈ IntermediateField.adjoin e.K {v0}, τ a = a) →
      ∀ z, IsAlgebraic e.K z → (∀ κ : Γ, φ κ = 1 → κ.1 z = z) → z ≠ 0 → e.v.ν (τ z - z) < e.v.ν z := by
    intro τ hτ hTau14 z hz hzf hzNe4
    obtain ⟨m, hm⟩ := hFixedNonzero z hz hzf hzNe4
    have hRootAux3 := root_ne_zero3 e ε hε v0 hPowEq18
    have hPowNeZero : v0 ^ (m * (ε / Nat.card φ.range : ℕ)) ≠ 0 := zpow_ne_zero _ hRootAux3
    have hνf : e.v.ν (v0 ^ (m * (ε / Nat.card φ.range : ℕ))) = e.v.ν z := by rw [map_zpow₀, hm]
    have hTauFixes : τ (v0 ^ (m * (ε / Nat.card φ.range : ℕ))) = v0 ^ (m * (ε / Nat.card φ.range : ℕ)) := by
      rw [map_zpow₀, hTau14 _ (root_mem_adjoin e v0)]
    have hTauFix6 : ∀ a : e.K, τ a = a := fun a => hTau14 _ (mem_adjoin_of_mem_K e v0 _ a.2)
    have hzpos : 0 < e.v.ν z := e.v.ν.pos hzNe4
    have hu : e.v.ν (z / v0 ^ (m * (ε / Nat.card φ.range : ℕ))) ≤ 1 := by
      rw [map_div₀, hνf, div_self hzpos.ne']
    have hr := valuation_isometry_sub_lt_one e hW τ hτ hTauFix6 _ hu
    rw [map_div₀, hTauFixes, ← sub_div, map_div₀, hνf] at hr
    exact (div_lt_one hzpos).1 hr
  have hKernelFixStable : ∀ t : Γ, ∀ z, (∀ κ : Γ, φ κ = 1 → κ.1 z = z) → ∀ κ : Γ, φ κ = 1 → κ.1 (t.1 z) = t.1 z := by
    intro t z hz κ hκ
    have h2 : φ (t⁻¹ * κ * t) = 1 := by rw [map_mul, map_mul, hκ, mul_one, map_inv, inv_mul_cancel]
    have h3 := hz _ h2
    calc κ.1 (t.1 z) = (t * (t⁻¹ * κ * t)).1 z := by rw [show t * (t⁻¹ * κ * t) = κ * t by group]; rfl
      _ = t.1 ((t⁻¹ * κ * t).1 z) := rfl
      _ = t.1 z := by rw [h3]
  have hFixesAdjoin : ∀ τ : ℂ ≃+* ℂ, e.EquivariantBasisChanges τ → (∀ a ∈ IntermediateField.adjoin e.K {v0}, τ a = a) →
      τ x = x := by
    intro τ hτ hTau14
    have hTauFix6 : ∀ a : e.K, τ a = a := fun a => hTau14 _ (mem_adjoin_of_mem_K e v0 _ a.2)
    let t : Γ := ⟨τ, (hΓ τ).2 ⟨hτ, fun a ha => hTauFix6 ⟨a, ha⟩⟩⟩
    have hPhiPow : φ t ^ d = 1 := by
      obtain ⟨r, hr⟩ := hQ
      rw [hr, pow_mul, pow_card_eq_one', one_pow]
    have htd : (τ ^ d) x = x := hxf (t ^ d) (by rw [map_pow, hPhiPow])
    by_contra hNonzero
    have hy0 : τ x - x ≠ 0 := sub_ne_zero.2 hNonzero
    have hyA : IsAlgebraic e.K (τ x - x) :=
      ((isAlgebraic_map_of_fixing e τ hTauFix6 x hx).isIntegral.sub hx.isIntegral).isAlgebraic
    have hyf : ∀ κ : Γ, φ κ = 1 → κ.1 (τ x - x) = τ x - x := by
      intro κ hκ
      rw [map_sub, hxf κ hκ, hKernelFixStable t x hxf κ hκ]
    have hlt := hres τ hτ hTau14 (τ x - x) hyA hyf hy0
    have hValLt : ∀ i : ℕ, e.v.ν ((τ ^ i) (τ x - x) - (τ x - x)) < e.v.ν (τ x - x) := by
      intro i
      induction i with
      | zero =>
        rw [pow_zero]
        show e.v.ν ((τ x - x) - (τ x - x)) < _
        rw [sub_self, AbsoluteValue.map_zero]
        exact e.v.ν.pos hy0
      | succ i ih =>
        have h3 : (τ ^ (i + 1)) (τ x - x) - (τ x - x) =
            τ ((τ ^ i) (τ x - x) - (τ x - x)) + (τ (τ x - x) - (τ x - x)) := by
          rw [pow_succ']
          show τ ((τ ^ i) (τ x - x)) - (τ x - x) = τ ((τ ^ i) (τ x - x) - (τ x - x)) + (τ (τ x - x) - (τ x - x))
          rw [map_sub τ ((τ ^ i) (τ x - x)) (τ x - x)]
          ring
        rw [h3]
        exact lt_of_le_of_lt (e.v.add7 _ _) (max_lt (by rw [hτ]; exact ih) hlt)
    have hsum : ∑ i ∈ Finset.range d, (τ ^ i) (τ x - x) = 0 := by
      have h3 : ∀ i, (τ ^ i) (τ x - x) = (τ ^ (i + 1)) x - (τ ^ i) x := by
        intro i
        rw [map_sub, pow_succ]
        rfl
      rw [Finset.sum_congr rfl (fun i _ => h3 i), Finset.sum_range_sub (fun i => (τ ^ i) x), htd,
        pow_zero]
      exact sub_self x
    have hsplit : ∑ i ∈ Finset.range d, (τ ^ i) (τ x - x) =
        (d : ℂ) * (τ x - x) + ∑ i ∈ Finset.range d, ((τ ^ i) (τ x - x) - (τ x - x)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have hValMul : e.v.ν ((d : ℂ) * (τ x - x)) = e.v.ν (τ x - x) := by
      rw [AbsoluteValue.map_mul, valuation_natCast_eq_one_of_coprime5 e d ?_, one_mul]
      exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd e.v.hp.1).2
        (Nat.not_dvd_of_pos_of_lt hDPos (lt_of_le_of_lt (Nat.le_of_dvd hε hd) hεp)))
    have hSumValLt : e.v.ν (∑ i ∈ Finset.range d, ((τ ^ i) (τ x - x) - (τ x - x))) <
        e.v.ν ((d : ℂ) * (τ x - x)) := by
      rw [hValMul]
      exact valuation_sum_lt_of_forall_lt e _ _ (e.v.ν.pos hy0) _ (fun i _ => hValLt i)
    have h4 := valuation_add_eq_of_lt2 e hSumValLt
    rw [← hsplit, hsum, AbsoluteValue.map_zero, hValMul] at h4
    exact (e.v.ν.pos hy0).ne' h4.symm
  have hBasis13 := isIntegral_root_of_p e ε hε v0 hPowEq18
  have : FiniteDimensional e.K (IntermediateField.adjoin e.K {v0}) :=
    IntermediateField.adjoin.finiteDimensional hBasis13
  have : Algebra.IsAlgebraic e.K (IntermediateField.adjoin e.K {v0}) := Algebra.IsAlgebraic.of_finite _ _
  refine ⟨mem_of_fixed_by_isometries e hG _ x (hx.tower_top (L := IntermediateField.adjoin e.K {v0})) hFixesAdjoin, fun hx0 => ?_⟩
  obtain ⟨m, hm⟩ := hFixedNonzero x hx hxf hx0
  refine ⟨m * (d / Nat.card φ.range : ℕ), ?_⟩
  rw [hm]
  congr 1
  have h5 : ε / Nat.card φ.range = (ε / d) * (d / Nat.card φ.range) := by
    apply Nat.div_eq_of_eq_mul_left hc0
    rw [mul_assoc, Nat.div_mul_cancel hcd, Nat.div_mul_cancel hd]
  rw [h5]
  push_cast
  ring

end

def restrictRingEquiv (F : Subfield ℂ) (g : ℂ ≃+* ℂ) (h1 : ∀ x ∈ F, g x ∈ F) (h2 : ∀ x ∈ F, g.symm x ∈ F) :
    F ≃+* F where
  toFun x := ⟨g x, h1 x x.2⟩
  invFun x := ⟨g.symm x, h2 x x.2⟩
  left_inv x := Subtype.ext (g.symm_apply_apply (x : ℂ))
  right_inv x := Subtype.ext (g.apply_symm_apply (x : ℂ))
  map_mul' x y := Subtype.ext (map_mul g (x : ℂ) (y : ℂ))
  map_add' x y := Subtype.ext (map_add g (x : ℂ) (y : ℂ))

theorem restrictRingEquiv_pow_apply (F : Subfield ℂ) (g : ℂ ≃+* ℂ) (h1 : ∀ x ∈ F, g x ∈ F)
    (h2 : ∀ x ∈ F, g.symm x ∈ F) :
    ∀ (n : ℕ) (x : F), (((restrictRingEquiv F g h1 h2 ^ n) x : F) : ℂ) = ((g : ℂ →+* ℂ) ^ n) x := by
  intro n
  induction n with
  | zero =>
    intro x
    rw [pow_zero, pow_zero]
    rfl
  | succ n ih =>
    intro x
    rw [pow_succ, pow_succ]
    exact ih _

theorem pow_apply_root_eq (τ : ℂ →+* ℂ) (ζ v : ℂ) (hK : τ ζ = ζ) (hWitness : τ v = ζ * v) :
    ∀ n : ℕ, (τ ^ n) v = ζ ^ n * v := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    show τ ((τ ^ n) v) = _
    rw [ih, map_mul, map_pow, hK, hWitness]
    ring

theorem pow_apply_fixed (τ : ℂ →+* ℂ) (a : ℂ) (h : τ a = a) : ∀ n : ℕ, (τ ^ n) a = a := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    show τ ((τ ^ n) a) = a
    rw [ih, h]

section
variable {p : ℕ} (e : Loc p)

theorem valuation_root_of_unity_sub_one (ε : ℕ) (hε : 0 < ε) (hεp : ε < p) (η : ℂ) (hη : η ^ ε = 1) (hEtaNe2 : η ≠ 1) :
    e.v.ν (η - 1) = 1 := by
  have hValEta : e.v.ν η = 1 := by
    have h := congrArg e.v.ν hη
    rw [AbsoluteValue.map_pow, AbsoluteValue.map_one] at h
    exact (pow_eq_one_iff_of_nonneg (e.v.ν.nonneg _) hε.ne').1 h
  have hle : e.v.ν (η - 1) ≤ 1 :=
    (valuation_sub_le_max5 e η 1).trans (by rw [hValEta, AbsoluteValue.map_one, max_self])
  apply le_antisymm hle
  by_contra hlt
  push Not at hlt
  have hk : ∀ k : ℕ, e.v.ν (η ^ k - 1) < 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h3 : η ^ (k + 1) - 1 = η * (η ^ k - 1) + (η - 1) := by ring
      rw [h3]
      refine lt_of_le_of_lt (e.v.add7 _ _) (max_lt ?_ hlt)
      rw [AbsoluteValue.map_mul, hValEta, one_mul]
      exact ih
  have hGeomSum : ∑ k ∈ Finset.range ε, η ^ k = 0 := by
    rw [geom_sum_eq hEtaNe2, hη, sub_self, zero_div]
  have hsplit : ∑ k ∈ Finset.range ε, η ^ k = (ε : ℂ) + ∑ k ∈ Finset.range ε, (η ^ k - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ring
  have hValEpsilon : e.v.ν (ε : ℂ) = 1 := valuation_natCast_eq_one_of_coprime5 e ε (Nat.Coprime.symm
    ((Nat.Prime.coprime_iff_not_dvd e.v.hp.1).2 (Nat.not_dvd_of_pos_of_lt hε hεp)))
  have hs : e.v.ν (∑ k ∈ Finset.range ε, (η ^ k - 1)) < e.v.ν (ε : ℂ) := by
    rw [hValEpsilon]
    exact valuation_sum_lt_of_forall_lt e _ 1 one_pos _ (fun k _ => hk k)
  have h4 := valuation_add_eq_of_lt2 e hs
  rw [← hsplit, hGeomSum, AbsoluteValue.map_zero, hValEpsilon] at h4
  exact zero_ne_one h4

end

theorem tower_existence_reduction_holds : TowerExistenceReduction := by
  unfold TowerExistenceReduction AdmissibleTowerExists
  intro hW hG p e ε hε hεp
  obtain ⟨v0, hPowEq18⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ) hε
  obtain ⟨zeta, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ ε := ⟨_, Complex.isPrimitiveRoot_exp ε hε.ne'⟩
  have hQuotMem2 : zeta ∈ e.K := root_of_unity_mem_K e ε hε hεp hζ.pow_eq_one
  have hRootAux3 := root_ne_zero3 e ε hε v0 hPowEq18
  have hQuotNe : zeta ≠ 0 := hζ.ne_zero hε.ne'
  have hDeg14 := valuation_root_pow_eq e ε v0 hPowEq18
  have hBasis13 := isIntegral_root_of_p e ε hε v0 hPowEq18
  have hdim := adjoin_root_dim_eq e hW ε hε v0 hPowEq18
  obtain ⟨hRootNe, hRootVal⟩ := valuation_root_pos_lt_one e ε hε v0 hDeg14
  obtain ⟨hTauNeZero, hTauMem, hTauFix6, hTauV⟩ := exists_isometry_map_root e hW hG ε hε v0 (zeta * v0) hPowEq18
    (by rw [mul_pow, hζ.pow_eq_one, one_mul, hPowEq18])
  have hSigmaPow : (e.v.σ v0) ^ ε = p := by rw [← map_pow, hPowEq18, map_natCast]
  obtain ⟨ρ, hIAux, hCompactSupport, hValInv⟩ := exists_isometry_map_root e hW hG ε hε (e.v.σ v0) v0 hSigmaPow hPowEq18
  have hSigmaCompat : ∀ a : e.K, e.v.σ a = ((e.σ a : e.K) : ℂ) := fun a => (e.hK.1 a).symm
  have hSigmaSymmCast : ∀ a : e.K, e.v.σ.symm a = ((e.σ.symm a : e.K) : ℂ) := fun a =>
    e.v.σ.injective (by rw [RingEquiv.apply_symm_apply, hSigmaCompat, RingEquiv.apply_symm_apply])
  have hRhoSymmFix : ∀ a : e.K, ρ.symm a = a := fun a => ρ.injective (by rw [RingEquiv.apply_symm_apply, hCompactSupport])
  have hTauSymmFix : ∀ a : e.K, hTauNeZero.symm a = a := fun a => hTauNeZero.injective (by rw [RingEquiv.apply_symm_apply, hTauFix6])
  have hCompMem3 : ∀ a : e.K, (e.v.σ.trans ρ) a ∈ e.K := fun a => by
    show ρ (e.v.σ a) ∈ e.K
    rw [hSigmaCompat, hCompactSupport]
    exact (e.σ a).2
  have hCompSymmMem : ∀ a : e.K, (e.v.σ.trans ρ).symm a ∈ e.K := fun a => by
    show e.v.σ.symm (ρ.symm a) ∈ e.K
    rw [hRhoSymmFix, hSigmaSymmCast]
    exact (e.σ.symm a).2
  have hCompSpec2 : e.EquivariantBasisChanges (e.v.σ.trans ρ) := fun a => by
    show e.v.ν (ρ (e.v.σ a)) = _
    rw [hIAux, (e.v.fr a).1]
  have hst : ∀ g : ℂ ≃+* ℂ, (∀ a : e.K, g a ∈ e.K) → ∀ x ∈ rootField2 e v0, g x ∈ rootField2 e v0 :=
    fun g hg x hx => map_mem_adjoin_root e ε hε hεp v0 hPowEq18 hBasis13 (g : ℂ →+* ℂ) hg x hx
  have hV0Mem : v0 ∈ rootField2 e v0 := root_mem_adjoin e v0
  have hQuotMem : zeta ∈ rootField2 e v0 := mem_adjoin_of_mem_K e v0 _ hQuotMem2
  have hVal8 : (⟨v0, hV0Mem⟩ : rootField2 e v0) ∈ rootValuationRing e v0 := (mem_rootValuationRing_iff e v0 _).2 hRootVal.le
  let sF : rootField2 e v0 ≃+* rootField2 e v0 :=
    restrictRingEquiv _ (e.v.σ.trans ρ) (hst _ hCompMem3) (hst _ hCompSymmMem)
  let tauRestrict : rootField2 e v0 ≃+* rootField2 e v0 :=
    restrictRingEquiv _ hTauNeZero (hst hTauNeZero (fun a => by rw [hTauFix6]; exact a.2)) (hst hTauNeZero.symm (fun a => by rw [hTauSymmFix]; exact a.2))
  let v0Unit : (rootField2 e v0)ˣ := Units.mk0 ⟨v0, hV0Mem⟩ (fun h => hRootAux3 (congrArg Subtype.val h))
  let quotUnit : (rootField2 e v0)ˣ := Units.mk0 ⟨zeta, hQuotMem⟩ (fun h => hQuotNe (congrArg Subtype.val h))
  have hres : ∀ (g : ℂ ≃+* ℂ), e.EquivariantBasisChanges g → (∀ a : e.K, g a = a) → ∀ y : rootField2 e v0,
      e.v.ν (y : ℂ) ≤ 1 → e.v.ν (g y - y) < 1 := fun g hg hFixK y hy => valuation_isometry_sub_lt_one e hW g hg hFixK _ hy
  let T : AdmissibleSubspaceSequence p ε e.K (rootField2 e v0) :=
    { ι := kToRootField e v0
      W := e.W
      O := rootValuationRing e v0
      ϖ := e.ϖ
      v := v0Unit
      ζ := quotUnit
      σ := e.σ
      s := sF
      τ := tauRestrict
      int := fun a => by
        rw [mem_rootValuationRing_iff, mem_W_iff_valuation_le_one2]
        rfl
      basics2 := ⟨(hW.2 p e).1, ⟨rootValuationRing_isNoetherian e hW ε hε v0 hPowEq18, hVal8,
              maximalIdeal_eq_span_root e hW ε hε v0 hPowEq18 ⟨_, hVal8⟩ rfl⟩, e.hϖ,
              Subtype.ext (by show v0 ^ ε = ((p : rootField2 e v0) : ℂ); rw [hPowEq18]; exact (map_natCast (rootField2 e v0).subtype p).symm), e.v.hp.1, hε⟩
      torsion_bound_of_projection_inputs := ⟨W_isAdicComplete e hW, rootValuationRing_isAdicComplete e hW ε hε v0 hPowEq18 ⟨_, hVal8⟩ rfl, (hW.2 p e).2.2.2.2.2.1,
              rootResidueField_isAlgClosed e hW v0⟩
      is_galois_of_algebraic_alg_closed := by
        refine ⟨fun a => Subtype.ext ?_, Subtype.ext hValInv, Subtype.ext hTauV, Subtype.ext (hTauFix6 ⟨zeta, hQuotMem2⟩),
          ?_, ?_, ?_, ?_⟩
        · show ρ (e.v.σ a) = ((e.σ a : e.K) : ℂ)
          rw [hSigmaCompat, hCompactSupport]
        · refine RingEquiv.ext fun x => Subtype.ext ?_
          rw [restrictRingEquiv_pow_apply]
          show ((hTauNeZero : ℂ →+* ℂ) ^ ε) x = (x : ℂ)
          exact eq_on_adjoin_of_eq_root e hBasis13 _ (RingHom.id ℂ)
            (fun a => pow_apply_fixed _ _ (hTauFix6 a) ε) (fun a => rfl)
            (by rw [pow_apply_root_eq _ zeta v0 (hTauFix6 ⟨zeta, hQuotMem2⟩) hTauV ε, hζ.pow_eq_one, one_mul]; rfl) _ x.2
        · apply Units.ext
          apply Subtype.ext
          show zeta ^ ε = 1
          exact hζ.pow_eq_one
        · intro x
          constructor
          · intro h
            exact ⟨⟨x, mem_K_of_fixed_by_kummer e hW ε hε hεp v0 hDeg14 hBasis13 hdim zeta hζ hTauNeZero hTauFix6 hTauV x x.2
              (congrArg Subtype.val h)⟩, Subtype.ext rfl⟩
          · rintro ⟨a, rfl⟩
            exact Subtype.ext (hTauFix6 a)
        · intro i hi
          by_contra hnd
          have hNonzero : zeta ^ i ≠ 1 := fun h => hnd (hζ.dvd_of_pow_eq_one i h)
          have hη : (zeta ^ i) ^ ε = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
          have h1 := valuation_root_of_unity_sub_one e ε hε hεp _ hη hNonzero
          rw [mem_rootValuationRing_iff] at hi
          have hi' : e.v.ν ((zeta ^ i - 1) / v0) ≤ 1 := hi
          rw [map_div₀, h1] at hi'
          have := one_lt_one_div hRootNe hRootVal
          linarith
      iso := by
        intro x
        refine ⟨?_, ?_, fun hx => ⟨?_, ?_, ?_⟩⟩
        · rw [mem_rootValuationRing_iff, mem_rootValuationRing_iff]
          exact Iff.of_eq (congrArg (· ≤ (1 : ℝ)) (hCompSpec2 x))
        · rw [mem_rootValuationRing_iff, mem_rootValuationRing_iff]
          exact Iff.of_eq (congrArg (· ≤ (1 : ℝ)) (hTauMem x))
        · have hx1 := (mem_rootValuationRing_iff e v0 x).1 hx
          rw [mem_rootValuationRing_iff]
          show e.v.ν ((ρ (e.v.σ x) - (x : ℂ) ^ p) / v0) ≤ 1
          have hlt : e.v.ν (ρ (e.v.σ x) - (x : ℂ) ^ p) < 1 := by
            have h2 : ρ (e.v.σ x) - (x : ℂ) ^ p = (ρ (e.v.σ x) - e.v.σ x) + (e.v.σ x - (x : ℂ) ^ p) := by ring
            rw [h2]
            refine lt_of_le_of_lt (e.v.add7 _ _) (max_lt ?_ ((e.v.fr x).2 hx1))
            exact valuation_isometry_sub_lt_one e hW ρ hIAux hCompactSupport _ (by rw [(e.v.fr x).1]; exact hx1)
          have hmem : ρ (e.v.σ x) - (x : ℂ) ^ p ∈ IntermediateField.adjoin e.K {v0} :=
            sub_mem (hst _ hCompMem3 x x.2) (pow_mem x.2 _)
          have hle := valuation_le_root_of_pow_eq e hW ε hε v0 hPowEq18 _ hmem hlt
          rw [map_div₀]
          exact div_le_one_of_le₀ hle (e.v.ν.nonneg _)
        · have hx1 := (mem_rootValuationRing_iff e v0 x).1 hx
          rw [mem_rootValuationRing_iff]
          show e.v.ν ((hTauNeZero x - (x : ℂ)) / v0) ≤ 1
          have hlt := valuation_isometry_sub_lt_one e hW hTauNeZero hTauMem hTauFix6 _ hx1
          have hmem : hTauNeZero x - (x : ℂ) ∈ IntermediateField.adjoin e.K {v0} :=
            sub_mem (hst hTauNeZero (fun a => by rw [hTauFix6]; exact a.2) x x.2) x.2
          have hle := valuation_le_root_of_pow_eq e hW ε hε v0 hPowEq18 _ hmem hlt
          rw [map_div₀]
          exact div_le_one_of_le₀ hle (e.v.ν.nonneg _)
        · exact exists_poly_eval_root_eq e hW ε hε v0 hPowEq18 x hx }
  refine ⟨rootField2 e v0, T, ⟨fun a => rfl, rfl, rfl, rfl, fun x => mem_rootValuationRing_iff e v0 x⟩, ?_, ?_⟩
  · intro g hg
    rcases hg with h | h
    · rw [h]
      exact ⟨e.v.σ.trans ρ, hCompSpec2, fun x => rfl⟩
    · rw [Set.mem_singleton_iff.1 h]
      exact ⟨hTauNeZero, hTauMem, fun x => rfl⟩
  · intro d hd Γ Q _ φ hΓ hQ x hx hxf
    exact mem_adjoin_of_fixed_by_kernel e hW hG ε hε hεp v0 hPowEq18 d hd Γ Q φ hΓ hQ x hx hxf


end PureShimura2.LatticeModel
