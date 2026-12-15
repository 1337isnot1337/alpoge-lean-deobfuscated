/- Reading edition
Lifts countable saturation to arbitrary countable index sets, realizes any valuation cut
outside the base value group with matching power classes, and transfers that matching to
all polynomial evaluations.
-/

import P.AdditionalResults.V.ValuationPowerClassMatching

namespace Computable2.PadicBackAndForth

open Polynomial

variable {K K' : Type} [Field K] [Field K'] {p : ℕ} [hp : Fact p.Prime] {O : ValuationSubring K}
  {O' : ValuationSubring K'} {k : Type} [Field k] [Algebra k K] [Algebra k K']

local notation "v" => ValuationSubring.valuation O
local notation "v'" => ValuationSubring.valuation O'
local notation "ι" => algebraMap k K
local notation "ι'" => algebraMap k K'

theorem exists_of_finite_satisfiable (hr : IsCountablySaturated O) {I : Type} [Countable I] [Nonempty I] (g h : I → K[X]) (n : I → ℕ)
    (c : I → K) (H : ∀ S : Finset I, ∃ x, ∀ i ∈ S, v ((g i).eval x) < v ((h i).eval x) ∧
      ∃ y, y ^ n i = c i * x) :
    ∃ x, ∀ i, v ((g i).eval x) < v ((h i).eval x) ∧ ∃ y, y ^ n i = c i * x := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat I
  obtain ⟨x, hx⟩ := hr (g ∘ e) (h ∘ e) (n ∘ e) (c ∘ e) fun m => (H ((Finset.range m).image e)).imp
    fun x hx i hi => hx _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hi))
  exact ⟨x, he.forall.2 hx⟩

variable (h : PadicValuationAxioms p O) (h' : PadicValuationAxioms p O')
  (hs : ∀ c : k, SamePowerClass (algebraMap k K c) (algebraMap k K' c))
  (hmax : ∀ (y : K) (y' : K'), IsAlgebraic k y →
    (∀ g : k[X], SamePowerClass (aeval y g) (aeval y' g)) → y ∈ Set.range (algebraMap k K))
  (hr : IsCountablySaturated O') [Countable k]
include h h' hs hmax hr

theorem exists_cut_preserving {y : K} (hy : ∀ c, v y ≠ v (ι c)) (h1 : v (ι 1) < v y) : ∃ y', SamePowerClass y y' ∧
    ∀ c, (v (ι c) < v y → v' (ι' c) < v' y') ∧ (v y < v (ι c) → v' y' < v' (ι' c)) := by
  classical
  have hNonzero44 := ne_zero_of_val_lt h1
  choose d t d0 e using fun N : ℕ => exists_bounded_representation3 h (Nat.add_one_ne_zero N) y
  obtain ⟨y', H⟩ := exists_of_finite_satisfiable hr (I := k × ℕ) (fun i => if v (ι i.1) < v y then C (ι' i.1) else X)
    (fun i => if v (ι i.1) < v y then X else C (ι' i.1)) (fun i => i.2 + 1)
    (fun i => (d i.2 : K')⁻¹) fun S => by
      have M0 : ∏ i ∈ S, (i.2 + 1) ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => Nat.succ_ne_zero _
      obtain ⟨c, s, c0, hcsSpec⟩ := exists_bounded_representation3 h M0 y
      obtain ⟨α, hAlphaMem, hAlphaMax⟩ := Finset.exists_max_image
        ((insert 1 (S.image Prod.fst)).filter fun c => v (ι c) < v y) (fun c => v (ι c))
        ⟨1, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, h1⟩⟩
      have α0 : ι α ≠ 0 := fun e => by
        simpa [e] using hAlphaMax 1 (Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, h1⟩)
      obtain ⟨j, -, w, hw⟩ := exists_val_eq_prime_pow_mul_pow h h' hs hmax M0 (α / (c * p))
      obtain ⟨b, hb⟩ : ∃ b, b = c * w ^ ∏ i ∈ S, (i.2 + 1) := ⟨_, rfl⟩
      have hValAlphaEq : v (ι α) = v (p ^ (j + 1) * ι b) := by
        rw [map_div₀, map_div₀, div_eq_iff ((v).ne_zero_iff.2 (by
          simpa using ⟨natCast_ne_zero4 h c0, prime_cast_ne_zero2 h⟩)), ← map_mul] at hw
        rw [hw, hb]
        congr 1
        simp only [map_mul, map_pow, map_natCast]
        ring
      have hValAlphaLt : v (ι α) < v (ι b) := by
        have := right_ne_zero_of_mul ((v).ne_zero_iff.1 (hValAlphaEq ▸ (v).ne_zero_iff.2 α0))
        rw [hValAlphaEq, pow_succ, mul_assoc]
        exact (mul_le_of_le_one (val_natCast_pow_le_one _ _ _) _).trans_lt (val_prime_mul_lt h this)
      have hValBLt : v (ι b) < v y := by
        by_contra h2
        obtain ⟨i, hi⟩ := metric_consequence_of_model h (hValAlphaEq ▸ (Finset.mem_filter.1 hAlphaMem).2.le) (not_lt.1 h2)
        exact hy (p ^ i * b) (by rw [hi, map_mul ι, map_pow, map_natCast])
      refine ⟨ι' b, fun i hi => ⟨?_, ?_⟩⟩
      · split_ifs with h2
        · rw [eval_C, eval_X, ← valuation_lt_iff h h' hs]
          exact (hAlphaMax _ (Finset.mem_filter.2
            ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi), h2⟩)).trans_lt hValAlphaLt
        · rw [eval_C, eval_X, ← valuation_lt_iff h h' hs]
          exact hValBLt.trans_le (not_lt.1 h2)
      · obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun i : k × ℕ => i.2 + 1) hi
        have := (hs ((d i.2 : k)⁻¹ * b)).exists_root_of_pow_eq h h' i.2.succ_ne_zero ⟨t i.2 * (ι w / s) ^ q, by
          have s0 := right_ne_zero_of_mul (hcsSpec ▸ hNonzero44)
          have := natCast_ne_zero4 h (d0 i.2)
          rw [mul_pow, ← pow_mul, mul_comm q, Nat.succ_eq_add_one, ← hq, hb, div_pow]
          simp only [map_mul, map_pow, map_natCast, map_inv₀]
          field_simp
          linear_combination ι w ^ (∏ i ∈ S, (i.2 + 1)) * ((e i.2).symm.trans hcsSpec)⟩
        simpa using this
  have cut : ∀ c, (v (ι c) < v y → v' (ι' c) < v' y') ∧ (v y < v (ι c) → v' y' < v' (ι' c)) :=
    fun c => ⟨fun h2 => by simpa [h2] using (H (c, 0)).1,
      fun h2 => by simpa [h2.not_gt] using (H (c, 0)).1⟩
  refine ⟨y', ⟨iff_of_false hNonzero44 (ne_zero_of_val_lt ((cut 1).1 h1)), fun n hn => ?_⟩, cut⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨z, hz⟩ := (H (0, n)).2
  exact ⟨d n, t n, z, d0 n, e n, by rw [hz, mul_inv_cancel_left₀ (natCast_ne_zero4 h' (d0 n))]⟩

omit hp h h' hs hmax hr in
theorem inv_lt_inv_iff {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : w a⁻¹ < w b⁻¹ ↔ w b < w a := by
  rw [map_inv₀, map_inv₀,
    inv_lt_inv₀ (zero_lt_iff.2 (w.ne_zero_iff.2 ha)) (zero_lt_iff.2 (w.ne_zero_iff.2 hb))]

theorem exists_matching_val_cut {y : K} (hy : ∀ c, v y ≠ v (ι c)) : ∃ y', SamePowerClass y y' ∧
    ∀ c, (v (ι c) < v y → v' (ι' c) < v' y') ∧ (v y < v (ι c) → v' y' < v' (ι' c)) := by
  have hNonzero44 : y ≠ 0 := by rintro rfl; simpa using hy 0
  rcases (hy 1).lt_or_gt with h1 | h1
  swap
  · exact exists_cut_preserving h h' hs hmax hr hy h1
  obtain ⟨z, s, cut⟩ := exists_cut_preserving h h' hs hmax hr (y := y⁻¹)
    (fun c e => hy c⁻¹ (by rw [map_inv₀, map_inv₀, ← e, map_inv₀, inv_inv]))
    (by rwa [← inv_one, map_inv₀ ι, inv_lt_inv_iff _ (by simp) hNonzero44])
  obtain ⟨z, rfl⟩ : ∃ w, z = w⁻¹ := ⟨z⁻¹, (inv_inv z).symm⟩
  have s' : SamePowerClass y z := by simpa using s.inv2 h h'
  have z0 := mt s'.1.2 hNonzero44
  refine ⟨z, s', fun c => ?_⟩
  rcases eq_or_ne c 0 with rfl | c0
  · simp [zero_lt_iff, z0]
  have c1 := (_root_.map_ne_zero ι).2 c0
  have c2 := (_root_.map_ne_zero ι').2 c0
  have := cut c⁻¹
  rw [map_inv₀ ι, map_inv₀ ι', inv_lt_inv_iff _ c1 hNonzero44, inv_lt_inv_iff _ hNonzero44 c1, inv_lt_inv_iff _ c2 z0, inv_lt_inv_iff _ z0 c2] at this
  exact this.symm

theorem exists_poly_match_of_new_val {y : K} (hy : ∀ c, v y ≠ v (ι c)) :
    ∃ y' : K', ∀ g : k[X], SamePowerClass (aeval y g) (aeval y' g) := by
  have hNonzero44 : y ≠ 0 := by rintro rfl; simpa using hy 0
  obtain ⟨y', s, cut⟩ := exists_matching_val_cut h h' hs hmax hr hy
  refine ⟨y', fun g => similar_aeval_of_cuts h h' hs s hNonzero44 (fun m m0 _ c e =>
    (exists_valuation_eq_of_pow h h' hs hmax ⟨m, m0, c, e⟩).elim hy) (fun m m0 c => ?_) g.natDegree.lt_succ_self⟩
  obtain ⟨i, hi, w, e⟩ := exists_val_eq_prime_pow_mul_pow h h' hs hmax m0 c
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi.le
  have l1 : v (ι c) ≤ v (ι (w ^ (i + j))) := by
    rw [e, map_mul ι, map_pow, map_natCast]; exact mul_le_of_le_one (val_natCast_pow_le_one _ _ _) _
  have hValPowLe : v (ι ((p * w) ^ (i + j))) ≤ v (ι c) := by
    rw [e, show (p * w) ^ (i + j) = p ^ j * (p ^ i * w ^ (i + j)) by ring, map_mul ι, map_pow,
      map_natCast]
    exact mul_le_of_le_one (val_natCast_pow_le_one _ _ _) _
  have hAppLeFirst := (valuation_le_iff2 h h' hs _ _).1 l1
  have hAppLeSecond := (valuation_le_iff2 h h' hs _ _).1 hValPowLe
  rw [map_pow (algebraMap k _)] at l1 hValPowLe hAppLeFirst hAppLeSecond
  have hValMulMono : v y < v (ι w) → v y < v (ι (p * w)) := fun h2 =>
    ((additional_joint_input_proof h h2).trans_eq (by rw [map_mul ι, map_natCast])).lt_of_ne (hy _)
  refine ⟨fun h2 => hAppLeFirst.trans_lt ((pow_lt_pow_iff m0).2 ((cut w).1 ?_)),
    fun h2 => ((pow_lt_pow_iff m0).2 ((cut _).2 (hValMulMono ((pow_lt_pow_iff m0).1 (h2.trans_le l1))))).trans_le hAppLeSecond⟩
  exact (hy w).lt_or_gt.resolve_left fun h3 => (hValMulMono h3).not_gt ((pow_lt_pow_iff m0).1 (hValPowLe.trans_lt h2))

end Computable2.PadicBackAndForth
