/- Reading edition
Studies vanishing orders of natural numbers at primes of a number field, showing each
prime lies over one rational prime and that weighted log norms sum to degree times log l.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements
public import P.Consequences.V.VanishingOrderProductFormula
public import P.AdditionalResults.P.ProjectiveVanishingOrderBasics

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {L : Type} [Field L] [NumberField L]

private theorem valuation_nat_cast_le_one (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) :
    w.valuation L (n : L) ≤ 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) n, HeightOneSpectrum.valuation_of_algebraMap]
  exact w.intValuation_le_one _

private theorem natCast_mem_asIdeal_of_valuation_lt_one {w : HeightOneSpectrum (𝓞 L)} {n : ℕ}
    (hw : w.valuation L (n : L) < 1) : (n : 𝓞 L) ∈ w.asIdeal := by
  rw [← map_natCast (algebraMap (𝓞 L) L) n, HeightOneSpectrum.valuation_of_algebraMap] at hw
  exact (w.intValuation_lt_one_iff_mem _).1 hw

theorem order_natCast_eq_zero_of_not_dvd {w : HeightOneSpectrum (𝓞 L)} {l n : ℕ} (hl : l.Prime)
    (hw : w.valuation L (l : L) < 1) (hn : ¬ l ∣ n) : projectiveVanishingOrder w (n : L) = 0 := by
  have hLogAux := natCast_mem_asIdeal_of_valuation_lt_one hw
  have hNormEq : (n : 𝓞 L) ∉ w.asIdeal := by
    intro hNormEq
    obtain ⟨a, b, hab⟩ : IsCoprime (l : ℤ) (n : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hl).2 hn)
    have h1 : (a : 𝓞 L) * (l : 𝓞 L) + (b : 𝓞 L) * (n : 𝓞 L) = 1 := by
      exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 L) hab
    apply w.isPrime.ne_top
    rw [Ideal.eq_top_iff_one, ← h1]
    exact add_mem (Ideal.mul_mem_left _ _ hLogAux) (Ideal.mul_mem_left _ _ hNormEq)
  exact NumberFieldHeights.vanishingOrder_natCast_of_dvd_pow w hNormEq (dvd_pow_self n one_ne_zero)

theorem order_natCast_pos {w : HeightOneSpectrum (𝓞 L)} {l : ℕ} (hl : l ≠ 0)
    (hw : w.valuation L (l : L) < 1) :
    0 < projectiveVanishingOrder w (l : L) := by
  have h := NumberFieldHeights.one_le_vanishingOrder_natCast w hl (natCast_mem_asIdeal_of_valuation_lt_one hw)
  exact lt_of_lt_of_le one_pos h

private theorem prime_eq_of_valuation_lt_one {w : HeightOneSpectrum (𝓞 L)} {l l' : ℕ} (hl : l.Prime)
    (hl' : l'.Prime) (h : w.valuation L (l : L) < 1) (h' : w.valuation L (l' : L) < 1) :
    l = l' := by
  by_contra hNonzero
  have h0 := order_natCast_eq_zero_of_not_dvd hl h
    (fun hd => hNonzero ((Nat.prime_dvd_prime_iff_eq hl hl').1 hd))
  have hpos := order_natCast_pos hl'.ne_zero h'
  omega

private theorem finsum_vanishing_order_mul_log_abs_norm {l : ℕ} (hl : l ≠ 0) :
    ∑ᶠ w : HeightOneSpectrum (𝓞 L), (projectiveVanishingOrder w (l : L) : ℝ) * log (Ideal.absNorm w.asIdeal) =
      finrank ℚ L * log l := by
  rw [(vanishingOrder_product_formula L (l : L)).2.1 (Nat.cast_ne_zero.2 hl)]
  simp only [map_natCast, Complex.norm_natCast, Finset.sum_const, Finset.card_univ,
    NumberField.Embeddings.card, nsmul_eq_mul]

theorem exists_places_sum_log_primes (P : Finset ℕ) (hP : ∀ l ∈ P, l.Prime) :
    ∃ (T : Finset (HeightOneSpectrum (𝓞 L))) (r : HeightOneSpectrum (𝓞 L) → ℕ),
      (∀ w ∈ T, r w ∈ P ∧ w.valuation L (r w : L) < 1) ∧
      ∑ w ∈ T, (projectiveVanishingOrder w (r w : L) : ℝ) * log (Ideal.absNorm w.asIdeal) =
        finrank ℚ L * ∑ l ∈ P, log l := by
  have hfin : ∀ l : ℕ, (Function.support fun w : HeightOneSpectrum (𝓞 L) =>
      projectiveVanishingOrder w (l : L)).Finite := fun l => (vanishingOrder_product_formula L (l : L)).1
  set S : ℕ → Finset (HeightOneSpectrum (𝓞 L)) := fun l => (hfin l).toFinset with hS4
  have hS : ∀ l ∈ P, ∀ w, w ∈ S l ↔ w.valuation L (l : L) < 1 := by
    intro l hl w
    have hx : (l : L) ≠ 0 := Nat.cast_ne_zero.2 (hP l hl).ne_zero
    simp only [hS4, Set.Finite.mem_toFinset, Function.mem_support]
    rw [show projectiveVanishingOrder w (l : L) = NumberFieldHeights.projectiveVanishingOrder w (l : L) from rfl,
      NumberFieldHeights.vanishingOrder_ne_zero_iff w hx]
    exact ⟨fun h => lt_of_le_of_ne (valuation_nat_cast_le_one w l) h, ne_of_lt⟩
  set r : HeightOneSpectrum (𝓞 L) → ℕ :=
    fun w => if h : ∃ l ∈ P, w ∈ S l then h.choose else 0 with hrDef2
  have hr : ∀ l ∈ P, ∀ w ∈ S l, r w = l := by
    intro l hl w hw
    have h : ∃ l ∈ P, w ∈ S l := ⟨l, hl, hw⟩
    simp only [hrDef2, h, ↓reduceDIte]
    obtain ⟨hGenCond, hSRel⟩ := h.choose_spec
    exact prime_eq_of_valuation_lt_one (hP _ hGenCond) (hP l hl) ((hS _ hGenCond w).1 hSRel) ((hS l hl w).1 hw)
  have hdisj : (P : Set ℕ).PairwiseDisjoint S := by
    intro l hl l' hl' hNonzero
    rw [Function.onFun, Finset.disjoint_left]
    intro w h1 h2
    exact hNonzero ((hr l hl w h1).symm.trans (hr l' hl' w h2))
  refine ⟨P.biUnion S, r, ?_, ?_⟩
  · intro w hw
    obtain ⟨l, hl, hwl⟩ := Finset.mem_biUnion.1 hw
    rw [hr l hl w hwl]
    exact ⟨hl, (hS l hl w).1 hwl⟩
  · rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.sum_congr rfl fun w hw => by rw [hr l hl w hw],
      ← finsum_vanishing_order_mul_log_abs_norm (L := L) (hP l hl).ne_zero]
    refine (finsum_eq_sum_of_support_subset _ ?_).symm
    intro w hw
    rw [Function.mem_support] at hw
    simp only [Finset.mem_coe, hS4, Set.Finite.mem_toFinset, Function.mem_support]
    intro h0
    exact hw (by rw [h0]; simp)

theorem finite_ringHom (F : Type) [Field F] [NumberField F] : Finite (F →+* L) :=
  inferInstance

theorem card_ringHom_le_finrank (F : Type) [Field F] [NumberField F] : Nat.card (F →+* L) ≤ finrank ℚ F := by
  rw [Nat.card_congr (RingHom.equivRatAlgHom F L)]
  have h := cardinalMk_algHom ℚ F L
  rw [Module.finrank_linearMap_self, ← Nat.cast_card] at h
  exact_mod_cast h

end ArithmeticResults.DegreeTheory
