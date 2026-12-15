/- Reading edition
Combines a weighted prime estimate with lower bounds on positive vanishing orders to bound
the normalized prime sum for distinct embeddings satisfying the trace condition.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements
import P.Consequences.I.InertiaFixesPrimeOrderRoots
import P.Consequences.F.FrickeIntegralityAtNumberFieldPrimes
import P.Consequences.N.NonCMExcludesExceptionalJInvariants
import P.Consequences.I.IntermediateFieldDegreeAndVanishing
import P.Consequences.P.PrimeVanishingOrdersOverNumberFields
import P.Consequences.H.HeightInvarianceAndRootBound

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical
private lemma valuation_le_one_of_order_nonneg3 {L : Type} [Field L] [NumberField L]
    {w : HeightOneSpectrum (𝓞 L)} {x : L} (h : 0 ≤ projectiveVanishingOrder w x) : w.valuation L x ≤ 1 := by
  have h' : WithZero.log (w.valuation L x) ≤ 0 := by
    unfold projectiveVanishingOrder at h
    linarith
  simpa using WithZero.le_exp_of_log_le h'

private lemma vanishing_order_pos_of_valuation_lt_one {L : Type} [Field L] [NumberField L]
    {w : HeightOneSpectrum (𝓞 L)} {x : L} (hx : x ≠ 0) (h : w.valuation L x < 1) :
    0 < projectiveVanishingOrder w x := by
  have hWitness : w.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl : WithZero.log (w.valuation L x) < 0 :=
    (WithZero.log_lt_iff_lt_exp hWitness).2 (by simpa using h)
  unfold projectiveVanishingOrder
  omega

private lemma embeddings_eq_of_agree_on_generator {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    {x : F} (hx : IntermediateField.adjoin ℚ {x} = ⊤) {a b : F →+* L} (h : a x = b x) : a = b := by
  let e := (IntermediateField.topEquiv (F := ℚ) (E := F)).toAlgHom
  have key : a.toRatAlgHom.comp e = b.toRatAlgHom.comp e := by
    refine IntermediateField.algHom_ext_of_eq_adjoin ℚ hx.symm ?_
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact h
  ext y
  exact congrArg (fun φ => φ ⟨y, IntermediateField.mem_top⟩) key

private lemma order_lower_bound_of_subfield_degree {L : Type} [Field L] [NumberField L] (E : IntermediateField ℚ L)
    {w : HeightOneSpectrum (𝓞 L)} {l d : ℕ} (hl : l.Prime) (hE : finrank ℚ E ≤ d ^ 2) (hd : 0 < d)
    {y : L} (hy : y ∈ E) (hpos : 0 < projectiveVanishingOrder w y) :
    (projectiveVanishingOrder w (l : L) : ℝ) / d ^ 2 ≤ projectiveVanishingOrder w y := by
  have h1 : (projectiveVanishingOrder w (l : L) : ℝ) ≤ (finrank ℚ E : ℝ) * projectiveVanishingOrder w y := by
    exact_mod_cast prime_order_le_finrank_mul_order E hl hy hpos
  have h2 : (finrank ℚ E : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast hE
  have h3 : (0 : ℝ) < projectiveVanishingOrder w y := by exact_mod_cast hpos
  have hDSqPos : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ hDSqPos]
  nlinarith
theorem trace_zero_prime_sum_le (hLocalOrderBound : localOrderHeightBound) {F : Type} [Field F] [NumberField F]
    {W : WeierstrassCurve F} {p d : ℕ} [Fact p.Prime] {L : Type} [Field L] [NumberField L]
    (f : Frame W p L) (hW : IsNormalizerCartanSetup W p) (hd : finrank ℚ F ≤ d) (hp : 10 ^ 40 ≤ p)
    {a b : F →+* L} (hab : a ≠ b) {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det ≠ 0)
    (hCompat92 : IsIsogenyAvoiding ψ (f.τ a) (f.τ b)) (Z : Finset (HeightOneSpectrum (𝓞 L)))
    (r : HeightOneSpectrum (𝓞 L) → ℕ)
    (hDataZ : ∀ w ∈ Z, (r w).Prime ∧ w.valuation L (r w : L) < 1 ∧ projectiveVanishingOrder w (6 * p : L) = 0 ∧
      0 ≤ projectiveVanishingOrder w (a (jInv2 W)) ∧ ∃ s : L ≃ₐ[ℚ] L,
        (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) ∧ (s : L →+* L).comp a = b ∧
          ((f.S s a).adjugate * ψ).trace = 0) :
    (∑ w ∈ Z, (projectiveVanishingOrder w (r w : L) : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
      16 * 10 ^ 30 * d ^ 2 * (2 * ht (jInv2 W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨hΔ, hWBound, hadj, -⟩ := hW
  have hF : 0 < finrank ℚ F := Module.finrank_pos
  have hdPos : 0 < d := hF.trans_le hd
  have hFinrankSqLe : finrank ℚ F ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hd 2
  have hj0 := j_inv_ne_zero_of_no_cm hΔ hWBound
  have hDeltaResult := j_inv_ne_1728_of_no_cm hΔ hWBound
  have haJNeZero : a (jInv2 W) ≠ 0 := (map_ne_zero a).2 hj0
  have hAJNe1728 : a (jInv2 W) ≠ 1728 := by
    intro h
    apply hDeltaResult
    apply a.injective
    rw [h, map_ofNat]
  have hbJNeZero : b (jInv2 W) ≠ 0 := (map_ne_zero b).2 hj0
  have hBJNe1728 : b (jInv2 W) ≠ 1728 := by
    intro h
    apply hDeltaResult
    apply b.injective
    rw [h, map_ofNat]
  have hab' : a (jInv2 W) ≠ b (jInv2 W) := fun h => hab (embeddings_eq_of_agree_on_generator hadj h)
  have hG := hLocalOrderBound L f.ι p ![f.τ a, f.τ b] ![a (jInv2 W), b (jInv2 W)] ![f.ξ a, f.ξ b] ψ Z
    (fun w => (projectiveVanishingOrder w (r w : L) : ℝ) / d ^ 2) hp ?_ hab' hψ hCompat92 ?_
  rotate_left
  · intro i
    fin_cases i
    · exact ⟨f.invariant a, haJNeZero, hAJNe1728, f.compat12 a⟩
    · exact ⟨f.invariant b, hbJNeZero, hBJNe1728, f.compat12 b⟩
  · intro w hw
    obtain ⟨hr, hrv, hValBounds, hValAux, s, hs, hcomp, hTraceHeight⟩ := hDataZ w hw
    obtain ⟨E, haJMem, hbJMem, hE⟩ := exists_common_field_finrank_le_sq a b (jInv2 W)
    have hFinrankELe : finrank ℚ E ≤ d ^ 2 := hE.trans hFinrankSqLe
    have hbs : b (jInv2 W) = s (a (jInv2 W)) := by rw [← hcomp]; rfl
    have hint : w.valuation L (a (jInv2 W)) ≤ 1 := valuation_le_one_of_order_nonneg3 hValAux
    have hpos : 0 < projectiveVanishingOrder w (a (jInv2 W) - b (jInv2 W)) := by
      refine vanishing_order_pos_of_valuation_lt_one (sub_ne_zero.2 hab') ?_
      rw [← Valuation.map_neg, neg_sub, hbs]
      exact hs _ hint
    refine ⟨hValBounds, hValAux, ?_, ?_, ?_, ⟨f.S s a, ?_, hTraceHeight, ?_⟩⟩
    · have := order_natCast_pos (L := L) hr.ne_zero hrv
      have : (0 : ℝ) < projectiveVanishingOrder w (r w : L) := by exact_mod_cast this
      positivity
    · exact order_lower_bound_of_subfield_degree E hr hFinrankELe hdPos (sub_mem haJMem hbJMem) hpos
    · intro c hc hcpos
      have hcMem : c ∈ E := by
        rcases hc with rfl | rfl
        · exact zero_mem E
        · simp
      exact order_lower_bound_of_subfield_degree E hr hFinrankELe hdPos (sub_mem haJMem hcMem) hcpos
    · exact inertia_root_exponent_eq_one f.root hValBounds hs (f.det s a)
    · intro k v hWitness
      have hact := f.galoisEquivariant s a k v
      rw [hcomp] at hact
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← hact]
      exact hs _ (fricke_integral_at_prime f.ι f.root hValBounds (f.invariant a) hValAux hWitness
        (f.compat12 a k v))
  have haJHeight : ht (a (jInv2 W)) = ht (jInv2 W) := by
    let := a.toAlgebra
    exact height_algebraMap_eq (jInv2 W)
  have hbJHeight : ht (b (jInv2 W)) = ht (jInv2 W) := by
    let := b.toAlgebra
    exact height_algebraMap_eq (jInv2 W)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, haJHeight, hbJHeight] at hG
  set negOrderSum := ∑ w ∈ Z, (projectiveVanishingOrder w (r w : L) : ℝ) * log (Ideal.absNorm w.asIdeal) with hNegOrderSum
  have hsum : ∑ w ∈ Z, (projectiveVanishingOrder w (r w : L) : ℝ) / d ^ 2 * log (Ideal.absNorm w.asIdeal) =
      negOrderSum / d ^ 2 := by
    rw [hNegOrderSum, Finset.sum_div]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [hsum] at hG
  have hP : (0 : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ) := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have hn : (0 : ℝ) < finrank ℚ L := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ L)
  have hD : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  have key : negOrderSum / finrank ℚ L = (p : ℝ) ^ (1 / 4 : ℝ) / 4 * (negOrderSum / d ^ 2) / finrank ℚ L *
      (4 * d ^ 2 / (p : ℝ) ^ (1 / 4 : ℝ)) := by
    field_simp
  rw [key]
  calc _ ≤ 4 * 10 ^ 30 * (ht (jInv2 W) + ht (jInv2 W) + log p ^ 3) *
        (4 * d ^ 2 / (p : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
    _ = _ := by ring

end ArithmeticResults.DegreeTheory
