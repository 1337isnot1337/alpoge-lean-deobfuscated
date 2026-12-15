import RationalAbc.RecursiveGrid.SeparateVariable
import RationalAbc.RecursiveGrid.ResultantWeights
import RationalAbc.RecursiveGrid.ResultantRatio

/-!
# Removing the largest rank by a resultant

Project 11, Q.M54146. Reading of Alpöge–Anonymous–Claude.
Triangular translation acts on the top variable by ordinary
Taylor translation and on the lower variables by a coefficient map.
Thus the same resultant works at every translation with the required
order. When the top rank is absent from P, keep P itself.
-/

open RationalAbcReading.WeightedCount.Support

noncomputable section
namespace RationalAbcReading.Preliminary.GridShift
open MvPolynomial
open scoped Polynomial ENNReal

namespace EliminateTop

theorem exponent_le_natDegree {σ k : Type*} [CommRing k] [DecidableEq σ] (y : σ)
    {P : MvPolynomial σ k} {a : σ →₀ ℕ} (ha : a ∈ P.support) : a y ≤ (asUnivariate y P).natDegree := by
  apply Polynomial.le_natDegree_of_ne_zero
  rw [MvPolynomial.ne_zero_iff]
  refine ⟨a - Finsupp.single y (a y), ?_⟩
  rw [coeff_asUnivariate, if_pos (by simp)]
  have : a - Finsupp.single y (a y) + Finsupp.single y (a y) = a :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr le_rfl)
  rw [this]; exact mem_support_iff.mp ha

theorem asUnivariate_translate {σ k : Type*} [CommRing k] [Nontrivial k] [DecidableEq σ] {rk : σ → ℕ}
    (hrk : Function.Injective rk) {l : ℕ} {y : σ} (hy : rk y = l)
    {τ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k} (hτ : Triangular rk τ)
    {P : MvPolynomial σ k} (hP : P ∈ supported k {v | rk v < l + 1}) :
    asUnivariate y (τ P) = Polynomial.taylor (τ (X y) - X y)
      ((asUnivariate y P).map (τ : MvPolynomial σ k →+* MvPolynomial σ k)) := by
  set c := τ (X y) - X y with hc
  have hcs : c ∈ supported k {v | rk v < l} := by have := hτ y; rwa [hy] at this
  have hyOutside : y ∉ {v | rk v < l} := by simp [hy]
  have hτC : ∀ a, τ (C a) = C a := fun a => by rw [← MvPolynomial.algebraMap_eq]; exact τ.commutes a
  rw [supported_eq_range_rename] at hP
  obtain ⟨P', rfl⟩ := hP
  have : ((asUnivariate y).comp (τ : MvPolynomial σ k →+* MvPolynomial σ k)).comp
      (rename ((↑) : {v | rk v < l + 1} → σ)).toRingHom =
      (((Polynomial.taylorAlgHom c).toRingHom).comp
        ((Polynomial.mapRingHom (τ : MvPolynomial σ k →+* MvPolynomial σ k)).comp (asUnivariate y))).comp
      (rename ((↑) : {v | rk v < l + 1} → σ)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [hτC, asUnivariate_constant]
    · intro u
      by_cases huy : (u : σ) = y
      · have htranslateY : τ (X y) = X y + c := by rw [hc]; ring
        simp [huy, htranslateY, asUnivariate_self, asUnivariate_of_omitted hyOutside hcs]
      · have hul : rk (u : σ) < l := by
          have h1 : rk (u : σ) < l + 1 := u.2
          have h2 : rk (u : σ) ≠ l := fun h => huy (hrk (h.trans hy.symm))
          omega
        have hτSupport : τ (X (u : σ)) ∈ supported k {v | rk v < l} := by
          have h1 := hτ (u : σ)
          have h2 : X (u : σ) ∈ supported k {v | rk v < l} := X_mem_supported.mpr hul
          have h3 : τ (X (u : σ)) - X (u : σ) ∈ supported k {v | rk v < l} :=
            supported_mono (fun v (hv : rk v < rk (u : σ)) => (lt_trans hv hul : rk v < l)) h1
          simpa using add_mem h3 h2
        simp [asUnivariate_other huy, asUnivariate_of_omitted hyOutside hτSupport]
  have := congrArg (fun f => f P') this
  simpa using this

end EliminateTop

variable {σ α k : Type*} [Field k] {w rk : σ → ℕ}
  {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}

theorem eliminate_top_rank (hw : ∀ v, 0 < w v) (hrk : Function.Injective rk) {P Q : MvPolynomial σ k}
    {N s M l : ℕ} (hP : P ≠ 0) (hPQ : IsRelPrime P Q)
    (hPl : P ∈ supported k {v | rk v < l + 1}) (hQl : Q ∈ supported k {v | rk v < l + 1})
    (hPN : UpperWeight w N P) (hQN : UpperWeight w N Q) (hs : 0 < s) (hM : N ≤ M * s) :
    ∃ (R : MvPolynomial σ k) (N' s' : ℕ), R ≠ 0 ∧ R ∈ supported k {v | rk v < l} ∧ UpperWeight w N' R ∧
      0 < s' ∧ N' ≤ 8 * (M + 1) ^ 2 * s' ∧
      ∀ τ, Triangular rk τ → LowerOrder w s (τ P) → LowerOrder w s (τ Q) → LowerOrder w s' (τ R) := by
  classical
  have already_lower : P ∈ supported k {v | rk v < l} →
      ∃ (R : MvPolynomial σ k) (N' s' : ℕ), R ≠ 0 ∧ R ∈ supported k {v | rk v < l} ∧
        UpperWeight w N' R ∧ 0 < s' ∧ N' ≤ 8 * (M + 1) ^ 2 * s' ∧
        ∀ τ, Triangular rk τ → LowerOrder w s (τ P) → LowerOrder w s (τ Q) → LowerOrder w s' (τ R) := by
    intro h
    refine ⟨P, N, s, hP, h, hPN, hs, ?_, fun τ _ h1 _ => h1⟩
    calc N ≤ M * s := hM
      _ ≤ 8 * (M + 1) ^ 2 * s := Nat.mul_le_mul_right _ (by nlinarith)
  by_cases hy : ∃ y, rk y = l
  swap
  · push Not at hy
    apply already_lower
    refine supported_mono ?_ hPl
    intro v hv
    simp only [Set.mem_ofPred_eq] at hv ⊢
    have := hy v; omega
  obtain ⟨y, hy⟩ := hy
  by_cases hδ1 : (EliminateTop.asUnivariate y P).natDegree = 0
  · apply already_lower
    rw [mem_supported] at hPl ⊢
    intro u hu
    have hu' := hu
    rw [Finset.mem_coe, mem_vars_iff_mem_support] at hu'
    obtain ⟨a, ha, hua⟩ := hu'
    have h1 : rk u < l + 1 := hPl hu
    have h2 : u ≠ y := by
      rintro rfl
      have := EliminateTop.exponent_le_natDegree u ha
      rw [hδ1] at this
      exact (Finsupp.mem_support_iff.mp hua) (by omega)
    have h3 : rk u ≠ l := fun h => h2 (hrk (h.trans hy.symm))
    show rk u < l
    omega
  have hdP := EliminateTop.degree_times_weight (y := y) hPN
  have hdQ := EliminateTop.degree_times_weight (y := y) hQN
  set F := EliminateTop.asUnivariate y P with hF
  set G := EliminateTop.asUnivariate y Q with hG
  have hsum := EliminateTop.resultant_ratio (δ := F.natDegree + G.natDegree) (W := w y) (M := M) (N := N)
    (by omega) (hw y) hs hM
    (by rw [Nat.add_mul]; omega)
  refine ⟨Polynomial.resultant F G F.natDegree G.natDegree, (F.natDegree + G.natDegree) * N,
    ∑ i ∈ Finset.range (F.natDegree + G.natDegree), (s - i * w y), ?_, ?_, ?_, hsum.1, hsum.2, ?_⟩
  ·
    have hrel : IsRelPrime (EliminateTop.separateVariable (k := k) y P) (EliminateTop.separateVariable y Q) := by
      intro d h1 h2
      have hu := hPQ (by simpa using map_dvd (EliminateTop.separateVariable y).symm h1)
        (by simpa using map_dvd (EliminateTop.separateVariable y).symm h2)
      simpa using hu.map (EliminateTop.separateVariable y)
    have hP' : EliminateTop.separateVariable (k := k) y P ≠ 0 :=
      fun h => hP ((EliminateTop.separateVariable y).injective (h.trans (map_zero _).symm))
    have hresultantNe := EliminateTop.resultant_ne_zero_of_isRelPrime hP' hrel
    have hresultant : Polynomial.resultant F G F.natDegree G.natDegree =
        rename (Subtype.val : {u // u ≠ y} → σ) (Polynomial.resultant (EliminateTop.separateVariable y P) (EliminateTop.separateVariable y Q)) := by
      rw [hF, hG, EliminateTop.natDegree_asUnivariate, EliminateTop.natDegree_asUnivariate, EliminateTop.asUnivariate_eq_map, EliminateTop.asUnivariate_eq_map,
        Polynomial.resultant_map_map]
      rfl
    rw [hresultant]
    intro h0
    apply hresultantNe
    exact rename_injective _ Subtype.val_injective (h0.trans (map_zero _).symm)
  ·
    exact EliminateTop.resultant_mem_subring (supported k {v | rk v < l}).toSubring
      (fun i => EliminateTop.coeff_support_below_rank hrk hy hPl i) (fun i => EliminateTop.coeff_support_below_rank hrk hy hQl i) _ _
  ·
    exact EliminateTop.resultant_degree (fun i => (EliminateTop.coeff_degree_bound hPN i).mono (Nat.sub_le _ _))
      (fun i => (EliminateTop.coeff_degree_bound hQN i).mono (Nat.sub_le _ _)) _ _
  ·
    intro τ hτ hτP hτQ
    have e1 : τ (Polynomial.resultant F G F.natDegree G.natDegree) =
        Polynomial.resultant (EliminateTop.asUnivariate y (τ P)) (EliminateTop.asUnivariate y (τ Q)) F.natDegree G.natDegree := by
      rw [EliminateTop.asUnivariate_translate hrk hy hτ hPl, EliminateTop.asUnivariate_translate hrk hy hτ hQl, EliminateTop.resultant_taylor_of_le _ _ _
        (Polynomial.natDegree_map_le) (Polynomial.natDegree_map_le), Polynomial.resultant_map_map]
      rfl
    rw [e1]
    exact EliminateTop.resultant_order (fun i => EliminateTop.coeff_order_bound hτP i) (fun i => EliminateTop.coeff_order_bound hτQ i) _ _

end RationalAbcReading.Preliminary.GridShift
